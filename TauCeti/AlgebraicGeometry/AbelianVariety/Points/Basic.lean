/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.RationalPoint.FixedField

/-!
# The group of points of an abelian variety

For an abelian variety `A` over a field `K` and a commutative `K`-algebra `L`, the `L`-valued
points of `A` are the morphisms `Spec L ⟶ A` over `Spec K`. They form a commutative group, written
additively here as `A.Points L`. This is the group `A(L)` in which Mordell–Weil groups, Kummer
quotients and the coefficients of the Galois cohomology of `A` are taken.

The group is functorial in both arguments: a `K`-algebra homomorphism `L → M` induces
`Points.map : A.Points L →+ A.Points M`, a homomorphism `φ : A ⟶ B` induces
`Points.mapHom L φ : A.Points L →+ B.Points L`, and the two commute. The kernel of the map
induced by `[n]` is the `n`-torsion subgroup `A.torsion n L`.

Points satisfy Galois descent in the following form: if `j : F → L` is a homomorphism of field
extensions of `K` whose image is the set of elements fixed by a family `S` of endomorphisms of
`L`, then a point of `A` over `L` comes from `F` exactly when it is fixed by `S`.

## Main definitions

* `AbelianVariety.Points`: the additive group `A(L)`.
* `AbelianVariety.Points.map`: the map `A(L) → A(M)` of a `K`-algebra homomorphism `L → M`.
* `AbelianVariety.Points.mapHom`: the map `A(L) → B(L)` of a homomorphism `A ⟶ B`.
* `AbelianVariety.torsion`: the kernel `A(L)[n]` of `[n]` on `A(L)`.
* `AbelianVariety.Points.baseChangeEquiv`: for a tower `K → L → M`, the points of `A.baseChange L`
  over `M` are the points of `A` over `M`.

## Main results

* `AbelianVariety.Points.map_mapHom`: extension of scalars commutes with homomorphisms.
* `AbelianVariety.Points.map_injective`: `A(L) → A(M)` is injective for `L` a field.
* `AbelianVariety.Points.mem_range_map_iff`: Galois descent for points.
* `AbelianVariety.mem_torsion_iff`: membership in `A(L)[n]` is `n • P = 0`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- **The group `A(L)` of `L`-valued points** of an abelian variety `A` over `K`, for a
commutative `K`-algebra `L`: the morphisms `Spec L ⟶ A` over `Spec K`, with the group law of `A`
written additively. -/
noncomputable abbrev Points (A : AbelianVariety K) (L : Type u) [CommRing L] [Algebra K L] :
    Type u :=
  Additive (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ A.toOver)

namespace Points

variable {A B C : AbelianVariety K} {L M N : Type u} [CommRing L] [Algebra K L]
  [CommRing M] [Algebra K M] [CommRing N] [Algebra K N]

/-- Two points are equal when their underlying morphisms of schemes are. -/
@[ext]
theorem ext {P Q : A.Points L} (h : P.toMul.left = Q.toMul.left) : P = Q :=
  Additive.toMul.injective (Over.OverMorphism.ext h)

/-! ### Extension of scalars -/

/-- **The map `A(L) → A(M)`** induced by a homomorphism `f : L →ₐ[K] M`: precomposition with
`Spec f`. -/
noncomputable def map (f : L →ₐ[K] M) : A.Points L →+ A.Points M :=
  MonoidHom.toAdditive
    { toFun := (specOverMap f ≫ ·)
      map_one' := MonObj.comp_one _
      map_mul' := MonObj.comp_mul _ }

/-- The point `map f P` is `P` precomposed with the morphism `Spec M ⟶ Spec L` over `Spec K`. -/
theorem toMul_map (f : L →ₐ[K] M) (P : A.Points L) :
    (map f P).toMul = specOverMap f ≫ P.toMul :=
  (rfl)

/-- On underlying morphisms of schemes, `map f` is precomposition with `Spec f`. -/
@[simp]
theorem toMul_map_left (f : L →ₐ[K] M) (P : A.Points L) :
    (map f P).toMul.left = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ P.toMul.left := by
  rw [toMul_map, Over.comp_left, specOverMap_left]

@[simp]
theorem map_id : map (AlgHom.id K L) = AddMonoidHom.id (A.Points L) := by
  refine AddMonoidHom.ext fun P ↦ ext ?_
  rw [toMul_map_left, AddMonoidHom.id_apply]
  exact (congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)

/-- Extension of scalars is functorial. -/
@[simp]
theorem map_map (g : M →ₐ[K] N) (f : L →ₐ[K] M) (P : A.Points L) :
    map g (map f P) = map (g.comp f) P := by
  ext
  simp only [toMul_map_left, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The points of an abelian variety over a field inject into its points over any nonzero
extension ring. -/
theorem map_injective {F : Type u} [Field F] [Algebra K F] [Nontrivial M] (f : F →ₐ[K] M) :
    Function.Injective (map f : A.Points F →+ A.Points M) := fun P Q h ↦ by
  ext1
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom f.toRingHom)), ← toMul_map_left,
    ← toMul_map_left, h]

/-- **Galois descent for points.** Let `j : F → E` be a homomorphism of field extensions of `K`
whose image is the set of elements of `E` fixed by a family `S` of endomorphisms. A point of `A`
over `E` comes from a point over `F` exactly when it is fixed by every `σ ∈ S`. -/
theorem mem_range_map_iff {F E : Type u} [Field F] [Field E] [Algebra K F] [Algebra K E]
    (j : F →ₐ[K] E) (S : Set (E →ₐ[K] E)) (hj : Set.range j = {a | ∀ σ ∈ S, σ a = a})
    {P : A.Points E} :
    P ∈ (map j : A.Points F →+ A.Points E).range ↔ ∀ σ ∈ S, map σ P = P := by
  have hσj (σ) (hσ : σ ∈ S) : σ.comp j = j :=
    AlgHom.ext fun a ↦ (hj.le (Set.mem_range_self a) : _) σ hσ
  refine ⟨?_, fun hP ↦ ?_⟩
  · rintro ⟨Q, rfl⟩ σ hσ
    rw [map_map, hσj σ hσ]
  · let S' : Set (E →+* E) := (↑) '' S
    have hj' : Set.range j = {a | ∀ σ ∈ S', σ a = a} := by
      rw [hj]
      ext a
      simp [S']
    let e := j.fromSpecOverEquivOfRangeEq S' hj' A.toOver.hom
    obtain ⟨g, hg⟩ := e.surjective ⟨P.toMul.left, Over.w P.toMul, by
      rintro _ ⟨σ, hσ, rfl⟩
      exact (toMul_map_left σ P).symm.trans congr(($(hP σ hσ)).toMul.left)⟩
    refine ⟨.ofMul (Over.homMk g.val g.property), ?_⟩
    ext1
    rw [toMul_map_left]
    exact (j.coe_fromSpecOverEquivOfRangeEq_apply S' hj' _ g).symm.trans (congrArg Subtype.val hg)

/-! ### Homomorphisms of abelian varieties -/

variable (L) in
/-- **The map `A(L) → B(L)`** induced by a homomorphism `φ : A ⟶ B` of abelian varieties:
postcomposition with `φ`. -/
noncomputable def mapHom (φ : A ⟶ B) : A.Points L →+ B.Points L :=
  (IsMonHom.monoidHom (Hom.toOverHom φ) _).toAdditive

/-- The point `mapHom L φ P` is `P` postcomposed with `φ`. -/
@[simp]
theorem toMul_mapHom (φ : A ⟶ B) (P : A.Points L) :
    (mapHom L φ P).toMul = P.toMul ≫ Hom.toOverHom φ :=
  (rfl)

@[simp]
theorem mapHom_id : mapHom L (𝟙 A) = AddMonoidHom.id (A.Points L) :=
  AddMonoidHom.ext fun P ↦ Additive.toMul.injective <| by
    rw [toMul_mapHom, Hom.toOverHom_id, Category.comp_id, AddMonoidHom.id_apply]

/-- The map on points is functorial in the abelian variety. -/
theorem mapHom_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    mapHom L (φ ≫ ψ) = (mapHom L ψ).comp (mapHom L φ) :=
  AddMonoidHom.ext fun P ↦ Additive.toMul.injective <| by
    simp only [AddMonoidHom.comp_apply, toMul_mapHom, Hom.toOverHom_comp, Category.assoc]

/-- The product of two homomorphisms in the pointwise group law induces the sum of their maps on
points. -/
@[simp]
theorem mapHom_mul (φ ψ : A ⟶ B) : mapHom L (φ * ψ) = mapHom L φ + mapHom L ψ :=
  AddMonoidHom.ext fun P ↦ Additive.toMul.injective <| by
    simp only [add_apply, toMul_mapHom, toMul_add, Hom.toOverHom_mul, MonObj.comp_mul]

/-- The trivial homomorphism induces the zero map on points. -/
@[simp]
theorem mapHom_one : mapHom L (1 : A ⟶ B) = 0 :=
  AddMonoidHom.ext fun P ↦ Additive.toMul.injective <| by
    rw [toMul_mapHom, Hom.toOverHom_one, MonObj.comp_one, zero_apply, toMul_zero]

/-- The endomorphism `[n]` multiplies points by `n`. -/
@[simp]
theorem mapHom_mulBy (n : ℤ) (P : A.Points L) : mapHom L (mulBy A n) P = n • P :=
  Additive.toMul.injective <| by rw [toMul_mapHom, comp_toOverHom_mulBy, toMul_zsmul]

/-- **Extension of scalars commutes with homomorphisms of abelian varieties.** -/
theorem map_mapHom (f : L →ₐ[K] M) (φ : A ⟶ B) (P : A.Points L) :
    map f (mapHom L φ P) = mapHom M φ (map f P) :=
  Additive.toMul.injective <| by simp only [toMul_map, toMul_mapHom, Category.assoc]

/-- The trivial abelian variety has exactly one point over every `K`-algebra. -/
noncomputable instance uniqueTrivial : Unique ((trivial K).Points L) where
  default := 0
  uniq _ := Additive.toMul.injective ((isTerminalTrivialToOver K).hom_ext _ _)

/-! ### Base change of the abelian variety -/

section BaseChange

variable (A) (L M : Type u) [Field L] [Algebra K L] [CommRing M] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- For a tower `K → L → M`, restricting the base of the test scheme `Spec M` from `Spec L` to
`Spec K` gives `Spec M` with its structure morphism over `Spec K`. -/
private noncomputable def specOverMapIso :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L M)))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) :=
  Over.isoMk (Iso.refl _) <| by
    simp only [Iso.refl_hom, Category.id_comp, Over.mk_hom, Over.map_obj_hom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K L M]

/-- **The points of a base change are the points of the original variety**: for a tower
`K → L → M`, the group `(A.baseChange L)(M)` is `A(M)`, by projection to `A`. -/
noncomputable def baseChangeEquiv : (A.baseChange L).Points M ≃+ A.Points M :=
  ((baseChangePointMulEquiv A L _).trans
    { toFun x := (specOverMapIso L M).inv ≫ x
      invFun x := (specOverMapIso L M).hom ≫ x
      left_inv _ := Iso.hom_inv_id_assoc _ _
      right_inv _ := Iso.inv_hom_id_assoc _ _
      map_mul' := MonObj.comp_mul _ }).toAdditive

variable {A L M}

/-- The comparison of points composes a point of `A.baseChange L` with the projection to `A`. -/
@[simp]
theorem toMul_baseChangeEquiv_left (P : (A.baseChange L).Points M) :
    (baseChangeEquiv A L M P).toMul.left = P.toMul.left ≫ A.baseChangeπ L := by
  refine Eq.trans ?_ (baseChangePointMulEquiv_apply_left_eq_comp_baseChangeπ A L _ P.toMul)
  exact Category.id_comp _

/-- The comparison of points commutes with extension of scalars. -/
theorem baseChangeEquiv_map [Algebra L N] [IsScalarTower K L N]
    (f : M →ₐ[L] N) (P : (A.baseChange L).Points M) :
    baseChangeEquiv A L N (map f P) = map (f.restrictScalars K) (baseChangeEquiv A L M P) := by
  ext1
  simp only [toMul_baseChangeEquiv_left, toMul_map_left, Category.assoc]
  rfl

/-- The comparison of points commutes with homomorphisms of abelian varieties. -/
theorem baseChangeEquiv_mapHom (φ : A ⟶ B) (P : (A.baseChange L).Points M) :
    baseChangeEquiv B L M (mapHom M (Hom.baseChange φ L) P) =
      mapHom M φ (baseChangeEquiv A L M P) := by
  ext1
  rw [toMul_baseChangeEquiv_left, toMul_mapHom, toMul_mapHom, Over.comp_left, Over.comp_left,
    toMul_baseChangeEquiv_left, Category.assoc, Category.assoc,
    (isPullback_toSchemeHom_baseChange φ L).w]

end BaseChange

end Points

/-! ### Torsion -/

/-- **The `n`-torsion subgroup `A(L)[n]`**: the kernel of the map induced by `[n]` on the
`L`-valued points of `A`. -/
noncomputable def torsion (A : AbelianVariety K) (n : ℤ) (L : Type u) [CommRing L] [Algebra K L] :
    AddSubgroup (A.Points L) :=
  (Points.mapHom L (mulBy A n)).ker

variable {A B : AbelianVariety K} {L M : Type u} [CommRing L] [Algebra K L] [CommRing M]
  [Algebra K M]

/-- A point is `n`-torsion exactly when `n` times it vanishes. -/
@[simp]
theorem mem_torsion_iff {n : ℤ} {P : A.Points L} : P ∈ A.torsion n L ↔ n • P = 0 := by
  rw [torsion, AddMonoidHom.mem_ker, Points.mapHom_mulBy]

/-- The kernel of `[n]` on points is the `n`-torsion subgroup of the group of points. -/
theorem torsion_eq_torsionBy (n : ℤ) : A.torsion n L = AddSubgroup.torsionBy (A.Points L) n := by
  ext P
  rw [mem_torsion_iff]
  exact (Submodule.mem_torsionBy_iff n P).symm

@[simp]
theorem torsion_one : A.torsion 1 L = ⊥ := by
  ext P
  rw [mem_torsion_iff, one_smul, AddSubgroup.mem_bot]

@[simp]
theorem torsion_zero : A.torsion 0 L = ⊤ := by
  ext P
  simp only [mem_torsion_iff, zero_smul, AddSubgroup.mem_top]

/-- The `n`-torsion is contained in the `m`-torsion when `n` divides `m`. -/
theorem torsion_le_torsion_of_dvd {n m : ℤ} (h : n ∣ m) : A.torsion n L ≤ A.torsion m L := by
  obtain ⟨k, rfl⟩ := h
  intro P hP
  rw [mem_torsion_iff] at hP ⊢
  rw [mul_comm, mul_smul, hP, smul_zero]

/-- Extension of scalars carries `n`-torsion points to `n`-torsion points. -/
theorem torsion_le_comap_map (f : L →ₐ[K] M) (n : ℤ) :
    A.torsion n L ≤ (A.torsion n M).comap (Points.map f) := fun P hP ↦ by
  rw [mem_torsion_iff] at hP
  rw [AddSubgroup.mem_comap, mem_torsion_iff, ← map_zsmul, hP, map_zero]

/-- Homomorphisms of abelian varieties carry `n`-torsion points to `n`-torsion points. -/
theorem torsion_le_comap_mapHom (φ : A ⟶ B) (n : ℤ) :
    A.torsion n L ≤ (B.torsion n L).comap (Points.mapHom L φ) := fun P hP ↦ by
  rw [mem_torsion_iff] at hP
  rw [AddSubgroup.mem_comap, mem_torsion_iff, ← map_zsmul, hP, map_zero]

end TauCeti.AlgebraicGeometry.AbelianVariety
