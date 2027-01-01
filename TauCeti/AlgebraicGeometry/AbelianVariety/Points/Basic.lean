/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial
public import TauCeti.AlgebraicGeometry.RationalPoint.Count
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.RationalPoint.FixedField
import TauCeti.AlgebraicGeometry.Scheme.OverPoints
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Separated
import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Points
import TauCeti.CategoryTheory.Monoidal.Cartesian.Hom

/-!
# The group of points of an abelian variety

For an abelian variety `A` over a field `K` and a commutative `K`-algebra `L`, the `L`-valued
points of `A` are the morphisms `Spec L ⟶ A` over `Spec K`. They form a commutative group, written
additively here as `A.Points L`. This is the group `A(L)` in which Mordell–Weil groups, Kummer
quotients and the coefficients of the Galois cohomology of `A` are taken.

The group is functorial in both arguments: a `K`-algebra homomorphism `L → M` induces
`Points.map : A.Points L →+ A.Points M`, a homomorphism `φ : A ⟶ B` induces
`Points.mapHom L φ : A.Points L →+ B.Points L`, and the two commute. The kernel of the map
induced by `[n]` is the `n`-torsion subgroup `AddSubgroup.torsionBy (A.Points L) n`. The maps of
torsion subgroups induced by `Points.map` and `Points.mapHom` are instances of
`TauCeti.torsionByMap`.

Points satisfy Galois descent in the following form: if `j : F → L` is a homomorphism of field
extensions of `K` whose image is the set of elements fixed by a family `S` of endomorphisms of
`L`, then a point of `A` over `L` comes from `F` exactly when it is fixed by `S`.

## Main definitions

* `AbelianVariety.Points`: the additive group `A(L)`.
* `AbelianVariety.Points.schemePointsEquiv`: the bijection from `A(L)` to the points of the scheme
  `A.toScheme` over `K` with values in `L`.
* `AbelianVariety.Points.map`: the map `A(L) → A(M)` of a `K`-algebra homomorphism `L → M`.
* `AbelianVariety.Points.mapEquiv`: the isomorphism `A(L) ≃ A(M)` of an isomorphism `L ≃ M`.
* `AbelianVariety.Points.mapHom`: the map `A(L) → B(L)` of a homomorphism `A ⟶ B`.
* `AbelianVariety.Points.kerMap`: the map from the kernel of `A(L) → B(L)` to that of `A(M) → B(M)`
  of a homomorphism `L → M`.
* `AbelianVariety.Points.baseChangeEquiv`: for a tower `K → L → M`, the points of `A.baseChange L`
  over `M` are the points of `A` over `M`.

## Main results

* `AbelianVariety.Points.map_mapHom`: extension of scalars commutes with homomorphisms.
* `AbelianVariety.Points.map_injective`: `A(L) → A(M)` is injective for an injective homomorphism
  `L → M`, so that the order of `A(L)` divides the order of `A(M)`
  (`CategoryTheory.Over.natCard_points_dvd_natCard_points`, for all separated group schemes).
* `AbelianVariety.Points.mem_range_map_iff`: Galois descent for points.
* `AbelianVariety.Points.ker_mapHom_mulBy`: the kernel of `[n]` on `A(L)` is the `n`-torsion.
* `AbelianVariety.Points.ker_mapHom_one_sub_pow_le_of_dvd`: the points fixed by `φ ^ m` are fixed
  by `φ ^ n` when `m ∣ n`, for an endomorphism `φ` of `A`.
* `AbelianVariety.natCard_points_eq_numberOfRationalPoints`: the order of `A(L)` is the number of
  `L`-valued points of the scheme `A`.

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

/-- The morphism of schemes underlying a point `P ∈ A(K)` is a section of the structure
morphism. -/
theorem toMul_left_comp_hom (P : A.Points K) :
    P.toMul.left ≫ A.toOver.hom = 𝟙 (Spec (.of K)) :=
  (Over.w P.toMul).trans (Spec.map_algebraMap_self K)

/-! ### Points of the underlying scheme -/

variable (A L) in
/-- **The points of `A` as points of its underlying scheme**: the bijection from `A(L)` to the
points over `K` of the scheme `A.toScheme` with values in `L`. It is
`TauCeti.SchemePointTopology.overHomEquiv`, with the structure morphism of `A` written as that of
the scheme `A.toScheme` over `Spec K`, the form used by results on arbitrary schemes over `K`. -/
noncomputable def schemePointsEquiv :
    A.Points L ≃ SchemePointTopology.Points (R := L) (A.toScheme ↘ Spec (.of K)) :=
  Additive.toMul.trans (SchemePointTopology.overHomEquiv L A.toOver)

/-- Corresponding points have the same underlying morphism of schemes. -/
@[simp]
theorem schemePointsEquiv_apply_val (P : A.Points L) :
    (schemePointsEquiv A L P).val = P.toMul.left :=
  SchemePointTopology.overHomEquiv_apply_val P.toMul

/-- The point of `A` of a point `x` of its underlying scheme has the same underlying morphism of
schemes. -/
@[simp]
theorem toMul_schemePointsEquiv_symm_left
    (x : SchemePointTopology.Points (R := L) (A.toScheme ↘ Spec (.of K))) :
    ((schemePointsEquiv A L).symm x).toMul.left = x.val := by
  rw [← schemePointsEquiv_apply_val, Equiv.apply_symm_apply]

/-! ### Extension of scalars -/

/-- **The map `A(L) → A(M)`** induced by a homomorphism `f : L →ₐ[K] M`: precomposition with
`Spec f`. -/
noncomputable def map (f : L →ₐ[K] M) : A.Points L →+ A.Points M :=
  CommGrp.pointsPrecomp (CommGrp.mk A.toOver) (specOverMap f)

/-- The point `map f P` is `P` precomposed with the morphism `Spec M ⟶ Spec L` over `Spec K`. -/
theorem toMul_map (f : L →ₐ[K] M) (P : A.Points L) :
    (map f P).toMul = specOverMap f ≫ P.toMul :=
  congrArg Additive.toMul (CommGrp.pointsPrecomp_apply (G := CommGrp.mk A.toOver) _ P)

/-- On underlying morphisms of schemes, `map f` is precomposition with `Spec f`. -/
@[simp]
theorem toMul_map_left (f : L →ₐ[K] M) (P : A.Points L) :
    (map f P).toMul.left = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ P.toMul.left := by
  rw [toMul_map, Over.comp_left, specOverMap_left]

@[simp]
theorem map_id : map (AlgHom.id K L) = AddMonoidHom.id (A.Points L) := by
  refine AddMonoidHom.ext fun P ↦ Additive.toMul.injective ?_
  rw [toMul_map, specOverMap_id, Category.id_comp, AddMonoidHom.id_apply]

/-- Extension of scalars is functorial. -/
@[simp]
theorem map_map (g : M →ₐ[K] N) (f : L →ₐ[K] M) (P : A.Points L) :
    map g (map f P) = map (g.comp f) P :=
  Additive.toMul.injective <| by
    simp only [toMul_map, specOverMap_comp, Category.assoc]

/-- The map on points depends only on the values of the algebra homomorphism. -/
theorem map_congr {f g : L →ₐ[K] M} (h : ∀ x, f x = g x) (P : A.Points L) : map f P = map g P := by
  rw [AlgHom.ext h]

/-- **The isomorphism `A(L) ≃ A(M)`** induced by an isomorphism `e : L ≃ₐ[K] M` of
`K`-algebras. -/
noncomputable def mapEquiv (e : L ≃ₐ[K] M) : A.Points L ≃+ A.Points M :=
  AddMonoidHom.toAddEquiv (map e.toAlgHom) (map e.symm.toAlgHom)
    (AddMonoidHom.ext fun P ↦ by simp) (AddMonoidHom.ext fun P ↦ by simp)

/-- The isomorphism of points induced by `e` is extension of scalars along `e`. -/
@[simp]
theorem mapEquiv_apply (e : L ≃ₐ[K] M) (P : A.Points L) : mapEquiv e P = map e.toAlgHom P :=
  (rfl)

/-- The inverse of the isomorphism of points induced by `e` is induced by the inverse of `e`. -/
@[simp]
theorem mapEquiv_symm (e : L ≃ₐ[K] M) : (mapEquiv (A := A) e).symm = mapEquiv e.symm :=
  (rfl)

open scoped CategoryTheory.Over in
/-- Extension of scalars along an automorphism `σ` of `L` over `K` is the action of `σ` on the
`L`-valued points of the scheme `A` over `K`. -/
theorem toMul_map_algEquiv (σ : L ≃ₐ[K] L) (P : A.Points L) :
    (map σ.toAlgHom P).toMul = σ • P.toMul :=
  Over.OverMorphism.ext <| by
    rw [toMul_map_left, Over.pointGaloisAction_smul_left, AlgHom.toRingHom_eq_coe,
      AlgEquiv.toAlgHom_toRingHom]

/-- The points of an abelian variety over a `K`-algebra `L` inject into its points over any larger
`K`-algebra. -/
theorem map_injective (f : L →ₐ[K] M) (hf : Function.Injective f) :
    Function.Injective (map f : A.Points L →+ A.Points M) := fun P Q h ↦
  Additive.toMul.injective <| A.toOver.specOverMap_comp_injective f hf <| by
    simpa only [toMul_map] using congrArg Additive.toMul h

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

/-- The quotient of two homomorphisms in the pointwise group law induces the difference of their
maps on points. -/
@[simp]
theorem mapHom_div (φ ψ : A ⟶ B) : mapHom L (φ / ψ) = mapHom L φ - mapHom L ψ := by
  rw [eq_sub_iff_add_eq, ← mapHom_mul, div_mul_cancel]

/-- The inverse of a homomorphism in the pointwise group law induces the negative of its map on
points. -/
@[simp]
theorem mapHom_inv (φ : A ⟶ B) : mapHom L φ⁻¹ = -mapHom L φ := by
  rw [eq_neg_iff_add_eq_zero, ← mapHom_mul, inv_mul_cancel, mapHom_one]

/-- The `n`-th power of a homomorphism in the pointwise group law induces `n` times its map on
points. -/
@[simp]
theorem mapHom_pow (φ : A ⟶ B) (n : ℕ) : mapHom L (φ ^ n) = n • mapHom L φ := by
  induction n with
  | zero => rw [pow_zero, mapHom_one, zero_nsmul]
  | succ n ih => rw [pow_succ, mapHom_mul, ih, succ_nsmul]

/-- The `n`-th power of a homomorphism in the pointwise group law, for an integer `n`, induces `n`
times its map on points. -/
@[simp]
theorem mapHom_zpow (φ : A ⟶ B) (n : ℤ) : mapHom L (φ ^ n) = n • mapHom L φ := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, mapHom_pow, natCast_zsmul]
  | negSucc n => rw [zpow_negSucc, mapHom_inv, mapHom_pow, negSucc_zsmul]

/-- The endomorphism `[n]` multiplies points by `n`. -/
@[simp]
theorem mapHom_mulBy (n : ℤ) (P : A.Points L) : mapHom L (mulBy A n) P = n • P :=
  Additive.toMul.injective <| by rw [toMul_mapHom, comp_toOverHom_mulBy, toMul_zsmul]

/-- The kernel of `[n]` on the points is the `n`-torsion subgroup `A(L)[n]`. -/
theorem ker_mapHom_mulBy (n : ℤ) :
    (mapHom L (mulBy A n)).ker = AddSubgroup.torsionBy (A.Points L) n := by
  ext P
  rw [AddMonoidHom.mem_ker, mapHom_mulBy]
  exact (Submodule.mem_torsionBy_iff n P).symm

/-- The kernel of `1 - φ` on the points, for an endomorphism `φ` of `A`, consists of the points
fixed by `φ`. -/
theorem mem_ker_mapHom_one_sub_iff (φ : End A) {P : A.Points L} :
    P ∈ (mapHom L (1 - φ).toHom).ker ↔ mapHom L φ.toHom P = P := by
  have h : mapHom L (1 - φ).toHom P = P - mapHom L φ.toHom P := by simp
  rw [AddMonoidHom.mem_ker, h, sub_eq_zero, eq_comm]

/-- **The points fixed by the powers of an endomorphism increase with divisibility.** For an
endomorphism `φ` of `A` and `m ∣ n`, the kernel of `1 - φ ^ m` on the points is contained in the
kernel of `1 - φ ^ n`. -/
theorem ker_mapHom_one_sub_pow_le_of_dvd (φ : End A) {m n : ℕ} (h : m ∣ n) :
    (mapHom L (1 - φ ^ m).toHom).ker ≤ (mapHom L (1 - φ ^ n).toHom).ker := by
  obtain ⟨c, rfl⟩ := h
  intro P hP
  rw [AddMonoidHom.mem_ker] at hP ⊢
  rw [pow_mul, ← geom_sum_mul_neg, End.toHom_mul, mapHom_comp, AddMonoidHom.comp_apply, hP,
    map_zero]

/-- **Extension of scalars commutes with homomorphisms of abelian varieties.** -/
theorem map_mapHom (f : L →ₐ[K] M) (φ : A ⟶ B) (P : A.Points L) :
    map f (mapHom L φ P) = mapHom M φ (map f P) :=
  Additive.toMul.injective <| by simp only [toMul_map, toMul_mapHom, Category.assoc]

/-- **The map from the kernel of `A(L) → B(L)` to the kernel of `A(M) → B(M)`** induced by a
homomorphism `f : L →ₐ[K] M`: extension of scalars along `f`. -/
noncomputable def kerMap (f : L →ₐ[K] M) (φ : A ⟶ B) : (mapHom L φ).ker →+ (mapHom M φ).ker :=
  (map f).restrict (M' := (mapHom L φ).ker.toAddSubmonoid)
    (N' := (mapHom M φ).ker.toAddSubmonoid) <| AddMonoidHom.ker_le_comap_ker_of_comp_eq
      (AddMonoidHom.ext (map_mapHom f φ) : (map f).comp (mapHom L φ) = (mapHom M φ).comp (map f))

/-- On underlying points, `kerMap f φ` is extension of scalars along `f`. -/
@[simp]
theorem coe_kerMap_apply (f : L →ₐ[K] M) (φ : A ⟶ B) (P : (mapHom L φ).ker) :
    (kerMap f φ P : A.Points M) = map f P :=
  (rfl)

@[simp]
theorem kerMap_id (φ : A ⟶ B) : kerMap (AlgHom.id K L) φ = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun P ↦ Subtype.ext (by simp)

@[simp]
theorem kerMap_kerMap {N : Type u} [CommRing N] [Algebra K N] (g : M →ₐ[K] N) (f : L →ₐ[K] M)
    (φ : A ⟶ B) (P : (mapHom L φ).ker) : kerMap g φ (kerMap f φ P) = kerMap (g.comp f) φ P :=
  Subtype.ext (by simp)

/-- Extension of scalars along an injective homomorphism is injective on kernels. -/
theorem kerMap_injective (f : L →ₐ[K] M) (hf : Function.Injective f) (φ : A ⟶ B) :
    Function.Injective (kerMap f φ) :=
  AddMonoidHom.restrict_injective _ (map_injective f hf)

/-- The trivial abelian variety has exactly one point over every `K`-algebra. -/
noncomputable instance uniqueTrivial : Unique ((trivial K).Points L) where
  default := 0
  uniq _ := Additive.toMul.injective ((isTerminalTrivialToOver K).hom_ext _ _)

/-! ### Base change of the abelian variety -/

section BaseChange

variable (A) (L M : Type u) [Field L] [Algebra K L] [CommRing M] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- **The points of a base change are the points of the original variety**: for a tower
`K → L → M`, the group `(A.baseChange L)(M)` is `A(M)`, by projection to `A`. -/
noncomputable def baseChangeEquiv : (A.baseChange L).Points M ≃+ A.Points M :=
  ((baseChangePointMulEquiv A L _).trans
    (Hom.mulEquivCongrLeft (overMapObjOverMkIsoOverMk K L M) A.toOver)).toAdditive

variable {A L M}

/-- The comparison of points composes a point of `A.baseChange L` with the projection to `A`. -/
@[simp]
theorem toMul_baseChangeEquiv_left (P : (A.baseChange L).Points M) :
    (baseChangeEquiv A L M P).toMul.left = P.toMul.left ≫ A.baseChangeπ L := by
  unfold baseChangeEquiv
  simp

/-- The comparison of points commutes with extension of scalars. -/
theorem baseChangeEquiv_map [Algebra L N] [IsScalarTower K L N]
    (f : M →ₐ[L] N) (P : (A.baseChange L).Points M) :
    baseChangeEquiv A L N (map f P) = map (f.restrictScalars K) (baseChangeEquiv A L M P) := by
  ext1
  simp only [toMul_baseChangeEquiv_left, toMul_map_left, Category.assoc,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_restrictScalars]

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

/-- For a field `L`, the order of the group `A(L)` is the number of `L`-valued points of the scheme
`A` over `K`. Both are `0` when `A(L)` is infinite. -/
theorem natCard_points_eq_numberOfRationalPoints (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] : Nat.card (A.Points L) = A.toOver.hom.numberOfRationalPoints L := by
  rw [Scheme.Hom.numberOfRationalPoints_def]
  exact Nat.card_congr (Additive.toMul.trans (SchemePointTopology.overHomEquiv L A.toOver))

end TauCeti.AlgebraicGeometry.AbelianVariety
