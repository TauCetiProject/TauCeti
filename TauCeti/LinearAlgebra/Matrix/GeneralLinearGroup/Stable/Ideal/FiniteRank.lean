/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Suslin
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.ClassMap
public import TauCeti.RingTheory.TwoSidedIdeal.Operations
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.CommutatorFormula

/-!
# The relative group `SK₁` in finite rank

Let `I` be an ideal of a commutative ring `A` and `n ≥ 3`. The relative elementary subgroup
`Eₙ(A, I)` is normal in `GLₙ(A)` by Suslin's theorem, and it lies in the principal congruence
subgroup `SLₙ(A, I)`, the kernel of `SLₙ(A) → SLₙ(A ⧸ I)`. The quotient

  `SK₁,ₙ(A, I) = SLₙ(A, I) ⧸ Eₙ(A, I)`

is the **unstable relative `SK₁`**. It measures how far the matrices of `SLₙ(A)` congruent to the
identity modulo `I` are from lying in `Eₙ(A, I)`, that is, from being products of conjugates by
elementary matrices of transvections `eᵢⱼ(t)` with `t ∈ I`. Its elements are classes of matrices
of determinant one, so the units congruent to `1` modulo `I` do not appear in it.

The groups `SK₁,ₙ(A, I)` are functorial in the pair `(A, I)`, extension of matrices by the identity
gives stabilization maps `SK₁,ₘ(A, I) → SK₁,ₙ(A, I)` for `m ≤ n`, and all of them map to the stable
group `SK₁(A, I)`. By the relative commutator formula, homomorphisms on `SK₁,ₙ(A, I)` are the
homomorphisms on `SLₙ(A, I)` that are invariant under conjugation by elementary matrices.

The condition `n ≥ 3` is the instance argument `Fact (3 ≤ n)`: it is what makes the quotient a
group.

## Main definitions

* `TauCeti.unstableSpecialIdealAlgebraicK1`: the group `SLₙ(A, I) ⧸ Eₙ(A, I)`.
* `TauCeti.unstableSpecialIdealAlgebraicK1.mk`: the class of a matrix of `SLₙ(A, I)`.
* `TauCeti.unstableSpecialIdealAlgebraicK1.lift`: the universal property.
* `TauCeti.unstableSpecialIdealAlgebraicK1.map`: functoriality in the pair `(A, I)`.
* `TauCeti.unstableSpecialIdealAlgebraicK1.stabilize`: the stabilization maps.
* `TauCeti.unstableSpecialIdealAlgebraicK1.toStable`: the homomorphism to the stable group
  `SK₁(A, I)`.

## Main results

* `TauCeti.unstableSpecialIdealAlgebraicK1.mk_eq_one_iff`: the class of a matrix is trivial exactly
  when the matrix lies in `Eₙ(A, I)`.
* `TauCeti.unstableSpecialIdealAlgebraicK1.toStable_surjective`: the homomorphism to `SK₁(A, I)` is
  surjective when `A` has Bass stable range at most `n`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §4 and §11.
* A. A. Suslin, *On the structure of the special linear group over polynomial rings*, Izv. Akad.
  Nauk SSSR Ser. Mat. 41 (1977), 235–252, §1.
-/

public section

noncomputable section

open Matrix (GeneralLinearGroup SpecialLinearGroup)

namespace TauCeti

variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

/-- **The relative group `SK₁` in rank `n`**, `SK₁,ₙ(A, I) = SLₙ(A, I) ⧸ Eₙ(A, I)`: the principal
congruence subgroup of level `I` in `SLₙ(A)` modulo the relative elementary subgroup. It is a group
for `n ≥ 3`. -/
abbrev unstableSpecialIdealAlgebraicK1 (n : ℕ) (I : Ideal A) : Type _ :=
  (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ⧸
    ((relativeElementarySubgroupGL (Fin n) I.toTwoSided).comap
      SpecialLinearGroup.toGL).subgroupOf (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker

namespace unstableSpecialIdealAlgebraicK1

variable {l m n : ℕ} [Fact (3 ≤ l)] [Fact (3 ≤ m)] [Fact (3 ≤ n)] {I : Ideal A} {J : Ideal B}
  {K : Ideal D}

/-! ### Classes of matrices -/

variable (n I) in
/-- The class in `SK₁,ₙ(A, I)` of a matrix of `SLₙ(A, I)`. -/
def mk : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →*
    unstableSpecialIdealAlgebraicK1 n I :=
  QuotientGroup.mk' _

/-- The coercion of `SLₙ(A, I)` into the quotient `SK₁,ₙ(A, I)` is the class map `mk`. -/
@[simp]
theorem coe_eq_mk (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    (g : unstableSpecialIdealAlgebraicK1 n I) = mk n I g :=
  (rfl)

/-- Every element of `SK₁,ₙ(A, I)` is the class of a matrix of `SLₙ(A, I)`. -/
theorem mk_surjective : Function.Surjective (mk n I) :=
  QuotientGroup.mk'_surjective _

/-- The class of a matrix of `SLₙ(A, I)` is trivial exactly when the matrix lies in the relative
elementary subgroup `Eₙ(A, I)`. -/
@[simp]
theorem mk_eq_one_iff {g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mk n I g = 1 ↔ SpecialLinearGroup.toGL (g : SpecialLinearGroup (Fin n) A) ∈
      relativeElementarySubgroupGL (Fin n) I.toTwoSided :=
  (QuotientGroup.eq_one_iff g).trans Subgroup.mem_subgroupOf

/-- Two matrices of `SLₙ(A, I)` have the same class exactly when they differ by a matrix of
`Eₙ(A, I)`. -/
theorem mk_eq_mk_iff {g h : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker} :
    mk n I g = mk n I h ↔ (SpecialLinearGroup.toGL (g : SpecialLinearGroup (Fin n) A))⁻¹ *
      SpecialLinearGroup.toGL (h : SpecialLinearGroup (Fin n) A) ∈
        relativeElementarySubgroupGL (Fin n) I.toTwoSided := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, mk_eq_one_iff, Subgroup.coe_mul, Subgroup.coe_inv,
    map_mul, map_inv]

/-- Conjugation by an elementary matrix does not change the class of a matrix of `SLₙ(A, I)`. -/
theorem mk_conjNormal {x : SpecialLinearGroup (Fin n) A}
    (hx : SpecialLinearGroup.toGL x ∈ elementarySubgroup (Fin n) A)
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    mk n I (MulAut.conjNormal x g) = mk n I g := by
  have h := Subgroup.commutator_mem_commutator (Subgroup.mem_comap.2 hx) g.property
  rw [commutator_comap_toGL_elementarySubgroup_ker_map_quotientMk
    (by simpa using Fact.out (p := 3 ≤ n)), Subgroup.mem_comap] at h
  rw [← div_eq_one, ← map_div, mk_eq_one_iff]
  simpa [div_eq_mul_inv, commutatorElement_def] using h

/-- The class of a transvection `eᵢⱼ(t)` with `t ∈ I` is trivial. -/
@[simp]
theorem mk_transvectionKer {i j : Fin n} (hij : i ≠ j) {t : A} (ht : t ∈ I) :
    mk n I (SpecialLinearGroup.transvectionKer hij ht) = 1 := by
  rw [mk_eq_one_iff, SpecialLinearGroup.coe_transvectionKer, toGL_transvection_eq_transvectionUnit]
  exact transvectionUnit_mem_relativeElementarySubgroupGL hij (Ideal.mem_toTwoSided.2 ht)

/-- At the zero ideal the group `SK₁,ₙ(A, 0)` is trivial. -/
instance subsingleton_bot : Subsingleton (unstableSpecialIdealAlgebraicK1 n (⊥ : Ideal A)) :=
  have : Subsingleton (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk (⊥ : Ideal A))).ker :=
    SpecialLinearGroup.ker_map_quotientMk_bot (n := Fin n) (R := A) ▸ inferInstance
  mk_surjective.subsingleton

/-- Homomorphisms on `SK₁,ₙ(A, I)` are equal when they agree on the classes of matrices. -/
@[ext]
theorem hom_ext {C : Type*} [Monoid C] {φ ψ : unstableSpecialIdealAlgebraicK1 n I →* C}
    (h : φ.comp (mk n I) = ψ.comp (mk n I)) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ h

/-! ### The universal property -/

section Lift

variable {C : Type*} [Monoid C]
  (κ : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)
  (hκ : ∀ x : SpecialLinearGroup (Fin n) A,
    SpecialLinearGroup.toGL x ∈ elementarySubgroup (Fin n) A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)

/-- **The universal property of `SK₁,ₙ(A, I)`**: a homomorphism on `SLₙ(A, I)` that is invariant
under conjugation by elementary matrices induces a homomorphism on `SK₁,ₙ(A, I)`. -/
def lift : unstableSpecialIdealAlgebraicK1 n I →* C :=
  QuotientGroup.lift _ κ <| by
    rw [← commutator_comap_toGL_elementarySubgroup_ker_map_quotientMk
      (by simpa using Fact.out (p := 3 ≤ n)), Subgroup.subgroupOf,
      ← Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) κ.ker]
    exact Subgroup.comap_mono (κ.commutator_le_map_ker_of_conjNormal hκ)

/-- The homomorphism induced by `κ` takes the value `κ g` at the class of `g`. -/
@[simp]
theorem lift_mk (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    lift κ hκ (mk n I g) = κ g :=
  (rfl)

end Lift

/-! ### Functoriality -/

/-- The homomorphism `SK₁,ₙ(A, I) →* SK₁,ₙ(B, J)` induced by a ring homomorphism `f : A →+* B`
carrying `I` into `J`. For `f = RingHom.id A` and `I ≤ J` it is the transition map between two
levels. -/
def map (f : A →+* B) (h : I ≤ J.comap f) :
    unstableSpecialIdealAlgebraicK1 n I →* unstableSpecialIdealAlgebraicK1 n J :=
  QuotientGroup.map _ _ (SpecialLinearGroup.kerMap f h) fun g hg ↦ by
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, SpecialLinearGroup.coe_kerMap,
      SpecialLinearGroup.toGL_map] at hg ⊢
    exact f.map_relativeElementarySubgroupGL_le (Ideal.toTwoSided_le_comap_toTwoSided_iff.2 h)
      (Subgroup.mem_map_of_mem _ hg)

/-- The induced homomorphism sends the class of `g` to the class of its image under `f`. -/
@[simp]
theorem map_mk (f : A →+* B) (h : I ≤ J.comap f)
    (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    map f h (mk n I g) = mk n J (SpecialLinearGroup.kerMap f h g) :=
  (rfl)

/-- The identity ring homomorphism induces the identity of `SK₁,ₙ(A, I)`. -/
@[simp]
theorem map_id :
    map (RingHom.id A) (Ideal.comap_id I).ge = MonoidHom.id (unstableSpecialIdealAlgebraicK1 n I) :=
  hom_ext <| MonoidHom.ext fun g ↦ by
    simp only [MonoidHom.comp_apply, map_mk, SpecialLinearGroup.kerMap_id, MonoidHom.id_apply]

/-- The induced homomorphisms compose according to the ring homomorphisms. -/
@[simp]
theorem map_map (g : B →+* D) (f : A →+* B) (hg : J ≤ K.comap g) (hf : I ≤ J.comap f)
    (x : unstableSpecialIdealAlgebraicK1 n I) :
    map g hg (map f hf x) = map (g.comp f) (hf.trans (Ideal.comap_mono hg)) x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  simp only [map_mk, SpecialLinearGroup.kerMap_kerMap]

/-! ### Stabilization -/

/-- **Stabilization** `SK₁,ₘ(A, I) →* SK₁,ₙ(A, I)` for `m ≤ n`: extension of matrices by the
identity. -/
def stabilize (hmn : m ≤ n) :
    unstableSpecialIdealAlgebraicK1 m I →* unstableSpecialIdealAlgebraicK1 n I :=
  QuotientGroup.map _ _ ((Fin.castLEEmb hmn).extendSLKer (Ideal.Quotient.mk I)) fun g hg ↦ by
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Function.Embedding.coe_extendSLKer,
      Function.Embedding.toGL_extendSL] at hg ⊢
    exact Function.Embedding.map_extendGL_relativeElementarySubgroupGL_le _
      (Subgroup.mem_map_of_mem _ hg)

/-- Stabilization sends the class of `g` to the class of its extension by the identity. -/
@[simp]
theorem stabilize_mk (hmn : m ≤ n)
    (g : (SpecialLinearGroup.map (n := Fin m) (Ideal.Quotient.mk I)).ker) :
    stabilize hmn (mk m I g) =
      mk n I ((Fin.castLEEmb hmn).extendSLKer (Ideal.Quotient.mk I) g) :=
  (rfl)

/-- Stabilization from a rank to itself is the identity. -/
@[simp]
theorem stabilize_refl : stabilize le_rfl = MonoidHom.id (unstableSpecialIdealAlgebraicK1 n I) :=
  hom_ext <| MonoidHom.ext fun g ↦ by
    have he : Fin.castLEEmb (le_refl n) = .refl (Fin n) := by ext; simp
    simp only [MonoidHom.comp_apply, stabilize_mk, he, Function.Embedding.extendSLKer_refl,
      MonoidHom.id_apply]

/-- Successive stabilizations compose. -/
@[simp]
theorem stabilize_stabilize (hlm : l ≤ m) (hmn : m ≤ n) (x : unstableSpecialIdealAlgebraicK1 l I) :
    stabilize hmn (stabilize hlm x) = stabilize (hlm.trans hmn) x := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  have he : (Fin.castLEEmb hlm).trans (Fin.castLEEmb hmn) = Fin.castLEEmb (hlm.trans hmn) := by
    ext; simp
  simp only [stabilize_mk, Function.Embedding.extendSLKer_extendSLKer, he]

/-- Stabilization is natural in the pair `(A, I)`. -/
@[simp]
theorem map_stabilize (hmn : m ≤ n) (f : A →+* B) (h : I ≤ J.comap f)
    (x : unstableSpecialIdealAlgebraicK1 m I) :
    map f h (stabilize hmn x) = stabilize hmn (map f h x) := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  simp only [stabilize_mk, map_mk, Function.Embedding.kerMap_extendSLKer]

/-! ### The stable group -/

variable (n I) in
/-- The homomorphism `SK₁,ₙ(A, I) →* SK₁(A, I)` to the stable relative group. -/
def toStable : unstableSpecialIdealAlgebraicK1 n I →* specialIdealAlgebraicK1 I.toTwoSided :=
  QuotientGroup.lift _ (specialIdealAlgebraicK1.mkSL n I) fun _ hg ↦
    specialIdealAlgebraicK1.mkSL_eq_one_iff.2 <|
      StableGeneralLinearGroup.of_mem_relativeElementarySubgroup (Subgroup.mem_subgroupOf.1 hg)

/-- The homomorphism to `SK₁(A, I)` sends the class of `g` to its stable class. -/
@[simp]
theorem toStable_mk (g : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    toStable n I (mk n I g) = specialIdealAlgebraicK1.mkSL n I g :=
  (rfl)

/-- The homomorphisms to `SK₁(A, I)` are compatible with stabilization. -/
@[simp]
theorem toStable_stabilize (hmn : m ≤ n) (x : unstableSpecialIdealAlgebraicK1 m I) :
    toStable n I (stabilize hmn x) = toStable m I x := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  simp only [stabilize_mk, toStable_mk, specialIdealAlgebraicK1.mkSL_extendSLKer_castLEEmb]

/-- The homomorphism to `SK₁(A, I)` is natural in the pair `(A, I)`. -/
@[simp]
theorem toStable_map (f : A →+* B) (h : I ≤ J.comap f) (x : unstableSpecialIdealAlgebraicK1 n I) :
    toStable n J (map f h x) = specialIdealAlgebraicK1.map f
      (Ideal.toTwoSided_le_comap_toTwoSided_iff.2 h) (toStable n I x) := by
  obtain ⟨g, rfl⟩ := mk_surjective x
  rw [map_mk, toStable_mk, toStable_mk, specialIdealAlgebraicK1.map_mkSL]

/-- **Surjective stability**: if `A` has Bass stable range at most `s` and `s ≤ n`, every element of
`SK₁(A, I)` comes from `SK₁,ₙ(A, I)`. -/
theorem toStable_surjective {s : ℕ} (hA : HasStableRangeLE A s) (hs : s ≤ n) :
    Function.Surjective (toStable n I) := fun x ↦
  have ⟨g, hg⟩ := specialIdealAlgebraicK1.mkSL_surjective hA hs x
  ⟨mk n I g, by rw [toStable_mk, hg]⟩

end unstableSpecialIdealAlgebraicK1

end TauCeti
