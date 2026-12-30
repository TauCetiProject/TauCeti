/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight
import Mathlib.RingTheory.Flat.Domain
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Tensor

/-!
# Highest weight vectors for a cocharacter of a diagonalizable group

Let `G = Spec H` be an affine group over a commutative ring, `π : H → R[X]` the coordinate map of a
homomorphism `D(X) → G`, and `ψ` a cocharacter of `D(X)`, with `l = π.cocharacter ψ` the resulting
cocharacter of `G`. A highest weight vector of a representation of `G` is a nonzero weight vector
for `D(X)` fixed by the dynamic unipotent subgroup `U(l)`, and its weight is a highest weight of the
representation. Representations are comodules over `H`, finite or not, and the two conditions are
read off the coaction.

For a split reductive group with a split maximal torus `T` and a Borel subgroup `B` containing `T`,
one takes `D(X) = T` and for `ψ` a cocharacter that is positive on the roots of `B`; then `U(l)` is
the unipotent radical of `B`, and these are the highest weight vectors of the classical theory.

This file has the part of the theory that needs no smoothness, connectedness or centralizer
hypothesis on `G`. The definitions and the image of a highest weight vector under a morphism make
sense over any commutative ring. The other results have further hypotheses, which over a field all
hold:

* a nonzero representation has a highest weight when `H` is a flat module;
* an injective morphism reflects highest weight vectors when the coordinate ring of `U(l)` is flat,
  and for the inclusion of a subrepresentation `H` is assumed to be flat as well;
* the tensor product of two highest weight vectors is one as soon as it is nonzero, for instance
  when the two representations are torsion-free modules over a ring without zero divisors;
* a highest weight is a highest weight of a simple subquotient over a field.

The theorems that use the density of the big cell are in
`TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Simple`.

## Main definitions

* `BialgHom.IsHighestWeightVector`: highest weight vectors.
* `BialgHom.IsHighestWeight`: highest weights of a representation.

## Main results

* `BialgHom.isHighestWeightVector_id_iff`: for `G = D(X)`, the highest weight vectors are the
  nonzero weight vectors.
* `BialgHom.IsHighestWeightVector.corestrict`: a highest weight vector for `G` is a highest weight
  vector for the restriction to `G'` along a homomorphism `G' → G`.
* `BialgHom.isHighestWeightVector_of_forall_cocharacterWeightSpace_eq_bot`: a nonzero vector of
  weight `x` for `D(X)` is a highest weight vector if all weights of `ψ` are at most `⟨x, ψ⟩`.
* `BialgHom.exists_isHighestWeight`: if `H` is a flat module, a nonzero representation has a highest
  weight.
* `BialgHom.IsHighestWeightVector.tmul_of_ne_zero`: a nonzero tensor product of highest weight
  vectors of weights `x` and `y` is a highest weight vector of weight `x * y`.
* `BialgHom.IsHighestWeightVector.tmul`: over a ring without zero divisors, the tensor product of
  highest weight vectors of weights `x` and `y` of torsion-free representations is a highest weight
  vector of weight `x * y`.
* `BialgHom.IsHighestWeightVector.mem_range_of_basis_cyclic`: over a field, the weight of a highest
  weight vector is among the weights of each basis of weight vectors of the subrepresentation that
  the vector generates.
* `BialgHom.IsHighestWeight.exists_isSimpleOrder_subquotient`: over a field, a highest weight of a
  representation is a highest weight of a simple subquotient.
* `BialgHom.IsHighestWeight.exists_isSimpleOrder_subquotient_tensor`: over a field, the highest
  weights of the simple representations are closed under products.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §§31.2 and 31.3.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]

/-- **Highest weight vectors.** Let `π` present a homomorphism `D(X) → G = Spec H` from the
diagonalizable group with character group `X`, let `ψ` be a cocharacter of `D(X)` and `l` the
resulting cocharacter of `G`. A vector `v` of a representation `V` of `G` is a highest weight vector
of weight `x` when it is nonzero, has weight `x` for `D(X)`, and is fixed by the dynamic unipotent
subgroup `U(l)`: its coaction `∑ v₀ ⊗ v₁` satisfies `∑ v₀ ⊗ q(v₁) = v ⊗ 1`, where `q` is the
restriction of functions from `G` to `U(l)`.

The conditions are on the coaction, not on the rational points of `D(X)` and `U(l)`, which can be
too few to detect them. -/
structure IsHighestWeightVector {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]
    (π : H →ₐc[R] MonoidAlgebra R X) (ψ : X →* Multiplicative ℤ) (x : X) (v : V) : Prop where
  /-- A highest weight vector is nonzero. -/
  ne_zero : v ≠ 0
  /-- A highest weight vector of weight `x` is a vector of weight `x` for `D(X)`. -/
  mem_weightSpace : v ∈ weightSpace V π.toCoalgHom x
  /-- The dynamic unipotent subgroup `U(l)` fixes a highest weight vector. -/
  lTensor_coact_eq_tmul_one :
    (Ideal.Quotient.mkₐ R (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap.lTensor
      V (Comodule.coact v) = v ⊗ₜ[R] 1

/-- The character `x` of `D(X)` is a **highest weight** of the representation `V` of `G` when `V`
has a highest weight vector of weight `x`. Here `π` presents a homomorphism `D(X) → G` and `ψ` is a
cocharacter of `D(X)`. -/
def IsHighestWeight (π : H →ₐc[R] MonoidAlgebra R X) (ψ : X →* Multiplicative ℤ) (V : Type*)
    [AddCommMonoid V] [Module R V] [Comodule R H V] (x : X) : Prop :=
  ∃ v : V, π.IsHighestWeightVector ψ x v

variable {π : H →ₐc[R] MonoidAlgebra R X} {ψ : X →* Multiplicative ℤ} {x y : X}

section Basic

variable {V W : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]
  [AddCommMonoid W] [Module R W] [Comodule R H W] {v : V}

/-- A highest weight of `V` is the weight of a highest weight vector of `V`. -/
theorem isHighestWeight_iff :
    π.IsHighestWeight ψ V x ↔ ∃ v : V, π.IsHighestWeightVector ψ x v :=
  Iff.rfl

namespace IsHighestWeightVector

/-- The weight of a highest weight vector is a highest weight. -/
theorem isHighestWeight (hv : π.IsHighestWeightVector ψ x v) : π.IsHighestWeight ψ V x :=
  ⟨v, hv⟩

/-- A nonzero multiple of a highest weight vector is a highest weight vector of the same weight. -/
theorem smul (hv : π.IsHighestWeightVector ψ x v) {c : R} (hc : c • v ≠ 0) :
    π.IsHighestWeightVector ψ x (c • v) where
  ne_zero := hc
  mem_weightSpace := Submodule.smul_mem _ c hv.mem_weightSpace
  lTensor_coact_eq_tmul_one := by
    rw [map_smul, map_smul, hv.lTensor_coact_eq_tmul_one, TensorProduct.smul_tmul']

/-- A morphism of representations maps a highest weight vector outside its kernel to a highest
weight vector of the same weight. -/
theorem map (hv : π.IsHighestWeightVector ψ x v) (φ : Comodule.Hom R H V W) (hφ : φ v ≠ 0) :
    π.IsHighestWeightVector ψ x (φ v) where
  ne_zero := hφ
  mem_weightSpace := map_mem_weightSpace _ φ hv.mem_weightSpace
  lTensor_coact_eq_tmul_one := φ.lTensor_coact_apply_eq_tmul hv.lTensor_coact_eq_tmul_one

/-- **Highest weight vectors along a homomorphism.** Let `φ` present a homomorphism `G' → G` that
restricts to the homomorphism `D(X') → D(X)` given by `f : X → X'`. If `v` is a highest weight
vector of weight `x` of a representation of `G`, for the image in `D(X)` of a cocharacter `ψ` of
`D(X')`, then it is a highest weight vector of weight `f x` of the restriction to `G'`. -/
theorem corestrict {H' X' : Type*} [CommRing H'] [HopfAlgebra R H'] [CommGroup X']
    {π' : H' →ₐc[R] MonoidAlgebra R X'} {φ : H →ₐc[R] H'} {f : X →* X'}
    (h : π'.comp φ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) {ψ : X' →* Multiplicative ℤ}
    (hv : π.IsHighestWeightVector (ψ.comp f) x v) :
    letI : Comodule R H' V := Comodule.Corestrict φ.toCoalgHom
    π'.IsHighestWeightVector ψ (f x) v := by
  let _ : Comodule R H' V := Comodule.Corestrict φ.toCoalgHom
  have hψ : ((BialgHom.id R (MonoidAlgebra R X')).cocharacter ψ).comp
      (MonoidAlgebra.mapDomainBialgHom R f) =
        (BialgHom.id R (MonoidAlgebra R X)).cocharacter (ψ.comp f) := by
    ext; simp [-cocharacter_id_comp]
  have hc : (π'.cocharacter ψ).comp φ = π.cocharacter (ψ.comp f) := by
    rw [cocharacter_comp, h, ← cocharacter_id_comp, ← BialgHom.comp_assoc, hψ, cocharacter_id_comp]
  refine ⟨hv.ne_zero, ?_, ?_⟩
  · rw [weightSpace_corestrict, ← comp_toCoalgHom, h, comp_toCoalgHom]
    exact weightSpace_le_weightSpace_mapDomainBialgHom_comp V _ f x hv.mem_weightSpace
  · have hu := hv.lTensor_coact_eq_tmul_one
    rw [← hc] at hu
    -- Functions on the dynamic unipotent subgroup of `G` pull back to that of `G'`.
    have hle : ((π'.cocharacter ψ).comp φ).unipotentDefiningHopfIdeal.toIdeal ≤
        (π'.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal.comap (φ : H →ₐ[R] H') :=
      fun _ ha ↦ map_mem_unipotentDefiningHopfIdeal φ _ ha
    let g := Ideal.quotientMapₐ _ (φ : H →ₐ[R] H') hle
    have hgφ : g.toLinearMap ∘ₗ (Ideal.Quotient.mkₐ R
        ((π'.cocharacter ψ).comp φ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap =
        (Ideal.Quotient.mkₐ R (π'.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
          φ.toCoalgHom.toLinearMap :=
      LinearMap.ext fun _ ↦ Ideal.quotient_map_mkₐ (I := HopfIdeal.toIdeal _) _ _ hle
    have hg := congrArg (g.toLinearMap.lTensor V) hu
    rw [LinearMap.lTensor_tmul, ← LinearMap.lTensor_comp_apply] at hg
    rw [Comodule.corestrict_coact_apply, ← LinearMap.lTensor_def, ← LinearMap.lTensor_comp_apply,
      ← hgφ, hg, AlgHom.toLinearMap_apply, map_one]

end IsHighestWeightVector

/-- **A weight vector of the largest weight of a cocharacter is a highest weight vector.** If all
weights of `ψ` on the representation `V` are at most `⟨x, ψ⟩`, then a nonzero vector of weight `x`
for `D(X)` is fixed by the dynamic unipotent subgroup `U(l)`, so it is a highest weight vector. -/
theorem isHighestWeightVector_of_forall_cocharacterWeightSpace_eq_bot (hv : v ≠ 0)
    (hx : v ∈ weightSpace V π.toCoalgHom x)
    (htop : ∀ m, pairing x ψ < m → (π.cocharacter ψ).cocharacterWeightSpace V m = ⊥) :
    π.IsHighestWeightVector ψ x v where
  ne_zero := hv
  mem_weightSpace := hx
  lTensor_coact_eq_tmul_one := by
    let I := (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal
    have h := lTensor_coact_eq_tmul_map_one_of_forall_cocharacterWeightSpace_eq_bot
      (π.cocharacter ψ) (q := (Ideal.Quotient.mkₐ R I).toLinearMap)
      (fun h hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh)
      (π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ x hx) htop
    rwa [AlgHom.toLinearMap_apply, map_one] at h

/-- A vector is fixed by `U(l)`, for the restriction of functions to `U(l)`, exactly when the
coaction corestricted to the coordinate ring of `U(l)` takes it to `v ⊗ 1`. -/
private theorem corestrict_coact_eq_tmul_one_iff :
    letI : Comodule R (H ⧸ (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal) V :=
      Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := R)
        (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toCoalgHom
    Comodule.coact v =
        v ⊗ₜ[R] (1 : H ⧸ (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal) ↔
      (Ideal.Quotient.mkₐ R
          (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap.lTensor V
        (Comodule.coact v) = v ⊗ₜ[R] 1 := by
  have hq : (Bialgebra.Quotient.mkBialgHom (R := R)
      (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toCoalgHom.toLinearMap =
      (Ideal.Quotient.mkₐ R (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap :=
    CommHopfAlgCat.mkQuotient_toLinearMap (_root_.CommHopfAlgCat.of R H)
      (π.cocharacter ψ).unipotentDefiningHopfIdeal
  rw [Comodule.corestrict_coact_apply, ← LinearMap.lTensor_def, hq]

/-- An injective morphism of representations preserves and reflects highest weight vectors. The
coordinate ring of `U(l)` is assumed to be flat, as it is over a field. -/
theorem isHighestWeightVector_map_iff_of_injective
    [Module.Flat R (H ⧸ (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal)]
    (φ : Comodule.Hom R H V W) (hφ : Function.Injective φ) :
    π.IsHighestWeightVector ψ x (φ v) ↔ π.IsHighestWeightVector ψ x v := by
  have h₀ : φ v ≠ 0 ↔ v ≠ 0 := (map_ne_zero_iff φ hφ)
  refine ⟨fun h ↦ ⟨h₀.mp h.ne_zero, ?_, ?_⟩, fun h ↦ h.map φ (h₀.mpr h.ne_zero)⟩
  · rw [weightSpace_eq_comap_of_injective _ φ hφ]
    exact h.mem_weightSpace
  · -- The vectors fixed by `U(l)` are the fixed vectors of the restriction to `U(l)`.
    let q := Bialgebra.Quotient.mkBialgHom (R := R)
      (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal
    let _ := Comodule.Corestrict (M := V) q.toCoalgHom
    let _ := Comodule.Corestrict (M := W) q.toCoalgHom
    have hv := (Comodule.corestrictHom q.toCoalgHom φ).mem_fixedSubcomodule_iff_of_injective hφ v
    rw [Comodule.mem_fixedSubcomodule, Comodule.mem_fixedSubcomodule,
      Comodule.corestrictHom_apply] at hv
    exact corestrict_coact_eq_tmul_one_iff.mp
      (hv.mp (corestrict_coact_eq_tmul_one_iff.mpr h.lTensor_coact_eq_tmul_one))

/-- A vector of a subrepresentation is a highest weight vector of it exactly when it is a highest
weight vector of the ambient representation. The coordinate rings of `G` and of `U(l)` are assumed
to be flat, as they are over a field. -/
@[simp]
theorem isHighestWeightVector_coe_iff [Module.Flat R H]
    [Module.Flat R (H ⧸ (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal)]
    {N : Subcomodule R H V} {w : N} :
    π.IsHighestWeightVector ψ x (w : V) ↔ π.IsHighestWeightVector ψ x w := by
  rw [← isHighestWeightVector_map_iff_of_injective (Subcomodule.subtype N)
    (Subcomodule.subtype_injective N), Subcomodule.subtype_apply]

variable (π ψ V) in
/-- **Every nonzero representation has a highest weight.** The coordinate ring of `G` is assumed to
be a flat module, as it is over a field. The representation may be infinite-dimensional. -/
theorem exists_isHighestWeight [Module.Flat R H] [Nontrivial V] :
    ∃ x, π.IsHighestWeight ψ V x := by
  obtain ⟨x, v, hv, hv₀, h⟩ := exists_mem_weightSpace_ne_zero_lTensor_coact_eq_tmul_one (V := V) π ψ
    (q := (Ideal.Quotient.mkₐ R
      (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap)
    fun h hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh
  exact ⟨x, v, hv₀, hv, h.trans (by rw [AlgHom.toLinearMap_apply, map_one])⟩

/-- For the diagonalizable group `D(X)` itself and any cocharacter `ψ`, the highest weight vectors
are the nonzero weight vectors, because the dynamic unipotent subgroup of `ψ` is trivial. -/
@[simp]
theorem isHighestWeightVector_id_iff [Comodule R (MonoidAlgebra R X) V] :
    (BialgHom.id R (MonoidAlgebra R X)).IsHighestWeightVector ψ x v ↔
      v ≠ 0 ∧ Comodule.coact v = v ⊗ₜ[R] (MonoidAlgebra.single x 1 : MonoidAlgebra R X) := by
  refine ⟨fun h ↦ ⟨h.ne_zero, by simpa using h.mem_weightSpace⟩,
    fun ⟨h₀, h⟩ ↦ ⟨h₀, by simpa using h, ?_⟩⟩
  have hx : (MonoidAlgebra.single x 1 - 1 : MonoidAlgebra R X) ∈
      ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal := by
    rw [HopfIdeal.mem_toIdeal, unipotentDefiningHopfIdeal_eq_augmentation]
    simp [HopfIdeal.mem_augmentation]
  rw [h, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq.mpr hx, map_one]

end Basic

/-! ### Tensor products -/

section Tensor

attribute [local instance] Comodule.tensor

variable {V W : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W]
  [Module R W] [Comodule R H W]

/-- **A nonzero tensor product of two highest weight vectors is a highest weight vector**, whose
weight is the product of the two weights, or their sum when the character group is written
additively. Over a ring without zero divisors the tensor product is nonzero for torsion-free
representations: see `BialgHom.IsHighestWeightVector.tmul`. -/
theorem IsHighestWeightVector.tmul_of_ne_zero {v : V} {w : W} (hv : π.IsHighestWeightVector ψ x v)
    (hw : π.IsHighestWeightVector ψ y w) (hvw : v ⊗ₜ[R] w ≠ 0) :
    π.IsHighestWeightVector ψ (x * y) (v ⊗ₜ[R] w) where
  ne_zero := hvw
  mem_weightSpace := tmul_mem_weightSpace_tensor π hv.mem_weightSpace hw.mem_weightSpace
  lTensor_coact_eq_tmul_one := by
    have h := LinearMap.tmul_mem_semiInvariants
      (LinearMap.mem_semiInvariants.mpr hv.lTensor_coact_eq_tmul_one)
      (LinearMap.mem_semiInvariants.mpr hw.lTensor_coact_eq_tmul_one)
    rwa [one_mul, LinearMap.mem_semiInvariants] at h

variable [NoZeroDivisors R] [Module.IsTorsionFree R V] [Module.IsTorsionFree R W]

/-- **The tensor product of two highest weight vectors is a highest weight vector**, whose weight is
the product of the two weights, or their sum when the character group is written additively. The
representations are torsion-free modules over a ring without zero divisors, for instance any
representations over a field. -/
theorem IsHighestWeightVector.tmul {v : V} {w : W} (hv : π.IsHighestWeightVector ψ x v)
    (hw : π.IsHighestWeightVector ψ y w) :
    π.IsHighestWeightVector ψ (x * y) (v ⊗ₜ[R] w) := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
  have := nontrivial_of_ne v 0 hv.ne_zero
  have := Module.nontrivial R V
  have := NoZeroDivisors.to_isDomain R
  -- Over a domain, the families consisting of `v` and of `w` are linearly independent.
  have hv' : LinearIndependent R fun _ : Unit ↦ v := .of_subsingleton () hv.ne_zero
  have hw' : LinearIndependent R fun _ : Unit ↦ w := .of_subsingleton () hw.ne_zero
  exact hv.tmul_of_ne_zero hw ((hv'.tmul_of_isDomain hw').ne_zero ((), ()))

/-- The product of a highest weight of `V` and a highest weight of `W` is a highest weight of
`V ⊗ W`, for torsion-free representations `V` and `W` over a ring without zero divisors. -/
theorem IsHighestWeight.tensor (hx : π.IsHighestWeight ψ V x) (hy : π.IsHighestWeight ψ W y) :
    π.IsHighestWeight ψ (V ⊗[R] W) (x * y) :=
  let ⟨_, hv⟩ := hx
  let ⟨_, hw⟩ := hy
  (hv.tmul hw).isHighestWeight

end Tensor

/-! ### Simple representations with a given highest weight -/

section Field

variable {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Comodule k H V] {π : H →ₐc[k] MonoidAlgebra k X}

/-- The weight of a highest weight vector `v` occurs in every basis of weight vectors of the
subrepresentation generated by `v`. -/
theorem IsHighestWeightVector.mem_range_of_basis_cyclic {v : V}
    (hv : π.IsHighestWeightVector ψ x v) {ι : Type*}
    (b : Module.Basis ι k (Subcomodule.cyclic k H v)) {wt : ι → X}
    (hb : ∀ i, b i ∈ weightSpace (Subcomodule.cyclic k H v) π.toCoalgHom (wt i)) :
    x ∈ Set.range wt :=
  (b.diagonalizableGroupWeightSpace_ne_bot_iff _ hb _).mp <|
    (Submodule.ne_bot_iff _).mpr ⟨⟨v, Subcomodule.self_mem_cyclic v⟩, by
      rw [weightSpace_subcomodule]
      exact hv.mem_weightSpace, fun h ↦ hv.ne_zero (congrArg Subtype.val h)⟩

/-- **Every highest weight is a highest weight of a simple representation.** Let `x` be a highest
weight of a representation `V` of `G` over a field. Then a simple quotient `N / K` of a
subrepresentation `N` of `V` has `x` as a highest weight. No hypothesis is made on `G`. -/
theorem IsHighestWeight.exists_isSimpleOrder_subquotient (hx : π.IsHighestWeight ψ V x) :
    ∃ (N : Subcomodule k H V) (K : Subcomodule k H N),
      IsSimpleOrder (Subcomodule k H (N ⧸ K.toSubmodule)) ∧
        π.IsHighestWeight ψ (N ⧸ K.toSubmodule) x := by
  obtain ⟨v, hv⟩ := hx
  -- The subrepresentation `N` generated by `v` is finite-dimensional, so the ascending chain
  -- condition gives a maximal proper subrepresentation.
  let N := Subcomodule.cyclic k H v
  have : WellFoundedGT (Subcomodule k H N) :=
    (strictMono_of_le_iff_le (f := Subcomodule.toSubmodule) fun _ _ ↦
      Subcomodule.toSubmodule_le_toSubmodule.symm).wellFoundedGT
  let v' : N := ⟨v, Subcomodule.self_mem_cyclic v⟩
  have hv' : π.IsHighestWeightVector ψ x v' := isHighestWeightVector_coe_iff.mp hv
  have : Nontrivial (Subcomodule k H N) :=
    Subcomodule.nontrivial_iff.mpr (nontrivial_of_ne v' 0 hv'.ne_zero)
  obtain ⟨K, hK⟩ := IsCoatomic.exists_coatom (Subcomodule k H N)
  refine ⟨N, K, (Subcomodule.isSimpleOrder_quotient_iff_isCoatom K).mpr hK,
    (hv'.map K.mkQ fun h ↦ hK.1 ?_).isHighestWeight⟩
  exact Subcomodule.cyclic_eq_top_iff.mp (Subcomodule.cyclic_mk_self v) K
    ((K.mkQ_eq_zero_iff v').mp h)

attribute [local instance] Comodule.tensor

/-- **The highest weights of the simple representations are closed under products**, or under sums
when the character group is written additively. Let `x` and `y` be highest weights of
representations `V` and `W` of `G` over a field, for instance of two simple ones. Then a simple
subquotient `N / K` of `V ⊗ W` has `x * y` as a highest weight. -/
theorem IsHighestWeight.exists_isSimpleOrder_subquotient_tensor {W : Type*} [AddCommGroup W]
    [Module k W] [Comodule k H W] (hx : π.IsHighestWeight ψ V x) (hy : π.IsHighestWeight ψ W y) :
    ∃ (N : Subcomodule k H (V ⊗[k] W)) (K : Subcomodule k H N),
      IsSimpleOrder (Subcomodule k H (N ⧸ K.toSubmodule)) ∧
        π.IsHighestWeight ψ (N ⧸ K.toSubmodule) (x * y) :=
  (hx.tensor hy).exists_isSimpleOrder_subquotient

end Field

end BialgHom
