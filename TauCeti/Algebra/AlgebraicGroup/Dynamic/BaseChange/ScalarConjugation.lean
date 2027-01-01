/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals

/-!
# Scalar automorphisms and dynamic subgroups

Let `G = Spec H` be an affine group over a commutative ring `R`, let `S` be a commutative
`R`-algebra and let `σ` be an automorphism of `S` over `R`. Then `σ` acts on the closed subgroups of
`G_S`, by `CommHopfAlgCat.mapBaseChangeHopfIdeal`, and on the cocharacters of `G_S`, by
`BialgHom.scalarConjCocharacter`. This file proves that the formation of the dynamic subgroups
`P(λ)`, `Z(λ)` and `U(λ)` is equivariant: `σ(P(λ)) = P(σ λ)`, and likewise for the other two.

More generally, an isomorphism `e : K₁ ≃ₐ[R] K₂` of base rings carries `P(λ)` to `P(λ')` if `λ'`
arises from `λ` by applying `e` to the coefficients, and likewise for `Z(λ)` and `U(λ)`.

In particular, if `P(λ)` is defined over `R`, then all the conjugates `σ λ` have the same dynamic
parabolic subgroup.

## Main results

* `AlgEquiv.mapBaseChangeHopfIdeal_parabolicDefiningHopfIdeal`: `σ(P(λ)) = P(σ λ)`.
* `AlgEquiv.mapBaseChangeHopfIdeal_leviDefiningHopfIdeal`: `σ(Z(λ)) = Z(σ λ)`.
* `AlgEquiv.mapBaseChangeHopfIdeal_unipotentDefiningHopfIdeal`: `σ(U(λ)) = U(σ λ)`.
* `AlgEquiv.mapBaseChangeHopfIdeal_parabolicDefiningHopfIdeal_of_apply_one_tmul`,
  `AlgEquiv.mapBaseChangeHopfIdeal_leviDefiningHopfIdeal_of_apply_one_tmul` and
  `AlgEquiv.mapBaseChangeHopfIdeal_unipotentDefiningHopfIdeal_of_apply_one_tmul`: the same for an
  isomorphism of base rings.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TensorProduct

namespace TauCeti.Cocharacter

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

section Equiv

/-! The three ideals are transported along an isomorphism `e : K₁ ≃ₐ[R] K₂` of base rings by
regarding `K₂` as a `K₁`-algebra. For an automorphism of `S` this structure would conflict with the
canonical one of `S` over itself, so the lemmas of this section keep the two rings apart. -/

variable {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] [Algebra R K₁] [Algebra R K₂]
  {l : K₁ ⊗[R] H →ₐc[K₁] LaurentPolynomial K₁} {l' : K₂ ⊗[R] H →ₐc[K₂] LaurentPolynomial K₂}

/-- If `l'` arises from `l` by applying `e` to the coefficients, then it is the base change of `l`
along `e`. -/
private theorem baseChangeCocharacter_comp_eq [Algebra K₁ K₂] [IsScalarTower R K₁ K₂]
    (e : K₁ ≃ₐ[R] K₂) (he : ∀ s, algebraMap K₁ K₂ s = e s)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapRingEquiv ℤ e.toRingEquiv (l (1 ⊗ₜ x))) :
    (l.baseChangeCocharacter K₂).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.toBialgHom = l' := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  ext n
  simp [h, Algebra.ofId_apply, he]

/-- If the cocharacter `l'` over `K₂` arises from `l` over `K₁` by applying `e : K₁ ≃ₐ[R] K₂` to
the coefficients, then transport along `e` carries the dynamic parabolic subgroup of `l` to that of
`l'`. -/
theorem _root_.AlgEquiv.mapBaseChangeHopfIdeal_parabolicDefiningHopfIdeal_of_apply_one_tmul
    (e : K₁ ≃ₐ[R] K₂)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapRingEquiv ℤ e.toRingEquiv (l (1 ⊗ₜ x))) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal (H := .of R H) e (parabolicDefiningHopfIdeal l) =
      parabolicDefiningHopfIdeal l' := by
  let _ : Algebra K₁ K₂ := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower R K₁ K₂ := .of_algebraMap_eq fun c ↦ (e.commutes c).symm
  -- The structure map of `K₂` over `K₁` is `e` by definition.
  rw [CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerBialgEquiv e
    fun _ ↦ rfl, ← baseChangeCocharacter_comp_eq e (fun _ ↦ rfl) h,
    baseChangeHopfIdeal_parabolicDefiningHopfIdeal,
    BialgHom.comapOfSurjective_parabolicDefiningHopfIdeal_of_injective _ _
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.injective]

/-- If the cocharacter `l'` over `K₂` arises from `l` over `K₁` by applying `e : K₁ ≃ₐ[R] K₂` to
the coefficients, then transport along `e` carries the dynamic unipotent subgroup of `l` to that of
`l'`. -/
theorem _root_.AlgEquiv.mapBaseChangeHopfIdeal_unipotentDefiningHopfIdeal_of_apply_one_tmul
    (e : K₁ ≃ₐ[R] K₂)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapRingEquiv ℤ e.toRingEquiv (l (1 ⊗ₜ x))) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal (H := .of R H) e l.unipotentDefiningHopfIdeal =
      l'.unipotentDefiningHopfIdeal := by
  let _ : Algebra K₁ K₂ := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower R K₁ K₂ := .of_algebraMap_eq fun c ↦ (e.commutes c).symm
  -- The structure map of `K₂` over `K₁` is `e` by definition.
  rw [CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerBialgEquiv e
    fun _ ↦ rfl, ← baseChangeCocharacter_comp_eq e (fun _ ↦ rfl) h,
    baseChangeHopfIdeal_unipotentDefiningHopfIdeal,
    BialgHom.comapOfSurjective_unipotentDefiningHopfIdeal_of_injective _ _
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.injective]

/-- If the cocharacter `l'` over `K₂` arises from `l` over `K₁` by applying `e : K₁ ≃ₐ[R] K₂` to
the coefficients, then transport along `e` carries the dynamic Levi subgroup of `l` to that of
`l'`. -/
theorem _root_.AlgEquiv.mapBaseChangeHopfIdeal_leviDefiningHopfIdeal_of_apply_one_tmul
    (e : K₁ ≃ₐ[R] K₂)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapRingEquiv ℤ e.toRingEquiv (l (1 ⊗ₜ x))) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal (H := .of R H) e (leviDefiningHopfIdeal l) =
      leviDefiningHopfIdeal l' := by
  let _ : Algebra K₁ K₂ := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower R K₁ K₂ := .of_algebraMap_eq fun c ↦ (e.commutes c).symm
  -- The structure map of `K₂` over `K₁` is `e` by definition.
  rw [CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerBialgEquiv e
    fun _ ↦ rfl, ← baseChangeCocharacter_comp_eq e (fun _ ↦ rfl) h,
    baseChangeHopfIdeal_leviDefiningHopfIdeal,
    BialgHom.comapOfSurjective_leviDefiningHopfIdeal_of_injective _ _
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.injective]

end Equiv

variable {S : Type w} [CommRing S] [Algebra R S]

/-- **Equivariance of the dynamic parabolic subgroup**: `σ(P(λ)) = P(σ λ)` for a cocharacter `λ` of
`G_S` and an automorphism `σ` of `S` over `R`. -/
@[simp]
theorem _root_.AlgEquiv.mapBaseChangeHopfIdeal_parabolicDefiningHopfIdeal (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal (H := .of R H) σ (parabolicDefiningHopfIdeal l) =
      parabolicDefiningHopfIdeal (l.scalarConjCocharacter σ) :=
  σ.mapBaseChangeHopfIdeal_parabolicDefiningHopfIdeal_of_apply_one_tmul
    fun x ↦ BialgHom.scalarConjCocharacter_one_tmul σ l x

/-- **Equivariance of the dynamic unipotent subgroup**: `σ(U(λ)) = U(σ λ)` for a cocharacter `λ` of
`G_S` and an automorphism `σ` of `S` over `R`. -/
@[simp]
theorem _root_.AlgEquiv.mapBaseChangeHopfIdeal_unipotentDefiningHopfIdeal (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal (H := .of R H) σ l.unipotentDefiningHopfIdeal =
      (l.scalarConjCocharacter σ).unipotentDefiningHopfIdeal :=
  σ.mapBaseChangeHopfIdeal_unipotentDefiningHopfIdeal_of_apply_one_tmul
    fun x ↦ BialgHom.scalarConjCocharacter_one_tmul σ l x

/-- **Equivariance of the dynamic Levi subgroup**: `σ(Z(λ)) = Z(σ λ)` for a cocharacter `λ` of
`G_S` and an automorphism `σ` of `S` over `R`. -/
@[simp]
theorem _root_.AlgEquiv.mapBaseChangeHopfIdeal_leviDefiningHopfIdeal (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal (H := .of R H) σ (leviDefiningHopfIdeal l) =
      leviDefiningHopfIdeal (l.scalarConjCocharacter σ) :=
  σ.mapBaseChangeHopfIdeal_leviDefiningHopfIdeal_of_apply_one_tmul
    fun x ↦ BialgHom.scalarConjCocharacter_one_tmul σ l x

end TauCeti.Cocharacter
