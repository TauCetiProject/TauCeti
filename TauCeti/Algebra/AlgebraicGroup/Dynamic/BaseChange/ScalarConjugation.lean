/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals

/-!
# Scalar automorphisms and dynamic subgroups

Let `G = Spec H` be an affine group over a commutative ring `R`, let `S` be a commutative
`R`-algebra and let `σ` be an automorphism of `S` over `R`. Then `σ` acts on the closed subgroups of
`G_S`, by `CommHopfAlgCat.mapScalarsHopfIdeal`, and on the cocharacters of `G_S`, by
`BialgHom.scalarConjCocharacter`. This file proves that the formation of the dynamic subgroups
`P(λ)`, `Z(λ)` and `U(λ)` is equivariant: `σ(P(λ)) = P(σ λ)`, and likewise for the other two.

More generally, base change along a homomorphism `f : K₁ →ₐ[R] K₂` of base rings carries `P(λ)` to
`P(λ')` if `λ'` arises from `λ` by applying `f` to the coefficients, and likewise for `Z(λ)` and
`U(λ)`.

In particular, if `P(λ)` is defined over `R`, then all the conjugates `σ λ` have the same dynamic
parabolic subgroup.

## Main results

* `AlgEquiv.mapScalarsHopfIdeal_parabolicDefiningHopfIdeal`: `σ(P(λ)) = P(σ λ)`.
* `AlgEquiv.mapScalarsHopfIdeal_leviDefiningHopfIdeal`: `σ(Z(λ)) = Z(σ λ)`.
* `AlgEquiv.mapScalarsHopfIdeal_unipotentDefiningHopfIdeal`: `σ(U(λ)) = U(σ λ)`.
* `AlgHom.mapScalarsHopfIdeal_parabolicDefiningHopfIdeal_of_apply_one_tmul`,
  `AlgHom.mapScalarsHopfIdeal_leviDefiningHopfIdeal_of_apply_one_tmul` and
  `AlgHom.mapScalarsHopfIdeal_unipotentDefiningHopfIdeal_of_apply_one_tmul`: the same for base
  change along a homomorphism of base rings.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TensorProduct

namespace TauCeti.Cocharacter

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

section AlgHom

/-! The three ideals are base-changed along a homomorphism `f : K₁ →ₐ[R] K₂` of base rings by
regarding `K₂` as a `K₁`-algebra. For an automorphism of `S` this structure would conflict with the
canonical one of `S` over itself, so the lemmas of this section keep the two rings apart. -/

variable {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] [Algebra R K₁] [Algebra R K₂]
  {l : K₁ ⊗[R] H →ₐc[K₁] LaurentPolynomial K₁} {l' : K₂ ⊗[R] H →ₐc[K₂] LaurentPolynomial K₂}

/-- Regard `K₂` as a `K₁`-algebra by `f`. Then base change along `f` is base change along the
structure map followed by the tower comparison, for Hopf ideals, and also for cocharacters if `l'`
arises from `l` by applying `f` to the coefficients. -/
private theorem exists_algebra_mapScalarsHopfIdeal_eq (f : K₁ →ₐ[R] K₂)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapAlgHom ℤ f (l (1 ⊗ₜ x))) :
    ∃ (_ : Algebra K₁ K₂) (_ : IsScalarTower R K₁ K₂),
      (∀ I : HopfIdeal K₁ (K₁ ⊗[R] H),
        CommHopfAlgCat.mapScalarsHopfIdeal (H := .of R H) f I =
          (CommHopfAlgCat.baseChangeHopfIdeal (H := .of K₁ (K₁ ⊗[R] H)) (K := K₂)
            I).comapOfSurjective
              (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.toBialgHom
              (by
                rw [BialgEquiv.coe_toBialgHom]
                exact EquivLike.surjective
                  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm)) ∧
      (l.baseChangeCocharacter K₂).comp
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.toBialgHom = l' := by
  let _ : Algebra K₁ K₂ := f.toRingHom.toAlgebra
  have : IsScalarTower R K₁ K₂ := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  refine ⟨_, this, fun I ↦ ?_, l.baseChangeCocharacter_tower_eq_of_apply_one_tmul l' fun x ↦ ?_⟩
  · -- The structure map of `K₂` over `K₁` is `f` by definition.
    exact CommHopfAlgCat.mapScalarsHopfIdeal_eq_comapOfSurjective
      (H := .of R H) f (fun _ ↦ rfl) I
  · ext n
    simp [h, Algebra.ofId_apply, RingHom.algebraMap_toAlgebra]

/-- If the cocharacter `l'` over `K₂` arises from `l` over `K₁` by applying `f : K₁ →ₐ[R] K₂` to
the coefficients, then base change along `f` carries the dynamic parabolic subgroup of `l` to that of
`l'`. -/
theorem _root_.AlgHom.mapScalarsHopfIdeal_parabolicDefiningHopfIdeal_of_apply_one_tmul
    (f : K₁ →ₐ[R] K₂)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapAlgHom ℤ f (l (1 ⊗ₜ x))) :
    CommHopfAlgCat.mapScalarsHopfIdeal (H := .of R H) f
        (parabolicDefiningHopfIdeal l) =
      parabolicDefiningHopfIdeal l' := by
  obtain ⟨_, _, hI, rfl⟩ := exists_algebra_mapScalarsHopfIdeal_eq f h
  rw [hI, baseChangeHopfIdeal_parabolicDefiningHopfIdeal,
    BialgHom.comapOfSurjective_parabolicDefiningHopfIdeal_of_injective _ _
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.injective]

/-- If the cocharacter `l'` over `K₂` arises from `l` over `K₁` by applying `f : K₁ →ₐ[R] K₂` to
the coefficients, then base change along `f` carries the dynamic unipotent subgroup of `l` to that of
`l'`. -/
theorem _root_.AlgHom.mapScalarsHopfIdeal_unipotentDefiningHopfIdeal_of_apply_one_tmul
    (f : K₁ →ₐ[R] K₂)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapAlgHom ℤ f (l (1 ⊗ₜ x))) :
    CommHopfAlgCat.mapScalarsHopfIdeal (H := .of R H) f
        l.unipotentDefiningHopfIdeal =
      l'.unipotentDefiningHopfIdeal := by
  obtain ⟨_, _, hI, rfl⟩ := exists_algebra_mapScalarsHopfIdeal_eq f h
  rw [hI, baseChangeHopfIdeal_unipotentDefiningHopfIdeal,
    BialgHom.comapOfSurjective_unipotentDefiningHopfIdeal_of_injective _ _
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.injective]

/-- If the cocharacter `l'` over `K₂` arises from `l` over `K₁` by applying `f : K₁ →ₐ[R] K₂` to
the coefficients, then base change along `f` carries the dynamic Levi subgroup of `l` to that of
`l'`. -/
theorem _root_.AlgHom.mapScalarsHopfIdeal_leviDefiningHopfIdeal_of_apply_one_tmul
    (f : K₁ →ₐ[R] K₂)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapAlgHom ℤ f (l (1 ⊗ₜ x))) :
    CommHopfAlgCat.mapScalarsHopfIdeal (H := .of R H) f (leviDefiningHopfIdeal l) =
      leviDefiningHopfIdeal l' := by
  obtain ⟨_, _, hI, rfl⟩ := exists_algebra_mapScalarsHopfIdeal_eq f h
  rw [hI, baseChangeHopfIdeal_leviDefiningHopfIdeal,
    BialgHom.comapOfSurjective_leviDefiningHopfIdeal_of_injective _ _
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K₁ H K₂).symm.injective]

end AlgHom

variable {S : Type w} [CommRing S] [Algebra R S]

/-- The cocharacter `σ λ` arises from `λ` by applying `σ`, as a homomorphism, to the coefficients. -/
private theorem scalarConjCocharacter_one_tmul_eq_mapAlgHom (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) (x : H) :
    l.scalarConjCocharacter σ (1 ⊗ₜ x) =
      AddMonoidAlgebra.mapAlgHom ℤ (σ : S →ₐ[R] S) (l (1 ⊗ₜ x)) := by
  rw [BialgHom.scalarConjCocharacter_one_tmul]
  ext n
  simp

/-- **Equivariance of the dynamic parabolic subgroup**: `σ(P(λ)) = P(σ λ)` for a cocharacter `λ` of
`G_S` and an automorphism `σ` of `S` over `R`. -/
@[simp]
theorem _root_.AlgEquiv.mapScalarsHopfIdeal_parabolicDefiningHopfIdeal (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    CommHopfAlgCat.mapScalarsHopfIdeal (H := .of R H) (σ : S →ₐ[R] S)
        (parabolicDefiningHopfIdeal l) =
      parabolicDefiningHopfIdeal (l.scalarConjCocharacter σ) :=
  (σ : S →ₐ[R] S).mapScalarsHopfIdeal_parabolicDefiningHopfIdeal_of_apply_one_tmul
    (scalarConjCocharacter_one_tmul_eq_mapAlgHom σ l)

/-- **Equivariance of the dynamic unipotent subgroup**: `σ(U(λ)) = U(σ λ)` for a cocharacter `λ` of
`G_S` and an automorphism `σ` of `S` over `R`. -/
@[simp]
theorem _root_.AlgEquiv.mapScalarsHopfIdeal_unipotentDefiningHopfIdeal (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    CommHopfAlgCat.mapScalarsHopfIdeal (H := .of R H) (σ : S →ₐ[R] S) l.unipotentDefiningHopfIdeal =
      (l.scalarConjCocharacter σ).unipotentDefiningHopfIdeal :=
  (σ : S →ₐ[R] S).mapScalarsHopfIdeal_unipotentDefiningHopfIdeal_of_apply_one_tmul
    (scalarConjCocharacter_one_tmul_eq_mapAlgHom σ l)

/-- **Equivariance of the dynamic Levi subgroup**: `σ(Z(λ)) = Z(σ λ)` for a cocharacter `λ` of
`G_S` and an automorphism `σ` of `S` over `R`. -/
@[simp]
theorem _root_.AlgEquiv.mapScalarsHopfIdeal_leviDefiningHopfIdeal (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    CommHopfAlgCat.mapScalarsHopfIdeal (H := .of R H) (σ : S →ₐ[R] S) (leviDefiningHopfIdeal l) =
      leviDefiningHopfIdeal (l.scalarConjCocharacter σ) :=
  (σ : S →ₐ[R] S).mapScalarsHopfIdeal_leviDefiningHopfIdeal_of_apply_one_tmul
    (scalarConjCocharacter_one_tmul_eq_mapAlgHom σ l)

end TauCeti.Cocharacter
