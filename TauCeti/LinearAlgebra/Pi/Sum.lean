/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod

/-!
# Coordinate inclusions of a product over a disjoint union

A product `Πₖ A k` over a disjoint union `S ⊕ T` is the product `(Πₛ A (inl s)) × (Πₜ A (inr t))`
(`LinearEquiv.sumPiEquivProdPi`). Under this identification the inclusion of the coordinate
`A (inl s)` of `Πₖ A k` is the inclusion of the coordinate `s` of the first factor, followed by the
inclusion of the first factor of the product, and similarly for `inr`. In the non-dependent case,
the identification `LinearEquiv.sumArrowLequivProdArrow` of `S ⊕ T → M` with
`(S → M) × (T → M)` sends `Sum.elim f g` to `(f, g)`.

## Main results

* `LinearEquiv.sumPiEquivProdPi_symm_comp_inl_comp_single`,
  `LinearEquiv.sumPiEquivProdPi_symm_comp_inr_comp_single`: the coordinate inclusions of
  `Πₖ A k` through the two factors of the product.
* `LinearEquiv.sumArrowLequivProdArrow_apply_sumElim`,
  `LinearEquiv.sumArrowLequivProdArrow_symm_apply`: `LinearEquiv.sumArrowLequivProdArrow` and its
  inverse in terms of `Sum.elim`.
-/

public section

namespace LinearEquiv

variable (R : Type*) [Semiring R] {S T : Type*} [DecidableEq S] [DecidableEq T]
  (A : S ⊕ T → Type*) [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]

/-- The inclusion of the coordinate `s` of `Πₛ A (inl s)`, followed by the inclusion of the first
factor of `(Πₛ A (inl s)) × (Πₜ A (inr t)) ≃ Πₖ A k`, is the inclusion of the coordinate `inl s`
of `Πₖ A k`. -/
@[simp]
theorem sumPiEquivProdPi_symm_comp_inl_comp_single (s : S) :
    (sumPiEquivProdPi R S T A).symm.toLinearMap ∘ₗ
        LinearMap.inl R _ _ ∘ₗ LinearMap.single R (fun s ↦ A (.inl s)) s =
      LinearMap.single R A (.inl s) := by
  ext x (s' | t)
  · obtain rfl | h := eq_or_ne s' s
    · simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Sum.inl_injective.ne h)]
  · simp

/-- The inclusion of the coordinate `t` of `Πₜ A (inr t)`, followed by the inclusion of the second
factor of `(Πₛ A (inl s)) × (Πₜ A (inr t)) ≃ Πₖ A k`, is the inclusion of the coordinate `inr t`
of `Πₖ A k`. -/
@[simp]
theorem sumPiEquivProdPi_symm_comp_inr_comp_single (t : T) :
    (sumPiEquivProdPi R S T A).symm.toLinearMap ∘ₗ
        LinearMap.inr R _ _ ∘ₗ LinearMap.single R (fun t ↦ A (.inr t)) t =
      LinearMap.single R A (.inr t) := by
  ext x (s | t')
  · simp
  · obtain rfl | h := eq_or_ne t' t
    · simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Sum.inr_injective.ne h)]

end LinearEquiv

namespace LinearEquiv

variable {R : Type*} [Semiring R] {S T M : Type*} [AddCommMonoid M] [Module R M]

/-- The identification of `S ⊕ T → M` with `(S → M) × (T → M)` sends `Sum.elim f g` to `(f, g)`. -/
@[simp]
theorem sumArrowLequivProdArrow_apply_sumElim (f : S → M) (g : T → M) :
    sumArrowLequivProdArrow S T R M (Sum.elim f g) = (f, g) := by
  ext <;> simp

/-- The inverse of the identification of `S ⊕ T → M` with `(S → M) × (T → M)` sends `(f, g)` to
`Sum.elim f g`. -/
@[simp]
theorem sumArrowLequivProdArrow_symm_apply (f : S → M) (g : T → M) :
    (sumArrowLequivProdArrow S T R M).symm (f, g) = Sum.elim f g := by
  ext (s | t) <;> simp

end LinearEquiv
