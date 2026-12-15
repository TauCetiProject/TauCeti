/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ranges of linear maps transported along linear equivalences

Transporting a linear map `f : M₁ → N₁` along linear equivalences `e₁ : M₁ ≃ M₂` and
`e₂ : N₁ ≃ N₂` gives `LinearEquiv.arrowCongr e₁ e₂ f = e₂ ∘ f ∘ e₁⁻¹`. Its range is the image under
`e₂` of the range of `f` (`LinearMap.range_arrowCongr`), so its cokernel is isomorphic to that of
`f` and has the same dimension (`LinearMap.finrank_quotient_range_arrowCongr`). These are the
range and cokernel counterparts of the invariance of the index, `LinearMap.index_arrowCongr`; they
transfer solvability statements between operators that are conjugate through isomorphisms of their
domains and codomains.
-/

public section

namespace LinearMap

section Semiring

variable {R M₁ M₂ N₁ N₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂]
  [Module R N₂]

/-- The range of `e₂ ∘ f ∘ e₁⁻¹` is the image under `e₂` of the range of `f`. -/
@[simp]
theorem range_arrowCongr (e₁ : M₁ ≃ₗ[R] M₂) (e₂ : N₁ ≃ₗ[R] N₂) (f : M₁ →ₗ[R] N₁) :
    range (e₁.arrowCongr e₂ f) = (range f).map (e₂ : N₁ →ₗ[R] N₂) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f (e₁.symm x), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e₁ x, by simp⟩

end Semiring

section Ring

variable {R M₁ M₂ N₁ N₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂]
  [Module R N₂]

/-- Transporting a linear map along linear equivalences of its domain and codomain leaves the
dimension of its cokernel unchanged. -/
@[simp]
theorem finrank_quotient_range_arrowCongr (e₁ : M₁ ≃ₗ[R] M₂) (e₂ : N₁ ≃ₗ[R] N₂)
    (f : M₁ →ₗ[R] N₁) :
    Module.finrank R (N₂ ⧸ range (e₁.arrowCongr e₂ f)) = Module.finrank R (N₁ ⧸ range f) :=
  (Submodule.Quotient.equiv _ _ e₂ (range_arrowCongr e₁ e₂ f).symm).finrank_eq.symm

end Ring

end LinearMap
