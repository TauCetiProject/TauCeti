/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Frame.Basic
public import TauCeti.Analysis.Polynomial.PluckerPath
public import TauCeti.Analysis.Polynomial.VectorPathNorm

/-!
# Plücker norms along polynomial paths

The degree bound depends on the ambient dimension and the degree of the path.
-/

public section

namespace TauCeti

open TauCeti.Polynomial

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {D : Set (ι → ℝ)} {W : Submodule ℝ (ι → ℝ)}

/-- The norm of the Plücker coordinates of a frame has a uniform degree bound. -/
theorem IsFrame.isPolynomialNorm {n d : ℕ} {v : Fin n → ι → ℝ}
    {Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hv : IsFrame D W v)
    (hQ : ∀ x, IsPolynomialPath d (fun t ↦ Q t x)) :
    IsPolynomialNorm (Fintype.card ι * d) (fun t ↦ ‖plucker (Q t ∘ v)‖) :=
  (isPolynomialPath_plucker (v := fun t ↦ Q t ∘ v)
    (fun i ↦ hQ (v i))).isPolynomialNorm.mono (Nat.mul_le_mul_right _ hv.le_card)

end TauCeti
