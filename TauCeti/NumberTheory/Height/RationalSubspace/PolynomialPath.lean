/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.PluckerPath
public import TauCeti.Analysis.Polynomial.VectorPathNorm
public import TauCeti.NumberTheory.Height.RationalSubspace.Basic

/-!
# Heights along polynomial paths

One integral frame computes a subspace height at every time. The number of
columns is at most the ambient dimension, so the degree bound is uniform.
-/

public section

namespace TauCeti.Polynomial

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {d : ℕ} {W : Submodule ℝ (ι → ℝ)}

/-- A polynomial path of linear maps gives a polynomial norm for each
height, with a single degree bound for every possible subspace. -/
theorem isPolynomialNorm_rationalSubspaceHeight {Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hQ : ∀ x, IsPolynomialPath d (fun t ↦ Q t x)) (hW : W ∈ rationalSubspaces ι) :
    IsPolynomialNorm (Fintype.card ι * d) (fun t ↦ rationalSubspaceHeight (Q t) W) := by
  obtain ⟨_, v, hv, he⟩ := exists_rationalSubspaceHeight_eq hW
  simp only [he]
  exact (isPolynomialPath_plucker (v := fun t ↦ Q t ∘ v)
    (fun i ↦ hQ (v i))).isPolynomialNorm.mono (Nat.mul_le_mul_right _ hv.le_card)

end TauCeti.Polynomial
