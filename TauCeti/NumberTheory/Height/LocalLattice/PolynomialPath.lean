/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LocalLattice.Basic
public import TauCeti.Analysis.Polynomial.PluckerPath
public import TauCeti.Analysis.Polynomial.VectorPathNorm

/-!
# Heights along polynomial paths

A single frame computes the height along the entire path.

## References

The choice of heights controls the lengths of vectors that commute with all short vectors.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

namespace TauCeti.Polynomial.LocalLattice

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {D : Set (ι → ℝ)}
  {W : Submodule ℝ (ι → ℝ)} {F : ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) → ℝ}

/-- The norm of the Plücker coordinates of a frame has a uniform degree bound. -/
theorem _root_.TauCeti.IsFrame.isPolynomialNorm {n d : ℕ} {v : Fin n → ι → ℝ}
    {Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (hv : IsFrame D W v)
    (hQ : ∀ x, IsPolynomialPath d (fun t ↦ Q t x)) :
    IsPolynomialNorm (Fintype.card ι * d) (fun t ↦ ‖plucker (Q t ∘ v)‖) :=
  (isPolynomialPath_plucker (v := fun t ↦ Q t ∘ v)
    (fun i ↦ hQ (v i))).isPolynomialNorm.mono (Nat.mul_le_mul_right _ hv.le_card)

/-- A polynomial path of matrices gives a polynomial norm for the height. -/
theorem IsHeight.isPolynomialNorm {d : ℕ} {Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hF : IsHeight D W F) (hQ : ∀ x, IsPolynomialPath d (fun t ↦ Q t x)) :
    IsPolynomialNorm (Fintype.card ι * d) (fun t ↦ F (Q t)) := by
  obtain ⟨_, v, hv, he⟩ := hF.exists_frame
  simp only [he]
  exact hv.isPolynomialNorm hQ

end TauCeti.Polynomial.LocalLattice
