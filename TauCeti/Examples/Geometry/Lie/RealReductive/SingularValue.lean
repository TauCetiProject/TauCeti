/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.KAK
public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.SpecialLinear

/-!
# The decomposition `G = K A K` of `SL(n, ℝ)` is the singular value decomposition

Let `θ g = (gᵀ)⁻¹` be the Cartan involution of `SL(n, ℝ)`, with `n = r + 1`, and let `𝔞` be the
space of the trace-zero diagonal matrices. For the positive system of the restricted roots
`e_i - e_j` with `i < j`, the closed positive chamber consists of the trace-zero diagonal matrices
with entries `a₁ ≥ ⋯ ≥ aₙ` (`TauCeti.Lie.IwasawaData.mem_chamber_specialLinear_iff`). So
`G = K exp(𝔞₊) K` is the singular value decomposition `g = k₁ diag(e^{a₁}, …, e^{aₙ}) k₂` with
`k₁, k₂ ∈ SO(n)`, and the chamber fixes the order of the singular values.

## Main results

* `TauCeti.Examples.SingularValue.exists_eq_mul_diagonal_exp_mul`: the singular value decomposition.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §3.
-/

public noncomputable section

open Matrix TauCeti.Lie
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.Examples.SingularValue

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {r : ℕ}

/-- **The singular value decomposition from `G = K A K`**: every `g ∈ SL(r + 1, ℝ)` is
`k₁ diag(e^{a₁}, …, e^{aₙ}) k₂` with `k₁, k₂ ∈ SO(r + 1)` and `a₁ ≥ ⋯ ≥ aₙ`. -/
theorem exists_eq_mul_diagonal_exp_mul (g : SpecialLinearGroup (Fin (r + 1)) ℝ) :
    ∃ k₁ k₂ : SpecialLinearGroup (Fin (r + 1)) ℝ, ∃ a : Fin (r + 1) → ℝ,
      (k₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ∈ orthogonalGroup (Fin (r + 1)) ℝ ∧
      (k₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ∈ orthogonalGroup (Fin (r + 1)) ℝ ∧
      Antitone a ∧ (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
        k₁ * diagonal (fun i ↦ Real.exp (a i)) * k₂ := by
  obtain ⟨k₁, hk₁, X, hX, k₂, hk₂, rfl⟩ :=
    (IwasawaData.specialLinear 𝓘(ℝ, SpecialLinearGroup.Model (Fin (r + 1)) ℝ) r).kakDecomposition g
  obtain ⟨hdiag, hanti⟩ := IwasawaData.mem_chamber_specialLinear_iff.1 hX
  refine ⟨k₁, k₂, _, IwasawaData.mem_K_specialLinear_iff.1 hk₁,
    IwasawaData.mem_K_specialLinear_iff.1 hk₂, hanti, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ← exp_realSpecialLinearLieEquiv]
  congr 2
  conv_lhs => rw [← hdiag.diagonal_diag]
  refine (Matrix.exp_diagonal _).trans (congrArg diagonal (funext fun i ↦ ?_))
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

end TauCeti.Examples.SingularValue
