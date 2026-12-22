/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Constructions
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Solution maps of a shifted form

Let `P` be a real compact form pair with inclusion `j : V → H` and form `a`, and let `S` be its
solution map on a subspace `L` of `V`, with solution operator `T = j ∘ S`. For a shift `ω` such that
`a + ω ⟪j ·, j ·⟫` is coercive on `L`, the operator `1 + ω T` is invertible on a complete `H`, by
the Fredholm alternative, and the solution map of the shifted pair on `L` is `S ∘ (1 + ω T)⁻¹`. Its
solution operator is `T (1 + ω T)⁻¹`. Since every form of a compact form pair becomes coercive after
a shift, statements on solution operators reduce in this way to coercive forms.

## Main results

* `TauCeti.CompactFormPair.IsSolutionMap.isUnit_one_add_smul`: `1 + ω T` is invertible.
* `TauCeti.CompactFormPair.IsSolutionMap.shift`: `S ∘ (1 + ω T)⁻¹` is the solution map of the
  shifted pair.
-/

public section

open scoped InnerProductSpace Ring

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {P : CompactFormPair ℝ V H} {L : Submodule ℝ V} {S : H →L[ℝ] V}

/-- Let `S` be the solution map of `P` on `L`. If the shifted energy is coercive on `L`,
`α ‖u‖² ≤ q(u) + ω ‖j u‖²` with `α > 0`, and `H` is complete, then `1 + ω j ∘ S` is invertible. -/
theorem IsSolutionMap.isUnit_one_add_smul [CompleteSpace H] (h : P.IsSolutionMap L S) {α ω : ℝ}
    (hα : 0 < α) (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u + ω * ‖P.inclusion u‖ ^ 2) :
    IsUnit (1 + ω • (P.inclusion ∘L S)) := by
  have hcomp : IsCompactOperator (-(ω • (P.inclusion ∘L S)) : H →L[ℝ] H) :=
    ((P.isCompactOperator.comp_clm S).smul ω).neg
  -- By the Fredholm alternative it suffices that `f = -ω j (S f)` forces `f = 0`.
  rcases hcomp.hasEigenvalue_or_mem_resolventSet one_ne_zero with hev | hres
  · obtain ⟨f, hf, hf0⟩ := hev.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, one_smul] at hf
    replace hf : -(ω • P.inclusion (S f)) = f := hf
    have henergy : P.energy (S f) = ⟪f, P.inclusion (S f)⟫_ℝ := by
      rw [h.inner_inclusion_apply, energy_def, RCLike.re_to_real]
    have hzero : ⟪f, P.inclusion (S f)⟫_ℝ = -(ω * ‖P.inclusion (S f)‖ ^ 2) := by
      nth_rw 1 [← hf]
      rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hle := hcoer _ (h.apply_mem f)
    rw [henergy, hzero, neg_add_cancel] at hle
    have hSf : S f = 0 := by
      by_contra hne
      have : 0 < α * ‖S f‖ ^ 2 := by positivity
      linarith
    exact absurd (by simpa [hSf] using hf.symm) hf0
  · simpa [spectrum.mem_resolventSet_iff] using hres

/-- **The solution map of a shifted pair.** If `S` is the solution map of `P` on `L` and
`1 + ω j ∘ S` is invertible, then `S ∘ (1 + ω j ∘ S)⁻¹` is the solution map on `L` of the pair with
the form `a + ω ⟪j ·, j ·⟫`. -/
theorem IsSolutionMap.shift (h : P.IsSolutionMap L S) {ω : ℝ}
    (hu : IsUnit (1 + ω • (P.inclusion ∘L S))) :
    (P.shift ω).IsSolutionMap L (S ∘L (1 + ω • (P.inclusion ∘L S))⁻¹ʳ) := by
  refine .intro (fun f ↦ h.apply_mem _) fun f v hv ↦ ?_
  set R := (1 + ω • (P.inclusion ∘L S))⁻¹ʳ
  have hR : R f + ω • P.inclusion (S (R f)) = f := by
    simpa using congrArg (fun A : H →L[ℝ] H ↦ A f) (Ring.mul_inverse_cancel _ hu)
  rw [shift_form_apply, shift_inclusion, ContinuousLinearMap.comp_apply, h.form_apply _ hv]
  nth_rw 3 [← hR]
  simp [inner_add_left, real_inner_smul_left]

end CompactFormPair

end TauCeti
