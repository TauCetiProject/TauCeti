/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Solution maps of a shifted form

Let `P` be a real compact form pair with inclusion `j : V → H` and form `a`, and let `S` be its
solution map on a subspace `L` of `V`, with solution operator `T = j ∘ S`. For a shift `ω` such that
the form `a + ω ⟪j ·, j ·⟫` has trivial kernel on `L`, in particular if it is coercive on `L`, the
operator `1 + ω T` is invertible on a complete `H`, by the Fredholm alternative, and the solution
map of the shifted pair on `L` is `S ∘ (1 + ω T)⁻¹`. Its solution operator is `T (1 + ω T)⁻¹`.
Since every form of a compact form pair becomes coercive after a shift, statements on solution
operators reduce in this way to coercive forms.

## Main results

* `TauCeti.CompactFormPair.IsSolutionMap.isUnit_one_add_smul`: `1 + ω T` is invertible if the
  shifted form has trivial kernel on `L`, and
  `TauCeti.CompactFormPair.IsSolutionMap.isUnit_one_add_smul_of_coercive`: if it is coercive on `L`.
* `TauCeti.CompactFormPair.IsSolutionMap.shift`: `S ∘ (1 + ω T)⁻¹` is the solution map of the
  shifted pair.
-/

public section

open scoped InnerProductSpace Ring

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {P : CompactFormPair ℝ V H} {L : Submodule ℝ V} {S : H →L[ℝ] V}

/-- **The Fredholm alternative for a shifted solution operator.** Let `S` be the solution map of `P`
on `L`, and let `H` be complete. If `0` is the only `u ∈ L` with `a(u, v) + ω ⟪j u, j v⟫ = 0` for
every `v ∈ L`, then `1 + ω j ∘ S` is invertible. The shifted form may be indefinite. -/
theorem IsSolutionMap.isUnit_one_add_smul [CompleteSpace H] (h : P.IsSolutionMap L S) {ω : ℝ}
    (hker : ∀ u ∈ L, (∀ v ∈ L, (P.shift ω).form u v = 0) → u = 0) :
    IsUnit (1 + ω • (P.inclusion ∘L S)) := by
  have hcomp : IsCompactOperator (-(ω • (P.inclusion ∘L S)) : H →L[ℝ] H) :=
    ((P.isCompactOperator.comp_clm S).smul ω).neg
  rw [← sub_neg_eq_add, hcomp.isUnit_one_sub_iff_injective, injective_iff_map_eq_zero]
  intro f hf
  replace hf : f + ω • P.inclusion (S f) = 0 := by simpa using hf
  -- The shifted form of `S f` against `v ∈ L` is `⟪f + ω j (S f), j v⟫ = 0`.
  have hSf : S f = 0 := hker _ (h.apply_mem f) fun v hv ↦ by
    rw [shift_form_apply, h.form_apply f hv]
    simpa [inner_add_left, real_inner_smul_left] using congrArg (⟪·, P.inclusion v⟫_ℝ) hf
  simpa [hSf] using hf

/-- Let `S` be the solution map of `P` on `L`. If the shifted energy is coercive on `L`,
`α ‖u‖² ≤ q(u) + ω ‖j u‖²` with `α > 0`, and `H` is complete, then `1 + ω j ∘ S` is invertible. -/
theorem IsSolutionMap.isUnit_one_add_smul_of_coercive [CompleteSpace H] (h : P.IsSolutionMap L S)
    {α ω : ℝ} (hα : 0 < α)
    (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u + ω * ‖P.inclusion u‖ ^ 2) :
    IsUnit (1 + ω • (P.inclusion ∘L S)) := by
  refine h.isUnit_one_add_smul fun u hu hker ↦ ?_
  have hle := hcoer u hu
  rw [← shift_energy, energy_def, hker u hu, map_zero] at hle
  simpa using nonpos_of_mul_nonpos_right hle hα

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
