/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Local `Lᵖ` membership of the inverse norm and of norm powers

On a nontrivial finite-dimensional real normed space `E` carrying a Borel additive Haar measure,
the singular radial kernel `x ↦ ‖x‖⁻¹` belongs to `TauCeti.MemLpLoc p U` on a neighbourhood `U`
of the origin if and only if `p < Module.finrank ℝ E` (`TauCeti.memLpLoc_norm_inv_iff_lt_finrank`).
For finite `p`, the norm power `x ↦ ‖x‖ ^ s` belongs to `TauCeti.MemLpLoc p U` if and only if
`-Module.finrank ℝ E < s * p.toReal` (`TauCeti.memLpLoc_norm_rpow_iff`); the
sufficiency holds on every set `U`, without nontriviality (`TauCeti.memLpLoc_norm_rpow`). In terms
of the critical exponent `r`, given by `s * r.toReal = -Module.finrank ℝ E`, membership is `p < r`,
also for `p = ∞` (`TauCeti.memLpLoc_norm_rpow_iff_lt`).

These characterizations are kept apart from `TauCeti/MeasureTheory/Function/MemLpLoc.lean`
because their proofs use the radial integral bounds in `TauCeti.MeasureTheory.Integral.NormRpow`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti

/-- On a nontrivial finite-dimensional real normed space, `x ↦ ‖x‖⁻¹` belongs to `MemLpLoc p U` on
a neighbourhood `U` of the origin if and only if `p < Module.finrank ℝ E`. -/
theorem memLpLoc_norm_inv_iff_lt_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {U : Set E}
    (hU : U ∈ 𝓝 (0 : E)) :
    MemLpLoc p U (fun x : E => ‖x‖⁻¹) μ ↔ p < Module.finrank ℝ E := by
  refine ⟨fun h => ?_, fun h => memLpLoc_iff.2 fun K _ hK =>
    hK.isBounded.memLp_norm_inv_restrict h⟩
  by_contra! hp
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  exact not_memLp_norm_inv_closedBall hε hp (memLpLoc_iff.1 h _ hεU (isCompact_closedBall 0 ε))

/-- On a finite-dimensional real normed space and for finite `p`, `x ↦ ‖x‖ ^ s` belongs to
`MemLpLoc p U` on every set `U` when `-Module.finrank ℝ E < s * p.toReal`. -/
theorem memLpLoc_norm_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {U : Set E} {s : ℝ}
    (hp : p ≠ ∞) (hs : -(Module.finrank ℝ E : ℝ) < s * p.toReal) :
    MemLpLoc p U (fun x : E => ‖x‖ ^ s) μ :=
  memLpLoc_iff.2 fun _ _ hK => hK.isBounded.memLp_norm_rpow_restrict hp hs

/-- On a nontrivial finite-dimensional real normed space and for finite `p`, `x ↦ ‖x‖ ^ s`
belongs to `MemLpLoc p U` on a neighbourhood `U` of the origin if and only if
`-Module.finrank ℝ E < s * p.toReal`. -/
theorem memLpLoc_norm_rpow_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {U : Set E} {s : ℝ}
    (hU : U ∈ 𝓝 (0 : E)) (hp : p ≠ ∞) :
    MemLpLoc p U (fun x : E => ‖x‖ ^ s) μ ↔ -(Module.finrank ℝ E : ℝ) < s * p.toReal := by
  refine ⟨fun h => ?_, memLpLoc_norm_rpow hp⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  exact (isBounded_closedBall.memLp_norm_rpow_restrict_iff (closedBall_mem_nhds 0 hε) hp).1
    (memLpLoc_iff.1 h _ hεU (isCompact_closedBall 0 ε))

/-- On a nontrivial finite-dimensional real normed space, let `r` be the critical exponent of
`x ↦ ‖x‖ ^ s`, given by `s * r.toReal = -Module.finrank ℝ E`. Then `x ↦ ‖x‖ ^ s` belongs to
`MemLpLoc p U` on a neighbourhood `U` of the origin if and only if `p < r`. Here `p = ∞` is
allowed. -/
theorem memLpLoc_norm_rpow_iff_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p r : ℝ≥0∞} {U : Set E} {s : ℝ}
    (hU : U ∈ 𝓝 (0 : E)) (hs : s * r.toReal = -(Module.finrank ℝ E : ℝ)) :
    MemLpLoc p U (fun x : E => ‖x‖ ^ s) μ ↔ p < r := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := mod_cast Module.finrank_pos
  have hr : r ≠ ∞ := by
    rintro rfl
    rw [ENNReal.toReal_top, mul_zero] at hs
    linarith
  have hs0 : s < 0 := by nlinarith [ENNReal.toReal_nonneg (a := r)]
  have key {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLpLoc q U (fun x : E => ‖x‖ ^ s) μ ↔ q < r := by
    rw [memLpLoc_norm_rpow_iff hU hq, ← hs, mul_lt_mul_left_of_neg hs0,
      ENNReal.toReal_lt_toReal hq hr]
  rcases eq_or_ne p ∞ with rfl | hp
  · exact iff_of_false (fun h => lt_irrefl r ((key hr).1 (h.mono_exponent le_top))) not_top_lt
  · exact key hp

end TauCeti
