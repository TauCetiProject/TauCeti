/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Exterior.Dirichlet
public import Mathlib.Analysis.Asymptotics.Defs
import TauCeti.Analysis.InnerProductSpace.FarFieldDistance
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Harmonic functions near infinity: linear functions, poles and the constant boundary datum

Let `E` be a real inner product space of dimension `n`.

* **The limit at infinity.** In dimension `n ≥ 3`, a harmonic function near infinity that is bounded
  on one side tends to a constant `c` with error `O(‖x‖ ^ (2 - n))`
  (`TauCeti.exists_tendsto_cocompact_of_harmonicOnNhd_of_isBoundedUnder`). For the pole
  `‖x - a‖ ^ (2 - n)`, harmonic on `‖x‖ > ‖a‖`, the limit is `c = 0`
  (`TauCeti.Examples.HarmonicExterior.harmonicOnNhd_norm_sub_rpow`,
  `tendsto_norm_sub_rpow_cocompact` and `isBigO_norm_sub_rpow_cocompact`, in the same namespace).
  A bound on one side is needed: the harmonic function `⟪e, x⟫`, `e ≠ 0`, has no limit at infinity
  (`TauCeti.Examples.HarmonicExterior.not_tendsto_inner_cocompact`).
* **The exterior Dirichlet problem.** In dimension `n ≥ 3` the solution with boundary datum `1` is
  `‖x‖ ^ (2 - n)` (`TauCeti.Examples.HarmonicExterior.isExteriorDirichletSolution_one`). The
  condition at infinity is needed for uniqueness: for `n ≥ 1` the function `1 - ‖x‖ ^ (2 - n)`, or
  `log ‖x‖` when `n = 2`, is harmonic on `‖x‖ > 1`, continuous on `‖x‖ ≥ 1` and zero on the sphere,
  like the function `0`, but it is nonzero at some point of `‖x‖ > 1`
  (`TauCeti.Examples.HarmonicExterior.exists_harmonicOnNhd_eqOn_sphere_zero_and_exists_ne_zero`).

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137, 2001,
  Theorems 4.8, 4.10 and 4.11 and the remark after the last.
-/

public section

namespace TauCeti.Examples.HarmonicExterior

open Asymptotics Bornology Filter InnerProductSpace Metric Module Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The limit at infinity -/

/-- **The one-sided bound is needed for a limit at infinity.** For `e ≠ 0` the harmonic function
`x ↦ ⟪e, x⟫` has no finite limit at infinity. -/
theorem not_tendsto_inner_cocompact {e : E} (he : e ≠ 0) (c : ℝ) :
    ¬Tendsto (fun x : E ↦ ⟪e, x⟫) (cocompact E) (𝓝 c) := by
  intro h
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  have hray : Tendsto (fun t : ℝ ↦ t • e) atTop (cocompact E) := by
    refine Tendsto.mono_right ?_ Metric.cobounded_le_cocompact
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_id.atTop_mul_const he').congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_smul, Real.norm_of_nonneg ht, id]
  refine not_tendsto_nhds_of_tendsto_atTop (tendsto_id.atTop_mul_const (pow_pos he' 2)) c
    ((h.comp hray).congr fun t ↦ ?_)
  simp [real_inner_smul_right]

variable [FiniteDimensional ℝ E]

/-- The pole `‖x - a‖ ^ (2 - n)` is harmonic on the exterior region `‖x‖ > ‖a‖`. -/
theorem harmonicOnNhd_norm_sub_rpow (a : E) :
    HarmonicOnNhd (fun x : E ↦ ‖x - a‖ ^ (2 - finrank ℝ E : ℝ)) {x | ‖a‖ < ‖x‖} :=
  (harmonicOnNhd_norm_sub_rpow_two_sub_finrank a).mono fun _ hx hxa ↦
    hx.ne (congrArg norm (mem_singleton_iff.1 hxa)).symm

/-- The pole `‖x - a‖ ^ (2 - n)` is `O(‖x‖ ^ (2 - n))` at infinity. -/
theorem isBigO_norm_sub_rpow_cocompact (a : E) :
    (fun x : E ↦ ‖x - a‖ ^ (2 - finrank ℝ E : ℝ)) =O[cocompact E]
      fun x ↦ ‖x‖ ^ (2 - finrank ℝ E : ℝ) := by
  rw [← cobounded_eq_cocompact]
  exact (isBigO_norm_sub_rpow (isBounded_singleton (x := a)) _).comp_tendsto
    (tendsto_id.prodMk (tendsto_principal.2 (.of_forall fun _ ↦ mem_singleton a)))

omit [FiniteDimensional ℝ E] in
/-- In dimension `n ≥ 3`, the limit at infinity of the pole `‖x - a‖ ^ (2 - n)` is `0`. -/
theorem tendsto_norm_sub_rpow_cocompact (hE : 3 ≤ finrank ℝ E) (a : E) :
    Tendsto (fun x : E ↦ ‖x - a‖ ^ (2 - finrank ℝ E : ℝ)) (cocompact E) (𝓝 0) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hE' : (3 : ℝ) ≤ finrank ℝ E := mod_cast hE
  refine (isBigO_norm_sub_rpow_cocompact a).trans_tendsto ?_
  rw [← cobounded_eq_cocompact]
  exact tendsto_norm_rpow_cobounded (by linarith)

/-! ### The exterior Dirichlet problem -/

/-- The radial function `‖x‖ ^ (2 - n)` is harmonic on `‖x‖ > 1`. -/
private theorem harmonicOnNhd_norm_rpow :
    HarmonicOnNhd (fun x : E ↦ ‖x‖ ^ (2 - finrank ℝ E : ℝ)) {x | 1 < ‖x‖} := fun _ hx ↦
  harmonicAt_norm_rpow_two_sub_finrank (norm_pos_iff.1 (one_pos.trans hx))

omit [FiniteDimensional ℝ E] in
/-- The radial function `‖x‖ ^ (2 - n)` is continuous on `‖x‖ ≥ 1`. -/
private theorem continuousOn_norm_rpow :
    ContinuousOn (fun x : E ↦ ‖x‖ ^ (2 - finrank ℝ E : ℝ)) {x | 1 ≤ ‖x‖} :=
  continuous_norm.continuousOn.rpow_const fun _ hx ↦ .inl (one_pos.trans_le hx).ne'

/-- **The exterior Dirichlet problem with boundary datum `1`.** In dimension `n ≥ 3` its solution is
`‖x‖ ^ (2 - n)`. -/
theorem isExteriorDirichletSolution_one (hE : 3 ≤ finrank ℝ E) :
    IsExteriorDirichletSolution (fun _ : E ↦ 1) fun x ↦ ‖x‖ ^ (2 - finrank ℝ E : ℝ) :=
  isExteriorDirichletSolution_iff.2 ⟨harmonicOnNhd_norm_rpow, continuousOn_norm_rpow,
    fun x hx ↦ by simp [mem_sphere_zero_iff_norm.1 hx],
    by simpa using tendsto_norm_sub_rpow_cocompact hE (0 : E)⟩

/-- **The condition at infinity is needed for uniqueness.** In every dimension `n ≥ 1` there is a
function that is harmonic on `‖x‖ > 1`, continuous on `‖x‖ ≥ 1` and zero on the unit sphere, as the
function `0` is, but differs from `0` at some point with `‖x‖ > 1`: for `n ≠ 2` it is
`1 - ‖x‖ ^ (2 - n)`, and for `n = 2` it is `log ‖x‖`. In dimension `0` no point has `‖x‖ > 1`. -/
theorem exists_harmonicOnNhd_eqOn_sphere_zero_and_exists_ne_zero [Nontrivial E] :
    ∃ u : E → ℝ, HarmonicOnNhd u {x | 1 < ‖x‖} ∧ ContinuousOn u {x | 1 ≤ ‖x‖} ∧
      EqOn u 0 (sphere 0 1) ∧ ∃ x, 1 < ‖x‖ ∧ u x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := NormedSpace.exists_lt_norm ℝ E 1
  by_cases hE : finrank ℝ E = 2
  · refine ⟨fun x ↦ Real.log ‖x‖, fun x hx ↦ ?_,
      continuous_norm.continuousOn.log fun x hx ↦ (one_pos.trans_le hx).ne',
      fun x hx ↦ by simp [mem_sphere_zero_iff_norm.1 hx], x₀, hx₀, (Real.log_pos hx₀).ne'⟩
    simpa using harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE (0 : E) x
      (norm_pos_iff.1 (one_pos.trans hx))
  · refine ⟨fun x ↦ 1 - ‖x‖ ^ (2 - finrank ℝ E : ℝ),
      (harmonicOnNhd_const 1).sub harmonicOnNhd_norm_rpow,
      continuousOn_const.sub continuousOn_norm_rpow,
      fun x hx ↦ by simp [mem_sphere_zero_iff_norm.1 hx], x₀, hx₀, ?_⟩
    have hE' : (2 - finrank ℝ E : ℝ) ≠ 0 := sub_ne_zero.2 (mod_cast Ne.symm hE)
    rcases hE'.lt_or_gt with h | h
    · exact (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hx₀ h)).ne'
    · exact (sub_neg.2 (Real.one_lt_rpow hx₀ h)).ne

end TauCeti.Examples.HarmonicExterior
