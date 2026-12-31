/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.Sewing.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Young integral

For an integrator `X : ℝ → E` and an operator-valued integrand `Y : ℝ → E →L[𝕜] F`, the *Young
integral* `∫_s^t Y dX` is the sewing `TauCeti.sewing` of the left-point increments
`(u, v) ↦ Y u (X v - X u)`: the limit of the dyadic Riemann--Stieltjes sums
`∑ Y u_k (X u_{k+1} - X u_k)`.

When `X` is `α`-Hölder and `Y` is `β`-Hölder on `[a, b]` with `α + β > 1`, the defect of the
increments is `(Y s - Y u) (X t - X u)`, of size at most `Cx Cy (t - s) ^ (α + β)`, so the
sewing lemma applies: the Young integral is additive and lies within
`Cx Cy / (1 - 2 ^ (1 - α - β)) (t - s) ^ (α + β)` of `Y s (X t - X s)`. When `X` is continuously
differentiable and `Y` is continuous, the Young integral is the Riemann integral of
`r ↦ Y r (X' r)`: the dyadic sums are Riemann sums of that integral, as the uniform continuity of
`Y` shows.

## Main declarations

* `TauCeti.youngIntegral`: the Young integral `∫_s^t Y dX`; `TauCeti.youngIntegral_self`: it
  vanishes on degenerate intervals.
* `TauCeti.youngIntegral_add` and `TauCeti.youngIntegral_smul`: linearity in the integrand
  when the dyadic sums converge; `TauCeti.youngIntegral_sum_smul`: the form for finite linear
  combinations.
* `TauCeti.youngIntegral_const`: the Young integral of a constant integrand `A` is
  `A (X t - X s)`.
* `TauCeti.youngIntegral_congr`: for `s ≤ t`, the Young integral over `[s, t]` depends only on the
  integrator on `[s, t]` and the integrand on `[s, t)`.
* `TauCeti.tendsto_dyadicSum_youngIntegral`: the convergence needed for these linearity laws
  holds under Young’s Hölder hypotheses.
* `TauCeti.norm_youngIncrement_defect_le`: the defect bound for Hölder paths.
* `TauCeti.youngIntegral_holder`: Young's theorem in Hölder form, additivity and the error bound.
* `TauCeti.norm_apply_sub_sub_intervalIntegral_le` and
  `TauCeti.norm_dyadicSum_sub_intervalIntegral_le`: the error of a left-point increment, and of a
  dyadic sum, against the Riemann integral of `r ↦ Y r (X' r)`.
* `TauCeti.tendsto_dyadicSum_intervalIntegral`: for `X` continuous on `[s, t]` and
  differentiable on `(s, t)` with derivative `X'` continuous on `[s, t]`, and continuous `Y`, the
  dyadic sums converge to `∫_s^t Y r (X' r) dr`.
* `TauCeti.youngIntegral_eq_intervalIntegral_of_hasDerivAt` and
  `TauCeti.youngIntegral_eq_intervalIntegral`: the Young integral of a `C¹` integrator is the
  Riemann integral.
* `TauCeti.youngIntegral_add_youngIntegral_eq_mul_sub`: integration by parts for real paths with
  Hölder exponents summing to more than one, `∫_s^t Y dX + ∫_s^t X dY = X t * Y t - X s * Y s`.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Section 4.1,
  (4.3).
* L. C. Young, *An inequality of the Hölder type, connected with Stieltjes integration*,
  Acta Math. 67 (1936).
* The Lean project CKMA (https://github.com/bjbraams/lean-CKMA, Apache 2.0),
  `CKMA/Analysis/RoughPath/Sewing.lean`: the defect bound `norm_youngIncrement_defect_le` and
  Young's theorem `young_holder` are adapted from it.
-/

public section

noncomputable section

open Filter Topology Set Finset
open scoped NNReal

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Young integral `∫_s^t Y dX` of `Y : ℝ → E →L[𝕜] F` against `X : ℝ → E`: the sewing of
the left-point increments `(u, v) ↦ Y u (X v - X u)`. It is a junk value when the dyadic sums of
the increments diverge. -/
def youngIntegral (X : ℝ → E) (Y : ℝ → E →L[𝕜] F) (s t : ℝ) : F :=
  sewing (fun u v ↦ Y u (X v - X u)) s t

theorem youngIntegral_def (X : ℝ → E) (Y : ℝ → E →L[𝕜] F) (s t : ℝ) :
    youngIntegral X Y s t = sewing (fun u v ↦ Y u (X v - X u)) s t := (rfl)

@[simp]
theorem youngIntegral_self (X : ℝ → E) (Y : ℝ → E →L[𝕜] F) (s : ℝ) :
    youngIntegral X Y s s = 0 := by
  rw [youngIntegral_def, sewing_def]
  exact (tendsto_const_nhds.congr fun n ↦ by simp [dyadicSum_def]).limUnder_eq

/-- The Young integral of `Y + Z` is the sum of the Young integrals of `Y` and `Z`
when both dyadic Riemann–Stieltjes sums converge on the given endpoints. -/
theorem youngIntegral_add {X : ℝ → E} {Y Z : ℝ → E →L[𝕜] F} {s t : ℝ}
    (hY : Tendsto (dyadicSum (fun u v ↦ Y u (X v - X u)) s t) atTop
      (𝓝 (youngIntegral X Y s t)))
    (hZ : Tendsto (dyadicSum (fun u v ↦ Z u (X v - X u)) s t) atTop
      (𝓝 (youngIntegral X Z s t))) :
    youngIntegral X (Y + Z) s t = youngIntegral X Y s t + youngIntegral X Z s t := by
  simp only [youngIntegral_def] at hY hZ ⊢
  simpa only [Pi.add_def, add_apply] using sewing_add hY hZ

/-- The Young integral of `c • Y` is `c` times the Young integral of `Y` when the dyadic
Riemann–Stieltjes sums of `Y` converge on the given endpoints. -/
theorem youngIntegral_smul {X : ℝ → E} {Y : ℝ → E →L[𝕜] F} {s t : ℝ} (c : 𝕜)
    (hY : Tendsto (dyadicSum (fun u v ↦ Y u (X v - X u)) s t) atTop
      (𝓝 (youngIntegral X Y s t))) :
    youngIntegral X (c • Y) s t = c • youngIntegral X Y s t := by
  simp only [youngIntegral_def] at hY ⊢
  simpa only [Pi.smul_def, smul_apply] using sewing_smul c hY

/-- The Young integral of a finite linear combination of integrands is the linear combination of
their Young integrals when the dyadic Riemann–Stieltjes sums of each integrand converge on the
given endpoints. -/
theorem youngIntegral_sum_smul {ι : Type*} (S : Finset ι) (c : ι → 𝕜) {X : ℝ → E}
    {Y : ι → ℝ → E →L[𝕜] F} {s t : ℝ}
    (hY : ∀ i ∈ S, Tendsto (dyadicSum (fun u v ↦ Y i u (X v - X u)) s t) atTop
      (𝓝 (youngIntegral X (Y i) s t))) :
    youngIntegral X (∑ i ∈ S, c i • Y i) s t = ∑ i ∈ S, c i • youngIntegral X (Y i) s t := by
  simp only [youngIntegral_def] at hY ⊢
  rw [← sewing_sum_smul S c hY]
  congr 1
  ext u v
  simp only [Finset.sum_apply, Pi.smul_apply, sum_apply, smul_apply]

/-- The Young integral of a constant integrand `A` is `A (X t - X s)`, for every path `X`. -/
@[simp]
theorem youngIntegral_const (X : ℝ → E) (A : E →L[𝕜] F) (s t : ℝ) :
    youngIntegral X (fun _ ↦ A) s t = A (X t - X s) := by
  simp only [youngIntegral_def, map_sub]
  exact sewing_sub_apply (fun r ↦ A (X r)) s t

/-- For `s ≤ t`, the Young integral over `[s, t]` depends only on the values of the integrator
on `[s, t]` and of the integrand on `[s, t)`. -/
theorem youngIntegral_congr {X X' : ℝ → E} {Y Y' : ℝ → E →L[𝕜] F} {s t : ℝ} (hst : s ≤ t)
    (hX : EqOn X X' (Icc s t)) (hY : EqOn Y Y' (Ico s t)) :
    youngIntegral X Y s t = youngIntegral X' Y' s t := by
  simp only [youngIntegral_def]
  refine sewing_congr hst fun u v hu huv hv ↦ ?_
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  rw [hY ⟨hu, hlt.trans_le hv⟩, hX ⟨hu, huv.trans hv⟩, hX ⟨hu.trans huv, hv⟩]

/-- The defect of the Young increments of an `α`-Hölder `X` and a `β`-Hölder `Y` on `[a, b]` is
at most `Cx Cy (t - s) ^ (α + β)`. -/
theorem norm_youngIncrement_defect_le {a b : ℝ} {Cx Cy α β : ℝ≥0} {X : ℝ → E}
    {Y : ℝ → E →L[𝕜] F} (hX : HolderOnWith Cx α X (Icc a b)) (hY : HolderOnWith Cy β Y (Icc a b))
    {s u t : ℝ} (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) :
    ‖Y s (X t - X s) - Y s (X u - X s) - Y u (X t - X u)‖ ≤
      Cx * Cy * (t - s) ^ ((α : ℝ) + β) := by
  have hdef : Y s (X t - X s) - Y s (X u - X s) - Y u (X t - X u) = (Y s - Y u) (X t - X u) := by
    rw [← map_sub, sub_sub_sub_cancel_right, sub_apply]
  have hsI : s ∈ Icc a b := ⟨hs, (hsu.trans hut).trans ht⟩
  have huI : u ∈ Icc a b := ⟨hs.trans hsu, hut.trans ht⟩
  have htI : t ∈ Icc a b := ⟨(hs.trans hsu).trans hut, ht⟩
  have hYn : ‖Y s - Y u‖ ≤ Cy * (u - s) ^ (β : ℝ) := by
    have h := hY.dist_le huI hsI
    rwa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hsu), norm_sub_rev] at h
  have hXn : ‖X t - X u‖ ≤ Cx * (t - u) ^ (α : ℝ) := by
    simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hut)] using hX.dist_le htI huI
  have hus : (u - s) ^ (β : ℝ) ≤ (t - s) ^ (β : ℝ) := by gcongr
  have htu : (t - u) ^ (α : ℝ) ≤ (t - s) ^ (α : ℝ) := by gcongr
  rw [hdef, Real.rpow_add_of_nonneg (by linarith) α.coe_nonneg β.coe_nonneg]
  calc ‖(Y s - Y u) (X t - X u)‖ ≤ ‖Y s - Y u‖ * ‖X t - X u‖ := (Y s - Y u).le_opNorm _
    _ ≤ (Cy * (t - s) ^ (β : ℝ)) * (Cx * (t - s) ^ (α : ℝ))  := by
      have hY' : ‖Y s - Y u‖ ≤ Cy * (t - s) ^ (β : ℝ) := hYn.trans (by gcongr)
      exact mul_le_mul hY' (hXn.trans (by gcongr)) (norm_nonneg _) ((norm_nonneg _).trans hY')
    _ = Cx * Cy * ((t - s) ^ (α : ℝ) * (t - s) ^ (β : ℝ)) := by ring

/-- The dyadic Riemann–Stieltjes sums converge to `youngIntegral X Y s t` for Hölder paths
`X`, `Y` on `[a, b]` with exponents summing to more than one and `a ≤ s ≤ t ≤ b`. -/
theorem tendsto_dyadicSum_youngIntegral [CompleteSpace F] {a b : ℝ} {Cx Cy α β : ℝ≥0}
    {X : ℝ → E} {Y : ℝ → E →L[𝕜] F} (hαβ : 1 < (α : ℝ) + β)
    (hX : HolderOnWith Cx α X (Icc a b)) (hY : HolderOnWith Cy β Y (Icc a b))
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Tendsto (dyadicSum (fun u v ↦ Y u (X v - X u)) s t) atTop (𝓝 (youngIntegral X Y s t)) := by
  rw [youngIntegral_def]
  exact tendsto_dyadicSum_sewing hαβ
    (fun _ _ _ hu huv hvw hw ↦ norm_youngIncrement_defect_le hX hY hu huv hvw hw) hs hst ht

/-- **Young's theorem**, Hölder form: if `X` is `α`-Hölder with constant `Cx` and `Y` is `β`-Hölder
with constant `Cy` on `[a, b]`, with `α + β > 1`, then the Young integral is additive on `[a, b]`
and `‖∫_s^t Y dX - Y s (X t - X s)‖ ≤ Cx Cy / (1 - 2 ^ (1 - α - β)) (t - s) ^ (α + β)` for
`a ≤ s ≤ t ≤ b`. -/
theorem youngIntegral_holder [CompleteSpace F] {a b : ℝ} {Cx Cy α β : ℝ≥0}
    (hαβ : 1 < (α : ℝ) + β) {X : ℝ → E} {Y : ℝ → E →L[𝕜] F}
    (hX : HolderOnWith Cx α X (Icc a b)) (hY : HolderOnWith Cy β Y (Icc a b)) :
    (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      youngIntegral X Y s t = youngIntegral X Y s u + youngIntegral X Y u t) ∧
    ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖youngIntegral X Y s t - Y s (X t - X s)‖ ≤
        Cx * Cy / (1 - 2 ^ (1 - ((α : ℝ) + β))) * (t - s) ^ ((α : ℝ) + β) := by
  have hδ := fun s u t (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) ↦
    norm_youngIncrement_defect_le hX hY hs hsu hut ht
  exact ⟨fun s u t hs hsu hut ht ↦ (sewing_add_adjacent hαβ hδ hs hsu hut ht).symm,
    fun s t hs hst ht ↦ norm_sewing_sub_le hαβ hδ hs hst ht⟩

section Consistency

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]

/-- On a piece `[u, v]` on which `Y` stays within `ε` of `Y u` and `‖X'‖ ≤ M`, the left-point
increment `Y u (X v - X u)` of an `X` that is continuous on `[u, v]` with derivative `X'` on
`(u, v)` is within `ε M (v - u)` of `∫_u^v Y r (X' r) dr`, provided `X'` and `r ↦ Y r (X' r)`
are integrable on `[u, v]`. -/
theorem norm_apply_sub_sub_intervalIntegral_le {X X' : ℝ → E} {Y : ℝ → E →L[ℝ] F}
    {u v ε M : ℝ} (huv : u ≤ v) (hXc : ContinuousOn X (Icc u v))
    (hX : ∀ r ∈ Ioo u v, HasDerivAt X (X' r) r)
    (hX' : IntervalIntegrable X' MeasureTheory.volume u v)
    (hYX' : IntervalIntegrable (fun r ↦ Y r (X' r)) MeasureTheory.volume u v)
    (hε : ∀ r ∈ Icc u v, ‖Y r - Y u‖ ≤ ε) (hM : ∀ r ∈ Icc u v, ‖X' r‖ ≤ M) :
    ‖Y u (X v - X u) - ∫ r in u..v, Y r (X' r)‖ ≤ ε * M * (v - u) := by
  have hint₁ : IntervalIntegrable (fun r ↦ Y u (X' r)) MeasureTheory.volume u v :=
    ⟨(Y u).integrable_comp hX'.1, (Y u).integrable_comp hX'.2⟩
  have hFTC : ∫ r in u..v, Y u (X' r) = Y u (X v) - Y u (X u) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r ↦ Y u (X r)) huv
      ((Y u).continuous.comp_continuousOn hXc)
      (fun r hr ↦ (Y u).hasFDerivAt.comp_hasDerivAt r (hX r hr)) hint₁
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hε0 : 0 ≤ ε := by simpa using hε u hu
  rw [map_sub, ← hFTC, ← intervalIntegral.integral_sub hint₁ hYX']
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.2 huv)])
  rw [uIoc_of_le huv] at hr
  have hr' : r ∈ Icc u v := Ioc_subset_Icc_self hr
  rw [← sub_apply]
  exact ((Y u - Y r).le_opNorm _).trans
    (mul_le_mul ((norm_sub_rev _ _).trans_le (hε r hr')) (hM r hr') (norm_nonneg _) hε0)

/-- For an `X` that is continuous on `[s, t]` with derivative `X'` on `(s, t)`, with `X'` and
`r ↦ Y r (X' r)` integrable on `[s, t]` and `‖X'‖ ≤ M` there, and a `Y` that varies by at most
`ε` between points of `[s, t]` at distance at most `(t - s) / 2 ^ n`, the dyadic
Riemann--Stieltjes sum of level `n` is within `ε M (t - s)` of `∫_s^t Y r (X' r) dr`. -/
theorem norm_dyadicSum_sub_intervalIntegral_le {X X' : ℝ → E} {Y : ℝ → E →L[ℝ] F}
    {s t ε M : ℝ} {n : ℕ} (hst : s ≤ t) (hXc : ContinuousOn X (Icc s t))
    (hX : ∀ r ∈ Ioo s t, HasDerivAt X (X' r) r)
    (hX' : IntervalIntegrable X' MeasureTheory.volume s t)
    (hYX' : IntervalIntegrable (fun r ↦ Y r (X' r)) MeasureTheory.volume s t)
    (hε : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, r' ≤ r → r - r' ≤ (t - s) / 2 ^ n → ‖Y r - Y r'‖ ≤ ε)
    (hM : ∀ r ∈ Icc s t, ‖X' r‖ ≤ M) :
    ‖dyadicSum (fun u v ↦ Y u (X v - X u)) s t n - ∫ r in s..t, Y r (X' r)‖ ≤
      ε * M * (t - s) := by
  set h := (t - s) / 2 ^ n with hh
  set p : ℕ → ℝ := dyadicNode s t n
  have hpk : ∀ k, p (k + 1) = p k + h := dyadicNode_succ s t n
  have hsub : ∀ k < 2 ^ n, Icc (p k) (p (k + 1)) ⊆ Icc s t := fun k hk ↦
    Icc_subset_Icc (dyadicNode_mem_Icc hst hk.le).1 (dyadicNode_mem_Icc hst hk).2
  have hle : ∀ k, p k ≤ p (k + 1) := fun k ↦ monotone_dyadicNode hst n k.le_succ
  -- Each piece `[p k, p (k + 1)]` lies in `[s, t]`, so the integrability hypotheses restrict.
  have hsub' : ∀ k < 2 ^ n, uIcc (p k) (p (k + 1)) ⊆ uIcc s t := fun k hk ↦ by
    rw [uIcc_of_le (hle k), uIcc_of_le hst]; exact hsub k hk
  have hpiece : ∀ k < 2 ^ n, ‖Y (p k) (X (p (k + 1)) - X (p k)) -
      ∫ r in p k..p (k + 1), Y r (X' r)‖ ≤ ε * M * h := fun k hk ↦ by
    have := norm_apply_sub_sub_intervalIntegral_le (hle k) (hXc.mono (hsub k hk))
      (fun r hr ↦ hX r ⟨(hsub k hk ⟨le_rfl, hle k⟩).1.trans_lt hr.1,
        hr.2.trans_le (hsub k hk ⟨hle k, le_rfl⟩).2⟩)
      (hX'.mono_set (hsub' k hk)) (hYX'.mono_set (hsub' k hk))
      (fun r hr ↦ hε r (hsub k hk hr) (p k) (hsub k hk ⟨le_rfl, hle k⟩) hr.1
        (by linarith [hr.2, hpk k]))
      (fun r hr ↦ hM r (hsub k hk hr))
    simpa only [hpk, add_sub_cancel_left] using this
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    fun k hk ↦ hYX'.mono_set (hsub' k hk)
  rw [show p 0 = s from dyadicNode_zero s t n, show p (2 ^ n) = t from dyadicNode_two_pow s t n]
    at hsum
  rw [dyadicSum_eq_sum_dyadicNode, ← hsum, ← sum_sub_distrib]
  calc ‖∑ k ∈ range (2 ^ n), (Y (p k) (X (p (k + 1)) - X (p k)) -
        ∫ r in p k..p (k + 1), Y r (X' r))‖
      ≤ ∑ _k ∈ range (2 ^ n), ε * M * h :=
        (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ hpiece k (mem_range.1 hk))
    _ = ε * M * (t - s) := by
        rw [sum_const, card_range, nsmul_eq_mul, hh]; push_cast; field_simp

/-- For an `X` that is continuous on `[s, t]` with derivative `X'` on `(s, t)`, where `X'`
is continuous on `[s, t]` (so one-sided derivatives at the endpoints are allowed), and a
continuous `Y`, the dyadic Riemann--Stieltjes sums `∑ Y u_k (X u_{k+1} - X u_k)` converge to
`∫_s^t Y r (X' r) dr`. -/
theorem tendsto_dyadicSum_intervalIntegral {X X' : ℝ → E} {Y : ℝ → E →L[ℝ] F} {s t : ℝ}
    (hst : s ≤ t) (hXc : ContinuousOn X (Icc s t)) (hX : ∀ r ∈ Ioo s t, HasDerivAt X (X' r) r)
    (hX' : ContinuousOn X' (Icc s t)) (hY : ContinuousOn Y (Icc s t)) :
    Tendsto (dyadicSum (fun u v ↦ Y u (X v - X u)) s t) atTop
      (𝓝 (∫ r in s..t, Y r (X' r))) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX'
  have hYu := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hY)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < (|M| + 1) * (t - s + 1) := by positivity
  set ε' := ε / ((|M| + 1) * (t - s + 1))
  have hε'0 : 0 < ε' := div_pos hε hK
  obtain ⟨δ, hδ, hYδ⟩ := hYu ε' hε'0
  have hmesh : Tendsto (fun n : ℕ ↦ (t - s) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_eq_norm]
  refine (norm_dyadicSum_sub_intervalIntegral_le hst hXc hX (hX'.intervalIntegrable_of_Icc hst)
    ((hY.clm_apply hX').intervalIntegrable_of_Icc hst) (ε := ε') (M := |M|)
    (fun r hr r' hr' hrr' hd ↦ ?_) (fun r hr ↦ (hM r hr).trans (le_abs_self M))).trans_lt ?_
  · rw [← dist_eq_norm]
    refine (hYδ r hr r' hr' ?_).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrr')]
    exact hd.trans_lt hn
  · calc ε' * |M| * (t - s) = ε' * (|M| * (t - s)) := mul_assoc _ _ _
      _ < ε' * ((|M| + 1) * (t - s + 1)) := mul_lt_mul_of_pos_left
          (mul_lt_mul'' (lt_add_one _) (lt_add_one _) (abs_nonneg _) (sub_nonneg.2 hst)) hε'0
      _ = ε := div_mul_cancel₀ _ hK.ne'

/-- **Consistency of the Young integral**: for `X` continuous on `[s, t]` with derivative `X'`
on `(s, t)`, where `X'` is continuous on `[s, t]` (so `X` may have a corner at an endpoint), and
a continuous `Y`, the Young integral is the Riemann integral `∫_s^t Y r (X' r) dr`. -/
theorem youngIntegral_eq_intervalIntegral_of_hasDerivAt {X X' : ℝ → E} {Y : ℝ → E →L[ℝ] F}
    {s t : ℝ} (hst : s ≤ t) (hXc : ContinuousOn X (Icc s t))
    (hX : ∀ r ∈ Ioo s t, HasDerivAt X (X' r) r) (hX' : ContinuousOn X' (Icc s t))
    (hY : ContinuousOn Y (Icc s t)) :
    youngIntegral X Y s t = ∫ r in s..t, Y r (X' r) := by
  rw [youngIntegral_def, sewing_def]
  exact (tendsto_dyadicSum_intervalIntegral hst hXc hX hX' hY).limUnder_eq

/-- **Consistency of the Young integral** for a `C¹` integrator: for `X` of class `C¹` and `Y`
continuous on `[a, b]`, the Young integral over `[s, t] ⊆ [a, b]` is `∫_s^t Y r (X' r) dr`. -/
theorem youngIntegral_eq_intervalIntegral {a b : ℝ} {X : ℝ → E} {Y : ℝ → E →L[ℝ] F}
    (hX : ContDiff ℝ 1 X) (hY : ContinuousOn Y (Icc a b)) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) : youngIntegral X Y s t = ∫ r in s..t, Y r (deriv X r) :=
  youngIntegral_eq_intervalIntegral_of_hasDerivAt hst hX.continuous.continuousOn
    (fun r _ ↦ ((hX.differentiable one_ne_zero) r).hasDerivAt)
    (hX.continuous_deriv le_rfl).continuousOn (hY.mono (Icc_subset_Icc hs ht))

end Consistency

/-- Integration by parts for real Young integrals on an ordered interval `[s, t]`: if `X` and
`Y` are Hölder with exponents summing to more than one, the sum of the two Young integrals
is the increment of their product. Scalar integrands act by `ContinuousLinearMap.mul ℝ ℝ`. -/
theorem youngIntegral_add_youngIntegral_eq_mul_sub {X Y : ℝ → ℝ} {s t : ℝ} {Cx Cy α β : ℝ≥0}
    (hst : s ≤ t) (hαβ : 1 < (α : ℝ) + β) (hX : HolderOnWith Cx α X (Icc s t))
    (hY : HolderOnWith Cy β Y (Icc s t)) :
    youngIntegral X (fun r ↦ ContinuousLinearMap.mul ℝ ℝ (Y r)) s t +
      youngIntegral Y (fun r ↦ ContinuousLinearMap.mul ℝ ℝ (X r)) s t = X t * Y t - X s * Y s := by
  have hmul {Z : ℝ → ℝ} {C γ : ℝ≥0} (hZ : HolderOnWith C γ Z (Icc s t)) :
      HolderOnWith C γ (fun r ↦ ContinuousLinearMap.mul ℝ ℝ (Z r)) (Icc s t) := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_mulₗᵢ] using
      (ContinuousLinearMap.mulₗᵢ ℝ ℝ).isometry.comp_holderOnWith hZ
  obtain ⟨hXYadd, hXYerr⟩ := youngIntegral_holder hαβ hX (hmul hY)
  obtain ⟨hYXadd, hYXerr⟩ := youngIntegral_holder (by rwa [add_comm]) hY (hmul hX)
  let Ξ (u v : ℝ) := Y u * (X v - X u) + X u * (Y v - Y u)
  trans sewing Ξ s t
  · refine eq_sewing (Ξ := Ξ) (I := fun u v ↦
      youngIntegral X (fun r ↦ ContinuousLinearMap.mul ℝ ℝ (Y r)) u v +
        youngIntegral Y (fun r ↦ ContinuousLinearMap.mul ℝ ℝ (X r)) u v)
      (K := (Cx * Cy + Cy * Cx) / (1 - 2 ^ (1 - ((α : ℝ) + β)))) hαβ ?_ ?_ le_rfl hst le_rfl
    · intro u v w hu huv hvw hw
      rw [hXYadd u v w hu huv hvw hw, hYXadd u v w hu huv hvw hw, add_add_add_comm]
    · intro u v hu huv hv
      simp only [ContinuousLinearMap.mul_apply', add_comm (β : ℝ) α] at hYXerr
      simpa only [Ξ, ContinuousLinearMap.mul_apply', add_div, add_mul, add_sub_add_comm] using
        norm_add_le_of_le (hXYerr u v hu huv hv) (hYXerr u v hu huv hv)
  · refine (eq_sewing (Ξ := Ξ) (I := fun u v ↦ X v * Y v - X u * Y u)
      (K := (Cx : ℝ) * Cy) hαβ (fun _ _ _ _ _ _ _ ↦ by abel) ?_ le_rfl hst le_rfl).symm
    intro u v hu huv hv
    simpa only [Ξ, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)] using
      HolderOnWith.norm_mul_increment_sub_le hX hY ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩

end TauCeti
