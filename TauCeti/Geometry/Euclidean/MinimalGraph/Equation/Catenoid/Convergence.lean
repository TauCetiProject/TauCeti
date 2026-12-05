/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Geometry.Euclidean.MinimalGraph.Equation.Catenoid
public import TauCeti.Geometry.Euclidean.MinimalGraph.Equation.Scaling
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Smooth convergence of scaled upper catenoid heights

This module defines `scaledUpperCatenoidHeight a x = a arcosh (‖x‖ / a)` and relates it to
`upperCatenoidHeight` by radial rescaling. For `0 < a`,
`contDiffAt_scaledUpperCatenoidHeight` gives smoothness on `a < ‖x‖`. When
`Module.finrank ℝ E = 2`, `nondivergenceOperator_scaledUpperCatenoidHeight_eq_zero` and
`fluxDivergence_scaledUpperCatenoidHeight_eq_zero` show that it solves the minimal-surface
equation there, providing upper half-catenoid barriers.

As `a` tends to `0` from above, the scaled height and all its iterated spatial derivatives
converge uniformly to zero on compact sets avoiding the origin, and on bounded annuli
separated from the origin, in any real inner product space. In dimension two, this describes
smooth convergence of the upper half `a arcosh (‖x‖ / a)` of the shrinking catenoid to the
punctured plane of height zero.

The proof writes `a arcosh (‖x‖ / a) = a log (‖x‖ + √(‖x‖² - a²)) - a log a`. The function
`(x, a) ↦ log (‖x‖ + √(‖x‖² - a²))` is smooth on the open set `{a² < ‖x‖²}`, so its iterated
derivatives in `x` are bounded on `K × [0, a₀]` for a compact `K ∌ 0` and small `a₀ > 0`. The
factor `a` and the term `a log a` then tend to `0`. Linear isometries transfer the compact
estimate on one radial segment to an annulus in any real inner product space.

## References

Adapted from Giada Franz's ColdingMinicozziTheory formalization at revision `1df23886`.

* O. Chodosh, *Introduction to minimal surfaces*, proof of Theorem 20.1.
-/

public noncomputable section

open Filter Set
open scoped Topology ContDiff Gradient

namespace TauCeti.MinimalGraph

variable {E : Type*} [NormedAddCommGroup E]

/-- The upper half-catenoid height of waist radius `a`, on the region `a ≤ ‖x‖`. -/
def scaledUpperCatenoidHeight (a : ℝ) (x : E) : ℝ := a * Real.arcosh (‖x‖ / a)

/-- The scaled upper half-catenoid height evaluated at a point. -/
@[simp] theorem scaledUpperCatenoidHeight_apply (a : ℝ) (x : E) :
    scaledUpperCatenoidHeight a x = a * Real.arcosh (‖x‖ / a) := (rfl)

/-- At unit waist radius, the scaled height is the upper half-catenoid height. -/
@[simp] theorem scaledUpperCatenoidHeight_one :
    scaledUpperCatenoidHeight (E := E) 1 = upperCatenoidHeight := by
  ext x
  simp

/-- Radial rescaling relates the scaled height to the unit-radius upper half-catenoid. -/
theorem scaledUpperCatenoidHeight_eq_mul_upperCatenoidHeight [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) (x : E) :
    scaledUpperCatenoidHeight a x = a * upperCatenoidHeight (a⁻¹ • x) := by
  simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha), div_eq_mul_inv, mul_comm]

/-- The scaled upper half-catenoid height is the simultaneous dilation of the unit-radius
height. -/
theorem scaledUpperCatenoidHeight_eq_dilatedHeight [NormedSpace ℝ E] {a : ℝ} (ha : 0 ≤ a) :
    scaledUpperCatenoidHeight (E := E) a = dilatedHeight upperCatenoidHeight a := by
  ext x
  rw [scaledUpperCatenoidHeight_eq_mul_upperCatenoidHeight ha, dilatedHeight_apply]

/-- The logarithmic form `a arcosh (‖x‖ / a) = a log (‖x‖ + √(‖x‖² - a²)) - a log a`. -/
theorem scaledUpperCatenoidHeight_eq_log {a : ℝ} (ha : 0 ≤ a) {x : E} (hx : x ≠ 0) :
    scaledUpperCatenoidHeight a x =
      a * Real.log (‖x‖ + √(‖x‖ ^ 2 - a ^ 2)) - a * Real.log a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [scaledUpperCatenoidHeight]
  have hquot : (‖x‖ / a) ^ 2 - 1 = (‖x‖ ^ 2 - a ^ 2) / a ^ 2 := by
    field_simp
  have hsqrt : √((‖x‖ / a) ^ 2 - 1) = √(‖x‖ ^ 2 - a ^ 2) / a := by
    rw [hquot, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]
  have hsum : ‖x‖ / a + √((‖x‖ / a) ^ 2 - 1) = (‖x‖ + √(‖x‖ ^ 2 - a ^ 2)) / a := by
    rw [hsqrt, add_div]
  have hpos : 0 < ‖x‖ + √(‖x‖ ^ 2 - a ^ 2) :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.2 hx) (Real.sqrt_nonneg _)
  rw [scaledUpperCatenoidHeight, Real.arcosh, hsum, Real.log_div hpos.ne' ha.ne', mul_sub]

/-- The smooth function `(x, a) ↦ log (‖x‖ + √(‖x‖² - a²))` of the logarithmic form. -/
private def catenoidLogProfile (p : E × ℝ) : ℝ := Real.log (‖p.1‖ + √(‖p.1‖ ^ 2 - p.2 ^ 2))

private theorem isOpen_setOf_sq_lt_norm_sq :
    IsOpen {p : E × ℝ | p.2 ^ 2 < ‖p.1‖ ^ 2} :=
  isOpen_lt (continuous_snd.pow 2) (continuous_fst.norm.pow 2)

variable [InnerProductSpace ℝ E]

/-- The scaled upper half-catenoid height is smooth outside its waist circle. -/
theorem contDiffAt_scaledUpperCatenoidHeight {n : WithTop ℕ∞} {a : ℝ} (ha : 0 < a)
    {x : E} (hx : a < ‖x‖) : ContDiffAt ℝ n (scaledUpperCatenoidHeight a) x := by
  have hx' : 1 < ‖a⁻¹ • x‖ := by
    simpa only [TauCeti.norm_inv_smul_of_nonneg ha.le, one_lt_div ha] using hx
  rw [scaledUpperCatenoidHeight_eq_dilatedHeight ha.le,
    funext (dilatedHeight_apply upperCatenoidHeight a)]
  exact contDiffAt_const.mul ((contDiffAt_upperCatenoidHeight hx').comp x
    (contDiffAt_id.const_smul a⁻¹))

/-- The scaled upper half-catenoid solves the two-dimensional nondivergence equation. -/
theorem nondivergenceOperator_scaledUpperCatenoidHeight_eq_zero [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {a : ℝ} (ha : 0 < a) {x : E} (hx : a < ‖x‖) :
    nondivergenceOperator (scaledUpperCatenoidHeight a) x = 0 := by
  have hx' : 1 < ‖a⁻¹ • x‖ := by
    simpa only [TauCeti.norm_inv_smul_of_nonneg ha.le, one_lt_div ha] using hx
  rw [scaledUpperCatenoidHeight_eq_dilatedHeight ha.le, nondivergenceOperator_dilatedHeight,
    nondivergenceOperator_upperCatenoidHeight_eq_zero hE hx', mul_zero]

/-- The scaled upper half-catenoid solves the two-dimensional divergence equation. -/
theorem fluxDivergence_scaledUpperCatenoidHeight_eq_zero [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {a : ℝ} (ha : 0 < a) {x : E} (hx : a < ‖x‖) :
    fluxDivergence (scaledUpperCatenoidHeight a) x = 0 := by
  have hu : ContDiffAt ℝ 2 (scaledUpperCatenoidHeight a) x :=
    contDiffAt_scaledUpperCatenoidHeight ha hx
  have hgrad := (hu.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (fluxDivergence_eq_zero_iff hgrad).2
    (nondivergenceOperator_scaledUpperCatenoidHeight_eq_zero hE ha hx)

private theorem contDiffOn_catenoidLogProfile :
    ContDiffOn ℝ ∞ catenoidLogProfile {p : E × ℝ | p.2 ^ 2 < ‖p.1‖ ^ 2} := by
  intro p hp
  have hp' : p.2 ^ 2 < ‖p.1‖ ^ 2 := hp
  have hx0 : p.1 ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hp'
    nlinarith [sq_nonneg p.2]
  have hnorm : ContDiffAt ℝ ∞ (fun q : E × ℝ ↦ ‖q.1‖) p :=
    (contDiffAt_norm ℝ hx0).comp p contDiffAt_fst
  have hdiff : ContDiffAt ℝ ∞ (fun q : E × ℝ ↦ ‖q.1‖ ^ 2 - q.2 ^ 2) p :=
    (((contDiff_norm_sq ℝ).comp contDiff_fst).sub (contDiff_snd.pow 2)).contDiffAt
  have hsqrt : ContDiffAt ℝ ∞ (fun q : E × ℝ ↦ √(‖q.1‖ ^ 2 - q.2 ^ 2)) p :=
    hdiff.sqrt (sub_pos.2 hp').ne'
  have hpos : 0 < ‖p.1‖ + √(‖p.1‖ ^ 2 - p.2 ^ 2) := by
    have := norm_pos_iff.2 hx0
    positivity
  exact ((hnorm.add hsqrt).log hpos.ne').contDiffWithinAt

omit [InnerProductSpace ℝ E] in
/-- Near a point outside the waist circle, the height is `a` times a slice of the smooth
profile, minus the constant `a log a`. -/
private theorem scaledUpperCatenoidHeight_eventuallyEq {a : ℝ} (ha : 0 < a) {x : E}
    (hx : a < ‖x‖) :
    scaledUpperCatenoidHeight a =ᶠ[𝓝 x]
      fun y ↦ a * catenoidLogProfile (y, a) - a * Real.log a := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  rw [scaledUpperCatenoidHeight_eq_log ha.le (norm_pos_iff.mp (ha.trans hy)),
    catenoidLogProfile]

/-- Outside the waist circle, the iterated derivatives of the height are bounded by `a` times
those of the profile slice, plus `|a log a|` for the zeroth derivative. -/
private theorem norm_iteratedFDeriv_scaledUpperCatenoidHeight_le (k : ℕ) {a : ℝ} (ha : 0 < a)
    {x : E} (hx : a < ‖x‖) :
    ‖iteratedFDeriv ℝ k (scaledUpperCatenoidHeight a) x‖ ≤
      a * ‖iteratedFDeriv ℝ k (fun y ↦ catenoidLogProfile (y, a)) x‖ + |a * Real.log a| := by
  have hW : (x, a) ∈ {p : E × ℝ | p.2 ^ 2 < ‖p.1‖ ^ 2} := by
    simp only [mem_ofPred_eq]
    nlinarith
  have hF : ContDiffAt ℝ k catenoidLogProfile (x, a) :=
    (contDiffOn_catenoidLogProfile.contDiffAt
      (isOpen_setOf_sq_lt_norm_sq.mem_nhds hW)).of_le (WithTop.coe_le_coe.2 le_top)
  have hslice : ContDiffAt ℝ k (fun y ↦ catenoidLogProfile (y, a)) x :=
    hF.comp (g := catenoidLogProfile) (f := fun y : E ↦ (y, a)) x
      (contDiffAt_id.prodMk contDiffAt_const)
  rw [((scaledUpperCatenoidHeight_eventuallyEq ha hx).iteratedFDeriv ℝ k).eq_of_nhds]
  simp_rw [← smul_eq_mul a (catenoidLogProfile _)]
  rw [← Pi.sub_def,
    iteratedFDeriv_sub_apply (hslice.const_smul a) contDiffAt_const]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [iteratedFDeriv_const_smul_apply' hslice, norm_smul, Real.norm_of_nonneg ha.le]
  · rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      exact abs_nonneg _

/-- As `a` tends to `0` from above, every iterated spatial derivative of the scaled height
`a arcosh (‖x‖ / a)` converges uniformly to `0` on every compact set avoiding the origin in
any real inner product space. When `Module.finrank ℝ E = 2`, this describes smooth convergence
of the upper half of the shrinking catenoid to the punctured plane of height zero. -/
theorem tendstoUniformlyOn_iteratedFDeriv_scaledUpperCatenoidHeight_of_isCompact
    (k : ℕ) {K : Set E}
    (hK : IsCompact K) (hK0 : (0 : E) ∉ K) :
    TendstoUniformlyOn (fun a x ↦ iteratedFDeriv ℝ k (scaledUpperCatenoidHeight a) x) 0
      (𝓝[>] 0) K := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl 0 hK0
  have hKδ : ∀ x ∈ K, δ ≤ ‖x‖ := fun x hx ↦ by
    by_contra h
    exact hball (mem_ball_zero_iff.2 (not_le.1 h)) hx
  set C : Set (E × ℝ) := K ×ˢ Icc 0 (δ / 2)
  have hCW : C ⊆ {p : E × ℝ | p.2 ^ 2 < ‖p.1‖ ^ 2} := by
    rintro ⟨x, a⟩ ⟨hx, ha0, ha⟩
    have := hKδ x hx
    simp only [mem_ofPred_eq]
    nlinarith
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    ((contDiffOn_catenoidLogProfile.continuousOn_iteratedFDeriv_partial
      isOpen_setOf_sq_lt_norm_sq (k := k) (WithTop.coe_le_coe.2 le_top)).mono hCW)
  have hlim : Tendsto (fun a : ℝ ↦ a * M + |a * Real.log a|) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun a : ℝ ↦ a * M + |a * Real.log a|) (𝓝 0) (𝓝 (0 * M + |0 * Real.log 0|))
      := ((continuous_id.mul continuous_const).add
        Real.continuous_mul_log.abs).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  apply TauCeti.tendstoUniformlyOn_of_dist_le hlim
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with a ha x hx
  have hax : a < ‖x‖ := by linarith [hKδ x hx, ha.2]
  rw [Pi.zero_apply, dist_zero_right]
  refine (norm_iteratedFDeriv_scaledUpperCatenoidHeight_le k ha.1 hax).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hM (x, a) ⟨hx, ha.1.le, ha.2.le⟩) ha.1.le) _

/-- As the waist radius tends to zero, every derivative of the upper half-catenoid height
converges uniformly to zero on any bounded annulus separated from the origin. -/
theorem tendstoUniformlyOn_iteratedFDeriv_scaledUpperCatenoidHeight (k : ℕ) {r R : ℝ}
    (hr : 0 < r) :
    TendstoUniformlyOn (fun a (x : E) ↦ iteratedFDeriv ℝ k (scaledUpperCatenoidHeight a) x) 0
      (𝓝[>] 0) ((norm : E → ℝ) ⁻¹' Icc r R) := by
  let S := (norm : E → ℝ) ⁻¹' Icc r R
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    have hx₀' : r ≤ ‖x₀‖ := hx₀.1
    have hxpos : 0 < ‖x₀‖ := hr.trans_le hx₀'
    let v := NormedSpace.normalize x₀
    have hv : ‖v‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp hxpos)
    let L : Set E := (fun t : ℝ ↦ t • v) '' Icc r R
    have hL : IsCompact L := isCompact_Icc.image (continuous_id.smul continuous_const)
    have hL0 : (0 : E) ∉ L := by
      rintro ⟨t, ht, he⟩
      have hn := congrArg norm he
      rw [norm_smul, hv, mul_one, norm_zero, Real.norm_of_nonneg (hr.trans_le ht.1).le] at hn
      exact (hr.trans_le ht.1).ne' hn
    have ht := tendstoUniformlyOn_iteratedFDeriv_scaledUpperCatenoidHeight_of_isCompact k hL hL0
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    filter_upwards [ht ε hε] with a ha x hx
    have hxL : ‖x‖ • v ∈ L := ⟨‖x‖, hx, rfl⟩
    have hvx : ‖x‖ = ‖‖x‖ • v‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), hv,
      mul_one]
    obtain ⟨e, -, he⟩ : ∃ e : E ≃ₗᵢ[ℝ] E, e 0 = 0 ∧ e x = ‖x‖ • v :=
      TauCeti.exists_linearIsometryEquiv_apply_eq_self_and_apply_eq 0 x (‖x‖ • v) hvx (by simp)
    have hrad : scaledUpperCatenoidHeight a ∘ e = scaledUpperCatenoidHeight a := by
      ext y
      simp [scaledUpperCatenoidHeight]
    have hn := e.norm_iteratedFDeriv_comp_right (scaledUpperCatenoidHeight a) x k
    rw [hrad, he] at hn
    simpa only [Pi.zero_apply, dist_zero_left, ← hn] using ha (‖x‖ • v) hxL
  · dsimp only [S] at hS
    rw [not_nonempty_iff_eq_empty.mp hS]
    exact tendstoUniformlyOn_empty

end TauCeti.MinimalGraph
