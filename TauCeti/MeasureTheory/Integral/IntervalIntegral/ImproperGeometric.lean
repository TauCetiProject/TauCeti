/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecificLimits.ZPow
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Improper integrals from geometric cutoffs

An integral with independently varying positive endpoints has the same limit as its
restriction to geometric endpoints, provided the integrals over incomplete end cells
vanish uniformly. The dilation ratio can be any real number greater than one.

For logarithmic convolution averages, apply this criterion to the integrand
`r ↦ r⁻¹ • (Kᵣ ⋆ f)(x)`. Convergence of dyadic averages supplies the geometric limit;
uniform control of the short scale intervals supplies the two endpoint errors. The
criterion applies equally to pointwise Banach-valued integrals and to integrals in `Lᵖ`.
No absolute integrability on the whole positive half-line is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1, proof of Theorem 5.1.13.
-/

public noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti.intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure ℝ} {f : ℝ → E} {q : ℝ}

private theorem tendsto_integral_intFloor_logb_error (hq : 1 < q) {l : Filter ℝ}
    (hpos : ∀ᶠ a in l, 0 < a)
    (hscale : Tendsto (fun a ↦ q ^ ⌊Real.logb q a⌋) l l)
    (hshort : TendstoUniformlyOn (fun a c ↦ ∫ t in a..c * a, f t ∂μ)
      (fun _ ↦ 0) l (Icc 1 q)) :
    Tendsto (fun a ↦ ∫ t in q ^ ⌊Real.logb q a⌋..a, f t ∂μ) l (𝓝 0) := by
  have hr : Tendsto (fun a ↦ a / q ^ ⌊Real.logb q a⌋) l (𝓟 (Icc 1 q)) := by
    apply tendsto_principal.mpr
    filter_upwards [hpos] with a ha
    have hcell := Real.mem_Ico_zpow_intFloor_logb hq ha
    have hs : 0 < q ^ ⌊Real.logb q a⌋ := zpow_pos (zero_lt_one.trans hq) _
    refine ⟨(one_le_div hs).mpr hcell.1, (div_le_iff₀ hs).mpr ?_⟩
    simpa only [zpow_add_one₀ (zero_lt_one.trans hq).ne', mul_comm] using hcell.2.le
  have h := (tendsto_prod_principal_iff.mpr hshort).comp
    (hscale.prodMk hr)
  simpa only [Function.comp_def, Function.HasUncurry.uncurry, id_eq, div_mul_cancel₀ _
    (zpow_ne_zero _ (zero_lt_one.trans hq).ne')] using h

/-- Geometric cutoff convergence and uniformly vanishing incomplete end cells imply
convergence with both positive real endpoints varying independently. The short-cell
hypotheses are uniform in the ratio `c ∈ [1,q]`. Integrability is required only on compact
intervals with positive endpoints, for an arbitrary measure on the line. -/
theorem tendsto_integral_of_geometric_cutoffs (hq : 1 < q)
    (hf : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable f μ a b)
    {L : E}
    (hgrid : Tendsto (fun u : ℤ × ℤ ↦ ∫ t in q ^ u.1..q ^ u.2, f t ∂μ)
      (atBot ×ˢ atTop) (𝓝 L))
    (hzero : TendstoUniformlyOn (fun a c ↦ ∫ t in a..c * a, f t ∂μ)
      (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 q))
    (htop : TendstoUniformlyOn (fun a c ↦ ∫ t in a..c * a, f t ∂μ)
      (fun _ ↦ 0) atTop (Icc 1 q)) :
    Tendsto (fun u : ℝ × ℝ ↦ ∫ t in u.1..u.2, f t ∂μ)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 L) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hi0 := (tendsto_floor_atBot (α := ℝ)).comp (Real.tendsto_logb_nhdsGT_zero hq)
  have hiTop := (tendsto_floor_atTop (α := ℝ)).comp (Real.tendsto_logb_atTop hq)
  have hs0 : Tendsto (fun a ↦ q ^ ⌊Real.logb q a⌋) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_zpow_atBot_nhds_zero_of_one_lt hq).comp hi0,
        .of_forall fun _ ↦ zpow_pos hq0 _⟩
  have hsTop := (tendsto_zpow_atTop_atTop_of_one_lt hq).comp hiTop
  have he0 := tendsto_integral_intFloor_logb_error hq self_mem_nhdsWithin hs0 hzero
  have heTop := tendsto_integral_intFloor_logb_error hq (eventually_gt_atTop 0) hsTop htop
  have h := ((hgrid.comp (hi0.prodMap hiTop)).add (heTop.comp tendsto_snd)).sub
    (he0.comp tendsto_fst)
  simp only [add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually (eventually_gt_atTop 0)] with u ha hb
  dsimp only [Function.comp_def, Prod.map]
  have hia := hf (q ^ ⌊Real.logb q u.1⌋) u.1 (zpow_pos hq0 _) ha
  have hib := hf (q ^ ⌊Real.logb q u.2⌋) u.2 (zpow_pos hq0 _) hb
  have hiab := hf (q ^ ⌊Real.logb q u.1⌋) (q ^ ⌊Real.logb q u.2⌋)
    (zpow_pos hq0 _) (zpow_pos hq0 _)
  rw [_root_.intervalIntegral.integral_add_adjacent_intervals hiab hib]
  exact _root_.intervalIntegral.integral_interval_sub_left (hia.trans (hf _ _ ha hb)) hia

/-- Under uniform vanishing of the short end intervals, an improper integral with
independent cutoffs converges if and only if its geometric-cutoff restriction does,
with exactly the same limit. -/
theorem tendsto_integral_iff_geometric_cutoffs (hq : 1 < q)
    (hf : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable f μ a b)
    (hzero : TendstoUniformlyOn (fun a c ↦ ∫ t in a..c * a, f t ∂μ)
      (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 q))
    (htop : TendstoUniformlyOn (fun a c ↦ ∫ t in a..c * a, f t ∂μ)
      (fun _ ↦ 0) atTop (Icc 1 q)) (L : E) :
    Tendsto (fun u : ℝ × ℝ ↦ ∫ t in u.1..u.2, f t ∂μ)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 L) ↔
      Tendsto (fun u : ℤ × ℤ ↦ ∫ t in q ^ u.1..q ^ u.2, f t ∂μ)
        (atBot ×ˢ atTop) (𝓝 L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_integral_of_geometric_cutoffs hq hf h hzero htop⟩
  have hz : Tendsto (fun n : ℤ ↦ q ^ n) atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_zpow_atBot_nhds_zero_of_one_lt hq,
        .of_forall fun _ ↦ zpow_pos (zero_lt_one.trans hq) _⟩
  exact h.comp (hz.prodMap (tendsto_zpow_atTop_atTop_of_one_lt hq))

end TauCeti.intervalIntegral
