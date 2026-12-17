/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Stieltjes
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# The convex order on the real line

For measures `μ, ν` on `ℝ`, `μ` lies below `ν` in the convex order, `TauCeti.ConvexOrderLE μ ν`,
when both have a finite first moment and `∫ φ dμ ≤ ∫ φ dν` for every convex `φ : ℝ → ℝ`
integrable under both (Shaked–Shanthikumar, (3.A.1)). For probability laws, `ν` is then a
mean-preserving spread of `μ`.

The order is decided by the hinge functions alone: for probability laws it holds exactly when the
means agree and the stop-loss transforms `t ↦ ∫ (x - t)⁺` are ordered. The proof writes a convex
function as an affine function plus a nonnegative mixture of hinges, through the Stieltjes measure
of its right derivative (`ConvexOn.ofReal_sub_eq_lintegral_rightDerivStieltjes`), and integrates
that formula. The same formula shows that the integrability of `φ` under `μ` in the definition is
automatic once `φ` is integrable under `ν`.

## Main results

* `TauCeti.convexOrderLE_iff_stopLoss`: the stop-loss characterisation (Shaked–Shanthikumar,
  Theorem 3.A.1).
* `TauCeti.convexOrderLE_iff_abs_sub`: the absolute-deviation form, with `∫ |x - t|` in place of
  the stop-loss transform (Shaked–Shanthikumar, Theorem 3.A.2).
* `TauCeti.ConvexOrderLE.integrable_and_integral_le`: every convex function integrable under the
  larger law is integrable under the smaller one, with ordered integrals.
* `TauCeti.eq_of_forall_integral_max_sub_zero_eq`: a finite measure with a finite first moment is
  determined by its stop-loss transform.
* `TauCeti.convexOrderLE_refl`, `TauCeti.ConvexOrderLE.trans`, `TauCeti.ConvexOrderLE.antisymm`:
  the order is a partial order on probability laws with a finite first moment.
* `TauCeti.convexOrderLE_dirac_integral`: the point mass at the mean lies below every law with a
  finite first moment (Jensen's inequality).

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, §3.A.1.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

/-- The convex order `μ ≤cx ν` between measures on `ℝ` with a finite first moment: every convex
`φ` integrable under both has `∫ φ dμ ≤ ∫ φ dν`. -/
def ConvexOrderLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
      ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the convex order. -/
theorem convexOrderLE_def : ConvexOrderLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  Iff.rfl

/-- The smaller law in the convex order has a finite first moment. -/
theorem ConvexOrderLE.integrable_id_left (h : ConvexOrderLE μ ν) : Integrable id μ :=
  h.1

/-- The larger law in the convex order has a finite first moment. -/
theorem ConvexOrderLE.integrable_id_right (h : ConvexOrderLE μ ν) : Integrable id ν :=
  h.2.1

/-- The convex order compares the integrals of a convex function integrable under both laws. -/
theorem ConvexOrderLE.integral_le (h : ConvexOrderLE μ ν) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  h.2.2 φ hφ hφμ hφν

/-- The hinge `x ↦ (x - t)⁺` is convex. -/
private theorem convexOn_max_sub_zero (t : ℝ) : ConvexOn ℝ univ fun x : ℝ ↦ max (x - t) 0 :=
  ((convexOn_id convex_univ).add_const (-t)).sup (convexOn_const 0 convex_univ) |>.congr
    fun x _ ↦ by simp only [Pi.sup_apply, Pi.add_apply, id_eq, sub_eq_add_neg]

/-- The lower integral of `(x - t)⁺` is the real one, for a law with a finite first moment. -/
private theorem lintegral_ofReal_sub_eq [IsFiniteMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (x - t) ∂μ = ENNReal.ofReal (∫ x, max (x - t) 0 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hμ.max_sub_zero (measure_ne_top _ _))
    (ae_of_all _ fun _ ↦ le_max_right _ _)]
  simp [ENNReal.ofReal_max]

/-- The hinge `x ↦ (t - x)⁺` is integrable for a finite measure with a finite first moment. -/
private theorem integrable_max_sub_zero' [IsFiniteMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ max (t - x) 0) μ :=
  ((integrable_const t).sub hμ).pos_part

/-- Against a probability law with a finite first moment, `∫ (t - x)⁺ = ∫ (x - t)⁺ - (m - t)`,
where `m` is the mean. -/
private theorem integral_max_sub_zero_swap [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (t : ℝ) : ∫ x, max (t - x) 0 ∂μ = ∫ x, max (x - t) 0 ∂μ - (∫ x, x ∂μ - t) := by
  have hid : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hlin : Integrable (fun x : ℝ ↦ x - t) μ := hid.sub (integrable_const t)
  have hsplit : ∀ x : ℝ, max (t - x) 0 = max (x - t) 0 - (x - t) := fun x ↦ by
    have h := max_zero_sub_max_neg_zero_eq_self (x - t)
    rw [neg_sub] at h
    linarith
  simp_rw [hsplit]
  rw [integral_sub (hμ.max_sub_zero (measure_ne_top _ _)) hlin, integral_sub hid
    (integrable_const t), integral_const, probReal_univ, one_smul]

/-- The lower integral of `(t - x)⁺` is the real one, for a law with a finite first moment. -/
private theorem lintegral_ofReal_sub_eq' [IsFiniteMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (t - x) ∂μ = ENNReal.ofReal (∫ x, max (t - x) 0 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_max_sub_zero' hμ t)
    (ae_of_all _ fun _ ↦ le_max_right _ _)]
  simp [ENNReal.ofReal_max]

/-- Integrating Taylor's formula for a convex `φ` against two probability laws with the same mean
and ordered stop-loss transforms: the gaps between `φ` and its tangent line at `a` have ordered
lower integrals. -/
private theorem lintegral_ofReal_sub_le_of_stopLoss [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hstop : ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (φ x - (φ a + derivWithin φ (Ioi a) a * (x - a))) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (φ x - (φ a + derivWithin φ (Ioi a) a * (x - a))) ∂ν := by
  have h₁ : Measurable (Function.uncurry fun x t : ℝ ↦ ENNReal.ofReal (x - t)) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  have h₂ : Measurable (Function.uncurry fun x t : ℝ ↦ ENNReal.ofReal (t - x)) :=
    (measurable_snd.sub measurable_fst).ennreal_ofReal
  -- Tonelli turns the integrated Taylor formula into integrals of hinge expectations.
  have hswap : ∀ κ : Measure ℝ, [SFinite κ] →
      ∫⁻ x, ENNReal.ofReal (φ x - (φ a + derivWithin φ (Ioi a) a * (x - a))) ∂κ =
        ∫⁻ t in Ioi a, ∫⁻ x, ENNReal.ofReal (x - t) ∂κ ∂hφ.rightDerivStieltjes.measure +
          ∫⁻ t in Iic a, ∫⁻ x, ENNReal.ofReal (t - x) ∂κ ∂hφ.rightDerivStieltjes.measure := by
    intro κ _
    have hA : Measurable fun x : ℝ ↦
        ∫⁻ t in Ioi a, ENNReal.ofReal (x - t) ∂hφ.rightDerivStieltjes.measure :=
      h₁.lintegral_prod_right'
    simp_rw [hφ.ofReal_sub_eq_lintegral_rightDerivStieltjes a]
    rw [lintegral_add_left hA]
    congr 1
    exacts [lintegral_lintegral_swap h₁.aemeasurable, lintegral_lintegral_swap h₂.aemeasurable]
  rw [hswap μ, hswap ν]
  refine add_le_add (lintegral_mono fun t ↦ ?_) (lintegral_mono fun t ↦ ?_)
  · rw [lintegral_ofReal_sub_eq hμ, lintegral_ofReal_sub_eq hν]
    exact ENNReal.ofReal_le_ofReal (hstop t)
  · rw [lintegral_ofReal_sub_eq' hμ, lintegral_ofReal_sub_eq' hν,
      integral_max_sub_zero_swap hμ, integral_max_sub_zero_swap hν, hmean]
    exact ENNReal.ofReal_le_ofReal (by linarith [hstop t])

/-- The stop-loss conditions control every convex function integrable under the larger law: it is
integrable under the smaller law, with the smaller integral. -/
private theorem integrable_and_integral_le_of_stopLoss [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hstop : ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hφν : Integrable φ ν) :
    Integrable φ μ ∧ ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  -- `g` is the gap between `φ` and its tangent line at `0`, and `ℓ` is that tangent line.
  set c := derivWithin φ (Ioi 0) 0
  set ℓ : ℝ → ℝ := fun x ↦ φ 0 + c * x
  set g : ℝ → ℝ := fun x ↦ φ x - ℓ x
  have hg₀ : ∀ x, 0 ≤ g x := fun x ↦ by
    have h := hφ.add_rightDeriv_mul_sub_le (x := 0) (by simp) (mem_univ x)
    rw [sub_zero] at h
    exact sub_nonneg.2 h
  have hgc : Continuous g :=
    (continuousOn_univ.1 (hφ.continuousOn isOpen_univ)).sub (by fun_prop)
  have hℓ : ∀ κ : Measure ℝ, [IsProbabilityMeasure κ] → Integrable id κ →
      Integrable ℓ κ ∧ ∫ x, ℓ x ∂κ = φ 0 + c * ∫ x, x ∂κ := fun κ _ hκ ↦ by
    have hid : Integrable (fun x : ℝ ↦ x) κ := hκ
    refine ⟨(integrable_const _).add (hid.const_mul c), ?_⟩
    rw [integral_add (integrable_const _) (hid.const_mul c), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  have hlin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
    simpa only [sub_zero] using lintegral_ofReal_sub_le_of_stopLoss hμ hν hmean hstop hφ 0
  have hgν : Integrable g ν := hφν.sub (hℓ ν hν).1
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂ν < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg₀)).1 hgν.2
  have hgμ : Integrable g μ := ⟨hgc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg₀)).2 (hlin.trans_lt hfin)⟩
  have hφg : φ = g + ℓ := by
    ext x
    simp only [g, Pi.add_apply, sub_add_cancel]
  have hφμ : Integrable φ μ := hφg ▸ hgμ.add (hℓ μ hμ).1
  refine ⟨hφμ, ?_⟩
  have hgle : ∫ x, g x ∂μ ≤ ∫ x, g x ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg₀) hgc.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg₀) hgc.aestronglyMeasurable]
    exact ENNReal.toReal_mono hfin.ne hlin
  have hsplit : ∀ κ : Measure ℝ, Integrable g κ → Integrable ℓ κ →
      ∫ x, φ x ∂κ = ∫ x, g x ∂κ + ∫ x, ℓ x ∂κ := fun κ hg hl ↦ by
    rw [← integral_add hg hl]
    exact congrArg (fun f : ℝ → ℝ ↦ ∫ x, f x ∂κ) hφg
  rw [hsplit μ hgμ (hℓ μ hμ).1, hsplit ν hgν (hℓ ν hν).1, (hℓ μ hμ).2, (hℓ ν hν).2, hmean]
  linarith

/-- **The stop-loss characterisation of the convex order.** Two probability laws on `ℝ` are in the
convex order exactly when both have a finite first moment, their means agree, and their stop-loss
transforms `t ↦ ∫ (x - t)⁺` are ordered. -/
theorem convexOrderLE_iff_stopLoss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, le_antisymm ?_ ?_, fun t ↦ ?_⟩,
    fun ⟨hμ, hν, hmean, hstop⟩ ↦ ⟨hμ, hν, fun φ hφ _ hφν ↦
      (integrable_and_integral_le_of_stopLoss hμ hν hmean hstop hφ hφν).2⟩⟩
  · exact h.integral_le (φ := fun x ↦ x) (convexOn_id convex_univ) h.1 h.2.1
  · have hneg := h.integral_le (φ := fun x ↦ -x) (concaveOn_id convex_univ).neg h.1.neg h.2.1.neg
    rw [integral_neg, integral_neg] at hneg
    exact neg_le_neg_iff.1 hneg
  · exact h.integral_le (convexOn_max_sub_zero t) (h.1.max_sub_zero (measure_ne_top _ _))
      (h.2.1.max_sub_zero (measure_ne_top _ _))

/-- **The convex order controls every convex function integrable under the larger law.** If
`μ ≤cx ν` and the convex `φ` is integrable under `ν`, then it is integrable under `μ` and
`∫ φ dμ ≤ ∫ φ dν`. So the two-sided integrability in the definition is no restriction. -/
theorem ConvexOrderLE.integrable_and_integral_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ConvexOrderLE μ ν) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφν : Integrable φ ν) : Integrable φ μ ∧ ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  let ⟨hμ, hν, hmean, hstop⟩ := convexOrderLE_iff_stopLoss.1 h
  integrable_and_integral_le_of_stopLoss hμ hν hmean hstop hφ hφν

/-- **The absolute-deviation form of the convex order.** Two probability laws on `ℝ` are in the
convex order exactly when both have a finite first moment, their means agree, and
`∫ |x - t| dμ ≤ ∫ |x - t| dν` for every `t`. -/
theorem convexOrderLE_iff_abs_sub [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ t : ℝ, ∫ x, |x - t| ∂μ ≤ ∫ x, |x - t| ∂ν := by
  -- `|x - t| = (x - t)⁺ + (t - x)⁺`, and `∫ (t - x)⁺` is `∫ (x - t)⁺` corrected by the mean.
  have habs : ∀ κ : Measure ℝ, [IsProbabilityMeasure κ] → Integrable id κ → ∀ t : ℝ,
      ∫ x, |x - t| ∂κ = 2 * ∫ x, max (x - t) 0 ∂κ - (∫ x, x ∂κ - t) := fun κ _ hκ t ↦ by
    have hsplit : ∀ x : ℝ, |x - t| = max (x - t) 0 + max (t - x) 0 := fun x ↦ by
      rw [← neg_sub x t, max_zero_add_max_neg_zero_eq_abs_self]
    simp_rw [hsplit]
    rw [integral_add (hκ.max_sub_zero (measure_ne_top _ _)) (integrable_max_sub_zero' hκ t),
      integral_max_sub_zero_swap hκ]
    ring
  rw [convexOrderLE_iff_stopLoss]
  refine ⟨fun ⟨hμ, hν, hmean, hstop⟩ ↦ ⟨hμ, hν, hmean, fun t ↦ ?_⟩,
    fun ⟨hμ, hν, hmean, habs'⟩ ↦ ⟨hμ, hν, hmean, fun t ↦ ?_⟩⟩
  · rw [habs μ hμ, habs ν hν, hmean]
    linarith [hstop t]
  · have := habs' t
    rw [habs μ hμ, habs ν hν, hmean] at this
    linarith

/-- The difference quotients `(π(t) - π(t + h)) / h` of the stop-loss transform `π` of a finite
measure with a finite first moment converge to the mass of `(t, ∞)` as `h = 1 / (n + 1) → 0`:
the ramps `(n + 1) ((x - t)⁺ - (x - t - 1 / (n + 1))⁺)` are bounded by `1` and converge to the
indicator of `(t, ∞)`. -/
private theorem tendsto_mul_sub_integral_max_sub_zero [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (∫ x, max (x - t) 0 ∂μ -
      ∫ x, max (x - (t + 1 / (n + 1))) 0 ∂μ)) atTop (𝓝 (μ.real (Ioi t))) := by
  have hF : ∀ n : ℕ, (n + 1 : ℝ) * (∫ x, max (x - t) 0 ∂μ -
      ∫ x, max (x - (t + 1 / (n + 1))) 0 ∂μ) =
        ∫ x, (n + 1 : ℝ) * (max (x - t) 0 - max (x - (t + 1 / (n + 1))) 0) ∂μ := fun n ↦ by
    rw [integral_const_mul, integral_sub (hμ.max_sub_zero (measure_ne_top _ _))
      (hμ.max_sub_zero (measure_ne_top _ _))]
  simp_rw [hF, ← integral_indicator_one measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ by fun_prop)
    (integrable_const 1) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · have hn : (0 : ℝ) < n + 1 := by positivity
    have hramp := abs_max_sub_max_le_abs (x - t) (x - (t + 1 / (n + 1))) 0
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    rw [show x - t - (x - (t + 1 / (n + 1))) = 1 / (n + 1) by ring, abs_of_pos hpos] at hramp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    calc (n + 1 : ℝ) * |max (x - t) 0 - max (x - (t + 1 / (n + 1))) 0|
        ≤ (n + 1) * (1 / (n + 1)) := mul_le_mul_of_nonneg_left hramp hn.le
      _ = 1 := by field_simp
  · rcases le_or_gt x t with hxt | hxt
    · rw [indicator_of_notMem (show x ∉ Ioi t from not_lt.2 hxt)]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [max_eq_right (sub_nonpos.2 hxt), max_eq_right (sub_nonpos.2 (hxt.trans
        (le_add_of_nonneg_right (by positivity)))), sub_self, mul_zero]
    · rw [indicator_of_mem (show x ∈ Ioi t from hxt), Pi.one_apply]
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hxt)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have hle : 1 / ((n : ℝ) + 1) ≤ x - t := (Nat.one_div_le_one_div hn).trans hN.le
      dsimp only
      rw [max_eq_left (sub_nonneg.2 hxt.le), max_eq_left (by linarith)]
      field_simp
      ring

/-- **The stop-loss transform determines the law.** Two finite measures on `ℝ` with a finite
first moment and the same stop-loss transform `t ↦ ∫ (x - t)⁺` are equal: the mass of `(t, ∞)` is
the limit of the difference quotients `(π(t) - π(t + h)) / h` as `h → 0⁺`. -/
theorem eq_of_forall_integral_max_sub_zero_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ = ∫ x, max (x - t) 0 ∂ν) : μ = ν := by
  have hIoi : ∀ t : ℝ, μ (Ioi t) = ν (Ioi t) := fun t ↦ by
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    refine tendsto_nhds_unique ((tendsto_mul_sub_integral_max_sub_zero hμ t).congr fun n ↦ ?_)
      (tendsto_mul_sub_integral_max_sub_zero hν t)
    rw [h t, h (t + 1 / (n + 1))]
  refine Measure.ext_of_Ioc μ ν fun a b hab ↦ ?_
  rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet
    (measure_ne_top _ _), measure_sdiff (Ioi_subset_Ioi hab.le)
    measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _), hIoi a, hIoi b]

/-- The convex order is antisymmetric on probability laws: by the stop-loss characterisation, two
laws below each other have the same stop-loss transform, which determines the law. -/
theorem ConvexOrderLE.antisymm [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : ConvexOrderLE μ ν) (hνμ : ConvexOrderLE ν μ) : μ = ν :=
  eq_of_forall_integral_max_sub_zero_eq hμν.1 hμν.2.1 fun t ↦
    le_antisymm ((convexOrderLE_iff_stopLoss.1 hμν).2.2.2 t)
      ((convexOrderLE_iff_stopLoss.1 hνμ).2.2.2 t)

/-- The convex order is transitive. Integrability through the middle law comes from
`TauCeti.ConvexOrderLE.integrable_and_integral_le`. -/
theorem ConvexOrderLE.trans [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμν : ConvexOrderLE μ ν) (hνρ : ConvexOrderLE ν ρ) : ConvexOrderLE μ ρ := by
  refine ⟨hμν.1, hνρ.2.1, fun φ hφ hφμ hφρ ↦ ?_⟩
  obtain ⟨hφν, hle⟩ := hνρ.integrable_and_integral_le hφ hφρ
  exact (hμν.integral_le hφ hφμ hφν).trans hle

/-- **Jensen's inequality as a convex-order statement.** The point mass at the mean of a
probability law with a finite first moment lies below the law in the convex order. -/
theorem convexOrderLE_dirac_integral [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    ConvexOrderLE (Measure.dirac (∫ x, x ∂μ)) μ := by
  refine ⟨integrable_dirac (by simp), hμ, fun φ hφ _ hφμ ↦ ?_⟩
  rw [integral_dirac]
  exact hφ.map_integral_le (continuousOn_univ.2 (continuousOn_univ.1
    (hφ.continuousOn isOpen_univ))) isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hμ hφμ

end TauCeti
