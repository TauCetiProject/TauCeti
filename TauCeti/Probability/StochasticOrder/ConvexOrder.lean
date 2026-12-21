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
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Function.Basic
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
  have hint_sub : ∀ {κ : Measure ℝ} [IsFiniteMeasure κ], Integrable id κ → ∀ t : ℝ,
      Integrable (fun x : ℝ ↦ x - t) κ := fun hκ t ↦ hκ.sub (integrable_const t)
  have hint_sub' : ∀ {κ : Measure ℝ} [IsFiniteMeasure κ], Integrable id κ → ∀ t : ℝ,
      Integrable (fun x : ℝ ↦ t - x) κ := fun hκ t ↦ (integrable_const t).sub hκ
  rw [hswap μ, hswap ν]
  refine add_le_add (lintegral_mono fun t ↦ ?_) (lintegral_mono fun t ↦ ?_)
  · rw [(hint_sub hμ t).lintegral_ofReal_eq_ofReal_integral_max_zero,
      (hint_sub hν t).lintegral_ofReal_eq_ofReal_integral_max_zero]
    exact ENNReal.ofReal_le_ofReal (hstop t)
  · rw [(hint_sub' hμ t).lintegral_ofReal_eq_ofReal_integral_max_zero,
      (hint_sub' hν t).lintegral_ofReal_eq_ofReal_integral_max_zero,
      hμ.integral_max_const_sub_zero, hν.integral_max_const_sub_zero, hmean]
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
  · exact h.integral_le (convexOn_max_sub_zero convex_univ t)
      (h.1.max_sub_zero (measure_ne_top _ _)) (h.2.1.max_sub_zero (measure_ne_top _ _))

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
    have hint : Integrable (fun x : ℝ ↦ t - x) κ := (integrable_const t).sub hκ
    rw [integral_add (hκ.max_sub_zero (measure_ne_top _ _)) hint.pos_part,
      hκ.integral_max_const_sub_zero]
    ring
  rw [convexOrderLE_iff_stopLoss]
  refine ⟨fun ⟨hμ, hν, hmean, hstop⟩ ↦ ⟨hμ, hν, hmean, fun t ↦ ?_⟩,
    fun ⟨hμ, hν, hmean, habs'⟩ ↦ ⟨hμ, hν, hmean, fun t ↦ ?_⟩⟩
  · rw [habs μ hμ, habs ν hν, hmean]
    linarith [hstop t]
  · have := habs' t
    rw [habs μ hμ, habs ν hν, hmean] at this
    linarith

/-- **The stop-loss transform determines the law.** Two finite measures on `ℝ` with a finite
first moment and the same stop-loss transform `t ↦ ∫ (x - t)⁺` are equal. -/
theorem eq_of_forall_integral_max_sub_zero_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (h : ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ = ∫ x, max (x - t) 0 ∂ν) : μ = ν := by
  -- The mass of `(t, ∞)` is the limit of the difference quotients of the stop-loss transform.
  have hIoi : ∀ t : ℝ, μ (Ioi t) = ν (Ioi t) := fun t ↦ by
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    refine tendsto_nhds_unique ((hμ.tendsto_mul_sub_integral_max_sub_zero t).congr fun n ↦ ?_)
      (hν.tendsto_mul_sub_integral_max_sub_zero t)
    rw [h t, h (t + 1 / (n + 1))]
  refine Measure.ext_of_Ioc μ ν fun a b hab ↦ ?_
  rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet
    (measure_ne_top _ _), measure_sdiff (Ioi_subset_Ioi hab.le)
    measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _), hIoi a, hIoi b]

/-- The convex order is reflexive on measures with a finite first moment. -/
theorem convexOrderLE_refl (hμ : Integrable id μ) : ConvexOrderLE μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ ↦ le_rfl⟩

/-- The convex order is antisymmetric on probability laws. -/
theorem ConvexOrderLE.antisymm [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : ConvexOrderLE μ ν) (hνμ : ConvexOrderLE ν μ) : μ = ν :=
  -- Two laws below each other have the same stop-loss transform, which determines the law.
  eq_of_forall_integral_max_sub_zero_eq hμν.1 hμν.2.1 fun t ↦
    le_antisymm ((convexOrderLE_iff_stopLoss.1 hμν).2.2.2 t)
      ((convexOrderLE_iff_stopLoss.1 hνμ).2.2.2 t)

/-- The convex order is transitive on probability laws. -/
theorem ConvexOrderLE.trans [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμν : ConvexOrderLE μ ν) (hνρ : ConvexOrderLE ν ρ) : ConvexOrderLE μ ρ := by
  -- Integrability through the middle law comes from `ConvexOrderLE.integrable_and_integral_le`.
  refine ⟨hμν.1, hνρ.2.1, fun φ hφ hφμ hφρ ↦ ?_⟩
  obtain ⟨hφν, hle⟩ := hνρ.integrable_and_integral_le hφ hφρ
  exact (hμν.integral_le hφ hφμ hφν).trans hle

/-- **Jensen's inequality as a convex-order statement.** The point mass at the mean of a
probability law with a finite first moment lies below the law in the convex order. -/
theorem convexOrderLE_dirac_integral [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    ConvexOrderLE (Measure.dirac (∫ x, x ∂μ)) μ := by
  refine ⟨integrable_dirac (by simp), hμ, fun φ hφ _ hφμ ↦ ?_⟩
  rw [integral_dirac]
  exact hφ.map_integral_le (hφ.continuousOn isOpen_univ) isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hμ hφμ

end TauCeti
