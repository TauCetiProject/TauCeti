/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The principal value as a limit over two cutoffs

The pointwise Hilbert transform `TauCeti.HasHilbertTransformAt f L x` truncates only near the
singularity: its approximants are the integrals of `f (x - t) / (π t)` over `ε < |t|`. The Fourier
analysis of the Hilbert kernel, and functions that do not decay, use the doubly truncated integrals
over `ε < |t| < R` instead, with `ε → 0⁺` and `R → ∞` independently. When the single truncations
converge absolutely the two limits are the same
(`TauCeti.hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel`); in particular this holds for
`f ∈ Lᵖ`, `1 ≤ p < ∞`, by `TauCeti.integrableOn_inv_sub_smul_of_memLp`.

Absolute convergence cannot be dropped. For `f = 1 + sin` the single truncations are Bochner
integrals of non-integrable functions, hence `0`, while the doubly truncated integrals at `x`
converge to `-cos x`.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Definition 5.1.1.
-/

public section

open scoped ENNReal
open Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {L : E} {x : ℝ}

/-- If the centred Hilbert kernel integrand `t ↦ (π * t)⁻¹ • f (x - t)` is integrable on
`ε < |t|`, then the single truncation splits at any outer radius `R ≥ ε` into the doubly truncated
integral over `ε < |t| < R` and the tail over `R ≤ |t|`. -/
theorem hilbertTruncated_eq_integral_hilbertKernel_add {ε R : ℝ} (hεR : ε ≤ R)
    (hf : IntegrableOn (fun t ↦ (Real.pi * t)⁻¹ • f (x - t)) {t : ℝ | ε < |t|}) :
    hilbertTruncated f ε x =
      (∫ t in {t : ℝ | ε < |t| ∧ |t| < R}, (Real.pi * t)⁻¹ • f (x - t)) +
        ∫ t in {t : ℝ | R ≤ |t|}, (Real.pi * t)⁻¹ • f (x - t) := by
  rcases hεR.eq_or_lt with rfl | hεR
  · have hempty : {t : ℝ | ε < |t| ∧ |t| < ε} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact le_of_lt
    have hae : {t : ℝ | ε < |t|} =ᵐ[volume] {t : ℝ | ε ≤ |t|} := by
      have h := (volume.addHaar_closedBall_ae_eq_ball (0 : ℝ) ε).mono fun t ht ↦
        not_congr (show t ∈ Metric.closedBall (0 : ℝ) ε ↔ t ∈ Metric.ball (0 : ℝ) ε from ht)
      exact h.mono fun t ht ↦ by
        simpa only [mem_ofPred_eq, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
          Real.norm_eq_abs, not_le, not_lt] using ht
    rw [hilbertTruncated_eq_integral_hilbertKernel, hempty, setIntegral_empty, zero_add,
      setIntegral_congr_set hae]
  · have hset : {t : ℝ | ε < |t|} = {t : ℝ | ε < |t| ∧ |t| < R} ∪ {t : ℝ | R ≤ |t|} := by
      ext t; simp only [mem_ofPred_eq, mem_union]; grind
    have hdisj : Disjoint {t : ℝ | ε < |t| ∧ |t| < R} {t : ℝ | R ≤ |t|} :=
      disjoint_left.2 fun t (ht : ε < |t| ∧ |t| < R) ht' ↦ ht.2.not_ge ht'
    rw [hset] at hf
    rw [hilbertTruncated_eq_integral_hilbertKernel, hset, setIntegral_union hdisj
      (measurableSet_le measurable_const (by fun_prop)) (hf.mono_set subset_union_left)
      (hf.mono_set subset_union_right)]

/-- **One cutoff or two.** If the truncated integrals of `f` at `x` converge absolutely for all
small `ε > 0`, then the principal value of the Hilbert transform exists at `x` and equals `L` if
and only if the doubly truncated integrals `∫_{ε < |t| < R} f (x - t) / (π t) dt` tend to `L` as
`ε → 0⁺` and `R → ∞` independently. -/
theorem hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun r : ℝ × ℝ ↦ ∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2},
        (Real.pi * t)⁻¹ • f (x - t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) := by
  simp only [integrableOn_inv_sub_smul_iff_integrableOn_hilbertKernel] at hf
  obtain ⟨ε₀, hε₀⟩ := hf.exists
  have htail₀ : Tendsto (fun R : ℝ ↦ ∫ t in {t : ℝ | R ≤ |t|}, (Real.pi * t)⁻¹ • f (x - t)) atTop
      (𝓝 0) := by
    refine (tendsto_setIntegral_setOf_le hε₀ (ν := fun t ↦ |t|) (by fun_prop)).congr' ?_
    filter_upwards [eventually_gt_atTop ε₀] with R hR
    have hmeas : MeasurableSet {t : ℝ | R ≤ |t|} := measurableSet_le measurable_const (by fun_prop)
    have hsub : {t : ℝ | R ≤ |t|} ⊆ {t : ℝ | ε₀ < |t|} := fun t (ht : R ≤ |t|) ↦ hR.trans_le ht
    rw [Measure.restrict_restrict hmeas, inter_eq_left.2 hsub]
  have htail := htail₀.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := atTop))
  -- The single truncation is the double one plus the integral over `{t | R ≤ |t|}`.
  have hadd : ∀ᶠ r : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, hilbertTruncated f r.1 x =
      (∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2}, (Real.pi * t)⁻¹ • f (x - t)) +
        ∫ t in {t : ℝ | r.2 ≤ |t|}, (Real.pi * t)⁻¹ • f (x - t) := by
    filter_upwards [prod_mem_prod (hf.and (Ioo_mem_nhdsGT zero_lt_one))
      (eventually_ge_atTop (1 : ℝ))] with r hr
    obtain ⟨⟨hint, hr₁⟩, hr₂ : 1 ≤ r.2⟩ := hr
    exact hilbertTruncated_eq_integral_hilbertKernel_add (hr₁.2.trans_le hr₂).le hint
  rw [hasHilbertTransformAt_iff_tendsto]
  constructor
  · intro h
    have := (h.comp (tendsto_fst (g := (atTop : Filter ℝ)))).sub htail
    rw [sub_zero] at this
    refine this.congr' (hadd.mono fun r hr ↦ ?_)
    simp only [Function.comp_apply, hr, add_sub_cancel_right]
  · intro h
    have := h.add htail
    rw [add_zero] at this
    rw [← map_fst_prod (𝓝[>] (0 : ℝ)) (atTop : Filter ℝ), tendsto_map'_iff]
    exact this.congr' (hadd.mono fun r hr ↦ hr.symm)

/-- For `f ∈ Lᵖ`, `1 ≤ p < ∞`, a limit of the integrals over `ε < |t| < R` is the principal
value. -/
theorem hasHilbertTransformAt_of_tendsto {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : MemLp f p)
    (h : Tendsto (fun u : ℝ × ℝ ↦ ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
      (Real.pi * t)⁻¹ • f (x - t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L)) :
    HasHilbertTransformAt f L x :=
  (hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel
    (eventually_nhdsWithin_of_forall fun _ hε ↦
      integrableOn_inv_sub_smul_of_memLp hp hp_top hf x hε)).2 h

end TauCeti
