/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.StochasticOrder.HazardRate

/-!
# The likelihood ratio order in terms of densities

The likelihood ratio order `TauCeti.LikelihoodRatioLE μ ν` between measures on the real line is
defined without a reference measure, by `μ t * ν s ≤ μ s * ν t` for measurable sets `s` lying
below `t`. For finite measures `μ` and `ν` with densities `f` and `g` with respect to a common
measure `ρ`, this file shows that `μ ≤lr ν` exactly when `f y * g x ≤ f x * g y` for
`ρ ⊗ ρ`-almost every `(x, y)` with `x ≤ y`: the ratio `g / f` is nondecreasing, written without
division. The description by conditional laws is `TauCeti.likelihoodRatioLE_iff_cond`.

The density criterion is proved without differentiation of measures. If the set of pairs `x < y`
with `f x * g y < f y * g x` were not null, then, since a rational cut `p` separates `x` from `y`
and a rational `q` separates the two ratios, some rectangle `s ×ˢ t` with `s ⊆ (-∞, p]`,
`t ⊆ (p, ∞)`, `f < q * g` on `s` and `q * g < f` on `t` would have positive measure, and then
`μ s * ν t < μ t * ν s`.

## Main results

* `TauCeti.likelihoodRatioLE_withDensity_iff`: the density criterion.
* `TauCeti.likelihoodRatioLE_withDensity_of_forall`: its pointwise sufficient condition.
* `TauCeti.likelihoodRatioLE_iff_measure_mul_le`: the order in terms of `ℝ≥0∞`-valued measures.
* `ENNReal.exists_rat_mul_lt_of_mul_lt_mul`: a cross-multiplied strict inequality in `ℝ≥0∞` is
  witnessed by a rational ratio.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer Series in Statistics,
  Springer, 2007: (1.C.1), p. 42.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- A strict inequality `a * d < c * b` in `ℝ≥0∞`, with `a` and `d` finite, is witnessed by a
rational `q` separating the ratios `a / b` and `c / d`, in the cross-multiplied form
`a < q * b` and `q * d < c`. -/
theorem ENNReal.exists_rat_mul_lt_of_mul_lt_mul {a b c d : ℝ≥0∞} (ha : a ≠ ∞) (hd : d ≠ ∞)
    (h : a * d < c * b) : ∃ q : ℚ, a < ENNReal.ofReal q * b ∧ ENNReal.ofReal q * d < c := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at h
  have hc0 : c ≠ 0 := by rintro rfl; simp at h
  have hlt : a / b < c / d := by
    rcases eq_or_ne b ∞ with rfl | hb
    · simpa using ENNReal.div_pos hc0 hd
    rw [ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb)]
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa [ENNReal.div_zero hc0, ENNReal.top_mul hb0] using ha.lt_top
    · rwa [← ENNReal.mul_div_right_comm, ENNReal.lt_div_iff_mul_lt (Or.inl hd0) (Or.inl hd)]
  obtain ⟨q, -, hq₁, hq₂⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
  refine ⟨q, ?_, ENNReal.mul_lt_of_lt_div hq₂⟩
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [ENNReal.ofReal, ENNReal.mul_top (pos_of_gt hq₁).ne']
    exact ha.lt_top
  · exact (ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb)).1 hq₁

namespace TauCeti

variable {μ ν ρ : Measure ℝ}

/-! ### Forms of the definition -/

/-- The likelihood ratio order between finite measures, in terms of the `ℝ≥0∞`-valued
measures. -/
theorem likelihoodRatioLE_iff_measure_mul_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    LikelihoodRatioLE μ ν ↔ ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, x ≤ y) → μ t * ν s ≤ μ s * ν t := by
  rw [likelihoodRatioLE_def]
  refine forall₅_congr fun s t _ _ _ ↦ ?_
  simp only [measureReal_def]
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]

/-! ### Densities -/

section Density

variable {f g : ℝ → ℝ≥0∞} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- If the density ratio is monotone almost everywhere, the measures are ordered. -/
private theorem likelihoodRatioLE_of_ae_mul_le [SFinite ρ] (hf : AEMeasurable f ρ)
    (hg : AEMeasurable g ρ) (hμ : μ = ρ.withDensity f) (hν : ν = ρ.withDensity g)
    (h : ∀ᵐ z ∂(ρ.prod ρ), z.1 ≤ z.2 → f z.2 * g z.1 ≤ f z.1 * g z.2) :
    LikelihoodRatioLE μ ν := by
  subst hμ hν
  refine likelihoodRatioLE_iff_measure_mul_le.2 fun s t hs ht hst ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ ht, withDensity_apply _ hs,
    withDensity_apply _ ht, mul_comm, ← lintegral_prod_mul hg.restrict hf.restrict,
    ← lintegral_prod_mul hf.restrict hg.restrict, Measure.prod_restrict]
  exact setLIntegral_mono_ae' (hs.prod ht) <| h.mono fun z hz hzst ↦
    (mul_comm _ _).trans_le (hz (hst _ hzst.1 _ hzst.2))

/-- Between ordered measures with densities `f` and `g`, a set on which `f < r * g` lying below
a set on which `r * g < f` cannot both have positive reference measure. -/
private theorem measure_eq_zero_or_of_likelihoodRatioLE (hf : Measurable f) (hg : Measurable g)
    (hμ : μ = ρ.withDensity f) (hν : ν = ρ.withDensity g) (h : LikelihoodRatioLE μ ν) {r : ℝ≥0∞}
    (hr : r ≠ ∞) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) (hsr : ∀ x ∈ s, f x < r * g x)
    (htr : ∀ y ∈ t, r * g y < f y) : ρ s = 0 ∨ ρ t = 0 := by
  subst hμ hν
  by_contra! h0
  have h1 : ρ.withDensity f s < r * ρ.withDensity g s := by
    have hfin : ∫⁻ x in s, f x ∂ρ ≠ ∞ := by
      rw [← withDensity_apply _ hs]
      finiteness
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul' r _ hr]
    exact setLIntegral_strict_mono hs h0.1 (hg.const_mul r) hfin (ae_of_all _ hsr)
  have h2 : r * ρ.withDensity g t < ρ.withDensity f t := by
    have hfin : ∫⁻ x in t, r * g x ∂ρ ≠ ∞ := by
      rw [lintegral_const_mul' r _ hr, ← withDensity_apply _ ht]
      finiteness
    rw [withDensity_apply _ ht, withDensity_apply _ ht, ← lintegral_const_mul' r _ hr]
    exact setLIntegral_strict_mono ht h0.2 hf hfin (ae_of_all _ htr)
  refine (ENNReal.mul_lt_mul h1 h2).not_ge ?_
  calc r * ρ.withDensity g s * ρ.withDensity f t
      = r * (ρ.withDensity f t * ρ.withDensity g s) := by ring
    _ ≤ r * (ρ.withDensity f s * ρ.withDensity g t) := by
      gcongr r * ?_
      exact likelihoodRatioLE_iff_measure_mul_le.1 h s t hs ht hst
    _ = ρ.withDensity f s * (r * ρ.withDensity g t) := by ring

/-- Between ordered measures with measurable densities, the density ratio is monotone almost
everywhere. -/
private theorem ae_mul_le_of_likelihoodRatioLE [SFinite ρ] (hf : Measurable f) (hg : Measurable g)
    (hμ : μ = ρ.withDensity f) (hν : ν = ρ.withDensity g) (h : LikelihoodRatioLE μ ν) :
    ∀ᵐ z ∂(ρ.prod ρ), z.1 ≤ z.2 → f z.2 * g z.1 ≤ f z.1 * g z.2 := by
  have hf_top : ∀ᵐ z ∂(ρ.prod ρ), f z.1 ≠ ∞ := by
    refine Measure.quasiMeasurePreserving_fst.ae ((ae_lt_top hf ?_).mono fun _ ↦ LT.lt.ne)
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hμ]
    finiteness
  have hg_top : ∀ᵐ z ∂(ρ.prod ρ), g z.2 ≠ ∞ := by
    refine Measure.quasiMeasurePreserving_snd.ae ((ae_lt_top hg ?_).mono fun _ ↦ LT.lt.ne)
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hν]
    finiteness
  have hrect : ∀ p q : ℚ, ∀ᵐ z ∂(ρ.prod ρ),
      z ∉ (Iic (p : ℝ) ∩ {x | f x < ENNReal.ofReal q * g x}) ×ˢ
        (Ioi (p : ℝ) ∩ {y | ENNReal.ofReal q * g y < f y}) := fun p q ↦ by
    rw [← measure_eq_zero_iff_ae_notMem, Measure.prod_prod, mul_eq_zero]
    exact measure_eq_zero_or_of_likelihoodRatioLE hf hg hμ hν h ENNReal.ofReal_ne_top
      (measurableSet_Iic.inter (measurableSet_lt hf (hg.const_mul _)))
      (measurableSet_Ioi.inter (measurableSet_lt (hg.const_mul _) hf))
      (fun x hx y hy ↦ hx.1.trans hy.1.le) (fun x hx ↦ hx.2) fun y hy ↦ hy.2
  filter_upwards [hf_top, hg_top, ae_all_iff.2 fun p ↦ ae_all_iff.2 (hrect p)] with z hzf hzg hz hle
  by_contra hlt
  rw [not_le] at hlt
  have hne : z.1 < z.2 := hle.lt_of_ne fun heq ↦ by
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn hne
  obtain ⟨q, hq₁, hq₂⟩ := ENNReal.exists_rat_mul_lt_of_mul_lt_mul hzf hzg hlt
  exact hz p q ⟨⟨hp₁.le, hq₁⟩, hp₂, hq₂⟩

/-- **The likelihood ratio order in terms of densities.** For finite measures `μ` and `ν` with
densities `f` and `g` with respect to an s-finite measure `ρ`, `μ ≤lr ν` exactly when
`f y * g x ≤ f x * g y` for `ρ ⊗ ρ`-almost every `(x, y)` with `x ≤ y`
(Shaked–Shanthikumar, (1.C.1)). -/
theorem likelihoodRatioLE_withDensity_iff [SFinite ρ] (hf : AEMeasurable f ρ)
    (hg : AEMeasurable g ρ) (hμ : μ = ρ.withDensity f) (hν : ν = ρ.withDensity g) :
    LikelihoodRatioLE μ ν ↔ ∀ᵐ z ∂(ρ.prod ρ), z.1 ≤ z.2 → f z.2 * g z.1 ≤ f z.1 * g z.2 := by
  refine ⟨fun h ↦ ?_, likelihoodRatioLE_of_ae_mul_le hf hg hμ hν⟩
  have h' := ae_mul_le_of_likelihoodRatioLE hf.measurable_mk hg.measurable_mk
    (hμ.trans (withDensity_congr_ae hf.ae_eq_mk)) (hν.trans (withDensity_congr_ae hg.ae_eq_mk)) h
  filter_upwards [h', Measure.quasiMeasurePreserving_fst.ae_eq_comp hf.ae_eq_mk,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hf.ae_eq_mk,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hg.ae_eq_mk,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hg.ae_eq_mk] with z hz h₁ h₂ h₃ h₄ hle
  simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  exact hz hle

/-- Measures whose densities with respect to a common measure satisfy `f y * g x ≤ f x * g y`
for all `x ≤ y` are in the likelihood ratio order. -/
theorem likelihoodRatioLE_withDensity_of_forall [SFinite ρ] (hf : AEMeasurable f ρ)
    (hg : AEMeasurable g ρ) (hμ : μ = ρ.withDensity f) (hν : ν = ρ.withDensity g)
    (h : ∀ x y, x ≤ y → f y * g x ≤ f x * g y) : LikelihoodRatioLE μ ν :=
  (likelihoodRatioLE_withDensity_iff hf hg hμ hν).2 (ae_of_all _ fun z ↦ h z.1 z.2)

end Density

end TauCeti
