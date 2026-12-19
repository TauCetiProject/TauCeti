/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Data.ENNReal.Mul
public import TauCeti.Probability.StochasticOrder.HazardRate

/-!
# The likelihood ratio order in terms of densities and point masses

The likelihood ratio order `TauCeti.LikelihoodRatioLE μ ν` between measures on the real line is
defined without a reference measure, by `μ.real t * ν.real s ≤ μ.real s * ν.real t` for measurable
sets `s` lying below `t`. For finite measures `μ` and `ν` with densities `f` and `g` with respect
to a common s-finite measure `ρ`, this file shows that `μ ≤lr ν` exactly when
`f y * g x ≤ f x * g y` for `ρ ⊗ ρ`-almost every `(x, y)` with `x ≤ y`: the ratio `g / f` is
nondecreasing, written without division. The description by conditional laws is
`TauCeti.likelihoodRatioLE_iff_cond`.

The density criterion reduces likelihood ratio comparisons to inequalities between densities,
including where either density vanishes. Its pointwise sufficient condition applies to any
reference measure, without an s-finiteness assumption.

## Main results

* `TauCeti.likelihoodRatioLE_withDensity_iff`: the density criterion.
* `TauCeti.likelihoodRatioLE_withDensity_of_forall`: its pointwise sufficient condition.
* `TauCeti.likelihoodRatioLE_map_natCast_of_forall`: finite measures on `ℕ` whose point masses
  satisfy `μ {n} ν {k} ≤ μ {k} ν {n}` for `k ≤ n` are in the likelihood ratio order on `ℝ`.
* `TauCeti.likelihoodRatioLE_dirac_dirac`: `δ_a ≤lr δ_b` for `a ≤ b`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer Series in Statistics,
  Springer, 2007: (1.C.1), p. 42.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {μ ν ρ : Measure ℝ}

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

/- The density criterion is proved without differentiation of measures. If the set of pairs `x < y`
with `f x * g y < f y * g x` were not null, then, since a rational cut `p` separates `x` from `y`
and a rational `q` separates the two ratios, some rectangle `s ×ˢ t` with `s ⊆ (-∞, p]`,
`t ⊆ (p, ∞)`, `f < q * g` on `s` and `q * g < f` on `t` would have positive measure, and then
`μ s * ν t < μ t * ν s`. -/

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
theorem likelihoodRatioLE_withDensity_of_forall (hf : AEMeasurable f ρ)
    (hg : AEMeasurable g ρ) (hμ : μ = ρ.withDensity f) (hν : ν = ρ.withDensity g)
    (h : ∀ x y, x ≤ y → f y * g x ≤ f x * g y) : LikelihoodRatioLE μ ν := by
  subst hμ hν
  refine likelihoodRatioLE_iff_measure_mul_le.2 fun s t hs ht hst ↦ ?_
  rw [withDensity_apply _ ht, withDensity_apply _ hs, withDensity_apply _ hs,
    withDensity_apply _ ht]
  calc
    (∫⁻ y in t, f y ∂ρ) * ∫⁻ x in s, g x ∂ρ
        = ∫⁻ x in s, (∫⁻ y in t, f y ∂ρ) * g x ∂ρ :=
      (lintegral_const_mul'' _ hg.restrict).symm
    _ ≤ ∫⁻ x in s, f x * (∫⁻ y in t, g y ∂ρ) ∂ρ := by
      refine setLIntegral_mono' hs fun x hx ↦ ?_
      rw [← lintegral_mul_const'' _ hf.restrict, ← lintegral_const_mul'' _ hg.restrict]
      exact setLIntegral_mono' ht fun y hy ↦ h x y (hst x hx y hy)
    _ = (∫⁻ x in s, f x ∂ρ) * ∫⁻ y in t, g y ∂ρ := lintegral_mul_const'' _ hf.restrict

end Density

/-! ### Laws on `ℕ` -/

/-- **The likelihood ratio order for laws on `ℕ`.** Finite measures `μ` and `ν` on `ℕ` whose point
masses satisfy `μ {n} ν {k} ≤ μ {k} ν {n}` for `k ≤ n` (the ratio `ν {n} / μ {n}` is
nondecreasing) give laws on `ℝ`, through the cast, in the likelihood ratio order. -/
theorem likelihoodRatioLE_map_natCast_of_forall {μ ν : Measure ℕ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ k n : ℕ, k ≤ n → μ {n} * ν {k} ≤ μ {k} * ν {n}) :
    LikelihoodRatioLE (μ.map (Nat.cast : ℕ → ℝ)) (ν.map (Nat.cast : ℕ → ℝ)) := by
  refine likelihoodRatioLE_iff_measure_mul_le.2 fun s t hs ht hst ↦ ?_
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  simp only [Measure.map_apply hm hs, Measure.map_apply hm ht,
    ← Measure.tsum_indicator_apply_singleton _ _ (hm hs),
    ← Measure.tsum_indicator_apply_singleton _ _ (hm ht), ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  refine (tsum_le_tsum fun n ↦ tsum_le_tsum fun k ↦ ?_).trans_eq tsum_comm
  -- Only pairs `k ∈ s`, `n ∈ t` contribute, and for those `k ≤ n`.
  by_cases hk : k ∈ (Nat.cast : ℕ → ℝ) ⁻¹' s
  · by_cases hn : n ∈ (Nat.cast : ℕ → ℝ) ⁻¹' t
    · simp only [indicator_of_mem hk, indicator_of_mem hn]
      exact h k n (by exact_mod_cast hst _ hk _ hn)
    · simp [indicator_of_notMem hn]
  · simp [indicator_of_notMem hk]

/-! ### Dirac laws -/

/-- Dirac laws are in the likelihood ratio order in the order of their atoms: `δ_a ≤lr δ_b` for
`a ≤ b`. -/
theorem likelihoodRatioLE_dirac_dirac {a b : ℝ} (hab : a ≤ b) :
    LikelihoodRatioLE (Measure.dirac a) (Measure.dirac b) := by
  refine likelihoodRatioLE_iff_measure_mul_le.2 fun s t hs ht hst ↦ ?_
  rw [Measure.dirac_apply' _ ht, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ ht]
  by_cases hat : a ∈ t
  · by_cases hbs : b ∈ s
    · -- `b ∈ s` lies below `a ∈ t`, so `a = b` lies in both sets.
      have hba : b = a := le_antisymm (hst b hbs a hat) hab
      subst hba
      simp [indicator_of_mem hat, indicator_of_mem hbs]
    · simp [indicator_of_notMem hbs]
  · simp [indicator_of_notMem hat]

end TauCeti
