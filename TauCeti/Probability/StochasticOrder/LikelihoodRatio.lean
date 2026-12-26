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

The likelihood ratio order is transitive through any finite nonzero middle measure, in particular
among probability laws. It is not transitive through the zero measure: `δ_1 ≤lr 0` and
`0 ≤lr δ_0` hold, but `δ_1 ≤lr δ_0` fails.

## Main results

* `TauCeti.likelihoodRatioLE_withDensity_iff`: the density criterion.
* `TauCeti.likelihoodRatioLE_withDensity_of_forall`: its pointwise sufficient condition.
* `TauCeti.likelihoodRatioLE_map_natCast_of_forall`: finite measures on `ℕ` whose point masses
  satisfy `μ {n} ν {k} ≤ μ {k} ν {n}` for `k ≤ n` are in the likelihood ratio order on `ℝ`.
* `TauCeti.likelihoodRatioLE_dirac_dirac`: `δ_a ≤lr δ_b` for `a ≤ b`.
* `TauCeti.LikelihoodRatioLE.trans_of_ne_zero`: `μ ≤lr ν` and `ν ≤lr ρ` imply `μ ≤lr ρ` for
  finite `ν ≠ 0`.
* `TauCeti.LikelihoodRatioLE.trans`: transitivity through a probability law `ν`.

## Implementation notes

For `s` lying below `t`, multiplying `μ(t) ν(s) ≤ μ(s) ν(t)` and `ν(t) ρ(s) ≤ ν(s) ρ(t)` gives
`ν(s) ν(t) μ(t) ρ(s) ≤ ν(s) ν(t) μ(s) ρ(t)`, so transitivity follows when `ν(s) ν(t) ≠ 0`. If
exactly one of `ν(s)`, `ν(t)` vanishes, one of the two inequalities forces `ρ(s) = 0` or
`μ(t) = 0`. If both vanish while `μ(t) ρ(s) > 0`, then `μ ≤lr ν` makes `ν` vanish on the lower
bounds of `t` and `ν ≤lr ρ` makes it vanish on the upper bounds of `s`; these two sets cover `ℝ`,
so `ν = 0`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer Series in Statistics,
  Springer, 2007: (1.C.1)–(1.C.3), p. 42.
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

/-! ### Transitivity -/

/-- If `μ ≤lr ν ≤lr ρ` with `ν` finite, measurable `s` lies below `t`, `μ(t) > 0`, `ρ(s) > 0`
and `ν(t) = 0`, then `ν = 0`: it vanishes on the lower bounds of `t`, hence on `s`, and then on
the upper bounds of `s`; these two sets cover `ℝ`. -/
theorem LikelihoodRatioLE.eq_zero_of_measureReal_eq_zero [IsFiniteMeasure ν]
    (h₁ : LikelihoodRatioLE μ ν) (h₂ : LikelihoodRatioLE ν ρ) {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) (hνt : ν.real t = 0)
    (hμt : 0 < μ.real t) (hρs : 0 < ρ.real s) : ν = 0 := by
  have hT : MeasurableSet (⋂ y ∈ t, Iic y) :=
    (isClosed_biInter fun y _ ↦ isClosed_Iic).measurableSet
  have hS : MeasurableSet (⋂ x ∈ s, Ici x) :=
    (isClosed_biInter fun x _ ↦ isClosed_Ici).measurableSet
  have hνT : ν.real (⋂ y ∈ t, Iic y) = 0 := by
    have := likelihoodRatioLE_def.1 h₁ _ t hT ht fun x hx y hy ↦ mem_iInter₂.1 hx y hy
    rw [hνt, mul_zero] at this
    nlinarith [measureReal_nonneg (μ := ν) (s := ⋂ y ∈ t, Iic y)]
  have hνs : ν.real s = 0 := le_antisymm (hνT ▸ measureReal_mono fun x hx ↦
    mem_iInter₂.2 fun y hy ↦ hst x hx y hy) measureReal_nonneg
  have hνS : ν.real (⋂ x ∈ s, Ici x) = 0 := by
    have := likelihoodRatioLE_def.1 h₂ s _ hs hS fun x hx y hy ↦ mem_iInter₂.1 hy x hx
    rw [hνs, zero_mul] at this
    nlinarith [measureReal_nonneg (μ := ν) (s := ⋂ x ∈ s, Ici x)]
  have hcover : (⋂ y ∈ t, Iic y) ∪ ⋂ x ∈ s, Ici x = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : ∀ x ∈ s, x ≤ z
    · exact Or.inr (mem_iInter₂.2 hz)
    · simp only [not_forall, not_le] at hz
      obtain ⟨x, hx, hzx⟩ := hz
      exact Or.inl (mem_iInter₂.2 fun y hy ↦ hzx.le.trans (hst x hx y hy))
  refine Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 ?_)
  refine le_antisymm ?_ measureReal_nonneg
  rw [← hcover]
  exact (measureReal_union_le _ _).trans (by rw [hνT, hνS, add_zero])

/-- **Transitivity of the likelihood ratio order** through a finite nonzero middle measure `ν`.
Neither condition on `ν` can be dropped: `δ_1 ≤lr 0 ≤lr δ_0`, but not `δ_1 ≤lr δ_0`, and the same
holds with `∞ • δ_0`, all of whose real-valued masses vanish, in place of `0`. -/
theorem LikelihoodRatioLE.trans_of_ne_zero [IsFiniteMeasure ν] (h₁ : LikelihoodRatioLE μ ν)
    (h₂ : LikelihoodRatioLE ν ρ) (hν : ν ≠ 0) : LikelihoodRatioLE μ ρ := by
  rw [likelihoodRatioLE_def]
  intro s t hs ht hst
  have e₁ := likelihoodRatioLE_def.1 h₁ s t hs ht hst
  have e₂ := likelihoodRatioLE_def.1 h₂ s t hs ht hst
  have hμt : 0 ≤ μ.real t := measureReal_nonneg
  have hμs : 0 ≤ μ.real s := measureReal_nonneg
  have hρt : 0 ≤ ρ.real t := measureReal_nonneg
  have hρs : 0 ≤ ρ.real s := measureReal_nonneg
  have hνt : 0 ≤ ν.real t := measureReal_nonneg
  have hνs : 0 ≤ ν.real s := measureReal_nonneg
  rcases hνs.eq_or_lt with hνs0 | hνs0 <;> rcases hνt.eq_or_lt with hνt0 | hνt0
  · -- `ν(s) = ν(t) = 0`: then `μ(t) = 0` or `ρ(s) = 0`, as `ν ≠ 0`.
    by_contra hlt
    exact hν (h₁.eq_zero_of_measureReal_eq_zero h₂ hs ht hst hνt0.symm
      (by nlinarith) (by nlinarith))
  · -- `ν(s) = 0 < ν(t)`: then `ρ(s) = 0` by `ν ≤lr ρ`.
    have : ρ.real s = 0 := by nlinarith
    rw [this, mul_zero]
    positivity
  · -- `ν(t) = 0 < ν(s)`: then `μ(t) = 0` by `μ ≤lr ν`.
    have : μ.real t = 0 := by nlinarith
    rw [this, zero_mul]
    positivity
  · refine le_of_mul_le_mul_left ?_ (mul_pos hνs0 hνt0)
    nlinarith [mul_le_mul e₁ e₂ (mul_nonneg hνt hρs) (mul_nonneg hμs hνt)]

/-- **Transitivity of the likelihood ratio order** through a probability law: `μ ≤lr ν` and
`ν ≤lr ρ` imply `μ ≤lr ρ`. In particular the order is transitive among probability laws, for
instance among laws with densities positive on a common interval. -/
theorem LikelihoodRatioLE.trans [IsProbabilityMeasure ν] (h₁ : LikelihoodRatioLE μ ν)
    (h₂ : LikelihoodRatioLE ν ρ) : LikelihoodRatioLE μ ρ :=
  h₁.trans_of_ne_zero h₂ (IsProbabilityMeasure.ne_zero ν)

end TauCeti
