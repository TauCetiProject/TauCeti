/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Probability.StochasticOrder.HazardRate
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.StochasticOrder.LikelihoodRatio

/-!
# Convolution and the likelihood ratio order

If `μ ≤lr ν` and `ρ` has a log-concave Lebesgue density `k`, then `μ ∗ ρ ≤lr ν ∗ ρ`
(`TauCeti.LikelihoodRatioLE.conv_withDensity`). The laws `μ` and `ν` need not have densities.

The convolution `μ ∗ ρ` has the Lebesgue density `p_μ(x) = ∫⁻ y, k (x - y) ∂μ`
(`MeasureTheory.conv_withDensity_eq_withDensity_lintegral`), so it suffices that
`p_μ(x') p_ν(x) ≤ p_μ(x) p_ν(x')` for `x ≤ x'`. Log-concavity of `k` makes the kernel
`(x, y) ↦ k (x - y)` totally positive of order two (`TauCeti.LogConcave.mul_le_mul_add_sub`), and
the basic composition formula for such kernels against a pair of laws in the likelihood ratio
order is `TauCeti.LikelihoodRatioLE.lintegral_mul_lintegral_le`: for functions `K, L ≥ 0` with
`K y₁ L y₂ ≤ L y₁ K y₂` whenever `y₁ ≤ y₂`,
`(∫⁻ K dμ) (∫⁻ L dν) ≤ (∫⁻ L dμ) (∫⁻ K dν)`. It is proved by writing `μ` and `ν` with densities
`f, g` with respect to `μ + ν`, for which the order says `f y₂ g y₁ ≤ f y₁ g y₂` almost
everywhere on `y₁ ≤ y₂`, and symmetrising the double integral under the swap of coordinates:
pointwise, this is the rearrangement inequality.

## Main results

* `TauCeti.LikelihoodRatioLE.lintegral_mul_lintegral_le`: the composition inequality above.
* `TauCeti.LikelihoodRatioLE.conv_withDensity`: convolution with a log-concave density preserves
  the likelihood ratio order.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 1.C.9, p. 46.
* S. Karlin, *Total Positivity*, Vol. I, Stanford University Press, 1968, Chapter 3, Lemma 3.1.1
  (the basic composition formula).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ}

/-- The binary rearrangement inequality in `ℝ≥0∞`: if `a ≤ b` and `c ≤ d`, then
`a d + b c ≤ a c + b d`. -/
private theorem mul_add_mul_le_mul_add_mul_ennreal {a b c d : ℝ≥0∞} (hab : a ≤ b)
    (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  obtain ⟨e, rfl⟩ := exists_add_of_le hab
  obtain ⟨f, rfl⟩ := exists_add_of_le hcd
  calc a * (c + f) + (a + e) * c = a * c + (a + e) * c + a * f := by ring
    _ ≤ a * c + (a + e) * c + a * f + e * f := le_self_add
    _ = a * c + (a + e) * (c + f) := by ring

/-- **Composition with a totally positive pair.** If `μ ≤lr ν` for finite measures, and
`K, L : ℝ → ℝ≥0∞` satisfy `K y₁ L y₂ ≤ L y₁ K y₂` whenever `y₁ ≤ y₂`, then
`(∫⁻ K dμ) (∫⁻ L dν) ≤ (∫⁻ L dμ) (∫⁻ K dν)`. -/
theorem LikelihoodRatioLE.lintegral_mul_lintegral_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : LikelihoodRatioLE μ ν) {K L : ℝ → ℝ≥0∞} (hK : Measurable K) (hL : Measurable L)
    (hKL : ∀ ⦃y₁ y₂⦄, y₁ ≤ y₂ → K y₁ * L y₂ ≤ L y₁ * K y₂) :
    (∫⁻ y, K y ∂μ) * (∫⁻ y, L y ∂ν) ≤ (∫⁻ y, L y ∂μ) * (∫⁻ y, K y ∂ν) := by
  -- Densities `f, g` of `μ, ν` with respect to `π = μ + ν`.
  set π := μ + ν
  set f := μ.rnDeriv π
  set g := ν.rnDeriv π
  have hf : Measurable f := Measure.measurable_rnDeriv μ π
  have hg : Measurable g := Measure.measurable_rnDeriv ν π
  have hμ : μ = π.withDensity f :=
    (Measure.withDensity_rnDeriv_eq μ π (Measure.AbsolutelyContinuous.rfl.add_right ν)).symm
  have hν : ν = π.withDensity g :=
    (Measure.withDensity_rnDeriv_eq ν π (Measure.AbsolutelyContinuous.rfl.add_right' μ)).symm
  have hfg := (likelihoodRatioLE_withDensity_iff hf.aemeasurable hg.aemeasurable hμ hν).1 h
  have hfg' : ∀ᵐ z ∂(π.prod π), z.2 ≤ z.1 → f z.1 * g z.2 ≤ f z.2 * g z.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
  -- Both products are integrals over `π ⊗ π`.
  have hprod (P Q : ℝ → ℝ≥0∞) (hP : Measurable P) (hQ : Measurable Q) :
      (∫⁻ y, P y ∂μ) * (∫⁻ y, Q y ∂ν) = ∫⁻ z, P z.1 * f z.1 * (Q z.2 * g z.2) ∂(π.prod π) := by
    rw [hμ, hν, lintegral_withDensity_eq_lintegral_mul _ hf hP,
      lintegral_withDensity_eq_lintegral_mul _ hg hQ,
      ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
    simp only [Pi.mul_apply, mul_comm (f _), mul_comm (g _)]
  rw [hprod K L hK hL, hprod L K hL hK]
  set A : ℝ × ℝ → ℝ≥0∞ := fun z ↦ K z.1 * f z.1 * (L z.2 * g z.2)
  set B : ℝ × ℝ → ℝ≥0∞ := fun z ↦ L z.1 * f z.1 * (K z.2 * g z.2)
  have hA : Measurable A := by fun_prop
  have hB : Measurable B := by fun_prop
  -- Symmetrising under the swap reduces the claim to the rearrangement inequality.
  have hle : ∫⁻ z, A z + A z.swap ∂(π.prod π) ≤ ∫⁻ z, B z + B z.swap ∂(π.prod π) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hfg, hfg'] with z h₁ h₂
    simp only [A, B, Prod.fst_swap, Prod.snd_swap]
    rcases le_total z.1 z.2 with hz | hz
    · calc _ = K z.1 * L z.2 * (f z.1 * g z.2) + L z.1 * K z.2 * (f z.2 * g z.1) := by ring
        _ ≤ K z.1 * L z.2 * (f z.2 * g z.1) + L z.1 * K z.2 * (f z.1 * g z.2) :=
          mul_add_mul_le_mul_add_mul_ennreal (hKL hz) (h₁ hz)
        _ = _ := by ring
    · calc _ = L z.1 * K z.2 * (f z.2 * g z.1) + K z.1 * L z.2 * (f z.1 * g z.2) := by ring
        _ ≤ L z.1 * K z.2 * (f z.1 * g z.2) + K z.1 * L z.2 * (f z.2 * g z.1) :=
          mul_add_mul_le_mul_add_mul_ennreal
            ((mul_comm _ _).trans_le ((hKL hz).trans_eq (mul_comm _ _))) (h₂ hz)
        _ = _ := by ring
  have htwo (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ z, F z + F z.swap ∂(π.prod π) = 2 * ∫⁻ z, F z ∂(π.prod π) := by
    rw [lintegral_add_left hF, lintegral_prod_swap F, two_mul]
  rw [htwo A hA, htwo B hB] at hle
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hle

/-- **Log-concave convolution.** If `μ ≤lr ν` for finite measures and the finite measure `ρ` has
a log-concave Lebesgue density `k`, then `μ ∗ ρ ≤lr ν ∗ ρ`. -/
theorem LikelihoodRatioLE.conv_withDensity [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : LikelihoodRatioLE μ ν) {ρ : Measure ℝ} [IsFiniteMeasure ρ] {k : ℝ → ℝ≥0∞}
    (hlc : LogConcave k) (hρ : ρ = volume.withDensity k) :
    LikelihoodRatioLE (μ ∗ ρ) (ν ∗ ρ) := by
  have hk := hlc.measurable
  have hμρ := conv_withDensity_eq_withDensity_lintegral (μ := volume) μ hk
  have hνρ := conv_withDensity_eq_withDensity_lintegral (μ := volume) ν hk
  subst hρ
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ∫⁻ y, k (x - y) ∂μ) := hμρ ▸ inferInstance
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ∫⁻ y, k (x - y) ∂ν) := hνρ ▸ inferInstance
  have hmeas : Measurable fun q : ℝ × ℝ ↦ k (q.1 - q.2) := by fun_prop
  rw [hμρ, hνρ]
  refine likelihoodRatioLE_withDensity_of_forall hmeas.lintegral_prod_right'.aemeasurable
    hmeas.lintegral_prod_right'.aemeasurable rfl rfl fun x x' hxx' ↦
    h.lintegral_mul_lintegral_le (by fun_prop) (by fun_prop) fun y₁ y₂ hy ↦ ?_
  -- Total positivity of `(x, y) ↦ k (x - y)`, with `x - y₂ ≤ x - y₁ ≤ x' - y₁`.
  have := hlc.mul_le_mul_add_sub (s := x - y₂) (u := x - y₁) (t := x' - y₁) (by linarith)
    (by linarith)
  rw [show x - y₂ + (x' - y₁) - (x - y₁) = x' - y₂ by ring, mul_comm] at this
  exact this

end TauCeti
