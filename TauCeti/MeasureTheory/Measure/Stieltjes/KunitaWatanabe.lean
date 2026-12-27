/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.MeasureCauchySchwarz
import TauCeti.MeasureTheory.Measure.CauchySchwarz
import TauCeti.Topology.EMetricSpace.BoundedVariation.CauchySchwarz
import TauCeti.Topology.Order.Cadlag

/-!
# The Kunita–Watanabe inequality for Stieltjes measures

Let `ι` be a linear order with a second-countable order topology in which closed intervals are
compact, and with its Borel σ-algebra. Let `f` and `h` be monotone right-continuous real functions
on `ι`, and let `g` be a function on `ι` with values in a pseudometric space such that
`d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for all `a ≤ b`. Then `g` is right-continuous and has
locally bounded variation, and for every set `s` and all `H, K ≥ 0` with `H` a.e.-measurable for
`df` restricted to `s` and `K` a.e.-measurable for `dh` restricted to `s`,
`∫ₛ H K |dg| ≤ (∫ₛ H² df)^(1/2) (∫ₛ K² dh)^(1/2)`.
Here `|dg|` is the Stieltjes measure of the cumulative variation `variationOnFromTo g univ x₀` of
`g`, from any base point `x₀`; no measurability with respect to `|dg|` is needed. The order may have
gaps, so that sums over `ℕ` are covered.

This is the deterministic part of the Kunita–Watanabe inequality for the quadratic covariation of
two processes. There the bound on the increments of `g` comes from the fact that
`f + 2 q g + q² h` is monotone for every `q`; it is enough to know this for rational `q`, that is
for countably many functions (`TauCeti.sq_sub_le_mul_of_forall_rat_monotone`).

## Main results

* `Monotone.sq_stieltjesMeasureOfMono_variationOnFromTo_apply_le`: the inequality
  `|dg|(s) ^ 2 ≤ df(s) dh(s)` for every set `s`.
* `Monotone.setLIntegral_mul_stieltjesMeasureOfMono_variationOnFromTo_le`: the **Kunita–Watanabe
  inequality** for Stieltjes measures.

## Provenance

The statement of the inequality is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SquareIntegrable/KunitaWatanabe.lean` by Rémy Degenne, declaration
`lintegral_mul_variation_stieltjesMeasureIic_le`. The proof there uses densities with respect to
`df + dh`; the one here does not.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §6.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §18.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace Monotone

variable {ι E : Type*} [LinearOrder ι] [PseudoMetricSpace E] {f h : ι → ℝ} {g : ι → E}
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι]

/-- If the increments of `u` satisfy `(u b - u a) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`, with
`f` and `h` monotone and right-continuous, then
`stieltjesMeasureOfMono u s ^ 2 ≤ stieltjesMeasureOfMono f s * stieltjesMeasureOfMono h s` for every
set `s`.

The function `u` is not assumed to be monotone, but the bound has content only if it is: otherwise
`stieltjesMeasureOfMono u` is `0` by definition. In particular this does not bound the signed
Stieltjes measure of `u` or its variation; for that, see
`Monotone.sq_stieltjesMeasureOfMono_variationOnFromTo_apply_le`, which applies this lemma to the
cumulative variation. -/
theorem sq_stieltjesMeasureOfMono_apply_le {u : ι → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (hh : Monotone h) (hh_rc : IsRightContinuous h)
    (hle : ∀ a b, a ≤ b → (u b - u a) ^ 2 ≤ (f b - f a) * (h b - h a)) (s : Set ι) :
    stieltjesMeasureOfMono u s ^ 2 ≤ stieltjesMeasureOfMono f s * stieltjesMeasureOfMono h s := by
  by_cases hu : Monotone u
  swap
  · simp [stieltjesMeasureOfMono_of_not (hu ·.1)]
  have hu_rc : IsRightContinuous u := hf_rc.of_sq_dist_le hh_rc fun a b hab ↦ by
    rw [dist_comm, Real.dist_eq, sq_abs]
    exact hle a b hab
  refine Measure.sq_apply_le_mul_of_forall_two_smul_le (fun q hq ↦ ?_) s
  have hsmul (c : ℝ≥0) {v : ι → ℝ} (hv : Monotone v) (hv_rc : IsRightContinuous v) :
      Monotone (fun t ↦ (c : ℝ) * v t) ∧ IsRightContinuous (fun t ↦ (c : ℝ) * v t) ∧
        stieltjesMeasureOfMono (fun t ↦ (c : ℝ) * v t) = c • stieltjesMeasureOfMono v :=
    ⟨hv.const_mul c.coe_nonneg, IsRightContinuous.const.mul hv_rc,
      (stieltjesMeasureOfMono_const_mul c.coe_nonneg v).trans (by
        rw [ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul])⟩
  obtain ⟨hf₁, hf₂, hf₃⟩ := hsmul q hf hf_rc
  obtain ⟨hh₁, hh₂, hh₃⟩ := hsmul q⁻¹ hh hh_rc
  obtain ⟨hu₁, hu₂, hu₃⟩ := hsmul 2 hu hu_rc
  -- `w` is monotone by the inequality of arithmetic and geometric means
  let w : ι → ℝ := fun t ↦ ((q : ℝ) * f t + (q⁻¹ : ℝ≥0) * h t) - (2 : ℝ≥0) * u t
  have hw : Monotone w := fun a b hab ↦ by
    have hq' : (q : ℝ) ≠ 0 := mod_cast hq
    have : 2 * (u b - u a) ≤ (q : ℝ) * (f b - f a) + (q : ℝ)⁻¹ * (h b - h a) :=
      two_mul_le_add_of_sq_le_mul (mul_nonneg q.coe_nonneg (sub_nonneg.2 (hf hab)))
        (mul_nonneg (inv_nonneg.2 q.coe_nonneg) (sub_nonneg.2 (hh hab)))
        ((hle a b hab).trans_eq (by field_simp))
    simp only [w]
    push_cast
    linarith
  have hw_rc : IsRightContinuous w := (hf₂.add hh₂).sub hu₂
  rw [← hu₃, ← hf₃, ← hh₃, ← hf₁.stieltjesMeasureOfMono_add hf₂ hh₁ hh₂,
    show ((fun t ↦ (q : ℝ) * f t) + fun t ↦ ((q⁻¹ : ℝ≥0) : ℝ) * h t) =
      w + fun t ↦ ((2 : ℝ≥0) : ℝ) * u t by ext; simp [w],
    hw.stieltjesMeasureOfMono_add hw_rc hu₁ hu₂]
  exact Measure.le_add_left le_rfl

/-- If `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`, with `f` and `h` monotone and
right-continuous, then the Stieltjes measure `|dg|` of the cumulative variation of `g` satisfies
`|dg|(s) ^ 2 ≤ df(s) dh(s)` for every set `s`. -/
theorem sq_stieltjesMeasureOfMono_variationOnFromTo_apply_le (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (hh : Monotone h) (hh_rc : IsRightContinuous h)
    (hg : ∀ a b, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a)) (x₀ : ι) (s : Set ι) :
    stieltjesMeasureOfMono (variationOnFromTo g univ x₀) s ^ 2 ≤
      stieltjesMeasureOfMono f s * stieltjesMeasureOfMono h s :=
  sq_stieltjesMeasureOfMono_apply_le hf hf_rc hh hh_rc
    (fun a b _ ↦ (hf.monotoneOn univ).sq_variationOnFromTo_sub_le (hh.monotoneOn univ)
      (fun a _ b _ ↦ hg a b) (mem_univ x₀) (mem_univ a) (mem_univ b)) s

/-- **Kunita–Watanabe inequality for Stieltjes measures.** Let `f` and `h` be monotone and
right-continuous, and let `g` satisfy `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`. Then
`∫ₛ H K |dg| ≤ (∫ₛ H² df)^(1/2) (∫ₛ K² dh)^(1/2)` for every set `s` and all `H, K ≥ 0` with `H`
a.e.-measurable for `df` restricted to `s` and `K` a.e.-measurable for `dh` restricted to `s`, where
`|dg|` is the Stieltjes measure of the cumulative variation of `g`. -/
theorem setLIntegral_mul_stieltjesMeasureOfMono_variationOnFromTo_le (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (hh : Monotone h) (hh_rc : IsRightContinuous h)
    (hg : ∀ a b, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a)) (x₀ : ι) {s : Set ι}
    {H K : ι → ℝ≥0∞} (hH : AEMeasurable H ((stieltjesMeasureOfMono f).restrict s))
    (hK : AEMeasurable K ((stieltjesMeasureOfMono h).restrict s)) :
    ∫⁻ x in s, H x * K x ∂stieltjesMeasureOfMono (variationOnFromTo g univ x₀) ≤
      (∫⁻ x in s, H x ^ 2 ∂stieltjesMeasureOfMono f) ^ (2 : ℝ)⁻¹ *
        (∫⁻ x in s, K x ^ 2 ∂stieltjesMeasureOfMono h) ^ (2 : ℝ)⁻¹ := by
  refine ENNReal.sq_le_mul_iff.1 (sq_lintegral_mul_le_of_forall_sq_apply_le (fun t ht ↦ ?_) hH hK)
  simp only [Measure.restrict_apply ht]
  exact sq_stieltjesMeasureOfMono_variationOnFromTo_apply_le hf hf_rc hh hh_rc hg x₀ (t ∩ s)

end Monotone
