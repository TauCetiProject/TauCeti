/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.MeasureCauchySchwarz
import TauCeti.Topology.EMetricSpace.BoundedVariation.CauchySchwarz

/-!
# The Kunita–Watanabe inequality for Stieltjes measures

Let `f` and `h` be monotone right-continuous real functions on a linear order, and let `g` be a
function with values in a pseudometric space such that
`d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for all `a ≤ b`. Then `g` is right-continuous and has
locally bounded variation, and for all functions `H, K ≥ 0` and every set `s`,
`∫ₛ H K |dg| ≤ (∫ₛ H² df)^(1/2) (∫ₛ K² dh)^(1/2)`.
Here `|dg|` is the Stieltjes measure of the cumulative variation `variationOnFromTo g univ x₀` of
`g`, from any base point `x₀`. The order may have gaps, so that sums over `ℕ` are covered.

This is the deterministic part of the Kunita–Watanabe inequality for the quadratic covariation of
two processes. There the bound on the increments of `g` comes from the fact that
`f + 2 q g + q² h` is monotone for every `q`; it is enough to know this for rational `q`, that is
for countably many functions.

## Main results

* `TauCeti.sq_sub_le_mul_of_forall_rat_monotone`: if `f + 2 q g + q² h` is monotone for every
  rational `q`, then `(g b - g a) ^ 2 ≤ (f b - f a) (h b - h a)` for all `a` and `b`.
* `TauCeti.sq_stieltjesMeasureOfMono_variationOnFromTo_apply_le`: the inequality
  `|dg|(s) ^ 2 ≤ df(s) dh(s)` for every set `s`.
* `TauCeti.setLIntegral_mul_stieltjesMeasureOfMono_variationOnFromTo_le`: the **Kunita–Watanabe
  inequality** for Stieltjes measures.

## Provenance

The statement of the inequality and the passage from rational coefficients to the bound on the
increments are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/SquareIntegrable/KunitaWatanabe.lean` by Rémy Degenne, declarations
`lintegral_mul_variation_stieltjesMeasureIic_le` and `sq_le_mul_of_forall_rat`. The proof there
uses densities with respect to `df + dh`; the one here does not.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §6.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §18.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {ι E : Type*} [LinearOrder ι] [PseudoMetricSpace E] {f h : ι → ℝ} {g : ι → E}

/-- If `f + 2 q g + q² h` is monotone for every rational `q`, then the increments of `g` satisfy
`(g b - g a) ^ 2 ≤ (f b - f a) (h b - h a)`. -/
theorem sq_sub_le_mul_of_forall_rat_monotone {g : ι → ℝ}
    (hmono : ∀ q : ℚ, Monotone fun t ↦ f t + 2 * q * g t + q ^ 2 * h t) (a b : ι) :
    (g b - g a) ^ 2 ≤ (f b - f a) * (h b - h a) := by
  wlog hab : a ≤ b generalizing a b
  · linarith [this b a (le_of_not_ge hab)]
  have key (x : ℝ) : 0 ≤ (h b - h a) * (x * x) + 2 * (g b - g a) * x + (f b - f a) := by
    refine Rat.denseRange_cast.induction_on
      (p := fun x : ℝ ↦ 0 ≤ (h b - h a) * (x * x) + 2 * (g b - g a) * x + (f b - f a)) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun q ↦ ?_
    linarith [hmono q hab]
  have := discrim_le_zero key
  rw [discrim] at this
  linarith

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι]

/-- If the increments of `u` satisfy `(u b - u a) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`, with
`f` and `h` monotone and right-continuous, then the Stieltjes measures satisfy
`du(s) ^ 2 ≤ df(s) dh(s)` for every set `s`. -/
theorem sq_stieltjesMeasureOfMono_apply_le {u : ι → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (hh : Monotone h) (hh_rc : IsRightContinuous h)
    (hle : ∀ a b, a ≤ b → (u b - u a) ^ 2 ≤ (f b - f a) * (h b - h a)) (s : Set ι) :
    stieltjesMeasureOfMono u s ^ 2 ≤ stieltjesMeasureOfMono f s * stieltjesMeasureOfMono h s := by
  by_cases hu : Monotone u
  swap
  · simp [stieltjesMeasureOfMono_of_not (hu ·.1)]
  have hu_rc : IsRightContinuous u := isRightContinuous_of_sq_dist_le hf_rc hh_rc fun a b hab ↦ by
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
    have := two_mul_le_add_of_sq_le_mul
      (mul_nonneg q.coe_nonneg (sub_nonneg.2 (hf hab)))
      (mul_nonneg q⁻¹.coe_nonneg (sub_nonneg.2 (hh hab)))
      (r := u b - u a) ((hle a b hab).trans_eq (by
        change _ = (q : ℝ) * _ * ((q⁻¹ : ℝ≥0) * _)
        push_cast
        field_simp))
    simp only [w]
    change _ ≤ (q : ℝ) * _ + (q⁻¹ : ℝ≥0) * _ at this
    push_cast at this ⊢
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
    (fun a b _ ↦ sq_variationOnFromTo_sub_le hf hh hg x₀ a b) s

/-- **Kunita–Watanabe inequality for Stieltjes measures.** Let `f` and `h` be monotone and
right-continuous, and let `g` satisfy `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`. Then
`∫ₛ H K |dg| ≤ (∫ₛ H² df)^(1/2) (∫ₛ K² dh)^(1/2)` for all functions `H, K ≥ 0` and every set `s`,
where `|dg|` is the Stieltjes measure of the cumulative variation of `g`. -/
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

end TauCeti
