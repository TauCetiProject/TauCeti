/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype.Duality
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Probability.Martingale.TreeAverage.SeparatedHulls

/-!
# Reflexivity from martingale type and cotype

A Banach space with finite martingale cotype at any positive inner and outer exponents
is reflexive. Indeed, nonreflexivity produces unit-ball binary martingales of arbitrarily
large depth whose jumps all exceed one fixed positive number. Their jump norms grow as
the depth to the reciprocal cotype exponent, contradicting the cotype bound.

Nontrivial martingale type, with matching inner and outer exponents greater than one,
also implies reflexivity: type gives finite cotype of the dual, and reflexivity of the
dual implies reflexivity of the original Banach space. Both results hold over the real
and complex fields, and reflexivity is stated as surjectivity of the canonical bidual map.

The binary martingales come from
`TauCeti.exists_bounded_binary_martingale_of_not_surjective_inclusionInDoubleDual`;
the type-to-dual-cotype step uses
`TauCeti.MartingaleTypeBound.martingaleCotypeBound_strongDual`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, especially Theorem 4.3.5, p. 307.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory NormedSpace Set
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- Finite martingale cotype at any positive inner and outer exponents forces a real or
complex Banach space to be reflexive. -/
theorem MartingaleCotypeBound.surjective_inclusionInDoubleDual {q r : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound E q r C) (hq : 0 < q) (hr : 0 < r) :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  by_contra hE
  obtain ⟨θ, hθ, hf⟩ :=
    exists_bounded_binary_martingale_of_not_surjective_inclusionInDoubleDual hE
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hbound (n : ℕ) : (n : ℝ≥0∞) * ENNReal.ofReal θ ^ q ≤ (C : ℝ≥0∞) ^ q := by
    obtain ⟨f, hfm, hfn, hfj⟩ := hf n
    let μ : Measure (Fin (2 ^ n)) := uniformOn univ
    let a : ℝ≥0∞ := ((n : ℝ≥0∞) * ENNReal.ofReal θ ^ q) ^ (1 / q)
    have hlow : a ≤ eLpNorm (jumpNorm f n q) (.ofReal r) μ := by
      calc
        a = eLpNorm (fun _ : Fin (2 ^ n) ↦ a) (.ofReal r) μ := by
          simp [eLpNorm_const _ hr0 (NeZero.ne _)]
        _ ≤ _ := eLpNorm_mono_eNorm aestronglyMeasurable_const fun ω ↦ by
          simpa only [eNorm_eq_self] using rpow_le_jumpNorm_of_le_jumps f n hq ω
            (fun j hj ↦ by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hfj j hj ω))
    have hup : eLpNorm (f n) (.ofReal r) μ ≤ 1 := by
      calc
        _ ≤ eLpNorm (fun _ : Fin (2 ^ n) ↦ (1 : ℝ)) (.ofReal r) μ :=
          eLpNorm_mono .of_discrete fun ω ↦ by simpa using hfn n ω
        _ = 1 := by simp [eLpNorm_const _ hr0 (NeZero.ne _)]
    have ha : a ≤ C := hlow.trans ((h.eLpNorm_jumpNorm_le hfm n).trans
      ((mul_le_mul_right hup (C : ℝ≥0∞)).trans_eq (mul_one _)))
    simpa only [a, one_div, ENNReal.rpow_inv_rpow hq.ne'] using ENNReal.rpow_le_rpow ha hq.le
  obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) ^ q / θ ^ q)
  have hn' := ENNReal.toReal_mono (by finiteness : (C : ℝ≥0∞) ^ q ≠ ∞) (hbound n)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hθ.le, ENNReal.coe_toReal] at hn'
  exact (not_lt_of_ge hn') ((div_lt_iff₀ (Real.rpow_pos_of_pos hθ q)).mp hn)

/-- Nontrivial martingale type with matching exponents implies reflexivity of a real or
complex Banach space. The conclusion follows from finite cotype of its continuous dual. -/
theorem MartingaleTypeBound.surjective_inclusionInDoubleDual {t : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound E t t C) (ht : 1 < t) :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  have ht' : t.HolderConjugate (t / (t - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent ht).mpr rfl
  exact surjective_inclusionInDoubleDual_of_strongDual
    ((h.martingaleCotypeBound_strongDual 𝕜 ht').surjective_inclusionInDoubleDual
      (zero_lt_one.trans ht'.symm.lt) (zero_lt_one.trans ht'.symm.lt))

end TauCeti
