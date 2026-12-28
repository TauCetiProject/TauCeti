/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Probability.Martingale.TypeCotype.Duality
public import TauCeti.Probability.Martingale.TypeCotype.FiniteRepresentability
import TauCeti.Probability.Martingale.TreeAverage.SeparatedHulls
import TauCeti.Probability.Martingale.TypeCotype.ChangeExponent

/-!
# Superreflexivity from martingale type and cotype

A Banach space with finite martingale cotype at any positive inner and outer exponents
is reflexive. Indeed, nonreflexivity produces unit-ball binary martingales of arbitrarily
large depth whose jumps all exceed one fixed positive number. Their jump norms grow as
the depth to the reciprocal cotype exponent, contradicting the cotype bound.

Martingale type with both exponents greater than one also implies reflexivity.
Changing the outer exponent to the type exponent gives finite cotype of the dual,
and reflexivity of the dual implies reflexivity of the original Banach space.

Both conclusions hold for every Banach space finitely representable in the given
space, which is the superreflexivity assertion. We express reflexivity over the
real or complex field as surjectivity of the canonical bidual map.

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
      simpa using le_eLpNorm_of_bddBelow' (f := jumpNorm f n q) (μ := μ)
        hr0 ENNReal.ofReal_ne_top a (s := univ)
        (Filter.Eventually.of_forall fun ω _ ↦ by
          simpa only [eNorm_eq_self] using rpow_le_jumpNorm_of_le_jumps f n hq ω
            (fun j hj ↦ by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hfj j hj ω)))
    have hup : eLpNorm (f n) (.ofReal r) μ ≤ 1 := by
      simpa using eLpNorm_le_of_ae_bound (p := ENNReal.ofReal r) (μ := μ)
        (.of_discrete : AEStronglyMeasurable (f n) μ) (Filter.Eventually.of_forall (hfn n))
    have ha : a ≤ C := hlow.trans ((h.eLpNorm_jumpNorm_le hfm n).trans
      ((mul_le_mul_right hup (C : ℝ≥0∞)).trans_eq (mul_one _)))
    simpa only [a, one_div, ENNReal.rpow_inv_rpow hq.ne'] using ENNReal.rpow_le_rpow ha hq.le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal θ ^ q)
    (by positivity) (by finiteness : (C : ℝ≥0∞) ^ q ≠ ∞)
  exact (not_lt_of_ge (hbound n)) hn

/-- Martingale type with both exponents greater than one implies reflexivity of a real
or complex Banach space. -/
theorem MartingaleTypeBound.surjective_inclusionInDoubleDual {t r : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound E t r C) (ht : 1 < t) (hr : 1 < r) :
    Function.Surjective (inclusionInDoubleDual 𝕜 E) := by
  have ht' := Real.HolderConjugate.conjExponent ht
  have hd := (h.change_outer_exponent ht.le hr ht).martingaleCotypeBound_strongDual 𝕜 ht'
  exact surjective_inclusionInDoubleDual_of_strongDual
    (hd.surjective_inclusionInDoubleDual ht'.symm.pos ht'.symm.pos)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- Every Banach space finitely representable in a space of finite martingale cotype
is reflexive, for any positive inner and outer exponents. -/
theorem MartingaleCotypeBound.surjective_inclusionInDoubleDual_of_finitelyRepresentable
    {q r : ℝ} {C : ℝ≥0} (h : MartingaleCotypeBound E q r C) (hq : 0 < q) (hr : 0 < r)
    (hG : FinitelyRepresentable 𝕜 G E) :
    Function.Surjective (inclusionInDoubleDual 𝕜 G) :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 G
  (h.finitelyRepresentable hG hq).surjective_inclusionInDoubleDual hq hr

/-- Every Banach space finitely representable in a space of martingale type with both
exponents greater than one is reflexive. -/
theorem MartingaleTypeBound.surjective_inclusionInDoubleDual_of_finitelyRepresentable
    {t r : ℝ} {C : ℝ≥0} (h : MartingaleTypeBound E t r C) (ht : 1 < t) (hr : 1 < r)
    (hG : FinitelyRepresentable 𝕜 G E) :
    Function.Surjective (inclusionInDoubleDual 𝕜 G) :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 G
  (h.finitelyRepresentable hG (zero_lt_one.trans ht)).surjective_inclusionInDoubleDual ht hr

end TauCeti
