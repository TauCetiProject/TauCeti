/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Dimension
import TauCeti.Analysis.Fourier.FourierType.Interpolation
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.Holder

/-!
# Optimal Fourier bounds

`TauCeti.fourierENorm X V p q` is the optimal bound for the Fourier transform
`Lᵖ(V; X) → L^q(V; X)`, with value infinity when no bounded extension exists. For finite
source exponent it is the operator norm of the unique extension agreeing with the Fourier
integral on `L¹ ∩ Lᵖ`. In particular every finite optimal bound is attained
(`TauCeti.fourierBound_toNNReal_fourierENorm`).

Interpolation with the `L¹ → L∞` bound lowers the exponent: for `1 ≤ a ≤ p ≤ ∞` with conjugate
exponents `a'` and `p'`, the optimal bounds satisfy `F_(a) ≤ F_(p) ^ (p' / a')`
(`TauCeti.fourierENorm_le_rpow_of_le`).

For conjugate exponents `1 ≤ p ≤ 2` and `q = p'`, write `F_d` for this optimal bound on
`ℝᵈ`. The dimension comparison is

`(p ^ (1 / p) / q ^ (1 / q)) ^ ((d - 1) / 2) F₁ ≤ F_d ≤ F₁ ^ d`.

The statements include spaces without Fourier type, using extended nonnegative constants,
and the zero fibre. The convention `∞ ^ (1 / ∞) = 1` is implemented by `toReal`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.4 (Fourier type, its interpolation and dimension comparison).
-/

public noncomputable section

open MeasureTheory Module
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

/-- The optimal Fourier bound at `(p, q)`, or infinity if no bounded extension of the
Fourier integral from `L¹ ∩ Lᵖ` exists. -/
def fourierENorm (X V : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : FourierBound X V p q A), (A : ℝ≥0∞)

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ≥0}

/-- The optimal bound is the infimum of all finite Fourier bounds. -/
theorem fourierENorm_def : fourierENorm X V p q =
    ⨅ (A : ℝ≥0) (_ : FourierBound X V p q A), (A : ℝ≥0∞) := (rfl)

/-- Every Fourier bound bounds the optimal constant. -/
theorem FourierBound.fourierENorm_le (h : FourierBound X V p q A) :
    fourierENorm X V p q ≤ A :=
  iInf_le_of_le A (iInf_le_of_le h le_rfl)

/-- For finite source exponent, the optimal constant is the operator norm of any bounded
extension agreeing with the Fourier integral on `L¹ ∩ Lᵖ`. -/
theorem fourierENorm_eq_nnnorm (hp : p ≠ ∞)
    {U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V)}
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X)) :
    fourierENorm X V p q = ‖U‖₊ := by
  refine le_antisymm (FourierBound.intro U le_rfl hU).fourierENorm_le ?_
  refine le_iInf fun A => le_iInf fun hA => ?_
  obtain ⟨U', hA, hU'⟩ := fourierBound_iff.1 hA
  obtain rfl := eq_of_forall_ae_eq_fourier hp hU hU'
  exact ENNReal.coe_le_coe.2 (by exact_mod_cast hA)

/-- The optimal constant is finite exactly when some finite Fourier bound exists. -/
theorem fourierENorm_lt_top_iff :
    fourierENorm X V p q < ∞ ↔ ∃ A : ℝ≥0, FourierBound X V p q A := by
  simp [fourierENorm, iInf_lt_iff]

/-- For finite source exponent, a finite constant is a Fourier bound exactly when it bounds
the optimal constant. This includes attainment of the infimum. -/
theorem fourierENorm_le_iff (hp : p ≠ ∞) :
    fourierENorm X V p q ≤ A ↔ FourierBound X V p q A := by
  refine ⟨fun h => ?_, FourierBound.fourierENorm_le⟩
  obtain ⟨B, hB⟩ := fourierENorm_lt_top_iff.1 (h.trans_lt ENNReal.coe_lt_top)
  obtain ⟨U, _, hU⟩ := fourierBound_iff.1 hB
  rw [fourierENorm_eq_nnnorm hp hU] at h
  exact .intro U (by exact_mod_cast ENNReal.coe_le_coe.1 h) hU

/-- For finite source exponent, a finite optimal constant is itself a Fourier bound. -/
theorem fourierBound_toNNReal_fourierENorm (hp : p ≠ ∞) (h : fourierENorm X V p q ≠ ∞) :
    FourierBound X V p q (fourierENorm X V p q).toNNReal :=
  (fourierENorm_le_iff hp).1 (by rw [ENNReal.coe_toNNReal h])

/-- **Lowering the exponent of the optimal Fourier constant.** For `1 ≤ a ≤ p`, with `q`
conjugate to `p` and `r` conjugate to `a`, the optimal constants satisfy
`F_(a, r) ≤ F_(p, q) ^ (q / r)`, including when `F_(p, q)` is infinite. At `a = 1` the
exponent is zero and the bound is one. -/
theorem fourierENorm_le_rpow_of_le [CompleteSpace X] [p.HolderConjugate q] {a r : ℝ≥0∞}
    [Fact (1 ≤ a)] [Fact (1 ≤ r)] [a.HolderConjugate r] (hap : a ≤ p) :
    fourierENorm X V a r ≤ fourierENorm X V p q ^ (q.toReal / r.toReal) := by
  by_cases ha : a = 1
  · subst a
    obtain rfl : r = ∞ := ENNReal.HolderConjugate.unique 1 r ∞
    simpa using (fourierBound_one_top : FourierBound X V 1 ∞ 1).fourierENorm_le
  have ha1 : 1 < a := lt_of_le_of_ne Fact.out (Ne.symm ha)
  have hq : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.pos q p).ne'
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 (ha1.trans_le hap)).ne
  have hr : 0 < r.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.pos r a).ne'
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt r a).2 ha1).ne
  have hqr := div_pos hq hr
  -- Each Fourier bound `A` at `(p, q)` gives the bound `A ^ (q / r)` at `(a, r)`.
  simp only [fourierENorm_def (p := p), ENNReal.iInf_rpow_of_pos hqr]
  refine le_iInf₂ fun A hA => ?_
  simpa [ENNReal.coe_rpow_of_nonneg _ hqr.le] using (hA.of_le hap (r := r)).fourierENorm_le

/-- The optimal Fourier constant depends only on the dimension of the domain. -/
theorem fourierENorm_congr_of_finrank_eq (h : finrank ℝ V = finrank ℝ W) :
    fourierENorm X V p q = fourierENorm X W p q := by
  simp only [fourierENorm_def, fourierBound_congr_of_finrank_eq h]

/-- Iterating the transform in each coordinate bounds the optimal constant in dimension
`dim W` by the `dim W`-th power of the optimal constant in dimension one. -/
theorem fourierENorm_le_pow_finrank [CompleteSpace X] (hV : finrank ℝ V = 1)
    (hpq : p ≤ q) (hp : p ≠ ∞) :
    fourierENorm X W p q ≤ fourierENorm X V p q ^ finrank ℝ W := by
  by_cases h : fourierENorm X V p q = ∞
  · by_cases hW : finrank ℝ W = 0
    · simpa [hW] using
        (fourierBound_of_finrank_eq_zero (X := X) (p := p) (q := q) hW).fourierENorm_le
    · simp [h, hW]
  · have hb' :=
      ((fourierBound_toNNReal_fourierENorm hp h).pow_finrank (W := W) hV hpq hp).fourierENorm_le
    simpa only [ENNReal.coe_pow, ENNReal.coe_toNNReal h] using hb'

/-- Tensoring with a scalar Gaussian bounds the optimal constant on a lower-dimensional
space in terms of the one on the larger space. -/
theorem fourierENorm_le_mul_of_finrank_le [CompleteSpace X] (hp : p ≠ ∞)
    (hVW : finrank ℝ V ≤ finrank ℝ W) :
    fourierENorm X V p q ≤ fourierENorm X W p q *
      ENNReal.ofReal ((q.toReal ^ (q⁻¹).toReal / p.toReal ^ (p⁻¹).toReal) ^
        (((finrank ℝ W - finrank ℝ V : ℕ) : ℝ) / 2)) := by
  by_cases h : fourierENorm X W p q = ∞
  · rw [h, ENNReal.top_mul (by
      exact ne_of_gt (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
        (div_pos (ENNReal.toReal_rpow_inv_toReal_pos (zero_lt_one.trans_le Fact.out).ne')
          (ENNReal.toReal_rpow_inv_toReal_pos (zero_lt_one.trans_le Fact.out).ne')) _)))]
    exact le_top
  · have hb' :=
      ((fourierBound_toNNReal_fourierENorm hp h).of_finrank_le (V := V) hp hVW).fourierENorm_le
    simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal h, ENNReal.ofNNReal_toNNReal] using hb'

/-- The two-sided dimension comparison for optimal Fourier type constants, including when
the constants are infinite. The endpoint `p = 1`, `q = ∞` uses `∞ ^ (1 / ∞) = 1`. -/
theorem fourierENorm_euclideanSpace_dimension [CompleteSpace X] {d : ℕ} (hd : 0 < d)
    (hp : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) :
    ENNReal.ofReal ((p.toReal ^ (p⁻¹).toReal / q.toReal ^ (q⁻¹).toReal) ^
        (((d : ℝ) - 1) / 2)) * fourierENorm X (EuclideanSpace ℝ (Fin 1)) p q ≤
        fourierENorm X (EuclideanSpace ℝ (Fin d)) p q ∧
      fourierENorm X (EuclideanSpace ℝ (Fin d)) p q ≤
        fourierENorm X (EuclideanSpace ℝ (Fin 1)) p q ^ d := by
  have : p.HolderConjugate q := (ENNReal.holderTriple_iff p q 1).2 (by rwa [inv_one])
  have hp' : p ≠ ∞ := (hp.trans_lt ENNReal.ofNat_lt_top).ne
  set a := p.toReal ^ (p⁻¹).toReal
  set b := q.toReal ^ (q⁻¹).toReal
  have ha : 0 < a := ENNReal.toReal_rpow_inv_toReal_pos (zero_lt_one.trans_le Fact.out).ne'
  have hb : 0 < b := ENNReal.toReal_rpow_inv_toReal_pos (zero_lt_one.trans_le Fact.out).ne'
  set k := ((d : ℝ) - 1) / 2
  have hab : (a / b) ^ k * (b / a) ^ k = 1 := by
    rw [← Real.mul_rpow (div_nonneg ha.le hb.le) (div_nonneg hb.le ha.le)]
    rw [div_mul_div_cancel₀ hb.ne', div_self ha.ne', Real.one_rpow]
  have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd.ne'), Nat.cast_one]
  have hlow := fourierENorm_le_mul_of_finrank_le (X := X) (p := p) (q := q)
    (V := EuclideanSpace ℝ (Fin 1)) (W := EuclideanSpace ℝ (Fin d)) hp' (by simp; omega)
  simp only [finrank_euclideanSpace_fin, hcast] at hlow
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((a / b) ^ k) * fourierENorm X (EuclideanSpace ℝ (Fin 1)) p q
        ≤ ENNReal.ofReal ((a / b) ^ k) *
            (fourierENorm X (EuclideanSpace ℝ (Fin d)) p q * ENNReal.ofReal ((b / a) ^ k)) :=
          mul_le_mul_right hlow _
      _ = (ENNReal.ofReal ((a / b) ^ k) * ENNReal.ofReal ((b / a) ^ k)) *
            fourierENorm X (EuclideanSpace ℝ (Fin d)) p q := by ac_rfl
      _ = fourierENorm X (EuclideanSpace ℝ (Fin d)) p q := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg ha.le hb.le) _), hab,
            ENNReal.ofReal_one, one_mul]
  · simpa only [finrank_euclideanSpace_fin] using
      fourierENorm_le_pow_finrank (X := X) (p := p) (q := q)
      (V := EuclideanSpace ℝ (Fin 1)) (W := EuclideanSpace ℝ (Fin d)) (by simp)
      (hp.trans (ENNReal.HolderConjugate.two_le hp)) hp'

end TauCeti
