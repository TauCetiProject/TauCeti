/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Characteristic functions of projections, translates and sums of independent draws

Let `P` be a measure on a real inner product space `E`. The law of the projection `⟪y, u⟫` has
characteristic function `s ↦ charFun P (s • u)`, the restriction of that of `P` to the line `ℝ u`.
The law of `X - m` has the characteristic function of `X` multiplied by the phase `exp (-i ⟪m, t⟫)`.
For a σ-finite measure `Q`, the image of the product measure `Measure.pi fun _ : ι ↦ Q` under the
sum map, which for a probability law `Q` is the law of the sum of independent draws from `Q`, has
characteristic function `(charFun Q) ^ card ι`; Mathlib's `charFun_map_sum_pi_eq_prod` is the form
for distinct probability laws, and `TauCeti.charFun_iidSumLaw` is the case `ι = Fin n`.

## Main results

* `MeasureTheory.charFun_map_inner`: `charFun (P.map ⟪·, u⟫) s = charFun P (s • u)`.
* `AEMeasurable.charFun_map_sub_const`:
  `charFun (P.map fun ω ↦ X ω - m) t = exp (-i ⟪m, t⟫) * charFun (P.map X) t`.
* `MeasureTheory.charFun_map_sum_pi_eq_pow`: the characteristic function of the image of a product
  measure under the sum map is a power of the characteristic function of the factor.
-/

public section

open scoped RealInnerProductSpace

namespace MeasureTheory

/-- The characteristic function of the law of `⟪y, u⟫` is that of `P` along the line `ℝ u`. The norm
on `E` may be a seminorm. -/
theorem charFun_map_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (P : Measure E) (u : E) (s : ℝ) :
    charFun (P.map fun y ↦ ⟪y, u⟫) s = charFun P (s • u) := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_smul_right, Complex.ofReal_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

omit [OpensMeasurableSpace E] in
/-- Centring at `m` multiplies the characteristic function by the phase `exp (-i ⟪m, t⟫)`. -/
theorem _root_.AEMeasurable.charFun_map_sub_const [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → E} (hX : AEMeasurable X P) (m t : E) :
    charFun (P.map fun ω ↦ X ω - m) t =
      Complex.exp (-(⟪m, t⟫ * Complex.I)) * charFun (P.map X) t := by
  have h : (P.map fun ω ↦ X ω - m) = (P.map X).map (· + -m) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]
    simp only [Function.comp_def, sub_eq_add_neg]
  rw [h, charFun_map_add_const, mul_comm]
  simp

/-- A law on `ℝ` and its translate by `-c`:
`charFun μ t = exp (i t c) * charFun (μ.map (· - c)) t`. -/
theorem charFun_eq_exp_mul_charFun_map_sub_const (μ : Measure ℝ) (c t : ℝ) :
    charFun μ t = Complex.exp (t * c * Complex.I) * charFun (μ.map fun x ↦ x - c) t := by
  have hs := (aemeasurable_id (μ := μ)).charFun_map_sub_const c t
  simp only [id_eq, Measure.map_id] at hs
  have hin : inner ℝ c t = t * c := (RCLike.inner_apply c t).trans (by rw [conj_trivial])
  rw [hs, hin, ← mul_assoc, ← Complex.exp_add]
  have h0 : (t : ℂ) * c * Complex.I + -(((t * c : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast
    ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Translating a law on `ℝ` by `-c` moves its characteristic function at `t` away from `1` by at
most `|t| * |c|`. -/
theorem norm_charFun_map_sub_const_sub_one_le {μ : Measure ℝ} (c t : ℝ) :
    ‖charFun (μ.map fun x ↦ x - c) t - 1‖ ≤ ‖1 - charFun μ t‖ + |t| * |c| := by
  have hs := (aemeasurable_id (μ := μ)).charFun_map_sub_const c t
  simp only [id_eq, Measure.map_id] at hs
  rw [hs]
  set E := Complex.exp (-(inner ℝ c t * Complex.I))
  have hE : ‖E‖ = 1 := by
    dsimp [E]
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hE1 : ‖E - 1‖ ≤ |t| * |c| := by
    have hEI : E = Complex.exp (Complex.I * ((-(inner ℝ c t) : ℝ) : ℂ)) := by
      dsimp only [E]
      congr 1
      rw [Complex.ofReal_neg]
      ring
    have hin : inner ℝ c t = t * c := (RCLike.inner_apply c t).trans (by rw [conj_trivial])
    rw [hEI]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [norm_neg, hin, Real.norm_eq_abs, abs_mul]
  calc ‖E * charFun μ t - 1‖
      = ‖E * (charFun μ t - 1) + (E - 1)‖ := by ring_nf
    _ ≤ ‖E * (charFun μ t - 1)‖ + ‖E - 1‖ := norm_add_le _ _
    _ = ‖1 - charFun μ t‖ + ‖E - 1‖ := by rw [norm_mul, hE, one_mul, norm_sub_rev]
    _ ≤ ‖1 - charFun μ t‖ + |t| * |c| := add_le_add le_rfl hE1

/-- For a σ-finite measure `Q`, the image of the product measure `Measure.pi fun _ : ι ↦ Q` under
`p ↦ ∑ i, p i` (for a probability law `Q`, the law of the sum of independent draws from `Q`) has
characteristic function `(charFun Q) ^ card ι`. -/
theorem charFun_map_sum_pi_eq_pow [MeasurableAdd₂ E] (Q : Measure E) [SigmaFinite Q]
    {ι : Type*} [Fintype ι] (t : E) :
    charFun ((Measure.pi fun _ : ι ↦ Q).map fun p ↦ ∑ i, p i) t =
      charFun Q t ^ Fintype.card ι := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
  simp_rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  exact integral_fintype_prod_eq_pow fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I)

end MeasureTheory
