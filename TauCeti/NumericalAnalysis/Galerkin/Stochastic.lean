/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.MeasureTheory.Function.Lp.BilinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.Galerkin.QuasiOptimality
import TauCeti.NumericalAnalysis.Galerkin.WellPosedness

/-!
# The stochastic Galerkin method

Let `A(θ)` be a family of bounded bilinear forms on a real Banach space `U`, indexed by a measure
space `(Θ, P)`, and let `F` be a square-integrable family of functionals on `U`. Averaging over
`Θ` gives a form `α(X, Y) = ∫ A(θ)(X(θ), Y(θ)) dP(θ)` and a load `β(Y) = ∫ F(θ)(Y(θ)) dP(θ)` on
the Bochner space `L²(Θ, P; U)`. If `A` is uniformly bounded and uniformly coercive, the
averaged problem `α(X, Y) = β(Y)` is a bounded coercive problem on `L²(Θ, P; U)`, so the
Lax–Milgram lemma and Céa's lemma apply on every closed subspace: this is the stochastic
Galerkin method.

## Main definitions

* `TauCeti.stochasticForm A X Y`: the averaged form `α(X, Y)`.
* `TauCeti.stochasticLoad F Y`: the averaged load `β(Y)`.

## Main results

* `TauCeti.integrable_stochasticForm`, `TauCeti.abs_stochasticForm_le`,
  `TauCeti.mul_norm_sq_le_stochasticForm`: for a strongly measurable family with `‖A(θ)‖ ≤ C`
  and `c ‖v‖² ≤ A(θ)(v, v)` almost everywhere, the integrand of `α` is integrable,
  `|α(X, Y)| ≤ C ‖X‖ ‖Y‖` and `c ‖X‖² ≤ α(X, X)`.
* `TauCeti.exists_continuousLinearMap_eq_stochasticForm`,
  `TauCeti.exists_strongDual_eq_stochasticLoad`: `α` is a continuous bilinear form and `β` a
  continuous functional of norm at most `‖F‖`.
* `TauCeti.stochasticForm_spec`: these statements together.
* `TauCeti.existsUnique_stochasticGalerkin`: on every closed subspace `S` of `L²(Θ, P; U)` there
  is exactly one `X ∈ S` with `α(X, Y) = β(Y)` for every `Y ∈ S`.
* `TauCeti.norm_sub_stochasticGalerkin_le`: Céa's bound `‖X − X_N‖ ≤ (C / c) dist(X, S)`.
* `TauCeti.stochasticForm_sub_stochasticGalerkin_le`: for symmetric nonnegative forms the
  Galerkin solution minimises the energy `α(X − Y, X − Y)` over `Y ∈ S`.

## Implementation notes

No inner product on `U` is used: the existence statement rests on the Lax–Milgram lemma for
Banach spaces, `ContinuousLinearMap.bijective_of_coercive`. The measure `P` is arbitrary; in the
application it is a probability measure and the integrals are expectations.

## References

* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015, Lemma 12.11,
  p. 266, and Theorem 12.13, pp. 268–269.
* G. J. Lord, C. E. Powell and T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, Theorems 9.43, 9.45 and 9.46, p. 396.

The existence and uniqueness statement is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file
`NASC/GaussianApproximation/CovarianceAndGalerkin.lean`.
-/

public section

noncomputable section

open MeasureTheory Metric

namespace TauCeti

variable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-! ### The averaged form -/

/-- The averaged form `α(X, Y) = ∫ A(θ)(X(θ), Y(θ)) dP(θ)` on `L²(Θ, P; U)` of a family `A` of
bounded bilinear forms on `U`. If the integrand is not integrable this is the junk value `0`. -/
def stochasticForm (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (X Y : Lp U 2 P) : ℝ :=
  ∫ θ, A θ (X θ) (Y θ) ∂P

theorem stochasticForm_def (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (X Y : Lp U 2 P) :
    stochasticForm A X Y = ∫ θ, A θ (X θ) (Y θ) ∂P := (rfl)

/-- The averaged form is the integrated bilinear map of its essentially bounded coefficient
field. -/
theorem stochasticForm_eq_lpBilinearMap {A : Θ → U →L[ℝ] U →L[ℝ] ℝ} (hA : MemLp A ⊤ P)
    (X Y : Lp U 2 P) : stochasticForm A X Y = lpBilinearMap P (hA.toLp A) X Y := by
  rw [stochasticForm_def, lpBilinearMap_apply]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (E := U →L[ℝ] U →L[ℝ] ℝ) hA] with θ hθ
  exact congrArg (fun B : U →L[ℝ] U →L[ℝ] ℝ ↦ B (X θ) (Y θ)) hθ.symm

/-- For a strongly measurable family of forms with `‖A(θ)‖ ≤ C` almost everywhere, the integrand
`A(θ)(X(θ), Y(θ))` of the averaged form is integrable for `X, Y ∈ L²`. -/
theorem integrable_stochasticForm {A : Θ → U →L[ℝ] U →L[ℝ] ℝ} (hA : AEStronglyMeasurable A P)
    {C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C) (X Y : Lp U 2 P) :
    Integrable (fun θ ↦ A θ (X θ) (Y θ)) P := by
  exact MeasureTheory.MemLp.integrable_bilinear_apply (𝕜 := ℝ) (p := 2) (q := 2)
    (B := A) (f := X) (g := Y) (memLp_top_of_bound (E := U →L[ℝ] U →L[ℝ] ℝ) hA C hbd)
    (Lp.memLp X) (Lp.memLp Y)

/-- The averaged form is additive in its first argument. -/
theorem stochasticForm_add_left {A : Θ → U →L[ℝ] U →L[ℝ] ℝ} (hA : AEStronglyMeasurable A P)
    {C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C) (X X' Y : Lp U 2 P) :
    stochasticForm A (X + X') Y = stochasticForm A X Y + stochasticForm A X' Y := by
  have hAmem := memLp_top_of_bound (E := U →L[ℝ] U →L[ℝ] ℝ) hA C hbd
  simp only [stochasticForm_eq_lpBilinearMap hAmem, map_add, add_apply]

/-- The averaged form is additive in its second argument. -/
theorem stochasticForm_add_right {A : Θ → U →L[ℝ] U →L[ℝ] ℝ} (hA : AEStronglyMeasurable A P)
    {C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C) (X Y Y' : Lp U 2 P) :
    stochasticForm A X (Y + Y') = stochasticForm A X Y + stochasticForm A X Y' := by
  have hAmem := memLp_top_of_bound (E := U →L[ℝ] U →L[ℝ] ℝ) hA C hbd
  simp only [stochasticForm_eq_lpBilinearMap hAmem, map_add]

/-- The averaged form is homogeneous in its first argument. -/
@[simp] theorem stochasticForm_smul_left (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (a : ℝ) (X Y : Lp U 2 P) :
    stochasticForm A (a • X) Y = a * stochasticForm A X Y := by
  rw [stochasticForm_def, stochasticForm_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a X] with θ hθ
  rw [hθ, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]

/-- The averaged form is homogeneous in its second argument. -/
@[simp] theorem stochasticForm_smul_right (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (a : ℝ) (X Y : Lp U 2 P) :
    stochasticForm A X (a • Y) = a * stochasticForm A X Y := by
  rw [stochasticForm_def, stochasticForm_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a Y] with θ hθ
  rw [hθ, Pi.smul_apply, map_smul, smul_eq_mul]

/-- The averaged form vanishes when its first argument is zero. -/
@[simp] theorem stochasticForm_zero_left (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (Y : Lp U 2 P) :
    stochasticForm A 0 Y = 0 := by
  simpa only [zero_smul, zero_mul] using stochasticForm_smul_left A 0 Y Y

/-- The averaged form vanishes when its second argument is zero. -/
@[simp] theorem stochasticForm_zero_right (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (X : Lp U 2 P) :
    stochasticForm A X 0 = 0 := by
  simpa only [zero_smul, zero_mul] using stochasticForm_smul_right A 0 X X

/-- Negating the first argument negates the averaged form. -/
@[simp] theorem stochasticForm_neg_left (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (X Y : Lp U 2 P) :
    stochasticForm A (-X) Y = -stochasticForm A X Y := by
  simpa only [neg_one_smul, neg_one_mul] using stochasticForm_smul_left A (-1) X Y

/-- Negating the second argument negates the averaged form. -/
@[simp] theorem stochasticForm_neg_right (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (X Y : Lp U 2 P) :
    stochasticForm A X (-Y) = -stochasticForm A X Y := by
  simpa only [neg_one_smul, neg_one_mul] using stochasticForm_smul_right A (-1) X Y

/-- The averaged form preserves subtraction in its first argument. -/
theorem stochasticForm_sub_left {A : Θ → U →L[ℝ] U →L[ℝ] ℝ} (hA : AEStronglyMeasurable A P)
    {C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C) (X X' Y : Lp U 2 P) :
    stochasticForm A (X - X') Y = stochasticForm A X Y - stochasticForm A X' Y := by
  have hAmem := memLp_top_of_bound (E := U →L[ℝ] U →L[ℝ] ℝ) hA C hbd
  simp only [stochasticForm_eq_lpBilinearMap hAmem, map_sub, sub_apply]

/-- The averaged form preserves subtraction in its second argument. -/
theorem stochasticForm_sub_right {A : Θ → U →L[ℝ] U →L[ℝ] ℝ} (hA : AEStronglyMeasurable A P)
    {C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C) (X Y Y' : Lp U 2 P) :
    stochasticForm A X (Y - Y') = stochasticForm A X Y - stochasticForm A X Y' := by
  have hAmem := memLp_top_of_bound (E := U →L[ℝ] U →L[ℝ] ℝ) hA C hbd
  simp only [stochasticForm_eq_lpBilinearMap hAmem, map_sub]

/-- The averaged form of an almost everywhere symmetric family is symmetric. -/
theorem stochasticForm_comm {A : Θ → U →L[ℝ] U →L[ℝ] ℝ}
    (hsymm : ∀ᵐ θ ∂P, ∀ v w, A θ v w = A θ w v) (X Y : Lp U 2 P) :
    stochasticForm A X Y = stochasticForm A Y X :=
  integral_congr_ae (hsymm.mono fun _ hθ ↦ hθ _ _)

/-- The averaged form of an almost everywhere nonnegative family is nonnegative. -/
theorem stochasticForm_self_nonneg {A : Θ → U →L[ℝ] U →L[ℝ] ℝ}
    (hpos : ∀ᵐ θ ∂P, ∀ v, 0 ≤ A θ v v) (X : Lp U 2 P) : 0 ≤ stochasticForm A X X :=
  integral_nonneg_of_ae (hpos.mono fun _ hθ ↦ hθ _)

/-- **Boundedness of the averaged form.** If `‖A(θ)‖ ≤ C` almost everywhere, then
`|α(X, Y)| ≤ C ‖X‖ ‖Y‖`, by the Cauchy–Schwarz inequality in `L²`. -/
theorem abs_stochasticForm_le {A : Θ → U →L[ℝ] U →L[ℝ] ℝ} {C : ℝ}
    (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C) (X Y : Lp U 2 P) :
    |stochasticForm A X Y| ≤ C * ‖X‖ * ‖Y‖ := by
  rcases lt_or_ge C 0 with hC | hC
  · -- a negative bound forces the measure to vanish
    have hP : P = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1
      (hbd.mono fun θ hθ ↦ (hθ.trans_lt hC).not_ge (norm_nonneg (A θ))))
    subst hP
    rw [stochasticForm_def, integral_zero_measure, abs_zero, Lp.norm_measure_zero X, mul_zero,
      zero_mul]
  have hi : Integrable (fun θ ↦ C * (‖X θ‖ * ‖Y θ‖)) P :=
    ((Lp.memLp X).norm.integrable_mul (Lp.memLp Y).norm).const_mul C
  calc |stochasticForm A X Y| ≤ ∫ θ, C * (‖X θ‖ * ‖Y θ‖) ∂P := by
        rw [← Real.norm_eq_abs, stochasticForm_def]
        refine norm_integral_le_of_norm_le hi ?_
        filter_upwards [hbd] with θ hθ
        rw [← mul_assoc]
        exact ((A θ).le_opNorm₂ _ _).trans (by gcongr)
    _ = C * ∫ θ, ‖X θ‖ * ‖Y θ‖ ∂P := integral_const_mul _ _
    _ ≤ C * (‖X‖ * ‖Y‖) := by gcongr; exact Lp.integral_norm_mul_norm_le X Y
    _ = C * ‖X‖ * ‖Y‖ := (mul_assoc _ _ _).symm

/-- **Diagonal lower bound for the averaged form.** If `A` is strongly measurable with
`‖A(θ)‖ ≤ C` and `c ‖v‖² ≤ A(θ)(v, v)` almost everywhere, then `c ‖X‖² ≤ α(X, X)`.
This gives coercivity when `0 < c`. -/
theorem mul_norm_sq_le_stochasticForm {A : Θ → U →L[ℝ] U →L[ℝ] ℝ}
    (hA : AEStronglyMeasurable A P) {c C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C)
    (hco : ∀ᵐ θ ∂P, ∀ v, c * ‖v‖ ^ 2 ≤ A θ v v) (X : Lp U 2 P) :
    c * ‖X‖ ^ 2 ≤ stochasticForm A X X := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
  refine integral_mono_ae (((Lp.memLp X).integrable_norm_pow two_ne_zero).const_mul c)
    (integrable_stochasticForm hA hbd X X) ?_
  filter_upwards [hco] with θ hθ using hθ _

/-- For a strongly measurable family with `‖A(θ)‖ ≤ C` almost everywhere, the averaged form is a
continuous bilinear form on `L²(Θ, P; U)`. -/
theorem exists_continuousLinearMap_eq_stochasticForm {A : Θ → U →L[ℝ] U →L[ℝ] ℝ}
    (hA : AEStronglyMeasurable A P) {C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C) :
    ∃ 𝔄 : Lp U 2 P →L[ℝ] Lp U 2 P →L[ℝ] ℝ, ∀ X Y, 𝔄 X Y = stochasticForm A X Y := by
  have hAmem := memLp_top_of_bound (E := U →L[ℝ] U →L[ℝ] ℝ) hA C hbd
  exact ⟨lpBilinearMap P (hAmem.toLp A),
    fun X Y ↦ (stochasticForm_eq_lpBilinearMap hAmem X Y).symm⟩

/-! ### The averaged load -/

/-- The averaged load `β(Y) = ∫ F(θ)(Y(θ)) dP(θ)` on `L²(Θ, P; U)` of a square-integrable family
`F` of functionals on `U`. -/
def stochasticLoad (F : Lp (StrongDual ℝ U) 2 P) (Y : Lp U 2 P) : ℝ :=
  ∫ θ, F θ (Y θ) ∂P

theorem stochasticLoad_def (F : Lp (StrongDual ℝ U) 2 P) (Y : Lp U 2 P) :
    stochasticLoad F Y = ∫ θ, F θ (Y θ) ∂P := (rfl)

/-- The averaged load is the natural `L²` pairing with the dual space. -/
theorem stochasticLoad_eq_lpPairing (F : Lp (StrongDual ℝ U) 2 P) (Y : Lp U 2 P) :
    stochasticLoad F Y = (ContinuousLinearMap.id ℝ (StrongDual ℝ U)).lpPairing P 2 2 F Y := by
  rw [stochasticLoad_def, ContinuousLinearMap.lpPairing_eq_integral]
  simp only [ContinuousLinearMap.id_apply]

/-- The integrand `F(θ)(Y(θ))` of the averaged load is integrable. -/
theorem integrable_stochasticLoad (F : Lp (StrongDual ℝ U) 2 P) (Y : Lp U 2 P) :
    Integrable (fun θ ↦ F θ (Y θ)) P :=
  (Lp.memLp F).integrable_apply (Lp.memLp Y)

/-- The averaged load is additive. -/
@[simp] theorem stochasticLoad_add (F : Lp (StrongDual ℝ U) 2 P) (Y Y' : Lp U 2 P) :
    stochasticLoad F (Y + Y') = stochasticLoad F Y + stochasticLoad F Y' := by
  simp only [stochasticLoad_eq_lpPairing, map_add]

/-- The averaged load is homogeneous. -/
@[simp] theorem stochasticLoad_smul (F : Lp (StrongDual ℝ U) 2 P) (a : ℝ) (Y : Lp U 2 P) :
    stochasticLoad F (a • Y) = a * stochasticLoad F Y := by
  simp only [stochasticLoad_eq_lpPairing, map_smul, smul_eq_mul]

/-- The averaged load vanishes at zero. -/
@[simp] theorem stochasticLoad_zero (F : Lp (StrongDual ℝ U) 2 P) :
    stochasticLoad F 0 = 0 := by
  simp only [stochasticLoad_eq_lpPairing, map_zero]

/-- Negating the argument negates the averaged load. -/
@[simp] theorem stochasticLoad_neg (F : Lp (StrongDual ℝ U) 2 P) (Y : Lp U 2 P) :
    stochasticLoad F (-Y) = -stochasticLoad F Y := by
  simp only [stochasticLoad_eq_lpPairing, map_neg]

/-- The averaged load preserves subtraction. -/
@[simp] theorem stochasticLoad_sub (F : Lp (StrongDual ℝ U) 2 P) (Y Y' : Lp U 2 P) :
    stochasticLoad F (Y - Y') = stochasticLoad F Y - stochasticLoad F Y' := by
  simp only [stochasticLoad_eq_lpPairing, map_sub]

/-- **Boundedness of the averaged load**: `|β(Y)| ≤ ‖F‖ ‖Y‖`, by the Cauchy–Schwarz inequality in
`L²`. -/
theorem abs_stochasticLoad_le (F : Lp (StrongDual ℝ U) 2 P) (Y : Lp U 2 P) :
    |stochasticLoad F Y| ≤ ‖F‖ * ‖Y‖ := by
  rw [stochasticLoad_eq_lpPairing, ← Real.norm_eq_abs]
  exact ((bochnerDualMap ℝ U P 2 2 F).le_opNorm Y).trans
    (mul_le_mul_of_nonneg_right (norm_bochnerDualMap_apply_le F) (norm_nonneg Y))

/-- The averaged load is a continuous functional on `L²(Θ, P; U)` of norm at most `‖F‖`. -/
theorem exists_strongDual_eq_stochasticLoad (F : Lp (StrongDual ℝ U) 2 P) :
    ∃ ℓ : StrongDual ℝ (Lp U 2 P), (∀ Y, ℓ Y = stochasticLoad F Y) ∧ ‖ℓ‖ ≤ ‖F‖ :=
  ⟨bochnerDualMap ℝ U P 2 2 F, fun Y ↦ (stochasticLoad_eq_lpPairing F Y).symm,
    norm_bochnerDualMap_apply_le F⟩

/-! ### The averaged problem -/

/-- **Boundedness and a diagonal lower bound for the averaged problem**
(Sullivan, Theorem 12.13). If `A` is
strongly measurable with `‖A(θ)‖ ≤ C` and `c ‖v‖² ≤ A(θ)(v, v)` almost everywhere, then the
integrands of the averaged form are integrable, the averaged form is a continuous bilinear form
`𝔄` on `L²(Θ, P; U)` with `|𝔄(X, Y)| ≤ C ‖X‖ ‖Y‖` and `c ‖X‖² ≤ 𝔄(X, X)`, and the averaged load
is a continuous functional of norm at most `‖F‖`. The diagonal lower bound gives coercivity
when `0 < c`. -/
theorem stochasticForm_spec (A : Θ → U →L[ℝ] U →L[ℝ] ℝ) (hA : AEStronglyMeasurable A P)
    {c C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C) (hco : ∀ᵐ θ ∂P, ∀ v, c * ‖v‖ ^ 2 ≤ A θ v v)
    (F : Lp (StrongDual ℝ U) 2 P) :
    (∀ X Y : Lp U 2 P, Integrable (fun θ ↦ A θ (X θ) (Y θ)) P) ∧
      (∃ 𝔄 : Lp U 2 P →L[ℝ] Lp U 2 P →L[ℝ] ℝ, (∀ X Y, 𝔄 X Y = stochasticForm A X Y) ∧
        (∀ X Y, |𝔄 X Y| ≤ C * ‖X‖ * ‖Y‖) ∧ ∀ X, c * ‖X‖ ^ 2 ≤ 𝔄 X X) ∧
      ∃ ℓ : StrongDual ℝ (Lp U 2 P), (∀ Y, ℓ Y = stochasticLoad F Y) ∧ ‖ℓ‖ ≤ ‖F‖ := by
  obtain ⟨𝔄, h𝔄⟩ := exists_continuousLinearMap_eq_stochasticForm hA hbd
  refine ⟨integrable_stochasticForm hA hbd, ⟨𝔄, h𝔄, fun X Y ↦ ?_, fun X ↦ ?_⟩,
    exists_strongDual_eq_stochasticLoad F⟩
  · rw [h𝔄]
    exact abs_stochasticForm_le hbd X Y
  · rw [h𝔄]
    exact mul_norm_sq_le_stochasticForm hA hbd hco X

/-! ### Existence, uniqueness and quasi-optimality -/

/-- **Existence and uniqueness of the stochastic Galerkin solution** (Sullivan, Theorem 12.13).
If `A` is strongly measurable with `‖A(θ)‖ ≤ C` and `c ‖v‖² ≤ A(θ)(v, v)` almost everywhere,
`c > 0`, then on every closed subspace `S` of `L²(Θ, P; U)`, the whole space included, there is
exactly one `X ∈ S` with `α(X, Y) = β(Y)` for every `Y ∈ S`. -/
theorem existsUnique_stochasticGalerkin [CompleteSpace U] (A : Θ → U →L[ℝ] U →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A P) {c C : ℝ} (hc : 0 < c) (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C)
    (hco : ∀ᵐ θ ∂P, ∀ v, c * ‖v‖ ^ 2 ≤ A θ v v) (F : Lp (StrongDual ℝ U) 2 P)
    (S : Submodule ℝ (Lp U 2 P)) (hS : IsClosed (S : Set (Lp U 2 P))) :
    ∃! X : S, ∀ Y : S, stochasticForm A (X : Lp U 2 P) (Y : Lp U 2 P) = stochasticLoad F Y := by
  obtain ⟨-, ⟨𝔄, h𝔄, -, hcoer⟩, ℓ, hℓ, -⟩ := stochasticForm_spec A hA hbd hco F
  have : CompleteSpace S := hS.completeSpace_coe
  -- the Lax–Milgram lemma for the restriction of the averaged form to `S`
  obtain ⟨X, hX, huniq⟩ := ((𝔄.bilinearComp S.subtypeL S.subtypeL).bijective_of_coercive hc
    fun v ↦ hcoer v).existsUnique (ℓ.comp S.subtypeL)
  refine ⟨X, fun Y ↦ ?_, fun X' hX' ↦ huniq X' (ContinuousLinearMap.ext fun Y ↦ ?_)⟩
  · rw [← h𝔄, ← hℓ]
    exact DFunLike.congr_fun hX Y
  · exact (h𝔄 _ _).trans ((hX' Y).trans (hℓ _).symm)

/-- **Céa's bound for the stochastic Galerkin solution** (Sullivan, Lemma 12.11). If `X_N ∈ S`
solves the averaged problem on a subspace `S` and `X` satisfies the same equations (for instance
if `X` solves the problem on the whole space), then `‖X − X_N‖ ≤ (C / c) dist(X, S)`. -/
theorem norm_sub_stochasticGalerkin_le (A : Θ → U →L[ℝ] U →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A P) {c C : ℝ} (hc : 0 < c) (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C)
    (hco : ∀ᵐ θ ∂P, ∀ v, c * ‖v‖ ^ 2 ≤ A θ v v) (F : Lp (StrongDual ℝ U) 2 P)
    (S : Submodule ℝ (Lp U 2 P)) {X XN : Lp U 2 P}
    (hX : ∀ Y ∈ S, stochasticForm A X Y = stochasticLoad F Y) (hXN : XN ∈ S)
    (hXNS : ∀ Y ∈ S, stochasticForm A XN Y = stochasticLoad F Y) :
    ‖X - XN‖ ≤ C / c * infDist X (S : Set (Lp U 2 P)) := by
  rcases lt_or_ge C 0 with hC | hC
  · have hnorm : ‖X - XN‖ = 0 := by
      have h := (abs_nonneg (stochasticForm A (X - XN) (X - XN))).trans
        (abs_stochasticForm_le hbd (X - XN) (X - XN))
      rw [mul_assoc] at h
      have hsq := nonpos_of_mul_nonneg_right h hC
      nlinarith [norm_nonneg (X - XN)]
    have heq : X = XN := sub_eq_zero.1 (norm_eq_zero.1 hnorm)
    rw [heq, sub_self, norm_zero, infDist_zero_of_mem hXN, mul_zero]
  obtain ⟨-, ⟨𝔄, h𝔄, hbound, hcoer⟩, -⟩ := stochasticForm_spec A hA hbd hco F
  have hnorm : ‖𝔄‖ ≤ C := 𝔄.opNorm_le_bound₂ hC fun v w ↦ by
    rw [Real.norm_eq_abs]
    exact hbound v w
  have horth (Y : S) : 𝔄 (X - XN) Y = 0 := by
    rw [h𝔄, stochasticForm_sub_left hA hbd, hX _ Y.property, hXNS _ Y.property, sub_self]
  exact (𝔄.norm_sub_le_of_coercive S hc hcoer (uh := ⟨XN, hXN⟩) horth).trans
    (by gcongr; exact infDist_nonneg)

/-- **Energy best approximation** (Lord–Powell–Shardlow, Theorem 9.46). If `A(θ)` is symmetric
and nonnegative almost everywhere, the stochastic Galerkin solution `X_N` minimises the energy
`α(X − Y, X − Y)` over `Y ∈ S`. -/
theorem stochasticForm_sub_stochasticGalerkin_le (A : Θ → U →L[ℝ] U →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A P) {C : ℝ} (hbd : ∀ᵐ θ ∂P, ‖A θ‖ ≤ C)
    (hpos : ∀ᵐ θ ∂P, ∀ v, 0 ≤ A θ v v) (hsymm : ∀ᵐ θ ∂P, ∀ v w, A θ v w = A θ w v)
    (F : Lp (StrongDual ℝ U) 2 P) (S : Submodule ℝ (Lp U 2 P)) {X XN : Lp U 2 P}
    (hX : ∀ Y ∈ S, stochasticForm A X Y = stochasticLoad F Y) (hXN : XN ∈ S)
    (hXNS : ∀ Y ∈ S, stochasticForm A XN Y = stochasticLoad F Y) :
    ∀ Y ∈ S, stochasticForm A (X - XN) (X - XN) ≤ stochasticForm A (X - Y) (X - Y) := by
  intro Y hY
  -- with `e = X − X_N` and `d = X_N − Y ∈ S`: `α(e + d, e + d) = α(e, e) + α(d, d)`
  have hed : stochasticForm A (X - XN) (XN - Y) = 0 := by
    rw [stochasticForm_sub_left hA hbd, hX _ (S.sub_mem hXN hY),
      hXNS _ (S.sub_mem hXN hY), sub_self]
  have hde : stochasticForm A (XN - Y) (X - XN) = 0 := by
    rw [stochasticForm_comm hsymm, hed]
  have hdd : 0 ≤ stochasticForm A (XN - Y) (XN - Y) :=
    stochasticForm_self_nonneg hpos _
  have hsplit : X - Y = X - XN + (XN - Y) := (sub_add_sub_cancel X XN Y).symm
  rw [hsplit, stochasticForm_add_left hA hbd, stochasticForm_add_right hA hbd,
    stochasticForm_add_right hA hbd, hed, hde]
  linarith

end TauCeti
