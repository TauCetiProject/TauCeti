/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Fourier restriction norm spaces

Let `(Ξ, m)` be a measure space of frequencies, `h : Ξ → ℝ` a dispersion relation and
`w : Ξ → ℝ` a weight. For real `b`, Bourgain's **Fourier restriction norm space** `X^{w,b}_h` is
the space of classes of functions `F` of `(τ, ξ) ∈ ℝ × Ξ` with

`‖F‖² = ∫∫ w(ξ)² ⟨τ - h(ξ)⟩^{2b} ‖F(τ, ξ)‖² dτ dm(ξ) < ∞`,

where `⟨σ⟩ = (1 + σ²)^{1/2}`. The number `τ - h(ξ)` is the *modulation* of `(τ, ξ)`: it measures
the distance from the graph `τ = h(ξ)`, on which the space-time Fourier transforms of the free
solutions of the equation with dispersion relation `h` live. For `Ξ = ℝ`, `w = ⟨ξ⟩^s` and the Airy
relation `h(ξ) = 4π²ξ³` these are the spaces `X^{s,b}` in which the Korteweg–de Vries equation is
solved for data of low regularity; for the frequencies `λ⁻¹ℤ` of a circle of length `λ`, with
counting measure of mass `1/λ` at each point, they give the periodic spaces.

Here `F` is the space-time transform, so `X^{w,b}_h` is the weighted space
`L²(ℝ × Ξ, w(ξ)² ⟨τ - h(ξ)⟩^{2b} dτ dm(ξ))`. We define it as the `Lp` space of
`(volume.prod m).withDensity` of this weight. With values in a Hilbert space it is a Hilbert
space, by Mathlib's `MeasureTheory.L2.innerProductSpace`.

## Main definitions

* `TauCeti.fourierRestrictionWeight h w b`: the weight `w(ξ)² (1 + (τ - h(ξ))²)^b`.
* `TauCeti.fourierRestrictionMeasure m h w b`: the product measure `dτ dm` with this density.
* `TauCeti.FourierRestrictionSpace E m h w b`: the space `X^{w,b}_h` of `E`-valued classes.
* `TauCeti.FourierRestrictionSpace.shearEquiv`: for two dispersion relations `h₁` and `h₂`, the
  isometry `X^{w,b}_{h₂} ≃ₗᵢ X^{w,b}_{h₁}` given by `F ↦ F(τ + h₂(ξ) - h₁(ξ), ξ)`.
* `TauCeti.FourierRestrictionSpace.conjEquiv`: complex conjugation `F ↦ conj F(-τ, -ξ)`, a
  conjugate-linear isometry of `X^{w,b}_h` onto `X^{w',b}_{h*}`, where `h*(ξ) = -h(-ξ)` and
  `w'(ξ) = w(-ξ)`, for a measure `m` invariant under `ξ ↦ -ξ`.

The formulas for the norm, the comparison of null sets, the statements on the shear, the
reflection and translations, and the statement that moves the weight into the frequency measure
assume that `h` and `w` are measurable. The statements on the shear, the reflection and
translations, and the one that moves the weight, also assume that `m` is s-finite. Interpolation
assumes that `h`, `w₀` and `w₁` are measurable and that `F` is a.e. strongly measurable for
`dτ dm`.

## Main statements

* `TauCeti.eLpNorm_fourierRestrictionMeasure_sq`, `TauCeti.FourierRestrictionSpace.norm_sq_eq`:
  the square of the norm is `∫∫ w(ξ)² ⟨τ - h(ξ)⟩^{2b} ‖F‖² dτ dm`.
* `TauCeti.memLp_fourierRestrictionMeasure_iff`: `F` is in `X^{w,b}_h` exactly when it is
  measurable for the weighted measure and this integral is finite.
* `TauCeti.fourierRestrictionWeight_inv_neg`: the weight of `(w⁻¹, -b)` is the reciprocal of the
  weight of `(w, b)`. When `h` and `w` are measurable and `w ≠ 0` `m`-a.e., this makes
  `X^{1/w,-b}_h` the dual of `X^{w,b}_h` for a Hilbert space `E`
  (`TauCeti.FourierRestrictionSpace.dualEquiv`).
* `TauCeti.fourierRestrictionMeasure_one_zero`: for `w = 1` and `b = 0` the measure is `dτ dm`,
  whatever `h` is, so `X^{1,0}_h = L²(ℝ × Ξ)`.
* `TauCeti.absolutelyContinuous_fourierRestrictionMeasure`: if `h` and `w` are measurable and
  `w ≠ 0` almost everywhere, the measure has the same null sets as `dτ dm`, so the elements of
  `X^{w,b}_h` are classes of functions modulo `dτ dm`.
* `TauCeti.fourierRestrictionMeasure_eq_fourierRestrictionMeasure_withDensity`: the weight can be
  moved into the frequency measure, so `X^{w,b}_h` over `m` is `X^{1,b}_h` over `w² m`.
* `TauCeti.fourierRestrictionMeasure_mono`, `TauCeti.eLpNorm_fourierRestrictionMeasure_mono`: the
  norm increases with `|w|` and with `b`, so for `|w| ≤ |w'|` and `b ≤ b'` there is a natural map
  `X^{w',b'}_h → X^{w,b}_h` of norm at most one. It is injective when the two measures have the
  same null sets, for instance when `h` and `w` are measurable and `w ≠ 0` almost everywhere.
* `TauCeti.eLpNorm_fourierRestrictionMeasure_le_rpow_mul_rpow`: **interpolation**, if
  `|w| = |w₀|^{1-θ} |w₁|^θ` and `b = (1 - θ) b₀ + θ b₁` with `0 ≤ θ ≤ 1`, then
  `‖F‖_{X^{w,b}} ≤ ‖F‖_{X^{w₀,b₀}}^{1-θ} ‖F‖_{X^{w₁,b₁}}^θ`.
* `TauCeti.measurePreserving_fourierRestrictionMeasure_shear`: the shear
  `(τ, ξ) ↦ (τ + h₂(ξ) - h₁(ξ), ξ)` carries the measure of `h₁` to that of `h₂`. In particular
  `F ↦ F(τ + h(ξ), ξ)` is an isometry of `X^{w,b}_h` onto `X^{w,b}_0`.
* `TauCeti.measurePreserving_fourierRestrictionMeasure_neg`,
  `TauCeti.eLpNorm_fourierRestrictionMeasure_star_comp_neg`: complex conjugation of functions of
  `(t, x)`, which is `F ↦ conj F(-τ, -ξ)`, is an isometry from `X^{w,b}_h` to `X^{w',b}_{h*}`, where
  `h*(ξ) = -h(-ξ)` and `w'(ξ) = w(-ξ)`, if `m` is invariant under `ξ ↦ -ξ`.
* `TauCeti.eLpNorm_fourierRestrictionMeasure_comp_sub_le`: translating `F` in `τ` by `τ₀`, which
  is multiplication of the function of time by `e^{2πitτ₀}`, has norm at most
  `2^{|b|/2} ⟨τ₀⟩^{|b|}` on `X^{w,b}_h`, by Peetre's inequality.

## References

* J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and
  applications to nonlinear evolution equations*, Geom. Funct. Anal. 3 (1993), 107–156 and
  209–262.
* C. E. Kenig, G. Ponce, L. Vega, *A bilinear estimate with applications to the KdV equation*,
  J. Amer. Math. Soc. 9 (1996), 573–603, Definition 1.1.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Definition 2.7, Lemma 2.8 and the remarks after them.
* J. Ginibre, *Le problème de Cauchy pour des EDP semi-linéaires périodiques en variables
  d'espace (d'après Bourgain)*, Séminaire Bourbaki 796, Astérisque 237 (1996), (3.7)–(3.9).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ξ : Type*}

/-! ### The weight -/

/-- The weight `w(ξ)² ⟨τ - h(ξ)⟩^{2b} = w(ξ)² (1 + (τ - h(ξ))²)^b` of the Fourier restriction norm
at the point `p = (τ, ξ)`. -/
def fourierRestrictionWeight (h w : Ξ → ℝ) (b : ℝ) (p : ℝ × Ξ) : ℝ :=
  w p.2 ^ 2 * (1 + (p.1 - h p.2) ^ 2) ^ b

@[simp]
theorem fourierRestrictionWeight_apply (h w : Ξ → ℝ) (b τ : ℝ) (ξ : Ξ) :
    fourierRestrictionWeight h w b (τ, ξ) = w ξ ^ 2 * (1 + (τ - h ξ) ^ 2) ^ b :=
  (rfl)

theorem fourierRestrictionWeight_nonneg (h w : Ξ → ℝ) (b : ℝ) (p : ℝ × Ξ) :
    0 ≤ fourierRestrictionWeight h w b p :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)

theorem fourierRestrictionWeight_pos {h w : Ξ → ℝ} (b : ℝ) {p : ℝ × Ξ} (hw : w p.2 ≠ 0) :
    0 < fourierRestrictionWeight h w b p :=
  mul_pos (pow_pos (abs_pos.2 hw) 2 |>.trans_eq (sq_abs _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- The weight of `(w⁻¹, -b)` is the reciprocal of the weight of `(w, b)`, also where `w` vanishes,
since `0⁻¹ = 0`. When `h` and `w` are measurable, `w ≠ 0` `m`-almost everywhere and `E` is a
Hilbert space, it makes `X^{1/w,-b}_h` the dual of `X^{w,b}_h` under the unweighted pairing (see
`TauCeti.FourierRestrictionSpace.dualEquiv`). -/
theorem fourierRestrictionWeight_inv_neg (h w : Ξ → ℝ) (b : ℝ) :
    fourierRestrictionWeight h w⁻¹ (-b) = (fourierRestrictionWeight h w b)⁻¹ := by
  funext ⟨τ, ξ⟩
  rw [Pi.inv_apply, fourierRestrictionWeight_apply, fourierRestrictionWeight_apply, Pi.inv_apply,
    Real.rpow_neg (by positivity), inv_pow, mul_inv]

/-- The weight only sees the modulation `τ - h(ξ)`: shifting `τ` by `c(ξ)` is the same as shifting
the dispersion relation by `c`. -/
theorem fourierRestrictionWeight_add_fst (h c w : Ξ → ℝ) (b τ : ℝ) (ξ : Ξ) :
    fourierRestrictionWeight (fun ξ => h ξ + c ξ) w b (τ + c ξ, ξ) =
      fourierRestrictionWeight h w b (τ, ξ) := by
  simp only [fourierRestrictionWeight_apply, add_sub_add_right_eq_sub]

/-- The weight increases with `|w|` and with `b`. -/
theorem fourierRestrictionWeight_mono {h w w' : Ξ → ℝ} {b b' : ℝ} (hw : ∀ ξ, |w ξ| ≤ |w' ξ|)
    (hb : b ≤ b') (p : ℝ × Ξ) :
    fourierRestrictionWeight h w b p ≤ fourierRestrictionWeight h w' b' p :=
  mul_le_mul (sq_le_sq.2 (hw p.2)) (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hb)
    (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

/-- The weight is log-convex in `(|w|, b)`: if `|w| = |w₀|^{1-θ} |w₁|^θ` and
`b = (1 - θ) b₀ + θ b₁`, then the weight of `(w, b)` is the product of the powers `1 - θ` and `θ`
of the weights of `(w₀, b₀)` and `(w₁, b₁)`. -/
theorem fourierRestrictionWeight_eq_rpow_mul_rpow {h w w₀ w₁ : Ξ → ℝ} {b b₀ b₁ θ : ℝ}
    (hw : ∀ ξ, |w ξ| = |w₀ ξ| ^ (1 - θ) * |w₁ ξ| ^ θ)
    (hb : b = (1 - θ) * b₀ + θ * b₁) (p : ℝ × Ξ) :
    fourierRestrictionWeight h w b p =
      fourierRestrictionWeight h w₀ b₀ p ^ (1 - θ) * fourierRestrictionWeight h w₁ b₁ p ^ θ := by
  obtain ⟨τ, ξ⟩ := p
  have ha : 0 < 1 + (τ - h ξ) ^ 2 := by positivity
  -- Write each square `v ^ 2` as `|v| ^ 2`, then collect the powers of `|w₀ ξ|`, `|w₁ ξ|` and of
  -- `1 + (τ - h ξ) ^ 2`.
  simp only [fourierRestrictionWeight_apply]
  rw [← sq_abs (w ξ), ← sq_abs (w₀ ξ), ← sq_abs (w₁ ξ), hw ξ, hb]
  simp only [mul_pow, Real.mul_rpow, ← Real.rpow_pow_comm, ← Real.rpow_mul, Real.rpow_add ha,
    abs_nonneg, ha.le, Real.rpow_nonneg, pow_nonneg]
  ring_nf

/-- The weight at `(τ + τ₀, ξ)` is at most `2^{|b|} ⟨τ₀⟩^{2|b|}` times the weight at `(τ, ξ)`, by
Peetre's inequality. -/
theorem fourierRestrictionWeight_add_le (h w : Ξ → ℝ) (b τ₀ τ : ℝ) (ξ : Ξ) :
    fourierRestrictionWeight h w b (τ + τ₀, ξ) ≤
      2 ^ |b| * (1 + τ₀ ^ 2) ^ |b| * fourierRestrictionWeight h w b (τ, ξ) := by
  have hP := one_add_norm_add_sq_rpow_le_mul (2 * b) (τ - h ξ) τ₀
  simp only [Real.norm_eq_abs, sq_abs, abs_mul, abs_two,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hP
  rw [fourierRestrictionWeight_apply, fourierRestrictionWeight_apply, add_sub_right_comm]
  calc w ξ ^ 2 * (1 + (τ - h ξ + τ₀) ^ 2) ^ b
      ≤ w ξ ^ 2 * (2 ^ |b| * (1 + (τ - h ξ) ^ 2) ^ b * (1 + τ₀ ^ 2) ^ |b|) :=
        mul_le_mul_of_nonneg_left hP (sq_nonneg _)
    _ = _ := by ring

/-! ### The measure -/

variable [MeasurableSpace Ξ]

@[fun_prop]
theorem measurable_fourierRestrictionWeight {h w : Ξ → ℝ} (hh : Measurable h) (hw : Measurable w)
    (b : ℝ) : Measurable (fourierRestrictionWeight h w b) := by
  unfold fourierRestrictionWeight
  fun_prop

/-- The measure `w(ξ)² ⟨τ - h(ξ)⟩^{2b} dτ dm(ξ)` on `ℝ × Ξ`, whose `L²` space is the Fourier
restriction norm space `X^{w,b}_h`. -/
def fourierRestrictionMeasure (m : Measure Ξ) (h w : Ξ → ℝ) (b : ℝ) : Measure (ℝ × Ξ) :=
  (volume.prod m).withDensity fun p => ENNReal.ofReal (fourierRestrictionWeight h w b p)

theorem fourierRestrictionMeasure_def (m : Measure Ξ) (h w : Ξ → ℝ) (b : ℝ) :
    fourierRestrictionMeasure m h w b =
      (volume.prod m).withDensity fun p => ENNReal.ofReal (fourierRestrictionWeight h w b p) :=
  (rfl)

instance (m : Measure Ξ) [SFinite m] (h w : Ξ → ℝ) (b : ℝ) :
    SFinite (fourierRestrictionMeasure m h w b) := by
  rw [fourierRestrictionMeasure_def]
  infer_instance

instance (m : Measure Ξ) [SigmaFinite m] (h w : Ξ → ℝ) (b : ℝ) :
    SigmaFinite (fourierRestrictionMeasure m h w b) := by
  rw [fourierRestrictionMeasure_def]
  infer_instance

/-- For the weight `w = 1` and `b = 0` the measure is `dτ dm`, whatever the dispersion relation
is: `X^{1,0}_h` is `L²(ℝ × Ξ)`. -/
@[simp]
theorem fourierRestrictionMeasure_one_zero (m : Measure Ξ) (h : Ξ → ℝ) :
    fourierRestrictionMeasure m h 1 0 = volume.prod m := by
  simp [fourierRestrictionMeasure_def, fourierRestrictionWeight]

/-- At zero dispersion the restriction measure is the product of the Sobolev measure in
time frequency with `w² m` in space frequency. -/
theorem fourierRestrictionMeasure_zero {m : Measure Ξ} [SFinite m] {w : Ξ → ℝ}
    (hw : Measurable w) (b : ℝ) :
    fourierRestrictionMeasure m 0 w b =
      (volume.withDensity fun σ : ℝ ↦ ENNReal.ofReal ((1 + ‖σ‖ ^ 2) ^ b)).prod
        (m.withDensity fun ξ ↦ ENNReal.ofReal (w ξ ^ 2)) := by
  rw [fourierRestrictionMeasure_def, prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext ⟨σ, ξ⟩
  simp [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- The Fourier restriction measure is absolutely continuous with respect to `dτ dm`. -/
theorem fourierRestrictionMeasure_absolutelyContinuous (m : Measure Ξ) (h w : Ξ → ℝ) (b : ℝ) :
    fourierRestrictionMeasure m h w b ≪ volume.prod m :=
  withDensity_absolutelyContinuous _ _

/-- If the weight `w` vanishes only on an `m`-null set, then the Fourier restriction weight is
positive for almost every `(τ, ξ)`. -/
theorem ae_fourierRestrictionWeight_pos {m : Measure Ξ} (h : Ξ → ℝ) {w : Ξ → ℝ}
    (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) (b : ℝ) :
    ∀ᵐ p ∂(volume.prod m), 0 < fourierRestrictionWeight h w b p := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae hw0]
    with p hp
  exact fourierRestrictionWeight_pos b hp

/-- If `h` and `w` are measurable and the weight `w` vanishes only on an `m`-null set, then
`dτ dm` is absolutely continuous with respect to the Fourier restriction measure. So the two
measures have the same null sets, and the elements of `X^{w,b}_h` are classes of functions modulo
`dτ dm`. -/
theorem absolutelyContinuous_fourierRestrictionMeasure {m : Measure Ξ} {h w : Ξ → ℝ}
    (hh : Measurable h) (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) (b : ℝ) :
    volume.prod m ≪ fourierRestrictionMeasure m h w b :=
  absolutelyContinuous_withDensity_ofReal
    (measurable_fourierRestrictionWeight hh hw b).aemeasurable
    (ae_fourierRestrictionWeight_pos h hw0 b)

/-- **Moving the weight into the frequency measure.** For `m` s-finite and `h` and `w` measurable,
the Fourier restriction measure of `w` over `m` is that of the constant weight `1` over `w² m`: both
are `w(ξ)² ⟨τ - h(ξ)⟩^{2b} dτ dm(ξ)`. So `X^{w,b}_h` over `m` is `X^{1,b}_h` over `w² m`, and its
companion space of functions of time is `L²(w² m)`. -/
theorem fourierRestrictionMeasure_eq_fourierRestrictionMeasure_withDensity {m : Measure Ξ}
    [SFinite m] {h w : Ξ → ℝ} (hh : Measurable h) (hw : Measurable w) (b : ℝ) :
    fourierRestrictionMeasure m h w b =
      fourierRestrictionMeasure (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)) h 1 b := by
  rw [fourierRestrictionMeasure_def, fourierRestrictionMeasure_def,
    prod_withDensity_right (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext ⟨τ, ξ⟩
  simp [ENNReal.ofReal_mul (sq_nonneg _)]

/-- The product of `dτ` with the weighted frequency measure `w² m` is absolutely continuous with
respect to the Fourier restriction measure, whatever the zeros of `w` are. So a property of
`(τ, ξ)` that holds almost everywhere for the Fourier restriction measure holds for almost every
`(τ, ξ)` with respect to `dτ ⊗ w² m`. -/
theorem volume_prod_withDensity_absolutelyContinuous_fourierRestrictionMeasure {m : Measure Ξ}
    [SFinite m] {h w : Ξ → ℝ} (hh : Measurable h) (hw : Measurable w) (b : ℝ) :
    volume.prod (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)) ≪
      fourierRestrictionMeasure m h w b := by
  rw [fourierRestrictionMeasure_eq_fourierRestrictionMeasure_withDensity hh hw]
  exact absolutelyContinuous_fourierRestrictionMeasure hh measurable_one
    (.of_forall fun _ => one_ne_zero) b

/-- A function that is almost everywhere strongly measurable for the Fourier restriction measure is
almost everywhere strongly measurable for `dτ ⊗ w² m`
(`TauCeti.volume_prod_withDensity_absolutelyContinuous_fourierRestrictionMeasure`). -/
theorem aestronglyMeasurable_volume_prod_withDensity_of_fourierRestrictionMeasure
    {m : Measure Ξ} [SFinite m] {h w : Ξ → ℝ} {b : ℝ} {E : Type*} [TopologicalSpace E]
    (hh : Measurable h) (hw : Measurable w) {F : ℝ × Ξ → E}
    (hF : AEStronglyMeasurable F (fourierRestrictionMeasure m h w b)) :
    AEStronglyMeasurable F (volume.prod (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2))) :=
  hF.mono_ac (volume_prod_withDensity_absolutelyContinuous_fourierRestrictionMeasure hh hw b)

/-! ### The norm -/

/-- The `L²` norm for the Fourier restriction measure: its square is
`∫∫ w(ξ)² ⟨τ - h(ξ)⟩^{2b} ‖F(τ, ξ)‖² dτ dm(ξ)`. -/
theorem eLpNorm_fourierRestrictionMeasure_sq {E : Type*} [NormedAddCommGroup E] {m : Measure Ξ}
    {h w : Ξ → ℝ} (hh : Measurable h) (hw : Measurable w) (b : ℝ) {F : ℝ × Ξ → E}
    (hF : AEStronglyMeasurable F (fourierRestrictionMeasure m h w b)) :
    eLpNorm F 2 (fourierRestrictionMeasure m h w b) ^ 2 =
      ∫⁻ p, ENNReal.ofReal (fourierRestrictionWeight h w b p) * ‖F p‖ₑ ^ 2 ∂(volume.prod m) := by
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hF
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
  rw [h2, fourierRestrictionMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (measurable_fourierRestrictionWeight hh hw b).ennreal_ofReal.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]

/-- A function is in `X^{w,b}_h` exactly when it is a.e.-strongly measurable for the Fourier
restriction measure and `∫∫ w(ξ)² ⟨τ - h(ξ)⟩^{2b} ‖F(τ, ξ)‖² dτ dm(ξ)` is finite. -/
theorem memLp_fourierRestrictionMeasure_iff {E : Type*} [NormedAddCommGroup E] {m : Measure Ξ}
    {h w : Ξ → ℝ} (hh : Measurable h) (hw : Measurable w) (b : ℝ) {F : ℝ × Ξ → E} :
    MemLp F 2 (fourierRestrictionMeasure m h w b) ↔
      AEStronglyMeasurable F (fourierRestrictionMeasure m h w b) ∧
        ∫⁻ p, ENNReal.ofReal (fourierRestrictionWeight h w b p) * ‖F p‖ₑ ^ 2 ∂(volume.prod m) <
          ∞ := by
  refine ⟨fun hF => ⟨hF.aestronglyMeasurable, ?_⟩, fun ⟨hF, hlt⟩ => ?_⟩
  · rw [← eLpNorm_fourierRestrictionMeasure_sq hh hw b hF.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hF.eLpNorm_lt_top
  · rw [← eLpNorm_fourierRestrictionMeasure_sq hh hw b hF, ENNReal.pow_lt_top_iff] at hlt
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hlt.resolve_right two_ne_zero)

/-! ### Monotonicity in the weight and in `b` -/

/-- The Fourier restriction measure increases with `|w|` and with `b`. So for `|w| ≤ |w'|` and
`b ≤ b'` there is a natural linear map `X^{w',b'}_h → X^{w,b}_h` of norm at most one: see Mathlib's
`MeasureTheory.Lp.LpToLpOfMeasureLeSMul`. It need not be injective: for `w = 0` its target is
zero. -/
theorem fourierRestrictionMeasure_mono (m : Measure Ξ) (h : Ξ → ℝ) {w w' : Ξ → ℝ} {b b' : ℝ}
    (hw : ∀ ξ, |w ξ| ≤ |w' ξ|) (hb : b ≤ b') :
    fourierRestrictionMeasure m h w b ≤ fourierRestrictionMeasure m h w' b' :=
  withDensity_mono <| .of_forall fun p =>
    ENNReal.ofReal_le_ofReal (fourierRestrictionWeight_mono hw hb p)

/-- The Fourier restriction norm increases with `|w|` and with `b`. -/
theorem eLpNorm_fourierRestrictionMeasure_mono {E : Type*} [NormedAddCommGroup E]
    (m : Measure Ξ) (h : Ξ → ℝ) {w w' : Ξ → ℝ} {b b' : ℝ} (hw : ∀ ξ, |w ξ| ≤ |w' ξ|)
    (hb : b ≤ b') (F : ℝ × Ξ → E) :
    eLpNorm F 2 (fourierRestrictionMeasure m h w b) ≤
      eLpNorm F 2 (fourierRestrictionMeasure m h w' b') :=
  eLpNorm_mono_measure F (fourierRestrictionMeasure_mono m h hw hb)

/-! ### Interpolation -/

/-- **Interpolation of Fourier restriction norms.** If `|w| = |w₀|^{1-θ} |w₁|^θ` and
`b = (1 - θ) b₀ + θ b₁` with `0 ≤ θ ≤ 1`, then
`‖F‖_{X^{w,b}} ≤ ‖F‖_{X^{w₀,b₀}}^{1-θ} ‖F‖_{X^{w₁,b₁}}^θ`, for `h`, `w₀` and `w₁` measurable
and `F` a.e. strongly measurable for `dτ dm`. This is Hölder's inequality for the exponents
`1/(1 - θ)` and `1/θ`. -/
theorem eLpNorm_fourierRestrictionMeasure_le_rpow_mul_rpow {E : Type*} [NormedAddCommGroup E]
    {m : Measure Ξ} {h w w₀ w₁ : Ξ → ℝ} {b b₀ b₁ θ : ℝ} (hh : Measurable h)
    (hw₀ : Measurable w₀) (hw₁ : Measurable w₁) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hw : ∀ ξ, |w ξ| = |w₀ ξ| ^ (1 - θ) * |w₁ ξ| ^ θ) (hb : b = (1 - θ) * b₀ + θ * b₁)
    {F : ℝ × Ξ → E} (hF : AEStronglyMeasurable F (volume.prod m)) :
    eLpNorm F 2 (fourierRestrictionMeasure m h w b) ≤
      eLpNorm F 2 (fourierRestrictionMeasure m h w₀ b₀) ^ (1 - θ) *
        eLpNorm F 2 (fourierRestrictionMeasure m h w₁ b₁) ^ θ := by
  have hθ : 0 ≤ 1 - θ := sub_nonneg.2 hθ₁
  -- `F` is measurable for `dτ dm`, hence for every Fourier restriction measure.
  have hF' (w' : Ξ → ℝ) (b' : ℝ) : AEStronglyMeasurable F (fourierRestrictionMeasure m h w' b') :=
    hF.mono_ac (fourierRestrictionMeasure_absolutelyContinuous m h w' b')
  -- The measure of `w` only depends on `|w|`, which is measurable.
  set v : Ξ → ℝ := fun ξ => |w₀ ξ| ^ (1 - θ) * |w₁ ξ| ^ θ
  have hv : Measurable v := by fun_prop
  have hwv : fourierRestrictionWeight h w b = fourierRestrictionWeight h v b := by
    funext p
    simp only [fourierRestrictionWeight, ← sq_abs (w p.2), hw, v]
  have hμ : fourierRestrictionMeasure m h w b = fourierRestrictionMeasure m h v b := by
    rw [fourierRestrictionMeasure_def, fourierRestrictionMeasure_def, hwv]
  rw [hμ, ← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← ENNReal.pow_rpow_comm,
    ← ENNReal.pow_rpow_comm,
    eLpNorm_fourierRestrictionMeasure_sq hh hv b (hF' v b),
    eLpNorm_fourierRestrictionMeasure_sq hh hw₀ b₀ (hF' w₀ b₀),
    eLpNorm_fourierRestrictionMeasure_sq hh hw₁ b₁ (hF' w₁ b₁)]
  refine le_of_eq_of_le (lintegral_congr fun p => ?_) (ENNReal.lintegral_mul_norm_pow_le
    (by fun_prop) (by fun_prop) hθ hθ₀ (sub_add_cancel 1 θ))
  have hv' : ∀ ξ, |v ξ| = |w₀ ξ| ^ (1 - θ) * |w₁ ξ| ^ θ := fun ξ =>
    abs_of_nonneg (by positivity)
  have h₀ := fourierRestrictionWeight_nonneg h w₀ b₀ p
  have h₁ := fourierRestrictionWeight_nonneg h w₁ b₁ p
  rw [fourierRestrictionWeight_eq_rpow_mul_rpow hv' hb,
    ← ENNReal.ofReal_rpow_mul_ofReal_rpow h₀ h₁ hθ hθ₀,
    ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ₀ hθ₁]

/-! ### Shears: changing the dispersion relation -/

/-- **Changing the dispersion relation.** The shear `(τ, ξ) ↦ (τ + h₂(ξ) - h₁(ξ), ξ)` carries the
Fourier restriction measure of `h₁` to that of `h₂`, since it carries the modulation
`τ - h₁(ξ)` to `τ - h₂(ξ)`. -/
theorem measurePreserving_fourierRestrictionMeasure_shear {m : Measure Ξ} [SFinite m]
    {h₁ h₂ w : Ξ → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hw : Measurable w) (b : ℝ) :
    MeasurePreserving (fun p : ℝ × Ξ => (p.1 + (h₂ p.2 - h₁ p.2), p.2))
      (fourierRestrictionMeasure m h₁ w b) (fourierRestrictionMeasure m h₂ w b) := by
  have hweight : (fun p => ENNReal.ofReal (fourierRestrictionWeight h₂ w b p)) ∘
      (fun p : ℝ × Ξ => (p.1 + (h₂ p.2 - h₁ p.2), p.2)) =
        fun p => ENNReal.ofReal (fourierRestrictionWeight h₁ w b p) := by
    funext ⟨τ, ξ⟩
    have := fourierRestrictionWeight_add_fst h₁ (fun ξ => h₂ ξ - h₁ ξ) w b τ ξ
    simp only [add_sub_cancel] at this
    simp [this]
  rw [fourierRestrictionMeasure_def, fourierRestrictionMeasure_def, ← hweight]
  exact (measurePreserving_add_comp_prod volume m (hh₂.sub hh₁)).withDensity_comp
    (measurable_fourierRestrictionWeight hh₂ hw b).ennreal_ofReal.aemeasurable

/-- The Fourier restriction norm space `X^{w,b}_h`: the `L²` space of `E`-valued functions of
`(τ, ξ) ∈ ℝ × Ξ` for the measure `w(ξ)² ⟨τ - h(ξ)⟩^{2b} dτ dm(ξ)`. For a Hilbert space `E` it is a
Hilbert space. -/
abbrev FourierRestrictionSpace (E : Type*) [NormedAddCommGroup E] (m : Measure Ξ) (h w : Ξ → ℝ)
    (b : ℝ) : Type _ :=
  Lp E 2 (fourierRestrictionMeasure m h w b)

namespace FourierRestrictionSpace

/-- The square of the norm of `F ∈ X^{w,b}_h` is
`∫∫ w(ξ)² ⟨τ - h(ξ)⟩^{2b} ‖F(τ, ξ)‖² dτ dm(ξ)`. -/
theorem norm_sq_eq {E : Type*} [NormedAddCommGroup E] {m : Measure Ξ} {h w : Ξ → ℝ}
    (hh : Measurable h) (hw : Measurable w) {b : ℝ} (F : FourierRestrictionSpace E m h w b) :
    ‖F‖ ^ 2 = (∫⁻ p, ENNReal.ofReal (fourierRestrictionWeight h w b p) * ‖F p‖ₑ ^ 2
      ∂(volume.prod m)).toReal := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    eLpNorm_fourierRestrictionMeasure_sq hh hw b (Lp.aestronglyMeasurable F)]

/-- An element of `X^{w,b}_h` is a.e.-strongly measurable for the unweighted measure
`volume.prod m`, not only for the Fourier restriction measure: its representative is strongly
measurable. -/
theorem aestronglyMeasurable_volume_prod {E : Type*} [NormedAddCommGroup E] {m : Measure Ξ}
    {h w : Ξ → ℝ} {b : ℝ} (F : FourierRestrictionSpace E m h w b) :
    AEStronglyMeasurable F (volume.prod m) :=
  (Lp.stronglyMeasurable F).aestronglyMeasurable

variable (𝕜 : Type*) {E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E] {m : Measure Ξ} [SFinite m] {h₁ h₂ w : Ξ → ℝ} {b : ℝ}

/-- **Changing the dispersion relation.** For two dispersion relations `h₁` and `h₂`, the map
`F ↦ ((τ, ξ) ↦ F(τ + h₂(ξ) - h₁(ξ), ξ))` is a linear isometry of `X^{w,b}_{h₂}` onto
`X^{w,b}_{h₁}`. For `h₁ = 0` it identifies `X^{w,b}_h` with `X^{w,b}_0`, the space in which the
modulation is the time frequency itself. Its inverse is the shear in the other direction, since
the two shears compose to the identity. -/
def shearEquiv (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hw : Measurable w) :
    FourierRestrictionSpace E m h₂ w b ≃ₗᵢ[𝕜] FourierRestrictionSpace E m h₁ w b :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜
    (measurePreserving_fourierRestrictionMeasure_shear hh₁ hh₂ hw b)
    (measurePreserving_fourierRestrictionMeasure_shear hh₂ hh₁ hw b)
    (.of_forall fun p => Prod.ext (by simp only [Function.comp_apply, id_eq]; ring) rfl)

variable {𝕜}

/-- The shear isometry is precomposition with `(τ, ξ) ↦ (τ + h₂(ξ) - h₁(ξ), ξ)`. -/
theorem coeFn_shearEquiv (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hw : Measurable w)
    (F : FourierRestrictionSpace E m h₂ w b) :
    shearEquiv 𝕜 hh₁ hh₂ hw F =ᵐ[fourierRestrictionMeasure m h₁ w b]
      fun p => F (p.1 + (h₂ p.2 - h₁ p.2), p.2) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 _ _ _ F

/-- The inverse of the shear isometry is the shear in the other direction. -/
@[simp]
theorem shearEquiv_symm (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hw : Measurable w) :
    (shearEquiv (E := E) (m := m) (b := b) 𝕜 hh₁ hh₂ hw).symm = shearEquiv 𝕜 hh₂ hh₁ hw :=
  Lp.compMeasurePreservingₗᵢEquiv_symm 𝕜 _ _ _ _ _ _ (ae_eq_refl _)

end FourierRestrictionSpace

/-! ### Reflection and complex conjugation -/

/-- **Reflection.** If `m` is invariant under `ξ ↦ -ξ`, the map `(τ, ξ) ↦ (-τ, -ξ)` carries the
Fourier restriction measure of the dispersion relation `ξ ↦ -h(-ξ)` and the weight `ξ ↦ w(-ξ)` to
that of `h` and `w`. -/
theorem measurePreserving_fourierRestrictionMeasure_neg [InvolutiveNeg Ξ] [MeasurableNeg Ξ]
    {m : Measure Ξ} [SFinite m] [m.IsNegInvariant] {h w : Ξ → ℝ} (hh : Measurable h)
    (hw : Measurable w) (b : ℝ) :
    MeasurePreserving (fun p : ℝ × Ξ => (-p.1, -p.2))
      (fourierRestrictionMeasure m (fun ξ => -h (-ξ)) (fun ξ => w (-ξ)) b)
      (fourierRestrictionMeasure m h w b) := by
  have hweight : (fun p => ENNReal.ofReal (fourierRestrictionWeight h w b p)) ∘
      (fun p : ℝ × Ξ => (-p.1, -p.2)) =
        fun p => ENNReal.ofReal
          (fourierRestrictionWeight (fun ξ => -h (-ξ)) (fun ξ => w (-ξ)) b p) := by
    funext ⟨τ, ξ⟩
    simp only [Function.comp_apply, fourierRestrictionWeight_apply]
    ring_nf
  rw [fourierRestrictionMeasure_def, fourierRestrictionMeasure_def, ← hweight]
  exact ((Measure.measurePreserving_neg volume).prod
    (Measure.measurePreserving_neg m)).withDensity_comp
      (measurable_fourierRestrictionWeight hh hw b).ennreal_ofReal.aemeasurable

/-- **Complex conjugation.** If `m` is invariant under `ξ ↦ -ξ`, the map
`F ↦ ((τ, ξ) ↦ conj F(-τ, -ξ))` is an isometry from `X^{w,b}_h` to `X^{w',b}_{h*}`, where
`h*(ξ) = -h(-ξ)` and `w'(ξ) = w(-ξ)`. On the space-time side
it is complex conjugation of functions. For an odd dispersion relation such as the Airy relation
`h(ξ) = 4π²ξ³`, `h* = h`, and for an even weight such as `⟨ξ⟩^s`, `w' = w`. -/
theorem eLpNorm_fourierRestrictionMeasure_star_comp_neg [InvolutiveNeg Ξ] [MeasurableNeg Ξ]
    {E : Type*} [NormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E] {m : Measure Ξ}
    [SFinite m] [m.IsNegInvariant] {h w : Ξ → ℝ} (hh : Measurable h) (hw : Measurable w) (b : ℝ)
    {F : ℝ × Ξ → E} (hF : AEStronglyMeasurable F (fourierRestrictionMeasure m h w b)) :
    eLpNorm (fun p => star (F (-p.1, -p.2))) 2
        (fourierRestrictionMeasure m (fun ξ => -h (-ξ)) (fun ξ => w (-ξ)) b) =
      eLpNorm F 2 (fourierRestrictionMeasure m h w b) := by
  -- The function is `star (F ∘ φ)` for the reflection `φ`, by definition of `star` on functions.
  calc _ = eLpNorm (star (F ∘ fun p : ℝ × Ξ => (-p.1, -p.2))) 2
        (fourierRestrictionMeasure m (fun ξ => -h (-ξ)) (fun ξ => w (-ξ)) b) := rfl
    _ = _ := by
      rw [eLpNorm_star,
        eLpNorm_comp_measurePreserving hF (measurePreserving_fourierRestrictionMeasure_neg hh hw b)]

/-- The reflection `(τ, ξ) ↦ (-τ, -ξ)` also carries the Fourier restriction measure of `h` and `w`
to that of `ξ ↦ -h(-ξ)` and `ξ ↦ w(-ξ)`, since it is an involution. -/
private theorem measurePreserving_fourierRestrictionMeasure_neg_symm [InvolutiveNeg Ξ]
    [MeasurableNeg Ξ] {m : Measure Ξ} [SFinite m] [m.IsNegInvariant] {h w : Ξ → ℝ}
    (hh : Measurable h) (hw : Measurable w) (b : ℝ) :
    MeasurePreserving (fun p : ℝ × Ξ => (-p.1, -p.2)) (fourierRestrictionMeasure m h w b)
      (fourierRestrictionMeasure m (fun ξ => -h (-ξ)) (fun ξ => w (-ξ)) b) := by
  simpa only [neg_neg] using measurePreserving_fourierRestrictionMeasure_neg
    (h := fun ξ => -h (-ξ)) (w := fun ξ => w (-ξ)) (by fun_prop) (by fun_prop) b

namespace FourierRestrictionSpace

variable (𝕜 : Type*) {E : Type*} [NormedCommRing 𝕜] [StarRing 𝕜] [NormedAddCommGroup E]
  [StarAddMonoid E] [NormedStarGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [StarModule 𝕜 E]
  [InvolutiveNeg Ξ] [MeasurableNeg Ξ] {m : Measure Ξ} [SFinite m] [m.IsNegInvariant]
  {h w : Ξ → ℝ} {b : ℝ}

/-- **Complex conjugation.** If `m` is invariant under `ξ ↦ -ξ`, the map
`F ↦ ((τ, ξ) ↦ conj F(-τ, -ξ))` is a conjugate-linear
isometry of `X^{w,b}_h` onto `X^{w',b}_{h*}`, where `h*(ξ) = -h(-ξ)` and `w'(ξ) = w(-ξ)`. On the
space-time side it is complex conjugation of functions. It is precomposition with the reflection
`(τ, ξ) ↦ (-τ, -ξ)` followed by the pointwise `star`. -/
def conjEquiv (hh : Measurable h) (hw : Measurable w) :
    FourierRestrictionSpace E m h w b ≃ₗᵢ⋆[𝕜]
      FourierRestrictionSpace E m (fun ξ => -h (-ξ)) (fun ξ => w (-ξ)) b :=
  (Lp.compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_fourierRestrictionMeasure_neg hh hw b)
    (measurePreserving_fourierRestrictionMeasure_neg_symm hh hw b)
    (.of_forall fun p => by simp)).trans (starₗᵢ 𝕜)

variable {𝕜}

/-- Complex conjugation on `X^{w,b}_h` is `F ↦ ((τ, ξ) ↦ conj F(-τ, -ξ))`. -/
theorem coeFn_conjEquiv (hh : Measurable h) (hw : Measurable w)
    (F : FourierRestrictionSpace E m h w b) :
    conjEquiv 𝕜 hh hw F =ᵐ[fourierRestrictionMeasure m (fun ξ => -h (-ξ)) (fun ξ => w (-ξ)) b]
      fun p => star (F (-p.1, -p.2)) := by
  -- `conjEquiv` is the reflection followed by `starₗᵢ`, which is the pointwise `star`.
  rw [conjEquiv, LinearIsometryEquiv.trans_apply, starₗᵢ_apply]
  exact (Lp.coeFn_star _).trans <| .fun_comp (Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 _ _ _ F) star

/-- The inverse of complex conjugation is again `G ↦ ((τ, ξ) ↦ conj G(-τ, -ξ))`. -/
theorem coeFn_conjEquiv_symm (hh : Measurable h) (hw : Measurable w)
    (G : FourierRestrictionSpace E m (fun ξ => -h (-ξ)) (fun ξ => w (-ξ)) b) :
    (conjEquiv 𝕜 hh hw).symm G =ᵐ[fourierRestrictionMeasure m h w b]
      fun p => star (G (-p.1, -p.2)) := by
  -- The inverse is `starₗᵢ` (its own inverse) followed by the inverse reflection.
  rw [conjEquiv, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, symm_starₗᵢ,
    starₗᵢ_apply]
  exact (Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm 𝕜 _ _ _ (star G)).trans
    ((measurePreserving_fourierRestrictionMeasure_neg_symm hh hw b).quasiMeasurePreserving
      |>.ae_eq_comp (Lp.coeFn_star G))

end FourierRestrictionSpace

/-! ### Translation in the time frequency -/

/-- The square of the constant `2^{|b|/2} ⟨τ₀⟩^{|b|}` of the translation bound is the constant
`2^{|b|} ⟨τ₀⟩^{2|b|}` of Peetre's inequality for the weight. -/
private theorem ofReal_two_rpow_mul_rpow_sq (b τ₀ : ℝ) :
    ENNReal.ofReal (2 ^ (|b| / 2) * (1 + τ₀ ^ 2) ^ (|b| / 2)) ^ 2 =
      ENNReal.ofReal (2 ^ |b| * (1 + τ₀ ^ 2) ^ |b|) := by
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- **Translation in the time frequency.** Translating `F` in `τ` by `τ₀`, which is multiplication
of the function of time by `e^{2πitτ₀}`, has norm at most `2^{|b|/2} ⟨τ₀⟩^{|b|}` on `X^{w,b}_h`. -/
theorem eLpNorm_fourierRestrictionMeasure_comp_sub_le {E : Type*} [NormedAddCommGroup E]
    {m : Measure Ξ} [SFinite m] {h w : Ξ → ℝ} (hh : Measurable h) (hw : Measurable w) (b τ₀ : ℝ)
    {F : ℝ × Ξ → E} (hF : AEStronglyMeasurable F (volume.prod m)) :
    eLpNorm (fun p => F (p.1 - τ₀, p.2)) 2 (fourierRestrictionMeasure m h w b) ≤
      ENNReal.ofReal (2 ^ (|b| / 2) * (1 + τ₀ ^ 2) ^ (|b| / 2)) *
        eLpNorm F 2 (fourierRestrictionMeasure m h w b) := by
  have hT := measurePreserving_add_comp_prod volume m (g := fun _ : Ξ => τ₀) measurable_const
  have hTe : MeasurableEmbedding fun p : ℝ × Ξ => (p.1 + τ₀, p.2) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.addRight τ₀) (MeasurableEquiv.refl Ξ))
      |>.measurableEmbedding
  have hFτ := hF.comp_sub_fst τ₀
  have hac := fourierRestrictionMeasure_absolutelyContinuous m h w b
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ofReal_two_rpow_mul_rpow_sq,
    eLpNorm_fourierRestrictionMeasure_sq hh hw b (hFτ.mono_ac hac),
    eLpNorm_fourierRestrictionMeasure_sq hh hw b (hF.mono_ac hac),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hT.lintegral_comp_emb hTe]
  refine lintegral_mono fun ⟨τ, ξ⟩ => ?_
  simp only [add_sub_cancel_right]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact fourierRestrictionWeight_add_le h w b τ₀ τ ξ

end TauCeti
