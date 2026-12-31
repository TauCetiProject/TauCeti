/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.WhiteNoise.Walsh.Existence
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.Probability.Moments.Variance.SecondMoment

/-!
# Mild solutions of linear stochastic heat equations driven by space-time white noise

Let `W` be a space-time white noise on `ℝ × E` relative to a filtration `ℱ` after the time `t₀`, and
let `K t x y` be a kernel on `E`, for instance the heat kernel of `∂_t = (κ/2) ∂²_x` on the line, or
on an interval with boundary conditions. A *mild solution* of the equation

`∂_t Z = A Z + β Z ξ`, with `K` the kernel of `exp (t A)` and `ξ` the noise,

on `(t₀, t₀ + T] × D` with initial datum a random measure `Z₀` that is known at the initial time
(measurable for `ℱ 0`), is a predictable random field `Z` such that for all `r ∈ (0, T]` and `x ∈ D`
the kernel `K_r(x, ·)` is almost surely integrable for `Z₀` and almost surely

`Z(r, x) = ∫ K_r(x, y) Z₀(dy) + β ∫_(0,r) ∫_E K_(r-s)(x, y) Z(s, y) W(ds, dy)`,

the last integral being Walsh's. Times are counted from `t₀`.

This file develops what does not depend on the kernel. (For deterministic equations `u' = A u` see
`TauCeti.Semigroups.IsMildSolution`.) The set `D` consists of the points at which the equation is
asked to hold. If the noise lives on a part of `E`, as for the equation on `[0, L] ⊆ ℝ`, where `ν`
is Lebesgue measure on `[0, L]`, then `D` is that part, and the values of `Z` elsewhere play no
role.

A solution is determined by the definition only up to modification: if `(t, y) ↦ K_t(x, y)` is
measurable for every `x ∈ D` and the noise lives on `D`, replacing `Z` by a predictable field that
agrees with it almost surely at every time in `(0, T]` and every point of `D` gives another solution
(`TauCeti.IsWalshMildSolution.congr`). Existence and uniqueness of solutions are not treated here.

## Main definitions

* `TauCeti.duhamelField K r x Z`: the integrand `(s, y) ↦ 1_{s < r} K_(r-s)(x, y) Z(s, y)`.
* `TauCeti.HasSecondMomentBigO P T D w Z`: the second moments `E Z(r, x)²` are at most a constant
  times `w(r, x)` for `r ∈ (0, T]` and `x ∈ D`.
* `TauCeti.IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z`: the field `Z` is a mild solution.

## Main results

* `TauCeti.lintegral_fieldEnergy_duhamelField_le`: the mean energy of the integrand is at most
  the integral of a bound on the second moments of `Z`, which may depend on the point, against the
  squared kernel.
* `TauCeti.HasSecondMomentBigO.lintegral_fieldEnergy_duhamelField_ne_top`: the integrand has finite
  mean energy for a field in such a class, if the weighted energy of the kernel is finite.
* `TauCeti.IsWalshMildSolution.ae_fieldEnergy_lt_top`: if `ν` is s-finite, the integrand has almost
  surely finite energy.
* `TauCeti.IsWalshMildSolution.add`, `TauCeti.IsWalshMildSolution.mul_of_measurable_zero` and
  `TauCeti.IsWalshMildSolution.const_smul`: superposition, and multiplication by a nonnegative
  factor that is known at the initial time.
* `TauCeti.isWalshMildSolution_translateTime_iff`: translation in time.
* `TauCeti.isWalshMildSolution_smul_noise_iff`: a factor of the noise is a factor of the coupling.
* `TauCeti.IsWalshMildSolution.integral_eq`: the mean of a solution is the mean of the flow of its
  initial datum, if the integrand has finite mean energy.
* `TauCeti.IsWalshMildSolution.lintegral_enorm_sq_eq`: the second moment of a solution from a
  deterministic datum.
* `TauCeti.isWalshMildSolution_zero_coupling_iff`: the solutions for `β = 0`, for a measurable
  kernel.

## References

* G. Barraquand, I. Corwin, Z. Yang, *Stationary measures for integrable polymers on a strip*,
  Invent. Math. 237 (2024), arXiv:2306.05983, Definition 4.1 and (100).
* I. Corwin, H. Shen, *Open ASEP in the weakly asymmetric regime*, Comm. Pure Appl. Math. 71 (2018),
  arXiv:1610.04931, Definition 2.5.
* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986, Chapter 3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

open WhiteNoise

variable {E Ω : Type*} {K : ℝ → E → E → ℝ} {r s T : ℝ≥0} {x y : E} {ω : Ω}
  {Z Z' : ℝ≥0 → E → Ω → ℝ}

/-! ### The integrand of the Duhamel term -/

/-- The integrand `(s, y) ↦ 1_{s < r} K_(r-s)(x, y) Z(s, y)` of the stochastic convolution of the
kernel `K` with the random field `Z`, at the time `r` and the point `x`. -/
noncomputable def duhamelField (K : ℝ → E → E → ℝ) (r : ℝ≥0) (x : E) (Z : ℝ≥0 → E → Ω → ℝ) :
    ℝ≥0 → E → Ω → ℝ :=
  fun s y ω ↦ (Iio r).indicator (fun s : ℝ≥0 ↦ K (r - s) x y * Z s y ω) s

/-- The defining formula of the integrand. -/
theorem duhamelField_def (K : ℝ → E → E → ℝ) (r : ℝ≥0) (x : E) (Z : ℝ≥0 → E → Ω → ℝ) :
    duhamelField K r x Z =
      fun s y ω ↦ (Iio r).indicator (fun s : ℝ≥0 ↦ K (r - s) x y * Z s y ω) s :=
  (rfl)

/-- Before the time `r` the integrand is the kernel times the field. -/
@[simp]
theorem duhamelField_of_lt (h : s < r) : duhamelField K r x Z s y ω = K (r - s) x y * Z s y ω := by
  simp [duhamelField_def, h]

/-- From the time `r` on the integrand vanishes. -/
@[simp]
theorem duhamelField_of_le (h : r ≤ s) : duhamelField K r x Z s y ω = 0 := by
  simp [duhamelField_def, h]

/-- The integrand is additive in the field. -/
theorem duhamelField_add (K : ℝ → E → E → ℝ) (r : ℝ≥0) (x : E) (Z Z' : ℝ≥0 → E → Ω → ℝ) :
    duhamelField K r x (Z + Z') = duhamelField K r x Z + duhamelField K r x Z' := by
  ext s y ω
  rcases lt_or_ge s r with h | h <;> simp [h, mul_add]

/-- A factor that depends only on the sample point may be taken out of the integrand. -/
theorem duhamelField_mul (K : ℝ → E → E → ℝ) (r : ℝ≥0) (x : E) (c : Ω → ℝ)
    (Z : ℝ≥0 → E → Ω → ℝ) :
    duhamelField K r x (fun s y ω ↦ c ω * Z s y ω) =
      fun s y ω ↦ c ω * duhamelField K r x Z s y ω := by
  ext s y ω
  rcases lt_or_ge s r with h | h <;> simp [h, mul_left_comm]

variable [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure E}
  {ℱ : Filtration ℝ≥0 mΩ} {t₀ β : ℝ} {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ}
  {D : Set E} {Z₀ Z₀' : Ω → Measure E} {w : ℝ≥0 → E → ℝ≥0∞}

/-- The integrand is measurable for every σ-algebra on `ℝ≥0 × Ω` that makes the time measurable and
for which the field is measurable. -/
private theorem measurable_duhamelField_of_measurable_fst {m : MeasurableSpace (ℝ≥0 × Ω)}
    (hm : Measurable[m] Prod.fst)
    (hZ : Measurable[m.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦ Z p.1.1 p.2 p.1.2)
    (hK : Measurable fun p : ℝ × E ↦ K p.1 x p.2) (r : ℝ≥0) :
    Measurable[m.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ duhamelField K r x Z p.1.1 p.2 p.1.2 := by
  have hs : Measurable[m.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦ p.1.1 :=
    hm.comp measurable_fst
  exact ((hK.comp ((measurable_const.sub hs.coe_nnreal_real).prodMk measurable_snd)).mul
    hZ).indicator (hs measurableSet_Iio)

/-- The integrand is jointly measurable if the field is, for a measurable kernel. -/
theorem measurable_duhamelField (hZ : Measurable fun p : (ℝ≥0 × Ω) × E ↦ Z p.1.1 p.2 p.1.2)
    (hK : Measurable fun p : ℝ × E ↦ K p.1 x p.2) (r : ℝ≥0) :
    Measurable fun p : (ℝ≥0 × Ω) × E ↦ duhamelField K r x Z p.1.1 p.2 p.1.2 :=
  measurable_duhamelField_of_measurable_fst measurable_fst hZ hK r

/-- The integrand is predictable if the field is, for a measurable kernel. -/
theorem IsPredictableField.duhamelField (hZ : IsPredictableField ℱ Z)
    (hK : Measurable fun p : ℝ × E ↦ K p.1 x p.2) (r : ℝ≥0) :
    IsPredictableField ℱ (duhamelField K r x Z) :=
  isPredictableField_iff.2 <| measurable_duhamelField_of_measurable_fst
    ℱ.measurable_fst_predictable (isPredictableField_iff.1 hZ) hK r

/-- **The mean energy of the integrand.** If, up to the time `r`, the field and the kernel are
almost everywhere jointly measurable and the second moment of the field is at most `M s y` at almost
every point `(s, y)` of `(0, r] × E`, the mean energy of the integrand is at most
`∫_(0,r] ∫ M s y K_(r-s)(x, y)² ν(dy) ds`. The bound `M` may depend on the point and need not be
measurable. -/
theorem lintegral_fieldEnergy_duhamelField_le [SFinite P] [SFinite ν]
    (hZ : AEMeasurable (fun p : (ℝ≥0 × Ω) × E ↦ Z p.1.1 p.2 p.1.2)
      (((Probability.timeMeasure r).prod P).prod ν))
    (hK : AEMeasurable (fun z : ℝ≥0 × E ↦ K (r - z.1) x z.2)
      ((Probability.timeMeasure r).prod ν)) {M : ℝ≥0 → E → ℝ≥0∞}
    (hM : ∀ᵐ z ∂(Probability.timeMeasure r).prod ν, ∫⁻ ω, ‖Z z.1 z.2 ω‖ₑ ^ 2 ∂P ≤ M z.1 z.2) :
    ∫⁻ ω, ν.fieldEnergy (duhamelField K r x Z) r ω ∂P ≤
      ∫⁻ z, M z.1 z.2 * ‖K (r - z.1) x z.2‖ₑ ^ 2 ∂(Probability.timeMeasure r).prod ν := by
  have hZ' : AEMeasurable (fun q : Ω × ℝ≥0 × E ↦ Z q.2.1 q.2.2 q.1)
      (P.prod ((Probability.timeMeasure r).prod ν)) :=
    hZ.comp_quasiMeasurePreserving ((measurePreserving_prodRightComm _ ν P).comp
      Measure.measurePreserving_swap).quasiMeasurePreserving
  have hm : AEMeasurable (fun q : Ω × ℝ≥0 × E ↦ duhamelField K r x Z q.2.1 q.2.2 q.1)
      (P.prod ((Probability.timeMeasure r).prod ν)) :=
    (hK.comp_snd.mul hZ').indicator (measurable_snd.fst measurableSet_Iio)
  simp only [Measure.fieldEnergy_def]
  rw [lintegral_lintegral_swap (hm.eNorm.pow_const 2)]
  refine lintegral_mono_ae (hM.mono fun z hz ↦ ?_)
  rcases lt_or_ge z.1 r with h | h
  · simp only [duhamelField_of_lt h, eNorm_mul, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness), mul_comm (M z.1 z.2)]
    gcongr
  · simp [h]

/-! ### Classes of fields with bounds on the second moments -/

/-- The **second moments** of the random field `Z` are **at most a constant times the weight** `w`
on `(0, T] × D`: for some constant `C`, `E Z(r, x)² ≤ C w(r, x)` for all `r ∈ (0, T]` and `x ∈ D`,
that is, `E Z(r, x)² = O(w(r, x))` uniformly on `(0, T] × D`.
For the weight `1` this is the class of the fields with bounded second moments,
`sup E Z(r, x)² < ∞`. -/
def HasSecondMomentBigO (P : Measure Ω) (T : ℝ≥0) (D : Set E) (w : ℝ≥0 → E → ℝ≥0∞)
    (Z : ℝ≥0 → E → Ω → ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 T, ∀ x ∈ D, ∫⁻ ω, ‖Z r x ω‖ₑ ^ 2 ∂P ≤ C * w r x

omit [MeasurableSpace E] in
/-- The defining bound. -/
theorem hasSecondMomentBigO_iff : HasSecondMomentBigO P T D w Z ↔
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 T, ∀ x ∈ D, ∫⁻ ω, ‖Z r x ω‖ₑ ^ 2 ∂P ≤ C * w r x :=
  Iff.rfl

omit [MeasurableSpace E] in
/-- A bounded field has bounded second moments. -/
theorem hasSecondMomentBigO_one_of_forall_abs_le [IsFiniteMeasure P] {M : ℝ}
    (h : ∀ r ∈ Ioc 0 T, ∀ x ∈ D, ∀ᵐ ω ∂P, |Z r x ω| ≤ M) : HasSecondMomentBigO P T D 1 Z := by
  refine ⟨M.toNNReal ^ 2 * (P univ).toNNReal, fun r hr x hx ↦ ?_⟩
  calc ∫⁻ ω, ‖Z r x ω‖ₑ ^ 2 ∂P ≤ ∫⁻ _, (M.toNNReal : ℝ≥0∞) ^ 2 ∂P := by
        refine lintegral_mono_ae ((h r hr x hx).mono fun ω hω ↦ ?_)
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hω
    _ = _ := by simp

namespace HasSecondMomentBigO

omit [MeasurableSpace E] in
/-- The bound holds up to every earlier time and on every smaller set of points. -/
theorem mono (h : HasSecondMomentBigO P T D w Z) {S : ℝ≥0} (hS : S ≤ T) {D' : Set E} (hD : D' ⊆ D) :
    HasSecondMomentBigO P S D' w Z :=
  h.imp fun _ hC r hr x hx ↦ hC r (Ioc_subset_Ioc_right hS hr) x (hD hx)

omit [MeasurableSpace E] in
/-- A bound with the weight `w` gives one with every weight `w'` such that `w ≤ c w'` on
`(0, T] × D` for some constant `c`. -/
theorem mono_weight (h : HasSecondMomentBigO P T D w Z) {w' : ℝ≥0 → E → ℝ≥0∞} {c : ℝ≥0}
    (hw : ∀ r ∈ Ioc 0 T, ∀ x ∈ D, w r x ≤ c * w' r x) : HasSecondMomentBigO P T D w' Z := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C * c, fun r hr x hx ↦ (hC r hr x hx).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hw r hr x hx

omit [MeasurableSpace E] in
/-- The class only depends on the values of the field at each time and point up to null events. -/
theorem congr (h : HasSecondMomentBigO P T D w Z)
    (hZ : ∀ r ∈ Ioc 0 T, ∀ x ∈ D, Z r x =ᵐ[P] Z' r x) : HasSecondMomentBigO P T D w Z' :=
  h.imp fun _ hC r hr x hx ↦ (lintegral_congr_ae
    ((hZ r hr x hx).mono fun ω hω ↦ by simp only [hω])).symm.trans_le (hC r hr x hx)

omit [MeasurableSpace E] in
/-- Multiples of a field in the class are in the class. -/
theorem const_smul (h : HasSecondMomentBigO P T D w Z) (c : ℝ) :
    HasSecondMomentBigO P T D w (c • Z) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨‖c‖₊ ^ 2 * C, fun r hr x hx ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
  exact mul_le_mul_right (hC r hr x hx) _

omit [MeasurableSpace E] in
/-- Sums of two fields in the class are in the class. -/
theorem add (h : HasSecondMomentBigO P T D w Z) (h' : HasSecondMomentBigO P T D w Z')
    (hZ : ∀ r ∈ Ioc 0 T, ∀ x ∈ D, AEMeasurable (Z r x) P) :
    HasSecondMomentBigO P T D w (Z + Z') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨2 * (C + C'), fun r hr x hx ↦ ?_⟩
  calc ∫⁻ ω, ‖(Z + Z') r x ω‖ₑ ^ 2 ∂P
      ≤ 2 * (∫⁻ ω, ‖Z r x ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖Z' r x ω‖ₑ ^ 2 ∂P) := by
        simpa using lintegral_enorm_sub_sq_le_two_mul (μ := P) (f := Z r x) (g := -Z' r x) (h := 0)
          (by simpa using (hZ r hr x hx).eNorm.pow_const 2)
    _ ≤ 2 * (C * w r x + C' * w r x) := by
        gcongr
        exacts [hC r hr x hx, hC' r hr x hx]
    _ = _ := by push_cast; ring

/-- **The mean energy of the integrand.** Let the noise live on `D`. For a field in the class with
the weight `w`, the integrand of the stochastic convolution at `(r, x)` has finite mean energy if
`∫_(0,r] ∫ w(s, y) K_(r-s)(x, y)² ν(dy) ds < ∞`. The weight need not be measurable. -/
theorem lintegral_fieldEnergy_duhamelField_ne_top [SFinite P] [SFinite ν]
    (h : HasSecondMomentBigO P T D w Z) (hD : ∀ᵐ y ∂ν, y ∈ D)
    (hZ : AEMeasurable (fun p : (ℝ≥0 × Ω) × E ↦ Z p.1.1 p.2 p.1.2)
      (((Probability.timeMeasure r).prod P).prod ν))
    (hK : AEMeasurable (fun z : ℝ≥0 × E ↦ K (r - z.1) x z.2) ((Probability.timeMeasure r).prod ν))
    (hr : r ≤ T)
    (hfin : ∫⁻ z, w z.1 z.2 * ‖K (r - z.1) x z.2‖ₑ ^ 2 ∂(Probability.timeMeasure r).prod ν ≠ ∞) :
    ∫⁻ ω, ν.fieldEnergy (duhamelField K r x Z) r ω ∂P ≠ ∞ := by
  obtain ⟨C, hC⟩ := h
  refine ne_top_of_le_ne_top ?_ (lintegral_fieldEnergy_duhamelField_le
    (M := fun s y ↦ C * w s y) hZ hK ?_)
  · simp only [mul_assoc]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    finiteness
  · filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν r,
      Measure.quasiMeasurePreserving_snd.ae hD] with z hz hzD
    exact hC _ (Ioc_subset_Ioc_right hr hz) _ hzD

end HasSecondMomentBigO

/-! ### Mild solutions -/

/-- **Mild solutions.** The random field `Z` is a mild solution on `(t₀, t₀ + T] × D`, with times
counted from `t₀`, of the linear equation with kernel `K`, coupling `β` and initial datum the random
measure `Z₀`, driven by the space-time noise `W`: the field is predictable, the datum is known at
the initial time, and for all `r ∈ (0, T]` and `x ∈ D` the kernel `K_r(x, ·)` is almost surely
integrable for `Z₀` and almost surely
`Z(r, x) = ∫ K_r(x, y) Z₀(dy) + β ∫_(0,r) ∫_E K_(r-s)(x, y) Z(s, y) W(ds, dy)`,
where the stochastic integral is a Walsh integral.

If `ν` is s-finite, the existence of the Walsh integral implies that almost surely
`∫_(0,r) ∫_E K_(r-s)(x, y)² Z(s, y)² ν(dy) ds < ∞`, see
`TauCeti.IsWalshMildSolution.ae_fieldEnergy_lt_top`. -/
structure IsWalshMildSolution (K : ℝ → E → E → ℝ) (D : Set E) (β : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (t₀ : ℝ) (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0)
    (Z₀ : Ω → Measure E) (Z : ℝ≥0 → E → Ω → ℝ) : Prop where
  /-- The solution is a predictable random field. -/
  isPredictableField : IsPredictableField ℱ Z
  /-- The initial datum is known at the initial time. -/
  measurable_initial : Measurable[ℱ 0] Z₀
  /-- The flow of the initial datum is given by convergent integrals. -/
  ae_integrable_initial : ∀ r ∈ Ioc 0 T, ∀ x ∈ D, ∀ᵐ ω ∂P, Integrable (K r x) (Z₀ ω)
  /-- The mild equation. -/
  exists_isWalshIntegral : ∀ r ∈ Ioc 0 T, ∀ x ∈ D, ∃ I : Ω → ℝ,
    IsWalshIntegral ℱ t₀ W P r (duhamelField K r x Z) I ∧
      Z r x =ᵐ[P] fun ω ↦ (∫ y, K r x y ∂Z₀ ω) + β * I ω

/-- **Translation in time.** The mild solutions after `t₀ + c` driven by the noise translated by `c`
are the mild solutions after `t₀` driven by the original noise. -/
@[simp]
theorem isWalshMildSolution_translateTime_iff (c : ℝ) :
    IsWalshMildSolution K D β ℱ (t₀ + c) (fun φ ↦ W (translateTime ν c φ)) P T Z₀ Z ↔
      IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> refine ⟨h₁, h₂, h₃, ?_⟩ <;>
    simpa only [isWalshIntegral_translateTime_iff] using h₄

namespace IsWalshMildSolution

/-- A solution up to the time `T` is a solution up to every earlier time and on every smaller set of
points. -/
theorem mono (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z) {S : ℝ≥0} (hS : S ≤ T) {D' : Set E}
    (hD : D' ⊆ D) : IsWalshMildSolution K D' β ℱ t₀ W P S Z₀ Z where
  isPredictableField := hZ.isPredictableField
  measurable_initial := hZ.measurable_initial
  ae_integrable_initial r hr x hx :=
    hZ.ae_integrable_initial r (Ioc_subset_Ioc_right hS hr) x (hD hx)
  exists_isWalshIntegral r hr x hx :=
    hZ.exists_isWalshIntegral r (Ioc_subset_Ioc_right hS hr) x (hD hx)

/-- The integrand of the stochastic integral in the mild equation is predictable. -/
theorem isPredictableField_duhamelField (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z)
    (hr : r ∈ Ioc 0 T) (hx : x ∈ D) : IsPredictableField ℱ (duhamelField K r x Z) :=
  let ⟨_, hI, _⟩ := hZ.exists_isWalshIntegral r hr x hx
  hI.isPredictableField

/-- If `ν` is s-finite, the integrand of the stochastic integral in the mild equation has almost
surely finite energy. -/
theorem ae_fieldEnergy_lt_top [SFinite ν] (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z)
    (hr : r ∈ Ioc 0 T) (hx : x ∈ D) :
    ∀ᵐ ω ∂P, ν.fieldEnergy (duhamelField K r x Z) r ω < ∞ :=
  let ⟨_, hI, _⟩ := hZ.exists_isWalshIntegral r hr x hx
  hI.ae_fieldEnergy_lt_top

/-- The mild equation holds for every version of the Walsh integral. -/
theorem ae_eq_of_isWalshIntegral [SFinite ν] (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hr : r ∈ Ioc 0 T) (hx : x ∈ D) {I : Ω → ℝ}
    (hI : IsWalshIntegral ℱ t₀ W P r (duhamelField K r x Z) I) :
    Z r x =ᵐ[P] fun ω ↦ (∫ y, K r x y ∂Z₀ ω) + β * I ω := by
  obtain ⟨J, hJ, hZJ⟩ := hZ.exists_isWalshIntegral r hr x hx
  filter_upwards [hZJ, hJ.ae_eq hI hW] with ω h₁ h₂
  rw [h₁, h₂]

/-- **Multiples of the noise.** A solution with the coupling `β c` driven by the noise `W` is a
solution with the coupling `β` driven by the noise `c W`. For `c ≠ 0` the converse holds, see
`TauCeti.isWalshMildSolution_smul_noise_iff`. -/
theorem smul_noise {c : ℝ} (hZ : IsWalshMildSolution K D (β * c) ℱ t₀ W P T Z₀ Z) :
    IsWalshMildSolution K D β ℱ t₀ (c • W) P T Z₀ Z where
  isPredictableField := hZ.isPredictableField
  measurable_initial := hZ.measurable_initial
  ae_integrable_initial := hZ.ae_integrable_initial
  exists_isWalshIntegral r hr x hx := by
    obtain ⟨I, hI, hZI⟩ := hZ.exists_isWalshIntegral r hr x hx
    exact ⟨c • I, hI.smul_noise c, by simpa [mul_assoc] using hZI⟩

/-- **Modifications.** Suppose that `(t, y) ↦ K_t(x, y)` is measurable for every `x ∈ D` and that
the noise lives on `D`. Then a predictable field that agrees with a solution almost surely at every
time in `(0, T]` and every point of `D` is a solution. -/
theorem congr [SFinite P] [SFinite ν] (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z)
    (hK : ∀ x ∈ D, Measurable fun p : ℝ × E ↦ K p.1 x p.2) (hD : ∀ᵐ y ∂ν, y ∈ D)
    (hZ' : IsPredictableField ℱ Z') (h : ∀ r ∈ Ioc 0 T, ∀ x ∈ D, Z r x =ᵐ[P] Z' r x) :
    IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z' where
  isPredictableField := hZ'
  measurable_initial := hZ.measurable_initial
  ae_integrable_initial := hZ.ae_integrable_initial
  exists_isWalshIntegral r hr x hx := by
    obtain ⟨I, hI, hZI⟩ := hZ.exists_isWalshIntegral r hr x hx
    refine ⟨I, hI.congr (hZ'.duhamelField (hK x hx) r) ?_ .rfl, (h r hr x hx).symm.trans hZI⟩
    have hm : Measurable fun q : (ℝ≥0 × E) × Ω ↦ ((q.1.1, q.2), q.1.2) := by fun_prop
    have hset : MeasurableSet {q : (ℝ≥0 × E) × Ω | Z q.1.1 q.1.2 q.2 = Z' q.1.1 q.1.2 q.2} :=
      measurableSet_eq_fun (hZ.isPredictableField.measurable.comp hm) (hZ'.measurable.comp hm)
    -- exchange the sample point with the point of space-time
    have hae : ∀ᵐ ω ∂P, ∀ᵐ z ∂(Probability.timeMeasure r).prod ν, Z z.1 z.2 ω = Z' z.1 z.2 ω := by
      refine (Measure.ae_ae_comm hset).1 ?_
      filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν r,
        Measure.quasiMeasurePreserving_snd.ae hD] with z hz hzD
      exact h _ (Ioc_subset_Ioc_right hr.2 hz) _ hzD
    filter_upwards [hae] with ω hω
    filter_upwards [hω] with z hz
    rcases lt_or_ge z.1 r with h | h <;> simp [h, hz]

/-- **Superposition.** The sum of two solutions driven by the same noise is a solution, whose
initial datum is the sum of the initial data. -/
protected theorem add (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z)
    (hZ' : IsWalshMildSolution K D β ℱ t₀ W P T Z₀' Z') :
    IsWalshMildSolution K D β ℱ t₀ W P T (Z₀ + Z₀') (Z + Z') where
  isPredictableField := hZ.isPredictableField.add hZ'.isPredictableField
  measurable_initial := hZ.measurable_initial.add hZ'.measurable_initial
  ae_integrable_initial r hr x hx := by
    filter_upwards [hZ.ae_integrable_initial r hr x hx, hZ'.ae_integrable_initial r hr x hx]
      with ω h h'
    exact h.add_measure h'
  exists_isWalshIntegral r hr x hx := by
    obtain ⟨I, hI, hZI⟩ := hZ.exists_isWalshIntegral r hr x hx
    obtain ⟨J, hJ, hZJ⟩ := hZ'.exists_isWalshIntegral r hr x hx
    refine ⟨I + J, duhamelField_add K r x Z Z' ▸ hI.add hJ, ?_⟩
    filter_upwards [hZI, hZJ, hZ.ae_integrable_initial r hr x hx,
      hZ'.ae_integrable_initial r hr x hx] with ω h₁ h₂ h₃ h₄
    simp only [Pi.add_apply, h₁, h₂, integral_add_measure h₃ h₄]
    ring

/-- The product of a solution with a nonnegative random factor `c` known at the initial time solves
the equation for the datum multiplied by `c`, if `c` may be taken out of the stochastic
integrals. -/
private theorem mul_of_isWalshIntegral (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z)
    {c : Ω → ℝ≥0} (hc : Measurable[ℱ 0] c)
    (h : ∀ ⦃r x I⦄, IsWalshIntegral ℱ t₀ W P r (duhamelField K r x Z) I →
      IsWalshIntegral ℱ t₀ W P r (fun s y ω ↦ c ω * duhamelField K r x Z s y ω)
        fun ω ↦ c ω * I ω) :
    IsWalshMildSolution K D β ℱ t₀ W P T (fun ω ↦ c ω • Z₀ ω) (fun s y ω ↦ c ω * Z s y ω) where
  isPredictableField :=
    (IsPredictableField.of_measurable_zero hc.coe_nnreal_real).mul hZ.isPredictableField
  measurable_initial := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact hc.coe_nnreal_ennreal.mul ((Measure.measurable_coe hA).comp hZ.measurable_initial)
  ae_integrable_initial r hr x hx :=
    (hZ.ae_integrable_initial r hr x hx).mono fun ω h ↦ h.smul_measure_nnreal
  exists_isWalshIntegral r hr x hx := by
    obtain ⟨I, hI, hZI⟩ := hZ.exists_isWalshIntegral r hr x hx
    refine ⟨_, duhamelField_mul K r x (fun ω ↦ (c ω : ℝ)) Z ▸ h hI, ?_⟩
    filter_upwards [hZI] with ω hω
    simp only [hω, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    ring

/-- **Random factors.** A nonnegative factor `c` known at the initial time may multiply a solution
and its initial datum. -/
theorem mul_of_measurable_zero [SFinite ν] (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {c : Ω → ℝ≥0} (hc : Measurable[ℱ 0] c) :
    IsWalshMildSolution K D β ℱ t₀ W P T (fun ω ↦ c ω • Z₀ ω) (fun s y ω ↦ c ω * Z s y ω) :=
  hZ.mul_of_isWalshIntegral hc fun _ _ _ hI ↦ hI.mul_of_measurable_zero hW hc.coe_nnreal_real

/-- Nonnegative multiples of a solution are solutions. -/
protected theorem const_smul (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z) (c : ℝ≥0) :
    IsWalshMildSolution K D β ℱ t₀ W P T (c • Z₀) (c • Z) := by
  have h := hZ.mul_of_isWalshIntegral (c := fun _ ↦ c) measurable_const fun r x I hI ↦ by
    simpa only [Pi.smul_def, smul_eq_mul] using hI.const_smul (c : ℝ)
  simpa only [Pi.smul_def, NNReal.smul_def, smul_eq_mul] using h

/-- **The mean of a solution.** If the integrand of the stochastic integral at `(r, x)` has finite
mean energy, then `E Z(r, x)` is the mean of the flow `∫ K_r(x, y) Z₀(dy)` of the initial datum. If
one of the two sides is not integrable, neither is the other, and both means are zero by
convention. -/
theorem integral_eq [SigmaFinite ν] (hZ : IsWalshMildSolution K D β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hr : r ∈ Ioc 0 T) (hx : x ∈ D)
    (hfin : ∫⁻ ω, ν.fieldEnergy (duhamelField K r x Z) r ω ∂P ≠ ∞) :
    ∫ ω, Z r x ω ∂P = ∫ ω, ∫ y, K r x y ∂Z₀ ω ∂P := by
  have := hW.isProbabilityMeasure
  obtain ⟨I, hI, hZI⟩ := hZ.exists_isWalshIntegral r hr x hx
  have hIint : Integrable (fun ω ↦ β * I ω) P :=
    ((hI.memLp_two hW hfin).integrable one_le_two).const_mul β
  have hI₀ : ∫ ω, β * I ω ∂P = 0 := by
    rw [integral_const_mul, hI.integral_eq_zero hW hfin, mul_zero]
  rw [integral_congr_ae hZI]
  exact integral_add_of_integral_eq_zero hIint hI₀

/-- **The second moment of a solution.** Let the initial datum be a deterministic measure `μ₀`. If
the integrand of the stochastic integral at `(r, x)` has finite mean energy, then `E Z(r, x)²` is
the square of the flow of the initial datum plus `β²` times that mean energy. -/
theorem lintegral_enorm_sq_eq [SigmaFinite ν] {μ₀ : Measure E}
    (hZ : IsWalshMildSolution K D β ℱ t₀ W P T (fun _ ↦ μ₀) Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hr : r ∈ Ioc 0 T) (hx : x ∈ D)
    (hfin : ∫⁻ ω, ν.fieldEnergy (duhamelField K r x Z) r ω ∂P ≠ ∞) :
    ∫⁻ ω, ‖Z r x ω‖ₑ ^ 2 ∂P = ‖∫ y, K r x y ∂μ₀‖ₑ ^ 2 +
      ‖β‖ₑ ^ 2 * ∫⁻ ω, ν.fieldEnergy (duhamelField K r x Z) r ω ∂P := by
  have := hW.isProbabilityMeasure
  obtain ⟨I, hI, hZI⟩ := hZ.exists_isWalshIntegral r hr x hx
  have hmean : ∫ ω, Z r x ω ∂P = ∫ y, K r x y ∂μ₀ := by
    simpa using hZ.integral_eq hW hr hx hfin
  rw [lintegral_eNorm_sq_eq_evariance_add, evariance, hmean, add_comm, ← hI.lintegral_enorm_sq hW
    hfin, ← lintegral_const_mul' _ _ (by finiteness)]
  congr 1
  exact lintegral_congr_ae (hZI.mono fun ω hω ↦ by simp [hω, mul_pow])

end IsWalshMildSolution

/-- **Multiples of the noise.** For `c ≠ 0` the solutions with the coupling `β` driven by the noise
`c W` are the solutions with the coupling `β c` driven by the noise `W`. -/
theorem isWalshMildSolution_smul_noise_iff {c : ℝ} (hc : c ≠ 0) :
    IsWalshMildSolution K D β ℱ t₀ (c • W) P T Z₀ Z ↔
      IsWalshMildSolution K D (β * c) ℱ t₀ W P T Z₀ Z := by
  refine ⟨fun h ↦ ?_, .smul_noise⟩
  have h' : IsWalshMildSolution K D (β * c * c⁻¹) ℱ t₀ (c • W) P T Z₀ Z := by
    rwa [mul_inv_cancel_right₀ hc]
  simpa [smul_smul, inv_mul_cancel₀ hc] using h'.smul_noise

/-- **Zero coupling.** Let `(t, y) ↦ K_t(x, y)` be measurable for every `x ∈ D`. For `β = 0` a field
is a solution exactly when it is predictable, the initial datum is known at the initial time, and at
every time in `(0, T]` and every point of `D` the integral defining the flow of the initial datum
converges almost surely, the integrand of the stochastic integral has almost surely finite energy,
and the field is almost surely equal to the flow. -/
theorem isWalshMildSolution_zero_coupling_iff [SigmaFinite ν] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hK : ∀ x ∈ D, Measurable fun p : ℝ × E ↦ K p.1 x p.2) :
    IsWalshMildSolution K D 0 ℱ t₀ W P T Z₀ Z ↔ IsPredictableField ℱ Z ∧ Measurable[ℱ 0] Z₀ ∧
      ∀ r ∈ Ioc 0 T, ∀ x ∈ D, (∀ᵐ ω ∂P, Integrable (K r x) (Z₀ ω)) ∧
        (∀ᵐ ω ∂P, ν.fieldEnergy (duhamelField K r x Z) r ω < ∞) ∧
          Z r x =ᵐ[P] fun ω ↦ ∫ y, K r x y ∂Z₀ ω := by
  refine ⟨fun h ↦ ⟨h.isPredictableField, h.measurable_initial, fun r hr x hx ↦
    ⟨h.ae_integrable_initial r hr x hx, h.ae_fieldEnergy_lt_top hr hx, ?_⟩⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun r hr x hx ↦ (h₃ r hr x hx).1, fun r hr x hx ↦ ?_⟩⟩
  · obtain ⟨I, -, hI⟩ := h.exists_isWalshIntegral r hr x hx
    simpa using hI
  · obtain ⟨I, -, hI⟩ := exists_isWalshIntegral hW (h₁.duhamelField (hK x hx) r) (h₃ r hr x hx).2.1
    exact ⟨I, hI, by simpa using (h₃ r hr x hx).2.2⟩

end TauCeti
