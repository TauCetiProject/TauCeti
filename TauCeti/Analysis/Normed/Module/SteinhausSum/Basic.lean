/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Steinhaus moments and Rademacher bounds for families of operators

For a finite family `x : Fin n → E` in a complex normed space, the Steinhaus `p`-th moment
`TauCeti.steinhausMoment p x` is the `Lᵖ` norm of the random sum
`ω ↦ ∑ j, AddCircle.fourier 1 (ω j) • x j` over the torus `Fin n → AddCircle (1 : ℝ)`
equipped with its product Haar probability measure.

A family `S : Set (X →L[ℂ] Y)` of continuous linear operators has Rademacher `p`-bound `C`
(`TauCeti.RadBound p S C`) when `steinhausMoment p (fun j => T j (x j)) ≤ C * steinhausMoment p x`
for every finite choice of operators `T j ∈ S` and vectors `x j : X`.

Because rotating each coordinate by a unimodular complex scalar translates the torus and leaves
Haar measure invariant, every complex scalar `c` with `‖c‖ ≤ 1` is a midpoint of two unit-norm
complex numbers, giving the coordinatewise and simultaneous phase contraction principles for
`1 ≤ p` (`TauCeti.steinhausMoment_update_smul_le`, `TauCeti.steinhausMoment_smul_le`). Together
with Minkowski's inequality and continuity of `steinhausMoment`, this shows that for fixed
other coordinates the sublevel set `{z | steinhausMoment p (update y j z) ≤ C * M}` is closed
and absolutely convex, yielding preservation of `RadBound` under pointwise closed absolutely convex
hulls (`TauCeti.radBound_of_closedAbsConvexHull_image`), as well as the singleton, sum, and
composition rules.

## Main declarations

* `TauCeti.steinhausMoment`: the `Lᵖ` moment of a finite sum with independent uniform
  unit-circle phases.
* `TauCeti.steinhausMoment_mul_unit_eq`: invariance under coordinatewise unimodular scalings.
* `TauCeti.steinhausMoment_smul_le`: complex phase contraction for `1 ≤ p` and `‖c j‖ ≤ 1`.
* `TauCeti.RadBound`: finite Rademacher `p`-bound for a family of bounded complex linear maps.
* `TauCeti.radBound_singleton`: a singleton `{T}` has Rademacher `p`-bound `‖T‖₊`.
* `TauCeti.RadBound.add` and `TauCeti.RadBound.comp`: sum and composition rules for `RadBound`.
* `TauCeti.radBound_of_closedAbsConvexHull_image`: pointwise closed absolutely convex hulls
  preserve a uniform Rademacher `p`-bound for `1 ≤ p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  §5.2 and Vol. II, §8.1.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ComplexOrder

namespace TauCeti

/-- The `Lᵖ` moment of a finite sum with independent uniform unit-circle (Steinhaus) phases. -/
def steinhausMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℝ)
    {n : ℕ} (x : Fin n → E) : ℝ :=
  (eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume).toReal

/-- Finite Rademacher `p`-bound for a family of complex continuous linear maps, tested with
independent uniform unit-circle phases. -/
def RadBound (p : ℝ) {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (S : Set (X →L[ℂ] Y)) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (T : Fin n → X →L[ℂ] Y) (x : Fin n → X), (∀ j, T j ∈ S) →
    steinhausMoment p (fun j => T j (x j)) ≤ C * steinhausMoment p x

section SteinhausMoment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma volume_addCircle_one_univ :
    (volume : Measure (AddCircle (1 : ℝ))) Set.univ = 1 := by
  simp [AddCircle.measure_univ]

private lemma isProbabilityMeasure_addCircle_one :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨volume_addCircle_one_univ⟩

private lemma isProbabilityMeasure_pi_addCircle_one (n : ℕ) :
    IsProbabilityMeasure (volume : Measure (Fin n → AddCircle (1 : ℝ))) := by
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    isProbabilityMeasure_addCircle_one
  infer_instance

private lemma continuous_steinhausSum {n : ℕ} (x : Fin n → E) :
    Continuous (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) := by
  fun_prop

private lemma norm_steinhausSum_le {n : ℕ} (x : Fin n → E)
    (ω : Fin n → AddCircle (1 : ℝ)) :
    ‖∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j‖ ≤ ∑ j, ‖x j‖ := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

private lemma eLpNorm_steinhausSum_le {p : ℝ} {n : ℕ} (x : Fin n → E) :
    eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (∑ j, ‖x j‖) := by
  have : IsProbabilityMeasure (volume : Measure (Fin n → AddCircle (1 : ℝ))) :=
    isProbabilityMeasure_pi_addCircle_one n
  have h1 : eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
        ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun _ : Fin n → AddCircle (1 : ℝ) =>
        ∑ j, ‖x j‖) (ENNReal.ofReal p) volume :=
    eLpNorm_mono_eNorm (continuous_steinhausSum x).aestronglyMeasurable fun ω => by
      rw [eNorm_le_iff_norm_le]
      exact (norm_steinhausSum_le x ω).trans (le_abs_self _)
  refine h1.trans ?_
  by_cases hp0 : ENNReal.ofReal p = 0
  · simp [hp0, eLpNorm_exponent_zero aestronglyMeasurable_const]
  · rw [eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top]
    simp [measure_univ, Real.eNorm_eq_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

private lemma eLpNorm_steinhausSum_ne_top {p : ℝ} {n : ℕ} (x : Fin n → E) :
    eLpNorm (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) (ENNReal.ofReal p) volume ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eLpNorm_steinhausSum_le x)

/-- The Steinhaus moment is nonnegative. -/
theorem steinhausMoment_nonneg {p : ℝ} {n : ℕ} (x : Fin n → E) :
    0 ≤ steinhausMoment p x :=
  ENNReal.toReal_nonneg

/-- The Steinhaus moment of the zero family vanishes. -/
@[simp]
theorem steinhausMoment_zero (p : ℝ) (n : ℕ) :
    steinhausMoment p (0 : Fin n → E) = 0 := by
  simp [steinhausMoment]

/-- The Steinhaus moment is bounded above by the `ℓ¹` sum of norms. -/
theorem steinhausMoment_le_sum_norm {p : ℝ} {n : ℕ} (x : Fin n → E) :
    steinhausMoment p x ≤ ∑ j, ‖x j‖ := by
  unfold steinhausMoment
  exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun j _ => norm_nonneg _)
    (eLpNorm_steinhausSum_le x)

/-- The Steinhaus moment is positively homogeneous in the family of vectors. -/
theorem steinhausMoment_smul (p : ℝ) {n : ℕ} (c : ℂ) (x : Fin n → E) :
    steinhausMoment p (fun j => c • x j) = ‖c‖ * steinhausMoment p x := by
  let f : (Fin n → AddCircle (1 : ℝ)) → E := fun ω =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j
  have hfun : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (c • x j)) = c • f := by
    ext ω
    change ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (c • x j) = c • f ω
    dsimp only [f]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  unfold steinhausMoment
  rw [hfun, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Triangle inequality (Minkowski) for the Steinhaus moment when `1 ≤ p`. -/
theorem steinhausMoment_add_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x y : Fin n → E) :
    steinhausMoment p (x + y) ≤ steinhausMoment p x + steinhausMoment p y := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let f : (Fin n → AddCircle (1 : ℝ)) → E := fun ω =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j
  let g : (Fin n → AddCircle (1 : ℝ)) → E := fun ω =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • y j
  have hfun : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (x + y) j) = f + g := by
    ext ω
    change ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (x j + y j) = f ω + g ω
    simp [f, g, Finset.sum_add_distrib, smul_add]
  have hle : eLpNorm (f + g) (ENNReal.ofReal p) volume ≤
      eLpNorm f (ENNReal.ofReal p) volume + eLpNorm g (ENNReal.ofReal p) volume :=
    eLpNorm_add_le hp1
  unfold steinhausMoment
  rw [hfun]
  calc
    (eLpNorm (f + g) (ENNReal.ofReal p) volume).toReal
      ≤ (eLpNorm f (ENNReal.ofReal p) volume + eLpNorm g (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨eLpNorm_steinhausSum_ne_top x,
          eLpNorm_steinhausSum_ne_top y⟩) hle
    _ = (eLpNorm f (ENNReal.ofReal p) volume).toReal +
          (eLpNorm g (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_add (eLpNorm_steinhausSum_ne_top x) (eLpNorm_steinhausSum_ne_top y)

/-- Negating a family leaves its Steinhaus moment unchanged. -/
@[simp]
theorem steinhausMoment_neg (p : ℝ) {n : ℕ} (x : Fin n → E) :
    steinhausMoment p (-x) = steinhausMoment p x := by
  have h : (-x : Fin n → E) = fun j => (-1 : ℂ) • x j := by ext j; simp
  rw [h, steinhausMoment_smul, norm_neg, norm_one, one_mul]

/-- Reverse triangle inequality for the Steinhaus moment when `1 ≤ p`. -/
theorem abs_steinhausMoment_sub_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x y : Fin n → E) :
    |steinhausMoment p x - steinhausMoment p y| ≤ steinhausMoment p (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := steinhausMoment_add_le hp (x - y) y
    simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h
  · have h := steinhausMoment_add_le hp (y - x) x
    have hneg : steinhausMoment p (y - x) = steinhausMoment p (x - y) := by
      rw [← neg_sub x y, steinhausMoment_neg]
    rw [hneg] at h
    simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h

/-- Continuity of the Steinhaus moment on `Fin n → E` for `1 ≤ p`. -/
theorem continuous_steinhausMoment {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    Continuous (fun x : Fin n → E => steinhausMoment p x) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (n + 1), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 : |steinhausMoment p y - steinhausMoment p x| ≤ ∑ j : Fin n, ‖y j - x j‖ :=
    (abs_steinhausMoment_sub_le hp y x).trans (steinhausMoment_le_sum_norm (y - x))
  have h2 : ∑ j : Fin n, ‖y j - x j‖ ≤ n * (ε / (n + 1)) := by
    calc
      ∑ j : Fin n, ‖y j - x j‖ ≤ ∑ _j : Fin n, (ε / (n + 1)) :=
        Finset.sum_le_sum fun j _ => le_of_lt ((norm_le_pi_norm (y - x) j).trans_lt
          (by simpa [dist_eq_norm] using hy))
      _ = n * (ε / (n + 1)) := by simp
  have h3 : (n : ℝ) * (ε / (n + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    nlinarith
  exact (h1.trans h2).trans_lt h3

private lemma exists_fourier_one_eq {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ θ : AddCircle (1 : ℝ), AddCircle.fourier (1 : ℤ) θ = u := by
  refine ⟨((Complex.arg u / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [AddCircle.fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hexp :
      2 * Real.pi * Complex.I * (1 : ℤ) * (Complex.arg u / (2 * Real.pi) : ℝ) / (1 : ℝ) =
      (Complex.arg u : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [hexp]
  simpa [hu] using Complex.norm_mul_exp_arg_mul_I u

/-- Multiplying each coordinate by a unimodular complex number leaves the Steinhaus moment
invariant. -/
theorem steinhausMoment_mul_unit_eq (p : ℝ) {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) (x : Fin n → E) :
    steinhausMoment p (fun j => u j • x j) = steinhausMoment p x := by
  choose θ hθ using fun j => exists_fourier_one_eq (hu j)
  have hmp : MeasurePreserving (fun ω : Fin n → AddCircle (1 : ℝ) => ω + θ) volume volume :=
    measurePreserving_add_right volume θ
  have hfun : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • (u j • x j)) =
      (fun ω : Fin n → AddCircle (1 : ℝ) =>
        ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) ∘ (· + θ) := by
    ext ω
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [Pi.add_apply, ← hθ j, AddCircle.fourier_one, AddCircle.fourier_one,
      AddCircle.fourier_one, AddCircle.toCircle_add, Circle.coe_mul, smul_smul]
  unfold steinhausMoment
  rw [hfun, eLpNorm_comp_measurePreserving (continuous_steinhausSum x).aestronglyMeasurable hmp]

private lemma exists_unit_midpoint {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∃ u₁ u₂ : ℂ, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
      c = (2⁻¹ : ℂ) * u₁ + (2⁻¹ : ℂ) * u₂ := by
  let r : ℝ := ‖c‖
  let s : ℝ := Real.sqrt (1 - r ^ 2)
  let v : ℂ := if c = 0 then 1 else ((r⁻¹ : ℝ) : ℂ) * c
  have hv_norm : ‖v‖ = 1 := by
    by_cases h0 : c = 0
    · simp [v, h0]
    · simp only [v, r, h0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
  have hrv : (r : ℂ) * v = c := by
    by_cases h0 : c = 0
    · simp [r, v, h0]
    · simp only [v, h0, ↓reduceIte]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0),
        Complex.ofReal_one, one_mul]
  have hs : r ^ 2 + s ^ 2 = 1 := by
    have hnonneg : 0 ≤ 1 - r ^ 2 := by nlinarith [norm_nonneg c]
    dsimp [s]
    rw [Real.sq_sqrt hnonneg]
    ring
  have hplus : ‖(r : ℂ) + (s : ℂ) * Complex.I‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [← sq, ← sq, hs, Real.sqrt_one]
  have hminus : ‖(r : ℂ) - (s : ℂ) * Complex.I‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
      Complex.mul_im, add_zero, zero_sub, neg_mul_neg]
    rw [← sq, ← sq, hs, Real.sqrt_one]
  refine ⟨((r : ℂ) + (s : ℂ) * Complex.I) * v, ((r : ℂ) - (s : ℂ) * Complex.I) * v,
    by rw [norm_mul, hplus, hv_norm, mul_one],
    by rw [norm_mul, hminus, hv_norm, mul_one], ?_⟩
  rw [← hrv]
  ring

/-- Single-coordinate phase contraction: scaling one coordinate by a complex scalar of norm at
most `1` does not increase the Steinhaus `p`-th moment for `1 ≤ p`. -/
theorem steinhausMoment_update_smul_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → E)
    (j : Fin n) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    steinhausMoment p (Function.update x j (c • x j)) ≤ steinhausMoment p x := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hmid⟩ := exists_unit_midpoint hc
  let y₁ : Fin n → E := Function.update x j (u₁ • x j)
  let y₂ : Fin n → E := Function.update x j (u₂ • x j)
  have hdecomp : Function.update x j (c • x j) =
      (fun i => (2⁻¹ : ℂ) • y₁ i) + (fun i => (2⁻¹ : ℂ) • y₂ i) := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp only [y₁, y₂, Pi.add_apply, Function.update_self, hmid, add_smul, mul_smul]
    · simp only [y₁, y₂, Pi.add_apply, Function.update_of_ne hi, ← add_smul]
      norm_num
  have h1 : steinhausMoment p y₁ = steinhausMoment p x := by
    have hy₁ : y₁ = fun i => (Function.update (fun _ => (1 : ℂ)) j u₁ i) • x i := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [y₁]
      · simp [y₁, Function.update_of_ne hi]
    rw [hy₁, steinhausMoment_mul_unit_eq]
    intro i
    by_cases hi : i = j
    · subst hi; simp [hu₁]
    · simp [Function.update_of_ne hi]
  have h2 : steinhausMoment p y₂ = steinhausMoment p x := by
    have hy₂ : y₂ = fun i => (Function.update (fun _ => (1 : ℂ)) j u₂ i) • x i := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [y₂]
      · simp [y₂, Function.update_of_ne hi]
    rw [hy₂, steinhausMoment_mul_unit_eq]
    intro i
    by_cases hi : i = j
    · subst hi; simp [hu₂]
    · simp [Function.update_of_ne hi]
  have hnorm : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
  calc
    steinhausMoment p (Function.update x j (c • x j))
      ≤ steinhausMoment p (fun i => (2⁻¹ : ℂ) • y₁ i) +
          steinhausMoment p (fun i => (2⁻¹ : ℂ) • y₂ i) := by
        rw [hdecomp]; exact steinhausMoment_add_le hp _ _
    _ = (2 : ℝ)⁻¹ * steinhausMoment p x + (2 : ℝ)⁻¹ * steinhausMoment p x := by
        rw [steinhausMoment_smul, steinhausMoment_smul, hnorm, h1, h2]
    _ = steinhausMoment p x := by ring

/-- Complex phase contraction: scaling every coordinate by a complex scalar of norm at most `1`
does not increase the Steinhaus `p`-th moment for `1 ≤ p`. -/
theorem steinhausMoment_smul_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (c : Fin n → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ 1) (x : Fin n → E) :
    steinhausMoment p (fun j => c j • x j) ≤ steinhausMoment p x := by
  suffices ∀ k (_hk : k ≤ n),
      steinhausMoment p (fun j : Fin n => if j.val < k then c j • x j else x j) ≤
        steinhausMoment p x by
    simpa [Fin.is_lt] using this n le_rfl
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    let j : Fin n := ⟨k, hk⟩
    let prev : Fin n → E := fun i => if i.val < k then c i • x i else x i
    have hupd : (fun i : Fin n => if i.val < k + 1 then c i • x i else x i) =
        Function.update prev j (c j • prev j) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp [prev, j]
      · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        simp only [Function.update_of_ne hi, prev, Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]
    rw [hupd]
    exact (steinhausMoment_update_smul_le hp prev j (hc j)).trans (ih (Nat.le_of_succ_le hk))

end SteinhausMoment

section RadBound

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Monotonicity of `RadBound` in the set of operators and the constant. -/
theorem RadBound.mono {p : ℝ} {S₁ S₂ : Set (X →L[ℂ] Y)} {C₁ C₂ : ℝ≥0}
    (h : RadBound p S₂ C₁) (hS : S₁ ⊆ S₂) (hC : C₁ ≤ C₂) :
    RadBound p S₁ C₂ := by
  intro n T x hT
  exact (h n T x fun j => hS (hT j)).trans <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (steinhausMoment_nonneg x)

/-- A singleton family `{T}` has Rademacher `p`-bound `‖T‖₊`. -/
theorem radBound_singleton (p : ℝ) (T : X →L[ℂ] Y) :
    RadBound p {T} ‖T‖₊ := by
  intro n F x hF
  have hfun : (fun ω : Fin n → AddCircle (1 : ℝ) =>
      ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • F j (x j)) =
      fun ω => T (∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j) := by
    ext ω
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Set.mem_singleton_iff.mp (hF j)]
  let f : (Fin n → AddCircle (1 : ℝ)) → X := fun ω =>
    ∑ j, AddCircle.fourier (1 : ℤ) (ω j) • x j
  have hle : eLpNorm (fun ω => T (f ω)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ‖T‖ * eLpNorm f (ENNReal.ofReal p) volume := by
    have h1 : eLpNorm (fun ω => T (f ω)) (ENNReal.ofReal p) volume ≤
        eLpNorm (‖T‖ • f) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_eNorm (T.continuous.comp (continuous_steinhausSum x)).aestronglyMeasurable
        fun ω => by
          rw [eNorm_le_iff_norm_le]
          change ‖T (f ω)‖ ≤ ‖‖T‖ • f ω‖
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg T)]
          exact T.le_opNorm _
    rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg T)] at h1
  unfold steinhausMoment
  rw [hfun]
  have hne : ENNReal.ofReal ‖T‖ * eLpNorm f (ENNReal.ofReal p) volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (eLpNorm_steinhausSum_ne_top x)
  calc
    (eLpNorm (fun ω => T (f ω)) (ENNReal.ofReal p) volume).toReal
      ≤ (ENNReal.ofReal ‖T‖ * eLpNorm f (ENNReal.ofReal p) volume).toReal :=
        ENNReal.toReal_mono hne hle
    _ = (‖T‖₊ : ℝ) * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg T), coe_nnNorm]

/-- Sum rule (Minkowski) for Rademacher `p`-bounds when `1 ≤ p`. -/
theorem RadBound.add {p : ℝ} (hp : 1 ≤ p) {S₁ S₂ : Set (X →L[ℂ] Y)}
    {C₁ C₂ : ℝ≥0} (h₁ : RadBound p S₁ C₁) (h₂ : RadBound p S₂ C₂) :
    RadBound p {A | ∃ B₁ ∈ S₁, ∃ B₂ ∈ S₂, A = B₁ + B₂} (C₁ + C₂) := by
  intro n T x hT
  choose B₁ hB₁ B₂ hB₂ hEq using fun j => hT j
  have hsum : (fun j => T j (x j)) = (fun j => B₁ j (x j)) + (fun j => B₂ j (x j)) := by
    ext j
    simp [hEq j]
  rw [hsum]
  calc
    steinhausMoment p ((fun j => B₁ j (x j)) + (fun j => B₂ j (x j)))
      ≤ steinhausMoment p (fun j => B₁ j (x j)) + steinhausMoment p (fun j => B₂ j (x j)) :=
        steinhausMoment_add_le hp _ _
    _ ≤ C₁ * steinhausMoment p x + C₂ * steinhausMoment p x :=
        add_le_add (h₁ n B₁ x hB₁) (h₂ n B₂ x hB₂)
    _ = ((C₁ + C₂ : ℝ≥0) : ℝ) * steinhausMoment p x := by push_cast; ring

/-- Composition (product) rule for Rademacher `p`-bounds. -/
theorem RadBound.comp {p : ℝ} {S : Set (Y →L[ℂ] Z)} {T : Set (X →L[ℂ] Y)}
    {C₁ C₂ : ℝ≥0} (hS : RadBound p S C₁) (hT : RadBound p T C₂) :
    RadBound p {A | ∃ B₁ ∈ S, ∃ B₂ ∈ T, A = B₁.comp B₂} (C₁ * C₂) := by
  intro n F x hF
  choose B₁ hB₁ B₂ hB₂ hEq using fun j => hF j
  have hcomp : (fun j => F j (x j)) = fun j => B₁ j (B₂ j (x j)) := by
    ext j
    simp [hEq j]
  rw [hcomp]
  calc
    steinhausMoment p (fun j => B₁ j (B₂ j (x j)))
      ≤ C₁ * steinhausMoment p (fun j => B₂ j (x j)) :=
        hS n B₁ (fun j => B₂ j (x j)) hB₁
    _ ≤ C₁ * (C₂ * steinhausMoment p x) :=
        mul_le_mul_of_nonneg_left (hT n B₂ x hB₂) C₁.coe_nonneg
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ) * steinhausMoment p x := by push_cast; ring

private lemma absConvex_sublevel_update {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (y : Fin n → Y)
    (j : Fin n) (M : ℝ) :
    AbsConvex ℂ {z : Y | steinhausMoment p (Function.update y j z) ≤ M} := by
  refine ⟨?_, ?_⟩
  · intro c hc z hz
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set] at hz ⊢
    rcases hz with ⟨w, hw, rfl⟩
    have hupd : Function.update y j (c • w) =
        Function.update (Function.update y j w) j (c • Function.update y j w j) := by
      simp
    rw [hupd]
    exact (steinhausMoment_update_smul_le hp (Function.update y j w) j hc).trans hw
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    have ha_re : 0 ≤ a.re := (Complex.le_def.mp ha).1
    have ha_im : a.im = 0 := (Complex.le_def.mp ha).2.symm
    have hb_re : 0 ≤ b.re := (Complex.le_def.mp hb).1
    have hb_im : b.im = 0 := (Complex.le_def.mp hb).2.symm
    have hna : ‖a‖ = a.re := by
      have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (by simp [ha_im])
      conv_lhs => rw [ha_eq]
      rw [Complex.norm_real, Real.norm_of_nonneg ha_re]
    have hnb : ‖b‖ = b.re := by
      have hb_eq : b = (b.re : ℂ) := Complex.ext rfl (by simp [hb_im])
      conv_lhs => rw [hb_eq]
      rw [Complex.norm_real, Real.norm_of_nonneg hb_re]
    have hab_re : a.re + b.re = 1 := by
      have := congrArg Complex.re hab
      simpa using this
    have hdecomp : Function.update y j (a • z₁ + b • z₂) =
        (fun i => a • Function.update y j z₁ i) +
        (fun i => b • Function.update y j z₂ i) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp only [Pi.add_apply, Function.update_of_ne hi, ← add_smul, hab, one_smul]
    rw [hdecomp]
    calc
      steinhausMoment p ((fun i => a • Function.update y j z₁ i) +
          (fun i => b • Function.update y j z₂ i))
        ≤ steinhausMoment p (fun i => a • Function.update y j z₁ i) +
            steinhausMoment p (fun i => b • Function.update y j z₂ i) :=
          steinhausMoment_add_le hp _ _
      _ = a.re * steinhausMoment p (Function.update y j z₁) +
            b.re * steinhausMoment p (Function.update y j z₂) := by
          rw [steinhausMoment_smul, steinhausMoment_smul, hna, hnb]
      _ ≤ a.re * M + b.re * M := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha_re)
          (mul_le_mul_of_nonneg_left hz₂ hb_re)
      _ = M := by rw [← add_mul, hab_re, one_mul]

private lemma isClosed_sublevel_update {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (y : Fin n → Y)
    (j : Fin n) (M : ℝ) :
    IsClosed {z : Y | steinhausMoment p (Function.update y j z) ≤ M} := by
  have hcont : Continuous (fun z : Y => steinhausMoment p (Function.update y j z)) :=
    (continuous_steinhausMoment hp n).comp (continuous_pi fun i => by
      by_cases hi : i = j
      · subst hi; simpa using continuous_id'
      · simpa [Function.update_of_ne hi] using continuous_const)
  exact isClosed_le hcont continuous_const

/-- Pointwise closed absolutely convex hulls preserve a uniform finite-family phase bound
for `1 ≤ p`. -/
theorem radBound_of_closedAbsConvexHull_image {p : ℝ} (hp : 1 ≤ p)
    {S T : Set (X →L[ℂ] Y)} {C : ℝ≥0} (hS : RadBound p S C)
    (hT : ∀ A ∈ T, ∀ x : X,
      A x ∈ closedAbsConvexHull ℂ ((fun B : X →L[ℂ] Y => B x) '' S)) :
    RadBound p T C := by
  intro n A x hA
  suffices ∀ k (_hk : k ≤ n) (y : Fin n → Y),
      (∀ i : Fin n, i.val < k →
        y i ∈ closedAbsConvexHull ℂ ((fun B : X →L[ℂ] Y => B (x i)) '' S)) →
      (∀ i : Fin n, k ≤ i.val → ∃ B ∈ S, y i = B (x i)) →
      steinhausMoment p y ≤ C * steinhausMoment p x by
    exact this n le_rfl (fun j => A j (x j)) (fun j _ => hT (A j) (hA j) (x j))
      (fun j hj => absurd j.is_lt (not_lt.mpr hj))
  intro k
  induction k with
  | zero =>
    intro _ y _ hrest
    choose B hB hy using fun j => hrest j (Nat.zero_le _)
    have heq : y = fun j => B j (x j) := funext hy
    rw [heq]
    exact hS n B x hB
  | succ k ih =>
    intro hk y hhead htail
    let j : Fin n := ⟨k, hk⟩
    have hsub : ((fun B : X →L[ℂ] Y => B (x j)) '' S) ⊆
        {z : Y | steinhausMoment p (Function.update y j z) ≤ C * steinhausMoment p x} := by
      rintro _ ⟨B, hB, rfl⟩
      refine ih (Nat.le_of_succ_le hk) (Function.update y j (B (x j))) ?_ ?_
      · intro i hi
        have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hi
        rw [Function.update_of_ne hne]
        exact hhead i (Nat.lt_succ_of_lt hi)
      · intro i hi
        by_cases hEq : i = j
        · subst hEq
          exact ⟨B, hB, by simp⟩
        · rw [Function.update_of_ne hEq]
          exact htail i (Nat.succ_le_of_lt (lt_of_le_of_ne hi (fun h => hEq (Fin.ext h.symm))))
    have hmem := closedAbsConvexHull_min hsub
      (absConvex_sublevel_update hp y j (C * steinhausMoment p x))
      (isClosed_sublevel_update hp y j (C * steinhausMoment p x))
      (hhead j (Nat.lt_succ_self k))
    simpa [Function.update_eq_self] using hmem

end RadBound

end TauCeti

