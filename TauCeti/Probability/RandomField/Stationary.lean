/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.Probability.RandomField.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.Probability.RandomField.GaussianField

/-!
# Stationary random fields, variograms and stationary covariances

Let `Z : G → Ω → ℝ` be a real random field on an additive commutative group `G`. It is

* *strictly stationary* (`TauCeti.IsStrictlyStationary`) when every finite-dimensional law is
  invariant under translation;
* *second-order stationary* (`TauCeti.IsSecondOrderStationary`) when it is second order, with
  constant mean and covariance invariant under translation of both arguments; its *stationary
  covariance* is `C(h) = cov(Z h, Z 0)` (`TauCeti.stationaryCov`), so `cov(Z s, Z t) = C(s - t)`;
* *intrinsically stationary* (`TauCeti.IsIntrinsicallyStationary`) when its increments
  `Z(s + h) - Z s` are square integrable and centred with variance depending only on `h`; its
  *semivariogram* is `γ(h) = Var(Z h - Z 0) / 2` (`TauCeti.semivariogram`).

## Main results

* `TauCeti.IsStrictlyStationary.isSecondOrderStationary`: a strictly stationary second-order
  field is second-order stationary.
* `TauCeti.isStrictlyStationary_iff_of_isGaussianProcess`: for a Gaussian field the two notions
  coincide.
* `TauCeti.IsSecondOrderStationary.isIntrinsicallyStationary`: a second-order stationary field
  over a finite measure is intrinsically stationary, with `γ(h) = C(0) - C(h)`.
* `TauCeti.IsSecondOrderStationary.stationaryCov_properties`: `C(0) ≥ 0`, `C(-h) = C(h)`,
  `|C(h)| ≤ C(0)`, and `C` is positive definite, over any measure
  (`TauCeti.IsSecondOrderStationary.posSemidef_covariance`).
* `TauCeti.exists_isGaussianProcess_stationaryCov`: every real positive-definite function is the
  stationary covariance of a centred Gaussian field.

Together with `TauCeti.abs_sub_le_sqrt_of_isPositiveDefiniteSub` and
`TauCeti.uniformContinuous_of_isPositiveDefiniteSub`, this gives the continuity estimate and the
uniform continuity of stationary covariances.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Definitions 1.4
  and 1.6, Proposition 1.1 and (1.5).
* N. Cressie, *Statistics for Spatial Data*, revised edition, Wiley, 1993, (2.3.2)–(2.3.4)
  and (2.5.2).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] {Z : G → Ω → ℝ} {P : Measure Ω}

/-! ### Definitions -/

variable (Z P) in
/-- A field on an additive group is **strictly stationary** when every finite-dimensional law is
invariant under translation: for every finite `I ⊆ G` and every `h`, the law of
`(Z (t + h))_{t ∈ I}` is that of `(Z t)_{t ∈ I}`. -/
def IsStrictlyStationary : Prop :=
  ∀ (I : Finset G) (h : G),
    P.map (fun ω (t : I) ↦ Z ((t : G) + h) ω) = P.map (fun ω (t : I) ↦ Z (t : G) ω)

/-- The defining property of a strictly stationary field. -/
theorem isStrictlyStationary_iff : IsStrictlyStationary Z P ↔ ∀ (I : Finset G) (h : G),
    P.map (fun ω (t : I) ↦ Z ((t : G) + h) ω) = P.map (fun ω (t : I) ↦ Z (t : G) ω) :=
  Iff.rfl

variable (Z P) in
/-- A **second-order stationary field**: second order, with constant mean and covariance
invariant under translation of both arguments. -/
def IsSecondOrderStationary : Prop :=
  IsSecondOrderField Z P ∧ (∀ s t, P[Z s] = P[Z t]) ∧
    ∀ s t h, cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P]

/-- The defining property of a second-order stationary field. -/
theorem isSecondOrderStationary_iff : IsSecondOrderStationary Z P ↔
    IsSecondOrderField Z P ∧ (∀ s t, P[Z s] = P[Z t]) ∧
      ∀ s t h, cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P] :=
  Iff.rfl

variable (Z P) in
/-- The **stationary covariance** `C(h) = cov(Z h, Z 0)` of a field on an additive group. -/
noncomputable def stationaryCov (h : G) : ℝ :=
  cov[Z h, Z 0; P]

/-- The stationary covariance is `cov(Z h, Z 0)`. -/
theorem stationaryCov_def (h : G) : stationaryCov Z P h = cov[Z h, Z 0; P] :=
  (rfl)

variable (Z P) in
/-- An **intrinsically stationary field**: its increments `Z (s + h) - Z s` are square
integrable and centred, with variance depending only on the lag `h`. -/
def IsIntrinsicallyStationary : Prop :=
  (∀ s h, MemLp (fun ω ↦ Z (s + h) ω - Z s ω) 2 P) ∧
    (∀ s h, ∫ ω, (Z (s + h) ω - Z s ω) ∂P = 0) ∧
    ∀ s t h, Var[fun ω ↦ Z (s + h) ω - Z s ω; P] = Var[fun ω ↦ Z (t + h) ω - Z t ω; P]

/-- The defining property of an intrinsically stationary field. -/
theorem isIntrinsicallyStationary_iff : IsIntrinsicallyStationary Z P ↔
    (∀ s h, MemLp (fun ω ↦ Z (s + h) ω - Z s ω) 2 P) ∧
      (∀ s h, ∫ ω, (Z (s + h) ω - Z s ω) ∂P = 0) ∧
      ∀ s t h, Var[fun ω ↦ Z (s + h) ω - Z s ω; P] = Var[fun ω ↦ Z (t + h) ω - Z t ω; P] :=
  Iff.rfl

variable (Z P) in
/-- The **semivariogram** `γ(h) = Var(Z h - Z 0) / 2` of a field on an additive group; `2 γ` is
its variogram. -/
noncomputable def semivariogram (h : G) : ℝ :=
  Var[fun ω ↦ Z h ω - Z 0 ω; P] / 2

/-- The semivariogram is `Var(Z h - Z 0) / 2`. -/
theorem semivariogram_def (h : G) : semivariogram Z P h = Var[fun ω ↦ Z h ω - Z 0 ω; P] / 2 :=
  (rfl)

/-- The semivariogram vanishes at the origin. -/
@[simp]
theorem semivariogram_zero : semivariogram Z P 0 = 0 := by
  simp [semivariogram_def, ← Pi.zero_def, variance_zero]

/-- The stationary covariance at the origin, `cov(Z 0, Z 0)`, is nonnegative. -/
theorem stationaryCov_zero_nonneg : 0 ≤ stationaryCov Z P 0 :=
  integral_nonneg fun _ ↦ mul_self_nonneg _

/-! ### Strict stationarity -/

/-- **Strict implies second-order stationarity**: a strictly stationary second-order field is
second-order stationary. Gaetan–Guyon, p. 5. -/
theorem IsStrictlyStationary.isSecondOrderStationary (hZ : IsStrictlyStationary Z P)
    (h2 : IsSecondOrderField Z P) : IsSecondOrderStationary Z P := by
  classical
  have hm (t : G) : AEMeasurable (Z t) P := (h2.memLp t).aestronglyMeasurable.aemeasurable
  -- Means and covariances are integrals against the one- and two-dimensional laws.
  have hmean (t h : G) : P[Z (t + h)] = P[Z t] := by
    let i : ({t} : Finset G) := ⟨t, Finset.mem_singleton_self t⟩
    have h₁ := integral_map (AEMeasurable.of_eval
      (f := fun ω (s : ({t} : Finset G)) ↦ Z ((s : G) + h) ω) fun _ ↦ hm _)
      (measurable_pi_apply i).aestronglyMeasurable
    have h₀ := integral_map (AEMeasurable.of_eval
      (f := fun ω (s : ({t} : Finset G)) ↦ Z (s : G) ω) fun _ ↦ hm _)
      (measurable_pi_apply i).aestronglyMeasurable
    rw [hZ {t} h] at h₁
    exact h₁.symm.trans h₀
  refine ⟨h2, fun s t ↦ by simpa using hmean t (s - t), fun s t h ↦ ?_⟩
  let I : Finset G := {s, t}
  let i : I := ⟨s, Finset.mem_insert_self s {t}⟩
  let j : I := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩
  have h₁ := covariance_map (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable
    (AEMeasurable.of_eval (f := fun ω (u : I) ↦ Z ((u : G) + h) ω) fun _ ↦ hm _)
  have h₀ := covariance_map (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable
    (AEMeasurable.of_eval (f := fun ω (u : I) ↦ Z (u : G) ω) fun _ ↦ hm _)
  rw [hZ I h] at h₁
  exact h₁.symm.trans h₀


/-! ### Second-order stationarity -/

namespace IsSecondOrderStationary

/-- A second-order stationary field is a second-order field. -/
theorem isSecondOrderField (hZ : IsSecondOrderStationary Z P) : IsSecondOrderField Z P :=
  hZ.1

/-- A second-order stationary field has constant mean. -/
theorem integral_eq (hZ : IsSecondOrderStationary Z P) (s t : G) : P[Z s] = P[Z t] :=
  hZ.2.1 s t

/-- The covariance of a second-order stationary field is invariant under translation of both
arguments. -/
theorem covariance_add_add (hZ : IsSecondOrderStationary Z P) (s t h : G) :
    cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P] :=
  hZ.2.2 s t h

/-- The covariance of a second-order stationary field depends only on the lag:
`cov(Z s, Z t) = C(s - t)`. -/
theorem covariance_eq (hZ : IsSecondOrderStationary Z P) (s t : G) :
    cov[Z s, Z t; P] = stationaryCov Z P (s - t) := by
  simpa [stationaryCov_def] using hZ.covariance_add_add (s - t) 0 t


/-- The stationary covariance is even: `C(-h) = C(h)`. -/
theorem stationaryCov_neg (hZ : IsSecondOrderStationary Z P) (h : G) :
    stationaryCov Z P (-h) = stationaryCov Z P h := by
  rw [← zero_sub, ← hZ.covariance_eq, covariance_comm, stationaryCov_def]

/-- The covariance matrix of a second-order stationary field is positive semidefinite, over any
measure. Over an infinite measure the covariances are the `L²` inner products when the common
mean is `0`, and they all vanish otherwise (the integrand tends to the square of the mean
outside a set of finite measure, so it is not integrable). -/
theorem posSemidef_covariance (hZ : IsSecondOrderStationary Z P) :
    (Matrix.of fun s t ↦ cov[Z s, Z t; P]).PosSemidef := by
  by_cases hP : IsFiniteMeasure P
  · exact hZ.isSecondOrderField.posSemidef_covariance
  have hP' : P Set.univ = ⊤ := by simpa [isFiniteMeasure_iff, lt_top_iff_ne_top] using hP
  have hL := hZ.isSecondOrderField.memLp
  set m := P[Z 0]
  have hmean (s : G) : P[Z s] = m := hZ.integral_eq s 0
  by_cases hm : m = 0
  · have hgram : (Matrix.of fun s t ↦ cov[Z s, Z t; P]) =
        Matrix.gram ℝ fun s ↦ (hL s).toLp (Z s) := by
      ext s t
      rw [Matrix.gram_apply, L2.inner_def, Matrix.of_apply, covariance, hmean, hmean, hm]
      refine integral_congr_ae ?_
      filter_upwards [(hL s).coeFn_toLp, (hL t).coeFn_toLp] with ω hs ht
      simp [hs, ht, mul_comm]
    rw [hgram]
    exact Matrix.posSemidef_gram ℝ _
  -- Otherwise every covariance integrand is at least `m² / 4` outside a set of finite measure.
  have hzero (s t : G) : cov[Z s, Z t; P] = 0 := by
    rw [covariance, hmean, hmean]
    refine integral_undef fun hint ↦ ?_
    have hε : (‖m‖₊ / 2 : NNReal) ≠ 0 := by simpa using hm
    have h1 := (memLp_one_iff_integrable.2 hint).meas_ge_lt_top' one_ne_zero ENNReal.one_ne_top
      (ε := ((‖m‖₊ / 2) * (‖m‖₊ / 2) : NNReal)) (by simpa using hε)
    have h2 := (hL s).meas_ge_lt_top two_ne_zero ENNReal.ofNat_ne_top hε
    have h3 := (hL t).meas_ge_lt_top two_ne_zero ENNReal.ofNat_ne_top hε
    have key := ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h1, h2⟩, h3⟩)
    refine key.ne (eq_top_mono (measure_mono fun ω _ ↦ ?_) hP')
    by_contra hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_mul, NNReal.coe_div, Real.norm_eq_abs,
      abs_mul, NNReal.coe_ofNat] at hω
    obtain ⟨⟨hg, hs⟩, ht⟩ := hω
    have a1 : |m| / 2 ≤ |Z s ω - m| := by
      linarith [abs_sub_abs_le_abs_sub m (Z s ω), abs_sub_comm m (Z s ω)]
    have a2 : |m| / 2 ≤ |Z t ω - m| := by
      linarith [abs_sub_abs_le_abs_sub m (Z t ω), abs_sub_comm m (Z t ω)]
    exact hg.not_ge (mul_le_mul a1 a2 (by positivity) (abs_nonneg _))
  have h0 : (Matrix.of fun s t ↦ cov[Z s, Z t; P]) = 0 := by
    ext s t
    simp [hzero]
  rw [h0]
  exact Matrix.PosSemidef.zero

/-- The stationary covariance of a second-order stationary field is positive definite. -/
theorem isPositiveDefiniteSub_stationaryCov (hZ : IsSecondOrderStationary Z P) :
    IsPositiveDefiniteSub fun h ↦ (stationaryCov Z P h : ℂ) := by
  rw [isPositiveDefiniteSub_iff_posSemidef]
  have h := hZ.posSemidef_covariance.map_ofReal
  have heq : (Matrix.of fun s t ↦ cov[Z s, Z t; P]).map ((↑) : ℝ → ℂ) =
      fun a b ↦ (stationaryCov Z P (a - b) : ℂ) := by
    ext a b
    simp [hZ.covariance_eq]
  rwa [heq] at h

/-- The stationary covariance is bounded by its value at the origin: `|C(h)| ≤ C(0)`. -/
theorem abs_stationaryCov_le (hZ : IsSecondOrderStationary Z P) (h : G) :
    |stationaryCov Z P h| ≤ stationaryCov Z P 0 := by
  simpa using hZ.isPositiveDefiniteSub_stationaryCov.norm_apply_le_map_zero_re h

/-- **Elementary properties of a stationary covariance**: `C(0) ≥ 0`, `C(-h) = C(h)`,
`|C(h)| ≤ C(0)`, and `C` is positive definite. Gaetan–Guyon, Proposition 1.1. -/
theorem stationaryCov_properties (hZ : IsSecondOrderStationary Z P) :
    0 ≤ stationaryCov Z P 0 ∧ (∀ h, stationaryCov Z P (-h) = stationaryCov Z P h) ∧
      (∀ h, |stationaryCov Z P h| ≤ stationaryCov Z P 0) ∧
      IsPositiveDefiniteSub fun h ↦ (stationaryCov Z P h : ℂ) :=
  ⟨stationaryCov_zero_nonneg, hZ.stationaryCov_neg, hZ.abs_stationaryCov_le,
    hZ.isPositiveDefiniteSub_stationaryCov⟩

/-- Over a finite measure, the variance of an increment of a second-order stationary field is
`Var(Z (s + h) - Z s) = 2 (C(0) - C(h))`. -/
theorem variance_sub [IsFiniteMeasure P] (hZ : IsSecondOrderStationary Z P) (s h : G) :
    Var[fun ω ↦ Z (s + h) ω - Z s ω; P] = 2 * (stationaryCov Z P 0 - stationaryCov Z P h) := by
  have hL := hZ.isSecondOrderField.memLp
  rw [variance_fun_sub (hL _) (hL _), ← covariance_self (hL _).aestronglyMeasurable.aemeasurable,
    ← covariance_self (hL s).aestronglyMeasurable.aemeasurable, hZ.covariance_eq,
    hZ.covariance_eq, hZ.covariance_eq]
  simp only [sub_self, add_sub_cancel_left]
  ring

/-- **Stationary implies intrinsic**: over a finite measure, a second-order stationary field is
intrinsically stationary, with semivariogram `γ(h) = C(0) - C(h)`. Gaetan–Guyon, (1.5). -/
theorem isIntrinsicallyStationary [IsFiniteMeasure P] (hZ : IsSecondOrderStationary Z P) :
    IsIntrinsicallyStationary Z P ∧
      ∀ h, semivariogram Z P h = stationaryCov Z P 0 - stationaryCov Z P h := by
  have hL := hZ.isSecondOrderField.memLp
  refine ⟨⟨fun s h ↦ (hL _).sub (hL _), fun s h ↦ ?_,
    fun s t h ↦ by rw [hZ.variance_sub, hZ.variance_sub]⟩, fun h ↦ ?_⟩
  · rw [integral_sub ((hL _).integrable one_le_two) ((hL _).integrable one_le_two),
      hZ.integral_eq, sub_self]
  · have := hZ.variance_sub 0 h
    simp only [zero_add] at this
    rw [semivariogram_def, this]
    ring

end IsSecondOrderStationary

/-! ### Gaussian fields -/

/-- **Stationarity of Gaussian fields**: for a Gaussian field, strict and second-order
stationarity coincide. Gaetan–Guyon, p. 5. -/
theorem isStrictlyStationary_iff_of_isGaussianProcess (hZ : IsGaussianProcess Z P) :
    IsStrictlyStationary Z P ↔ IsSecondOrderStationary Z P := by
  refine ⟨fun h ↦ h.isSecondOrderStationary hZ.isSecondOrderField, fun h I k ↦ ?_⟩
  -- The finite-dimensional laws are Gaussian with the same means and covariances.
  exact map_eq_of_isGaussianProcess (AEMeasurable.of_eval fun _ ↦ hZ.aemeasurable _)
    (AEMeasurable.of_eval fun _ ↦ hZ.aemeasurable _)
    (hZ.comp_right fun t : I ↦ (t : G) + k) (hZ.comp_right fun t : I ↦ (t : G))
    (fun _ ↦ h.integral_eq _ _) fun _ _ ↦ h.covariance_add_add _ _ _

/-- **Every real positive-definite function is a stationary covariance**: for a real `C` on an
additive commutative group with `h ↦ (C h : ℂ)` positive definite, there is a probability measure
on `G → ℝ` under which the coordinate process is a centred, second-order stationary Gaussian
field with stationary covariance `C`. -/
theorem exists_isGaussianProcess_stationaryCov (C : G → ℝ)
    (hC : IsPositiveDefiniteSub fun h ↦ (C h : ℂ)) :
    ∃ P : Measure (G → ℝ), IsProbabilityMeasure P ∧
      IsGaussianProcess (fun t (ω : G → ℝ) ↦ ω t) P ∧ (∀ t, ∫ ω, ω t ∂P = 0) ∧
      IsSecondOrderStationary (fun t (ω : G → ℝ) ↦ ω t) P ∧
      stationaryCov (fun t (ω : G → ℝ) ↦ ω t) P = C := by
  -- The kernel `C (s - t)` is the real part of a positive semidefinite complex kernel.
  have hK : (Matrix.of fun s t ↦ C (s - t)).PosSemidef := by
    convert (isPositiveDefiniteSub_iff_posSemidef.1 hC).map_re using 1
    ext s t
    exact (Complex.ofReal_re (C (s - t))).symm
  obtain ⟨P, hP, hG, hmean, hcov⟩ := exists_isGaussianProcess_coord 0 _ hK
  refine ⟨P, hP, hG, hmean, ⟨hG.isSecondOrderField, fun s t ↦ ?_, fun s t h ↦ ?_⟩,
    funext fun h ↦ ?_⟩
  · simp only [hmean, Pi.zero_apply]
  · simp [hcov]
  · simp [stationaryCov_def, hcov]

end TauCeti
