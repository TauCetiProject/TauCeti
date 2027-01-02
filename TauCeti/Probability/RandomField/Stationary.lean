/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Analysis.PositiveDefinite.Inner
public import TauCeti.Probability.RandomField.Basic
public import TauCeti.Probability.RandomField.CanonicalDist
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Analysis.PositiveDefinite.RealValued
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.MeasureTheory.Order.Lattice
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.RandomField.GaussianField.Basic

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

* `TauCeti.IsStrictlyStationary.identDistrib`: almost everywhere measurable coordinates of a
  strictly stationary field are identically distributed.
* `TauCeti.IsStrictlyStationary.comp`: `φ (Z t)` is strictly stationary for a measurable `φ`.
* `TauCeti.isStrictlyStationary_iff_map_add`: under a finite measure, a field with an almost
  everywhere measurable path map is strictly stationary exactly when its path law is invariant
  under translation.
* `TauCeti.IsStrictlyStationary.isSecondOrderStationary`: a strictly stationary second-order
  field is second-order stationary.
* `TauCeti.IsStrictlyStationary.integral_comp_add`: under a strictly stationary field, the
  integral of a strongly measurable function of a finite-dimensional marginal, with values in a
  real normed space, is translation invariant;
  in particular so is the expected maximum over a finite set
  (`TauCeti.IsStrictlyStationary.integral_sup'_add`).
* `TauCeti.isStrictlyStationary_iff_of_isGaussianProcess`: for a Gaussian field the two notions
  coincide.
* `TauCeti.IsIntrinsicallyStationary.variance_sub`: the increments of an intrinsically stationary
  field have variance `Var(Z (s + h) - Z s) = 2 γ(h)`; equivalently, `Var(Z s - Z t) = 2 γ(s - t)`
  (`TauCeti.IsIntrinsicallyStationary.variance_sub'`).
* `TauCeti.semivariogram_nonneg`: `γ(h) ≥ 0`.
* `TauCeti.IsIntrinsicallyStationary.integral_sub_mul_sub`: the product of two increments with a
  common end point has mean `E (Z s - Z t) (Z s - Z u) = γ(s - t) + γ(s - u) - γ(u - t)`.
* `TauCeti.IsIntrinsicallyStationary.canonicalDist_add_add`: the canonical distance of an
  intrinsically stationary field is translation invariant, `d(s + h, t + h) = d(s, t)`.
* `TauCeti.IsSecondOrderStationary.sub_const`: over a probability measure, subtracting a
  constant preserves second-order stationarity.
* `TauCeti.IsSecondOrderStationary.variance_eq`: a second-order stationary field has constant
  variance `C(0)`.
* `TauCeti.IsSecondOrderStationary.isIntrinsicallyStationary`: a second-order stationary field
  over a finite measure is intrinsically stationary, with `γ(h) = C(0) - C(h)`.
* `TauCeti.IsSecondOrderStationary.integral_sq_sub`: over a finite measure, the increments have
  mean square `E (Z x - Z y)² = 2 (C(0) - C(x - y))`; the canonical distance is translation
  invariant (`TauCeti.IsSecondOrderStationary.canonicalDist_add_add`).
* `TauCeti.IsSecondOrderStationary.stationaryCov_properties`: `C(0) ≥ 0`, `C(-h) = C(h)`,
  `|C(h)| ≤ C(0)`, and `C` is positive definite, over any measure
  (`TauCeti.IsSecondOrderStationary.posSemidef_covariance`).
* `TauCeti.exists_isGaussianProcess_stationaryCov`: every real positive-definite function is the
  stationary covariance of a centred Gaussian field.

Together with `TauCeti.abs_sub_le_sqrt_of_isPositiveDefiniteSub` and
`TauCeti.uniformContinuous_of_isPositiveDefiniteSub`, this gives the continuity estimate and the
uniform continuity of stationary covariances that are continuous at `0`.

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

namespace IsIntrinsicallyStationary

/-- The increments of an intrinsically stationary field are square integrable. -/
theorem memLp_sub (hZ : IsIntrinsicallyStationary Z P) (s h : G) :
    MemLp (fun ω ↦ Z (s + h) ω - Z s ω) 2 P :=
  hZ.1 s h

/-- The increments of an intrinsically stationary field are centred. -/
theorem integral_sub_eq_zero (hZ : IsIntrinsicallyStationary Z P) (s h : G) :
    ∫ ω, (Z (s + h) ω - Z s ω) ∂P = 0 :=
  hZ.2.1 s h

/-- The variance of an increment of an intrinsically stationary field depends only on the
lag. -/
theorem variance_sub_eq (hZ : IsIntrinsicallyStationary Z P) (s t h : G) :
    Var[fun ω ↦ Z (s + h) ω - Z s ω; P] = Var[fun ω ↦ Z (t + h) ω - Z t ω; P] :=
  hZ.2.2 s t h

/-- The variance of an increment of an intrinsically stationary field is twice the
semivariogram: `Var(Z (s + h) - Z s) = 2 γ(h)`. -/
theorem variance_sub (hZ : IsIntrinsicallyStationary Z P) (s h : G) :
    Var[fun ω ↦ Z (s + h) ω - Z s ω; P] = 2 * semivariogram Z P h := by
  rw [hZ.variance_sub_eq s 0 h, zero_add, semivariogram_def]
  ring

/-- Every increment `Z s - Z t` of an intrinsically stationary field is square integrable. -/
theorem memLp_sub' (hZ : IsIntrinsicallyStationary Z P) (s t : G) :
    MemLp (fun ω ↦ Z s ω - Z t ω) 2 P := by
  simpa only [add_sub_cancel] using hZ.memLp_sub t (s - t)

/-- Every increment `Z s - Z t` of an intrinsically stationary field is centred. -/
theorem integral_sub_eq_zero' (hZ : IsIntrinsicallyStationary Z P) (s t : G) :
    ∫ ω, (Z s ω - Z t ω) ∂P = 0 := by
  simpa only [add_sub_cancel] using hZ.integral_sub_eq_zero t (s - t)

/-- The increments of an intrinsically stationary field have variance
`Var(Z s - Z t) = 2 γ(s - t)`. -/
theorem variance_sub' (hZ : IsIntrinsicallyStationary Z P) (s t : G) :
    Var[fun ω ↦ Z s ω - Z t ω; P] = 2 * semivariogram Z P (s - t) := by
  simpa only [add_sub_cancel] using hZ.variance_sub t (s - t)

/-- The product of two increments with a common end point of an intrinsically stationary field is
integrable. -/
theorem integrable_sub_mul_sub (hZ : IsIntrinsicallyStationary Z P) (s t u : G) :
    Integrable (fun ω ↦ (Z s ω - Z t ω) * (Z s ω - Z u ω)) P :=
  (hZ.memLp_sub' s t).integrable_mul (hZ.memLp_sub' s u)

/-- The second moment of an increment of an intrinsically stationary field is twice the
semivariogram: `E (Z s - Z t)² = 2 γ(s - t)`. -/
theorem integral_sq_sub (hZ : IsIntrinsicallyStationary Z P) (s t : G) :
    ∫ ω, (Z s ω - Z t ω) ^ 2 ∂P = 2 * semivariogram Z P (s - t) := by
  rw [← hZ.variance_sub', variance_of_integral_eq_zero
    (hZ.memLp_sub' s t).aestronglyMeasurable.aemeasurable (hZ.integral_sub_eq_zero' s t)]

/-- The canonical distance of an intrinsically stationary field is invariant under translation:
`d(s + h, t + h) = d(s, t)`. -/
theorem canonicalDist_add_add (hZ : IsIntrinsicallyStationary Z P) (s t h : G) :
    canonicalDist Z P (s + h) (t + h) = canonicalDist Z P s t := by
  simp only [canonicalDist_def, hZ.integral_sq_sub, add_sub_add_right_eq_sub]

/-- **Polarization**: for an intrinsically stationary field with semivariogram `γ`, the product of
the increments `Z s - Z t` and `Z s - Z u` has mean `γ(s - t) + γ(s - u) - γ(u - t)`. -/
theorem integral_sub_mul_sub (hZ : IsIntrinsicallyStationary Z P) (s t u : G) :
    ∫ ω, (Z s ω - Z t ω) * (Z s ω - Z u ω) ∂P =
      semivariogram Z P (s - t) + semivariogram Z P (s - u) - semivariogram Z P (u - t) := by
  have hsq (a b : G) : Integrable (fun ω ↦ (Z a ω - Z b ω) ^ 2) P := by
    simpa only [← sq] using hZ.integrable_sub_mul_sub a b b
  have hadd : Integrable (fun ω ↦ (Z s ω - Z t ω) ^ 2 + (Z s ω - Z u ω) ^ 2) P :=
    (hsq s t).add (hsq s u)
  -- The product is a combination of three squared increments.
  have hpol (ω : Ω) : (Z s ω - Z t ω) * (Z s ω - Z u ω) =
      ((Z s ω - Z t ω) ^ 2 + (Z s ω - Z u ω) ^ 2 - (Z u ω - Z t ω) ^ 2) / 2 := by
    ring
  simp only [hpol]
  rw [integral_div, integral_sub hadd (hsq u t), integral_add (hsq s t) (hsq s u),
    hZ.integral_sq_sub, hZ.integral_sq_sub, hZ.integral_sq_sub]
  ring

end IsIntrinsicallyStationary

/-- The semivariogram vanishes at the origin. -/
@[simp]
theorem semivariogram_zero : semivariogram Z P 0 = 0 := by
  simp [semivariogram_def, ← Pi.zero_def, variance_zero]

/-- The semivariogram is nonnegative. -/
theorem semivariogram_nonneg (h : G) : 0 ≤ semivariogram Z P h := by
  rw [semivariogram_def]
  exact div_nonneg (variance_nonneg _ _) zero_le_two

/-- The stationary covariance at the origin, `cov(Z 0, Z 0)`, is nonnegative. -/
theorem stationaryCov_zero_nonneg : 0 ≤ stationaryCov Z P 0 := by
  rw [stationaryCov_def, covariance]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-! ### Strict stationarity -/

/-- Two almost everywhere measurable coordinates of a strictly stationary field are identically
distributed. -/
theorem IsStrictlyStationary.identDistrib (hZ : IsStrictlyStationary Z P) {s t : G}
    (hs : AEMeasurable (Z s) P) (ht : AEMeasurable (Z t) P) : IdentDistrib (Z s) (Z t) P P := by
  let i : ({s} : Finset G) := ⟨s, Finset.mem_singleton_self s⟩
  -- The marginals on `{s}` and on its translate `{t}`.
  have hlaw : IdentDistrib (fun ω (u : ({s} : Finset G)) ↦ Z (u : G) ω)
      (fun ω (u : ({s} : Finset G)) ↦ Z ((u : G) + (t - s)) ω) P P :=
    ⟨AEMeasurable.of_eval fun u ↦ by rwa [Finset.mem_singleton.1 u.property],
      AEMeasurable.of_eval fun u ↦ by rwa [Finset.mem_singleton.1 u.property, add_sub_cancel],
      (isStrictlyStationary_iff.1 hZ {s} (t - s)).symm⟩
  simpa [i, Function.comp_def] using hlaw.comp (measurable_pi_apply i)

/-- A measurable function `φ` applied to each coordinate of a strictly stationary field with
almost everywhere measurable coordinates gives a strictly stationary field. -/
theorem IsStrictlyStationary.comp (hZ : IsStrictlyStationary Z P)
    (hm : ∀ t, AEMeasurable (Z t) P) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsStrictlyStationary (fun t ω ↦ φ (Z t ω)) P := by
  refine isStrictlyStationary_iff.2 fun I h ↦ ?_
  have hlaw : IdentDistrib (fun ω (t : I) ↦ Z ((t : G) + h) ω) (fun ω (t : I) ↦ Z (t : G) ω) P P :=
    ⟨AEMeasurable.of_eval fun _ ↦ hm _, AEMeasurable.of_eval fun _ ↦ hm _,
      isStrictlyStationary_iff.1 hZ I h⟩
  exact (hlaw.comp (u := fun (f : I → ℝ) t ↦ φ (f t))
    (Measurable.of_eval fun t ↦ hφ.comp (measurable_pi_apply t))).map_eq

/-- Under a finite measure, a field with an almost everywhere measurable path map is strictly
stationary if and only if every translation preserves its law on the product σ-algebra. -/
theorem isStrictlyStationary_iff_map_add [IsFiniteMeasure P]
    (hZ : AEMeasurable (fun ω t ↦ Z t ω) P) :
    IsStrictlyStationary Z P ↔
      ∀ h, P.map (fun ω t ↦ Z (t + h) ω) = P.map (fun ω t ↦ Z t ω) := by
  rw [isStrictlyStationary_iff, forall_comm]
  refine forall_congr' fun h ↦ ?_
  have hs : Measurable (fun f : G → ℝ ↦ fun t ↦ f (t + h)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply (t + h)
  simpa only [Finset.restrict_def] using
    (map_eq_iff_forall_finset_map_restrict_eq (hs.comp_aemeasurable' hZ) hZ).symm

/-- Under a strictly stationary field, the integral of a strongly measurable function, with values
in a real normed space, of a finite-dimensional marginal is invariant under translation:
`E g((Z (t + h))_{t ∈ I}) = E g((Z t)_{t ∈ I})`. -/
theorem IsStrictlyStationary.integral_comp_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hZ : IsStrictlyStationary Z P) (hm : ∀ t, AEMeasurable (Z t) P)
    (I : Finset G) (h : G) {g : (I → ℝ) → E} (hg : StronglyMeasurable g) :
    ∫ ω, g (fun t : I ↦ Z ((t : G) + h) ω) ∂P = ∫ ω, g (fun t : I ↦ Z (t : G) ω) ∂P := by
  rw [← integral_map (AEMeasurable.of_eval fun _ ↦ hm _) hg.aestronglyMeasurable, hZ I h,
    integral_map (AEMeasurable.of_eval fun _ ↦ hm _) hg.aestronglyMeasurable]

/-- **Strict implies second-order stationarity**: a strictly stationary second-order field is
second-order stationary. Gaetan–Guyon, p. 5. -/
theorem IsStrictlyStationary.isSecondOrderStationary (hZ : IsStrictlyStationary Z P)
    (h2 : IsSecondOrderField Z P) : IsSecondOrderStationary Z P := by
  classical
  have hm (t : G) : AEMeasurable (Z t) P := (h2.memLp t).aestronglyMeasurable.aemeasurable
  -- Means and covariances are integrals of measurable functions of the one- and two-dimensional
  -- marginals; in each application, the integrands agree after evaluating the coordinates `i`, `j`.
  have hmean (t h : G) : P[Z (t + h)] = P[Z t] :=
    hZ.integral_comp_add hm {t} h
      (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩).stronglyMeasurable
  refine ⟨h2, fun s t ↦ by simpa using hmean t (s - t), fun s t h ↦ ?_⟩
  let i : ({s, t} : Finset G) := ⟨s, Finset.mem_insert_self s {t}⟩
  let j : ({s, t} : Finset G) := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩
  rw [covariance, covariance, hmean s h, hmean t h]
  exact hZ.integral_comp_add hm {s, t} h (g := fun x ↦ (x i - P[Z s]) * (x j - P[Z t]))
    (by fun_prop : Measurable _).stronglyMeasurable

/-- The expected maximum of a strictly stationary field over a finite set is invariant under
translation of the set: `E max_{t ∈ F} Z (t + h) = E max_{t ∈ F} Z t`. -/
theorem IsStrictlyStationary.integral_sup'_add (hZ : IsStrictlyStationary Z P)
    (hm : ∀ t, AEMeasurable (Z t) P) {F : Finset G} (hF : F.Nonempty) (h : G) :
    ∫ ω, F.sup' hF (fun t ↦ Z (t + h) ω) ∂P = ∫ ω, F.sup' hF (fun t ↦ Z t ω) ∂P := by
  have hne : (Finset.univ : Finset F).Nonempty := Finset.univ_nonempty_iff.2 hF.to_subtype
  -- The maximum over `F` is a measurable function of the marginal on `F`.
  have hg : Measurable fun x : F → ℝ ↦ Finset.univ.sup' hne x :=
    Finset.measurable_sup'' hne fun i _ ↦ measurable_pi_apply i
  simpa only [← Finset.sup'_coe_sort hF] using hZ.integral_comp_add hm F h hg.stronglyMeasurable


/-! ### Second-order stationarity -/

namespace IsSecondOrderStationary

/-- A second-order stationary field is a second-order field. -/
theorem isSecondOrderField (hZ : IsSecondOrderStationary Z P) : IsSecondOrderField Z P :=
  hZ.1

/-- Subtracting a constant from a second-order stationary field over a probability measure gives
a second-order stationary field. -/
theorem sub_const [IsProbabilityMeasure P] (hZ : IsSecondOrderStationary Z P) (c : ℝ) :
    IsSecondOrderStationary (fun t ω ↦ Z t ω - c) P := by
  have hint (t : G) : Integrable (Z t) P := (hZ.1.memLp t).integrable one_le_two
  refine ⟨isSecondOrderField_iff.2 fun t ↦ (hZ.1.memLp t).sub (memLp_const c), fun s t ↦ ?_,
    fun s t h ↦ ?_⟩
  · rw [integral_sub (hint s) (integrable_const c), integral_sub (hint t) (integrable_const c),
      hZ.2.1 s t]
  · rw [covariance_sub_const_left (hint _), covariance_sub_const_right (hint _),
      covariance_sub_const_left (hint _), covariance_sub_const_right (hint _), hZ.2.2]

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

/-- A second-order stationary field has constant variance `C(0)`. -/
theorem variance_eq (hZ : IsSecondOrderStationary Z P) (t : G) :
    Var[Z t; P] = stationaryCov Z P 0 := by
  rw [← covariance_self (hZ.isSecondOrderField.memLp t).aestronglyMeasurable.aemeasurable,
    hZ.covariance_eq, sub_self]

/-- Under a finite measure, a second-order stationary field on a separable index space with
zero variance and almost surely continuous paths is almost surely constant at its mean. -/
theorem ae_eq_const_of_variance_eq_zero [TopologicalSpace G] [TopologicalSpace.SeparableSpace G]
    [IsFiniteMeasure P] (hZ : IsSecondOrderStationary Z P) (hv : Var[Z 0; P] = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) : ∀ᵐ ω ∂P, (Z · ω) = fun _ ↦ P[Z 0] := by
  have h (t : G) : ∀ᵐ ω ∂P, Z t ω = P[Z 0] := by
    have ht : Var[Z t; P] = 0 := by rwa [hZ.variance_eq, ← hZ.variance_eq 0]
    rw [← hZ.integral_eq t 0]
    exact ae_eq_integral_of_variance_eq_zero (hZ.isSecondOrderField.memLp t) ht
  exact (indist_of_ae_continuous (X := Z) (Y := fun _ _ ↦ ∫ ω, Z 0 ω ∂P) hc
    (.of_forall fun _ ↦ continuous_const) h).ae_eq

/-- The stationary covariance is even: `C(-h) = C(h)`. -/
theorem stationaryCov_neg (hZ : IsSecondOrderStationary Z P) (h : G) :
    stationaryCov Z P (-h) = stationaryCov Z P h := by
  rw [← zero_sub, ← hZ.covariance_eq, covariance_comm, stationaryCov_def]

/-- The covariance matrix `(cov(Z s, Z t))_{s,t}` of a second-order stationary field is positive
semidefinite, over any (possibly infinite) measure. -/
theorem posSemidef_covariance (hZ : IsSecondOrderStationary Z P) :
    (Matrix.of fun s t ↦ cov[Z s, Z t; P]).PosSemidef := by
  by_cases hP : IsFiniteMeasure P
  · exact hZ.isSecondOrderField.posSemidef_covariance
  -- Over an infinite measure the covariances are the `L²` inner products when the common mean
  -- is `0`, and they all vanish otherwise.
  have hL := hZ.isSecondOrderField.memLp
  set m := P[Z 0]
  have hmean (s : G) : P[Z s] = m := hZ.integral_eq s 0
  by_cases hm : m = 0
  · have hgram : (Matrix.of fun s t ↦ cov[Z s, Z t; P]) =
        Matrix.gram ℝ fun s ↦ (hL s).toLp (Z s) := by
      ext s t
      rw [Matrix.gram_apply, Matrix.of_apply,
        (hL s).inner_toLp_eq_covariance_of_integral_eq_zero (hL t)
          ((hmean s).trans hm) ((hmean t).trans hm)]
    rw [hgram]
    exact Matrix.posSemidef_gram ℝ _
  have hzero (s t : G) : cov[Z s, Z t; P] = 0 :=
    covariance_eq_zero_of_not_isFiniteMeasure hP (by rwa [hmean]) (by rwa [hmean])
  have h0 : (Matrix.of fun s t ↦ cov[Z s, Z t; P]) = 0 := by
    ext s t
    simp [hzero]
  rw [h0]
  exact Matrix.PosSemidef.zero

/-- The stationary covariance of a second-order stationary field is positive definite. -/
theorem isPositiveDefiniteSub_stationaryCov (hZ : IsSecondOrderStationary Z P) :
    IsPositiveDefiniteSub fun h ↦ (stationaryCov Z P h : ℂ) := by
  refine isPositiveDefiniteSub_ofReal_iff_posSemidef.2 ?_
  convert hZ.posSemidef_covariance using 1
  ext s t
  simp [hZ.covariance_eq]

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

/-- Over a finite measure, the covariance of two increments of a second-order stationary field
with the same step `h` is a second difference of the stationary covariance:
`cov(Z (s + h) - Z s, Z (t + h) - Z t) = 2 C(s - t) - C(s - t + h) - C(s - t - h)`. -/
theorem covariance_sub_sub [IsFiniteMeasure P] (hZ : IsSecondOrderStationary Z P) (s t h : G) :
    cov[fun ω ↦ Z (s + h) ω - Z s ω, fun ω ↦ Z (t + h) ω - Z t ω; P] =
      2 * stationaryCov Z P (s - t) - stationaryCov Z P (s - t + h) -
        stationaryCov Z P (s - t - h) := by
  have hL := hZ.isSecondOrderField.memLp
  simp only [covariance_fun_sub_fun_sub (hL _) (hL _) (hL _) (hL _), hZ.covariance_eq,
    sub_add_eq_sub_sub, add_sub_right_comm s h t, add_sub_cancel_right]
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

/-- Over a finite measure, the mean square of an increment of a second-order stationary field is
`E (Z x - Z y)² = 2 (C(0) - C(x - y))`. -/
theorem integral_sq_sub [IsFiniteMeasure P] (hZ : IsSecondOrderStationary Z P) (x y : G) :
    ∫ ω, (Z x ω - Z y ω) ^ 2 ∂P = 2 * (stationaryCov Z P 0 - stationaryCov Z P (x - y)) := by
  rw [hZ.isIntrinsicallyStationary.1.integral_sq_sub, hZ.isIntrinsicallyStationary.2]

/-- Over a finite measure, the canonical distance of a second-order stationary field is invariant
under translation: `d(s + h, t + h) = d(s, t)`. -/
theorem canonicalDist_add_add [IsFiniteMeasure P] (hZ : IsSecondOrderStationary Z P)
    (s t h : G) : canonicalDist Z P (s + h) (t + h) = canonicalDist Z P s t :=
  hZ.isIntrinsicallyStationary.1.canonicalDist_add_add s t h

end IsSecondOrderStationary

open scoped InnerProductSpace in
/-- For centred square-integrable fields, stationarity of the L² inner products
is equivalent to weak stationarity. -/
theorem IsSecondOrderField.isInnerStationary_iff (h : IsSecondOrderField Z P)
    (hc : ∀ t, P[Z t] = 0) :
    IsInnerStationary ℝ (fun t ↦ (h.memLp t).toLp (Z t)) ↔ IsSecondOrderStationary Z P := by
  rw [TauCeti.isInnerStationary_iff]
  have hcov (s t : G) : ⟪(h.memLp s).toLp (Z s), (h.memLp t).toLp (Z t)⟫_ℝ =
      cov[Z s, Z t; P] :=
    (h.memLp s).inner_toLp_eq_covariance_of_integral_eq_zero (h.memLp t) (hc s) (hc t)
  simp only [hcov]
  constructor
  · intro hs
    refine isSecondOrderStationary_iff.mpr ⟨h, fun s t ↦ (hc s).trans (hc t).symm, fun s t u ↦ ?_⟩
    rw [hs (s + u), hs s, add_sub_add_right_eq_sub]
  · intro hs s t
    simpa only [zero_add, sub_add_cancel] using hs.covariance_add_add 0 (t - s) s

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
  obtain ⟨P, hP, hG, hmean, hcov⟩ :=
    exists_isGaussianProcess_coord 0 _ (isPositiveDefiniteSub_ofReal_iff_posSemidef.1 hC)
  refine ⟨P, hP, hG, hmean, ⟨hG.isSecondOrderField, fun s t ↦ ?_, fun s t h ↦ ?_⟩,
    funext fun h ↦ ?_⟩
  · simp only [hmean, Pi.zero_apply]
  · simp [hcov]
  · simp [stationaryCov_def, hcov]

end TauCeti
