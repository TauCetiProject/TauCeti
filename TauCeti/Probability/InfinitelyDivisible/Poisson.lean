/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.InfinitelyDivisible.LaplaceExponent

/-!
# The Lévy–Khintchine triplets of Poisson and compound Poisson laws

The Poisson law of mean `r`, pushed to `ℝ`, has the triplet `(r, 0, r δ₁)`. The drift is `r`, not
`0`, because the jump `1` lies inside the truncation `|x| ≤ 1`: the exponent is
`ψ(u) = i r u + r (e^{iu} - 1 - i u) = r (e^{iu} - 1)`. A law on `ℝ` has this triplet exactly when
it is the Poisson law of mean `r`.

More generally, the compound Poisson law with finite jump measure `λ` has the triplet
`(∫ x 1_{|x| ≤ 1} dλ, 0, λ|_{ℝ ∖ {0}})`, with exponent `ψ(t) = ∫ (e^{itx} - 1) dλ(x)`.

## Main definitions

* `TauCeti.LevyTriplet.poisson r`: the triplet `(r, 0, r δ₁)`.
* `TauCeti.LevyTriplet.compoundPoisson l`: the triplet `(∫ x 1_{|x| ≤ 1} dλ, 0, λ|_{ℝ ∖ {0}})`.

## Main results

* `TauCeti.LevyTriplet.exponent_poisson`: its exponent is `r (e^{iu} - 1)`.
* `TauCeti.laplaceExponent_poisson`: its Laplace exponent is `r (1 - e^{-s})`: the jump `1` is
  compensated exactly by the drift `r`.
* `TauCeti.hasLevyTriplet_map_cast_poissonMeasure`: the Poisson law of mean `r` has triplet
  `(r, 0, r δ₁)`.
* `TauCeti.hasLevyTriplet_poisson_iff`: a law has triplet `(r, 0, r δ₁)` iff it is the Poisson
  law of mean `r`.
* `TauCeti.LevyTriplet.poisson_zero`, `TauCeti.LevyTriplet.poisson_add_poisson` and
  `TauCeti.LevyTriplet.smul_poisson`: `(r, 0, r δ₁)` depends linearly on `r`.
* `TauCeti.LevyTriplet.integral_compoundPoisson_levyMeasure`: the Lévy measure of the compound
  Poisson triplet integrates functions vanishing at `0` like the jump measure.
* `TauCeti.LevyTriplet.exponent_compoundPoisson`: the exponent of the compound Poisson triplet
  with jump measure `λ` is `∫ (e^{itx} - 1) dλ(x)`.
* `TauCeti.LevyTriplet.exponent_compoundPoisson_smul`: for the jump measure `c • ν` with `ν` a
  probability law, it is `c (φ_ν(t) - 1)`.
* `TauCeti.LevyTriplet.compoundPoisson_zero`,
  `TauCeti.LevyTriplet.compoundPoisson_add_compoundPoisson` and
  `TauCeti.LevyTriplet.smul_compoundPoisson`: the compound Poisson triplet depends linearly on its
  jump measure.
* `TauCeti.LevyTriplet.gaussian_add_compoundPoisson`: a triplet with a finite Lévy measure is the
  sum of a Gaussian and a compound Poisson triplet.
* `TauCeti.LevyTriplet.restrict_add_compoundPoisson`: a triplet is the sum of its restriction to a
  set `s` containing `[-1, 1]` and of the compound Poisson triplet of the jumps outside `s`.
* `TauCeti.hasLevyTriplet_compoundPoissonMeasure`: the compound Poisson law with jump measure `λ`
  has the triplet `(∫ x 1_{|x| ≤ 1} dλ, 0, λ|_{ℝ ∖ {0}})`.

## References

* A. Klenke, *Probability Theory*, 2nd ed., Springer, 2014, Theorem 15.12(xi) for the Poisson
  characteristic function `exp (r (e^{iu} - 1))`, and Remark 16.18 for the change of truncation.
  Klenke truncates with `1_{|x| < 1}`, for which the drift of the Poisson law is `0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

namespace TauCeti

namespace LevyTriplet

/-- The triplet `(r, 0, r δ₁)`, the triplet of the Poisson law of mean `r`. The drift is `r`
because the jump `1` lies inside the truncation `|x| ≤ 1`. -/
def poisson (r : ℝ≥0) : LevyTriplet where
  drift := r
  gaussVar := 0
  levyMeasure := r • Measure.dirac 1
  measure_zero := by simp
  lintegral_min_lt_top := by simp [lintegral_smul_measure]

variable (r : ℝ≥0)

/-- The drift of `(r, 0, r δ₁)` is `r`. -/
@[simp]
theorem poisson_drift : (poisson r).drift = r :=
  (rfl)

/-- The Gaussian variance of `(r, 0, r δ₁)` is `0`. -/
@[simp]
theorem poisson_gaussVar : (poisson r).gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of `(r, 0, r δ₁)` is `r δ₁`. -/
@[simp]
theorem poisson_levyMeasure : (poisson r).levyMeasure = r • Measure.dirac 1 :=
  (rfl)

/-- The exponent of `(r, 0, r δ₁)` is `ψ(u) = r (e^{iu} - 1)`. -/
@[simp]
theorem exponent_poisson (u : ℝ) : (poisson r).exponent u = r * (cexp (u * I) - 1) := by
  simp only [exponent_def, poisson_drift, poisson_gaussVar, poisson_levyMeasure,
    integral_smul_nnreal_measure, integral_dirac, levyIntegrand_def, Real.truncate_apply, abs_one,
    le_refl, ↓reduceIte, NNReal.smul_def, Complex.real_smul]
  push_cast [mul_one]
  ring

/-- Scaling `(r, 0, r δ₁)` by `c` gives `(c r, 0, c r δ₁)`. -/
@[simp]
theorem smul_poisson (c : ℝ≥0) : c • poisson r = poisson (c * r) := by
  ext <;> simp [smul_smul]

/-- The Poisson triplet of mean `0` is the zero triplet. -/
@[simp]
theorem poisson_zero : poisson 0 = 0 := by
  ext1 <;> simp

/-- The sum of `(r, 0, r δ₁)` and `(r', 0, r' δ₁)` is `(r + r', 0, (r + r') δ₁)`. -/
@[simp]
theorem poisson_add_poisson (r' : ℝ≥0) : poisson r + poisson r' = poisson (r + r') := by
  ext1 <;> simp [add_smul]

/-- The triplet `(∫ x 1_{|x| ≤ 1} dλ, 0, λ|_{ℝ ∖ {0}})` of the compound Poisson law with finite
jump measure `λ`. -/
def compoundPoisson (l : Measure ℝ) [IsFiniteMeasure l] : LevyTriplet where
  drift := ∫ x, Real.truncate 1 x ∂l
  gaussVar := 0
  levyMeasure := l.restrict {0}ᶜ
  measure_zero := by simp
  lintegral_min_lt_top := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left 1 (x ^ 2))).trans_lt ?_
    simp [measure_lt_top]

variable (l : Measure ℝ) [IsFiniteMeasure l]

/-- The drift of the compound Poisson triplet with jump measure `λ` is `∫ x 1_{|x| ≤ 1} dλ`. -/
@[simp]
theorem compoundPoisson_drift : (compoundPoisson l).drift = ∫ x, Real.truncate 1 x ∂l :=
  (rfl)

/-- The Gaussian variance of a compound Poisson triplet is `0`. -/
@[simp]
theorem compoundPoisson_gaussVar : (compoundPoisson l).gaussVar = 0 :=
  (rfl)

/-- The Lévy measure of the compound Poisson triplet with jump measure `λ` is `λ|_{ℝ ∖ {0}}`. -/
@[simp]
theorem compoundPoisson_levyMeasure : (compoundPoisson l).levyMeasure = l.restrict {0}ᶜ :=
  (rfl)

instance : IsFiniteMeasure (compoundPoisson l).levyMeasure := by
  rw [compoundPoisson_levyMeasure]
  infer_instance

/-- The Lévy measure of the compound Poisson triplet with jump measure `λ` and `λ` itself give the
same integral to a function vanishing at `0`. -/
theorem integral_compoundPoisson_levyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : g 0 = 0) : ∫ x, g x ∂(compoundPoisson l).levyMeasure = ∫ x, g x ∂l := by
  rw [compoundPoisson_levyMeasure]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rwa [Set.mem_singleton_iff.1 (Set.notMem_compl_iff.1 hx)]

/-- Scaling the compound Poisson triplet with jump measure `λ` by `c` gives the one with jump
measure `c λ`. -/
@[simp]
theorem smul_compoundPoisson (c : ℝ≥0) :
    c • compoundPoisson l = compoundPoisson (c • l) := by
  ext1 <;> simp [integral_smul_nnreal_measure, NNReal.smul_def]

/-- The compound Poisson triplet with jump measure `0` is the zero triplet. -/
@[simp]
theorem compoundPoisson_zero : compoundPoisson 0 = 0 := by
  ext1 <;> simp

/-- The sum of the compound Poisson triplets with jump measures `λ` and `λ'` is the one with jump
measure `λ + λ'`. -/
@[simp]
theorem compoundPoisson_add_compoundPoisson (l' : Measure ℝ) [IsFiniteMeasure l'] :
    compoundPoisson l + compoundPoisson l' = compoundPoisson (l + l') := by
  have hint (m : Measure ℝ) [IsFiniteMeasure m] : Integrable (Real.truncate 1) m :=
    memLp_one_iff_integrable.1 (aemeasurable_id.memLp_truncate_comp 1 1)
  ext1
  · simp [integral_add_measure (hint l) (hint l')]
  · simp
  · simp

/-- The exponent of the compound Poisson triplet with jump measure `λ` is
`ψ(t) = ∫ (e^{itx} - 1) dλ(x)`. -/
@[simp]
theorem exponent_compoundPoisson (t : ℝ) :
    (compoundPoisson l).exponent t = ∫ x, (cexp (t * x * I) - 1) ∂l := by
  rw [exponent_eq_of_isFiniteMeasure, compoundPoisson_drift, compoundPoisson_gaussVar,
    integral_compoundPoisson_levyMeasure l (by simp [Real.truncate_of_abs_le]),
    integral_compoundPoisson_levyMeasure l (by simp)]
  simp

/-- The exponent of the compound Poisson triplet with jump measure `c • ν`, for a probability law
`ν` and `c ≥ 0`, is `c (φ_ν(t) - 1)`: this is the triplet of the compound Poisson law with rate
`c` and jump law `ν`. -/
theorem exponent_compoundPoisson_smul (c : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (t : ℝ) : (compoundPoisson (c • ν)).exponent t = (c : ℝ) * (charFun ν t - 1) := by
  rw [exponent_compoundPoisson, integral_smul_nnreal_measure,
    integral_sub (integrable_exp_mul_mul_I t) (integrable_const _), ← charFun_apply_real]
  simp [NNReal.smul_def, Complex.real_smul]

/-- **Triplets with a finite Lévy measure.** A triplet `(b, σ², ν)` with `ν` finite is the sum of
the Gaussian triplet `(b - ∫ x 1_{|x| ≤ 1} dν, σ², 0)` and the compound Poisson triplet with jump
measure `ν`. -/
theorem gaussian_add_compoundPoisson (T : LevyTriplet) [IsFiniteMeasure T.levyMeasure] :
    gaussian (T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure) T.gaussVar +
      compoundPoisson T.levyMeasure = T := by
  ext1
  · simp
  · simp
  · simp only [add_levyMeasure, gaussian_levyMeasure, compoundPoisson_levyMeasure, zero_add]
    exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 T.measure_zero)

/-- **Splitting off the large jumps.** Let `s` be a measurable set that contains `[-1, 1]` and on
whose complement the Lévy measure `ν` of `T` is finite. Then `T` is the sum of its restriction to
the jumps in `s` and of the compound Poisson triplet with jump measure `ν|_{sᶜ}`. The drift is not
changed, because the jumps outside `s` are not compensated. For `s = [-r, r]` with `r ≥ 1`, the
measure `ν|_{sᶜ}` is finite by `TauCeti.LevyTriplet.isFiniteMeasure_restrict_compl_Icc`. -/
theorem restrict_add_compoundPoisson (T : LevyTriplet) {s : Set ℝ} (hs : MeasurableSet s)
    (h1 : Set.Icc (-1) 1 ⊆ s) [IsFiniteMeasure (T.levyMeasure.restrict sᶜ)] :
    T.restrict s + compoundPoisson (T.levyMeasure.restrict sᶜ) = T := by
  ext1
  · have h0 : ∫ x in sᶜ, Real.truncate 1 x ∂T.levyMeasure = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ Real.truncate_of_lt_abs
        (Set.mem_compl_Icc_neg_self_iff.1 (Set.compl_subset_compl.2 h1 hx))
    simp [h0]
  · simp
  · have h0 : (T.levyMeasure.restrict sᶜ).restrict {0}ᶜ = T.levyMeasure.restrict sᶜ :=
      Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 <| by
        simpa using (T.restrict sᶜ).measure_zero)
    simp [h0, Measure.restrict_add_restrict_compl hs]

end LevyTriplet

/-- The Laplace exponent of the Poisson triplet `(r, 0, r δ₁)` is `r (1 - e^{-s})`: the drift `r`
cancels the compensation of the jump `1`, which lies in `(0, 1]`. -/
theorem laplaceExponent_poisson (r : ℝ≥0) (s : ℝ) :
    laplaceExponent (LevyTriplet.poisson r) s = r * (1 - Real.exp (-s)) := by
  simp [laplaceExponent_apply, Measure.restrict_smul, integral_smul_nnreal_measure,
    setIntegral_dirac, NNReal.smul_def]

/-- The Poisson law of mean `r`, pushed to `ℝ`, has the triplet `(r, 0, r δ₁)`. -/
theorem hasLevyTriplet_map_cast_poissonMeasure (r : ℝ≥0) :
    HasLevyTriplet ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (LevyTriplet.poisson r) :=
  hasLevyTriplet_iff.2 fun u ↦ by
    rw [charFun_map_cast_poissonMeasure, LevyTriplet.exponent_poisson]

/-- A measure on `ℝ` has the triplet `(r, 0, r δ₁)` iff it is the Poisson law of mean `r`, pushed
to `ℝ`. -/
@[simp]
theorem hasLevyTriplet_poisson_iff {μ : Measure ℝ} {r : ℝ≥0} :
    HasLevyTriplet μ (LevyTriplet.poisson r) ↔ μ = (poissonMeasure r).map (Nat.cast : ℕ → ℝ) :=
  ⟨fun h ↦ h.measure_eq (hasLevyTriplet_map_cast_poissonMeasure r),
    fun h ↦ h ▸ hasLevyTriplet_map_cast_poissonMeasure r⟩

/-- The compound Poisson law with finite jump measure `λ`, that is, with rate `λ ℝ` and jump law
`λ / λ ℝ`, has the triplet `(∫ x 1_{|x| ≤ 1} dλ, 0, λ|_{ℝ ∖ {0}})`. -/
theorem hasLevyTriplet_compoundPoissonMeasure (l : Measure ℝ) [IsFiniteMeasure l] :
    HasLevyTriplet (Probability.compoundPoissonMeasure (l Set.univ).toNNReal (cond l Set.univ))
      (LevyTriplet.compoundPoisson l) :=
  hasLevyTriplet_iff.2 fun t ↦ by
    rw [Probability.charFun_compoundPoissonMeasure_cond, LevyTriplet.exponent_compoundPoisson]
    simp only [RCLike.inner_apply, conj_trivial, ofReal_mul]

end TauCeti
