/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.RandomField.GaussianField.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.RandomField.Basic

/-!
# Gaussian field laws on path space

For an index set `D`, a mean function `m : D → ℝ` and a kernel `K : D → D → ℝ`, a measure `μ` on
the path space `D → ℝ` (with the product σ-algebra) is a *Gaussian field law* with mean `m` and
covariance `K` if it is a probability measure under which the coordinate process is Gaussian
with `E x_t = m t` and `cov(x_s, x_t) = K s t`. Such a law exists exactly when `K` is positive
semidefinite, in Mathlib's sense for the possibly infinite matrix `Matrix.of K`, and it is then
unique. `TauCeti.gaussianFieldLaw m K` is that law, and the Dirac mass at `m` when there is
none; the Dirac mass at `m` is the Gaussian field law with mean `m` and covariance `0`.

## Main definitions

* `TauCeti.IsGaussianFieldLaw m K μ`: `μ` is a Gaussian field law with mean `m` and covariance
  `K`.
* `TauCeti.gaussianFieldLaw m K`: the Gaussian field law with mean `m` and covariance `K`, with
  the Dirac mass at `m` as the value when no such law exists.

## Main results

* `TauCeti.IsGaussianFieldLaw.hasLaw_linearCombination`: the law of a finite linear combination of
  the coordinates.
* `TauCeti.IsGaussianFieldLaw.map_comp`: reading a Gaussian field law along a map of index sets
  gives a Gaussian field law.
* `TauCeti.IsGaussianFieldLaw.map_restrict`: the marginals of a Gaussian field law on finite index
  sets are `TauCeti.Probability.gaussianProjectiveFamily`.
* `TauCeti.IsGaussianFieldLaw.measure_eq`: a Gaussian field law is determined by its mean and
  covariance.
* `TauCeti.IsGaussianFieldLaw.posSemidef`, `TauCeti.exists_isGaussianFieldLaw_iff`: the
  covariance of a Gaussian field law is positive semidefinite, and a law exists exactly for
  positive semidefinite kernels.
* `TauCeti.isGaussianFieldLaw_iff_eq_gaussianFieldLaw`: for positive semidefinite `K`, a measure
  is a Gaussian field law with mean `m` and covariance `K` if and only if it is
  `gaussianFieldLaw m K`.
* `TauCeti.exists_isGaussianFieldLaw_gaussianFieldLaw`: for every `K`, `gaussianFieldLaw m K`
  is a Gaussian field law with mean `m` and some positive semidefinite covariance.
* `ProbabilityTheory.IsGaussianProcess.isGaussianFieldLaw_map`: the law of the paths of a Gaussian
  process is a Gaussian field law; `TauCeti.IsGaussianFieldLaw.map_add_right`: adding a function to
  the paths adds it to the mean.
* `TauCeti.isGaussianFieldLaw_dirac`, `TauCeti.gaussianFieldLaw_zero`,
  `TauCeti.gaussianFieldLaw_of_not_posSemidef`: the Dirac mass at `m` is the Gaussian field law
  with covariance `0`, and it is the value of `gaussianFieldLaw m K` when `K` is not positive
  semidefinite.

The two definitions and the specification of `gaussianFieldLaw` are adapted from
`IsGaussianFieldLaw`, `gaussianFieldLaw` and `gaussianFieldLaw_spec` in
`MSSS/Geostatistics/Equivalence.lean` of B. Braams, `lean-MSSS`,
<https://github.com/bjbraams/lean-MSSS>.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999.
* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, Definition 1.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open Finsupp (linearCombination)
open scoped ENNReal

namespace TauCeti

variable {D : Type*} {m : D → ℝ} {K : D → D → ℝ} {μ ν : Measure (D → ℝ)}

/-- A measure `μ` on `D → ℝ` is a **Gaussian field law** with mean `m` and covariance `K` if it
is a probability measure under which the coordinates form a Gaussian process with
`∫ x, x t ∂μ = m t` and `cov[x s, x t; μ] = K s t`. -/
def IsGaussianFieldLaw (m : D → ℝ) (K : D → D → ℝ) (μ : Measure (D → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) μ ∧
    (∀ t, ∫ x, x t ∂μ = m t) ∧ ∀ s t, cov[fun x : D → ℝ ↦ x s, fun x ↦ x t; μ] = K s t

/-- The defining conditions of a Gaussian field law. -/
theorem isGaussianFieldLaw_iff :
    IsGaussianFieldLaw m K μ ↔ IsProbabilityMeasure μ ∧
      IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) μ ∧ (∀ t, ∫ x, x t ∂μ = m t) ∧
        ∀ s t, cov[fun x : D → ℝ ↦ x s, fun x ↦ x t; μ] = K s t :=
  Iff.rfl

/-- A Gaussian field law is a probability measure. -/
theorem IsGaussianFieldLaw.isProbabilityMeasure (h : IsGaussianFieldLaw m K μ) :
    IsProbabilityMeasure μ :=
  (isGaussianFieldLaw_iff.mp h).1

/-- Under a Gaussian field law the coordinates form a Gaussian process. -/
theorem IsGaussianFieldLaw.isGaussianProcess (h : IsGaussianFieldLaw m K μ) :
    IsGaussianProcess (fun t (x : D → ℝ) ↦ x t) μ :=
  (isGaussianFieldLaw_iff.mp h).2.1

/-- The mean of the coordinate `t` under a Gaussian field law with mean `m` is `m t`. -/
theorem IsGaussianFieldLaw.integral_eval (h : IsGaussianFieldLaw m K μ) (t : D) :
    ∫ x, x t ∂μ = m t :=
  (isGaussianFieldLaw_iff.mp h).2.2.1 t

/-- The covariance of the coordinates `s` and `t` under a Gaussian field law with covariance `K`
is `K s t`. -/
theorem IsGaussianFieldLaw.covariance_eval (h : IsGaussianFieldLaw m K μ) (s t : D) :
    cov[fun x : D → ℝ ↦ x s, fun x ↦ x t; μ] = K s t :=
  (isGaussianFieldLaw_iff.mp h).2.2.2 s t

/-- The coordinates of a Gaussian field law have finite moments of every finite order. -/
theorem IsGaussianFieldLaw.memLp_eval (h : IsGaussianFieldLaw m K μ) (t : D) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun x : D → ℝ ↦ x t) p μ :=
  (h.isGaussianProcess.hasGaussianLaw_eval t).memLp hp

/-- The mean of the product of the coordinates `s` and `t` under a Gaussian field law with mean
`m` and covariance `K` is `K s t + m s * m t`. -/
theorem IsGaussianFieldLaw.integral_eval_mul_eval (h : IsGaussianFieldLaw m K μ) (s t : D) :
    ∫ x, x s * x t ∂μ = K s t + m s * m t := by
  have := h.isProbabilityMeasure
  have hcov := covariance_eq_sub (h.memLp_eval s ENNReal.ofNat_ne_top)
    (h.memLp_eval t ENNReal.ofNat_ne_top)
  rw [h.covariance_eval, h.integral_eval, h.integral_eval] at hcov
  simp only [hcov, sub_add_cancel, Pi.mul_apply]

/-- The marginal of a Gaussian field law on a finite index set `I` is the Gaussian law on `I → ℝ`
with the restricted mean and covariance. -/
theorem IsGaussianFieldLaw.map_restrict [DecidableEq D] (h : IsGaussianFieldLaw m K μ)
    (I : Finset D) : μ.map I.restrict = Probability.gaussianProjectiveFamily m K I := by
  have hlim := h.isGaussianProcess.isProjectiveLimit_map_multivariateGaussian aemeasurable_id I
  simpa only [id_eq, h.integral_eval, h.covariance_eval, Measure.map_id'] using hlim

/-- Reading a Gaussian field law along a map `f` of index sets gives the Gaussian field law with
the mean and the covariance read along `f`. -/
theorem IsGaussianFieldLaw.map_comp {D' : Type*} (h : IsGaussianFieldLaw m K μ) (f : D' → D) :
    IsGaussianFieldLaw (fun t ↦ m (f t)) (fun s t ↦ K (f s) (f t))
      (μ.map fun x t ↦ x (f t)) := by
  have := h.isProbabilityMeasure
  have hf : Measurable fun (x : D → ℝ) (t : D') ↦ x (f t) := by fun_prop
  refine isGaussianFieldLaw_iff.mpr ⟨inferInstance, ⟨fun I ↦ ⟨by fun_prop, ?_⟩⟩, fun t ↦ ?_,
    fun s t ↦ ?_⟩
  · rw [Measure.map_map (by fun_prop) hf]
    exact ((h.isGaussianProcess.comp_right f).hasGaussianLaw I).isGaussian_map
  · rw [integral_map hf.aemeasurable (measurable_pi_apply t).aestronglyMeasurable, h.integral_eval]
  · rw [covariance_map_fun (measurable_pi_apply s).aestronglyMeasurable
      (measurable_pi_apply t).aestronglyMeasurable hf.aemeasurable, h.covariance_eval]

namespace IsGaussianFieldLaw

/-- Finite linear combinations of the coordinates have a Gaussian law under a Gaussian field
law. -/
theorem hasGaussianLaw_linearCombination (h : IsGaussianFieldLaw m K μ) (a : D →₀ ℝ) :
    HasGaussianLaw (fun x ↦ linearCombination ℝ x a) μ := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
    (h.isGaussianProcess.smul a).hasGaussianLaw_fun_sum (I := a.support)

/-- **Laws of finite linear combinations of the coordinates.** Under a Gaussian field law with mean
`m` and covariance `K`, the linear combination `∑ t, a t * x t` is Gaussian with mean
`∑ t, a t * m t` and variance `∑ s, ∑ t, a s * a t * K s t`. -/
theorem hasLaw_linearCombination (h : IsGaussianFieldLaw m K μ) (a : D →₀ ℝ) :
    HasLaw (fun x ↦ linearCombination ℝ x a) (gaussianReal (linearCombination ℝ m a)
      (a.sum fun s c ↦ a.sum fun t d ↦ c * d * K s t).toNNReal) μ := by
  have := h.isProbabilityMeasure
  have hL (t : D) : MemLp (fun x : D → ℝ ↦ x t) 2 μ := h.memLp_eval t ENNReal.ofNat_ne_top
  have hG := h.hasGaussianLaw_linearCombination a
  convert hG.hasLaw_gaussianReal using 3
  · simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [integral_finsetSum _ fun t _ ↦ ((hL t).integrable one_le_two).const_mul (a t)]
    simp_rw [integral_const_mul, h.integral_eval]
  · rw [← covariance_self hG.aemeasurable]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [covariance_fun_sum_fun_sum' (fun t _ ↦ (hL t).const_mul (a t))
      fun t _ ↦ (hL t).const_mul (a t)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, h.covariance_eval, mul_assoc]

end IsGaussianFieldLaw

/-- **Uniqueness of the Gaussian field law**: two Gaussian field laws with the same mean and
the same covariance are equal. -/
theorem IsGaussianFieldLaw.measure_eq (hμ : IsGaussianFieldLaw m K μ)
    (hν : IsGaussianFieldLaw m K ν) : μ = ν := by
  have h := map_eq_of_isGaussianProcess (P := μ) (P' := ν) aemeasurable_id aemeasurable_id
    hμ.isGaussianProcess hν.isGaussianProcess
    (fun t ↦ (hμ.integral_eval t).trans (hν.integral_eval t).symm)
    (fun s t ↦ (hμ.covariance_eval s t).trans (hν.covariance_eval s t).symm)
  rwa [Measure.map_id, Measure.map_id] at h

/-- The covariance of a Gaussian field law is positive semidefinite. -/
theorem IsGaussianFieldLaw.posSemidef (h : IsGaussianFieldLaw m K μ) :
    (Matrix.of K).PosSemidef := by
  have := h.isProbabilityMeasure
  have hZ : IsSecondOrderField (fun t (x : D → ℝ) ↦ x t) μ :=
    isSecondOrderField_iff.mpr fun t ↦ h.memLp_eval t ENNReal.ofNat_ne_top
  have hK : (fun s t ↦ cov[fun x : D → ℝ ↦ x s, fun x ↦ x t; μ]) = K :=
    funext₂ h.covariance_eval
  rw [← hK]
  exact hZ.posSemidef_covariance

/-- A Gaussian field law with mean `m` and covariance `K` exists exactly when `K` is positive
semidefinite. -/
theorem exists_isGaussianFieldLaw_iff (m : D → ℝ) :
    (∃ μ, IsGaussianFieldLaw m K μ) ↔ (Matrix.of K).PosSemidef :=
  ⟨fun ⟨_, h⟩ ↦ h.posSemidef, fun hK ↦ exists_isGaussianProcess_coord m K hK⟩

open Classical in
/-- The law `G_D(m, K)` on `D → ℝ` of the Gaussian field with mean `m` and covariance `K`. It is
the Dirac mass at `m` when no such law exists, that is, when `K` is not positive semidefinite. -/
def gaussianFieldLaw (m : D → ℝ) (K : D → D → ℝ) : Measure (D → ℝ) :=
  if h : ∃ μ, IsGaussianFieldLaw m K μ then Classical.choose h else Measure.dirac m

open Classical in
/-- The defining formula of `gaussianFieldLaw`. -/
theorem gaussianFieldLaw_def (m : D → ℝ) (K : D → D → ℝ) :
    gaussianFieldLaw m K =
      if h : ∃ μ, IsGaussianFieldLaw m K μ then Classical.choose h else Measure.dirac m :=
  (rfl)

/-- When a Gaussian field law with mean `m` and covariance `K` exists, `gaussianFieldLaw m K` is
one. -/
theorem isGaussianFieldLaw_gaussianFieldLaw_of_exists (h : ∃ μ, IsGaussianFieldLaw m K μ) :
    IsGaussianFieldLaw m K (gaussianFieldLaw m K) := by
  rw [gaussianFieldLaw_def, dite_eq_left h]
  exact Classical.choose_spec h

instance (m : D → ℝ) (K : D → D → ℝ) : IsProbabilityMeasure (gaussianFieldLaw m K) := by
  by_cases h : ∃ μ, IsGaussianFieldLaw m K μ
  · exact (isGaussianFieldLaw_gaussianFieldLaw_of_exists h).isProbabilityMeasure
  · rw [gaussianFieldLaw_def, dite_eq_right h]
    infer_instance

/-- A Gaussian field law with mean `m` and covariance `K` is `gaussianFieldLaw m K`. -/
theorem IsGaussianFieldLaw.eq_gaussianFieldLaw (h : IsGaussianFieldLaw m K μ) :
    μ = gaussianFieldLaw m K :=
  h.measure_eq (isGaussianFieldLaw_gaussianFieldLaw_of_exists ⟨μ, h⟩)

/-- For a positive semidefinite kernel `K`, `gaussianFieldLaw m K` is a Gaussian field law with
mean `m` and covariance `K`. -/
theorem isGaussianFieldLaw_gaussianFieldLaw (m : D → ℝ) (hK : (Matrix.of K).PosSemidef) :
    IsGaussianFieldLaw m K (gaussianFieldLaw m K) :=
  isGaussianFieldLaw_gaussianFieldLaw_of_exists (exists_isGaussianProcess_coord m K hK)

/-- `gaussianFieldLaw m K` is a Gaussian field law with mean `m` and covariance `K` exactly when
`K` is positive semidefinite. -/
theorem isGaussianFieldLaw_gaussianFieldLaw_iff (m : D → ℝ) :
    IsGaussianFieldLaw m K (gaussianFieldLaw m K) ↔ (Matrix.of K).PosSemidef :=
  ⟨fun h ↦ h.posSemidef, isGaussianFieldLaw_gaussianFieldLaw m⟩

/-- **Existence and uniqueness of the Gaussian field law.** For a positive semidefinite kernel
`K`, a measure on `D → ℝ` is a Gaussian field law with mean `m` and covariance `K` if and only
if it is `gaussianFieldLaw m K`. -/
theorem isGaussianFieldLaw_iff_eq_gaussianFieldLaw (m : D → ℝ) {K : D → D → ℝ}
    (hK : (Matrix.of K).PosSemidef) (μ : Measure (D → ℝ)) :
    IsGaussianFieldLaw m K μ ↔ μ = gaussianFieldLaw m K :=
  ⟨fun h ↦ h.eq_gaussianFieldLaw, fun h ↦ h ▸ isGaussianFieldLaw_gaussianFieldLaw m hK⟩

/-- The law of the paths of a Gaussian process is a Gaussian field law, with the mean and the
covariance of the process, if the random path is almost everywhere measurable. -/
theorem _root_.ProbabilityTheory.IsGaussianProcess.isGaussianFieldLaw_map {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : D → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hm : AEMeasurable (fun ω t ↦ X t ω) P) :
    IsGaussianFieldLaw (fun t ↦ P[X t]) (fun s t ↦ cov[X s, X t; P]) (P.map fun ω t ↦ X t ω) := by
  have := hX.isProbabilityMeasure
  have he (t : D) : Measurable fun x : D → ℝ ↦ x t := measurable_pi_apply t
  refine isGaussianFieldLaw_iff.2 ⟨(Measure.isProbabilityMeasure_map_iff hm).2 this,
    ⟨fun I ↦ ⟨I.measurable_restrict.aemeasurable, ?_⟩⟩,
    fun t ↦ integral_map hm (he t).aestronglyMeasurable,
    fun s t ↦ covariance_map (he s).aestronglyMeasurable (he t).aestronglyMeasurable hm⟩
  rw [AEMeasurable.map_map_of_aemeasurable I.measurable_restrict.aemeasurable hm]
  exact (hX.hasGaussianLaw I).isGaussian_map

/-- Adding a function `c` to the paths of a Gaussian field law adds `c` to its mean and keeps its
covariance. -/
theorem IsGaussianFieldLaw.map_add_right (h : IsGaussianFieldLaw m K μ) (c : D → ℝ) :
    IsGaussianFieldLaw (m + c) K (μ.map (· + c)) := by
  have := h.isProbabilityMeasure
  have hL (t : D) : Integrable (fun x : D → ℝ ↦ x t) μ :=
    (h.memLp_eval t ENNReal.ofNat_ne_top).integrable one_le_two
  have hP : IsGaussianProcess (fun t (x : D → ℝ) ↦ x t + c t) μ :=
    ⟨fun I ↦ (h.isGaussianProcess.hasGaussianLaw I).add_const fun t ↦ c t⟩
  convert hP.isGaussianFieldLaw_map (measurable_add_const c).aemeasurable using 1
  · ext t
    simp [integral_add (hL t) (integrable_const _), h.integral_eval]
  · ext s t
    rw [covariance_add_const_left (hL s), covariance_add_const_right (hL t), h.covariance_eval]

/-- The Dirac mass at `m` is the Gaussian field law with mean `m` and covariance `0`. -/
theorem isGaussianFieldLaw_dirac (m : D → ℝ) : IsGaussianFieldLaw m 0 (Measure.dirac m) := by
  have hmeas (t : D) : StronglyMeasurable fun x : D → ℝ ↦ x t :=
    (measurable_pi_apply t).stronglyMeasurable
  have hmean (t : D) : ∫ x, x t ∂Measure.dirac m = m t := integral_dirac' _ m (hmeas t)
  refine isGaussianFieldLaw_iff.mpr ⟨inferInstance,
    ⟨fun I ↦ ⟨I.measurable_restrict.aemeasurable, ?_⟩⟩, hmean, fun s t ↦ ?_⟩
  · rw [Measure.map_dirac' I.measurable_restrict]
    infer_instance
  · simp [covariance, hmean, integral_dirac' (fun x : D → ℝ ↦ (x s - m s) * (x t - m t)) m
      (((hmeas s).sub stronglyMeasurable_const).mul ((hmeas t).sub stronglyMeasurable_const))]

/-- `gaussianFieldLaw m 0` is the Dirac mass at `m`. -/
@[simp]
theorem gaussianFieldLaw_zero (m : D → ℝ) : gaussianFieldLaw m 0 = Measure.dirac m :=
  (isGaussianFieldLaw_dirac m).eq_gaussianFieldLaw.symm

/-- For a kernel `K` that is not positive semidefinite, `gaussianFieldLaw m K` is the Gaussian
field law with mean `m` and zero covariance. -/
theorem gaussianFieldLaw_of_not_posSemidef (m : D → ℝ) (hK : ¬(Matrix.of K).PosSemidef) :
    gaussianFieldLaw m K = gaussianFieldLaw m 0 := by
  rw [gaussianFieldLaw_zero, gaussianFieldLaw_def,
    dite_eq_right fun h ↦ hK ((exists_isGaussianFieldLaw_iff m).mp h)]

/-- For every kernel `K`, `gaussianFieldLaw m K` is a Gaussian field law with mean `m` and
some positive semidefinite covariance. -/
theorem exists_isGaussianFieldLaw_gaussianFieldLaw (m : D → ℝ) (K : D → D → ℝ) :
    ∃ K', (Matrix.of K').PosSemidef ∧ IsGaussianFieldLaw m K' (gaussianFieldLaw m K) := by
  by_cases hK : (Matrix.of K).PosSemidef
  · exact ⟨K, hK, isGaussianFieldLaw_gaussianFieldLaw m hK⟩
  · refine ⟨0, (isGaussianFieldLaw_dirac m).posSemidef, ?_⟩
    rw [gaussianFieldLaw_of_not_posSemidef m hK, gaussianFieldLaw_zero]
    exact isGaussianFieldLaw_dirac m

end TauCeti
