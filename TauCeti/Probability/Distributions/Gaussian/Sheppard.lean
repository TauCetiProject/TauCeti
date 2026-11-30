/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Sheppard's formula: a random hyperplane separates two unit vectors with probability `θ / π`

Let `u` and `v` be unit vectors of a finite-dimensional real inner product space `E` at angle
`θ = arccos ⟪u, v⟫`, and let `g` be a standard Gaussian vector of `E`. The hyperplane `g^⊥`
separates `u` and `v`, in the sense that `⟪g, u⟫` and `⟪g, v⟫` have different signs, with
probability `θ / π`; and `⟪g, u⟫ < 0 ≤ ⟪g, v⟫` holds with probability `θ / (2π)`. Equivalently, two
standard normal variables with correlation `ρ` have different signs with probability
`arccos ρ / π` (Sheppard's formula). This is the probability with which the hyperplane rounding
of Goemans and Williamson cuts the pair of vertices carrying the vectors `u` and `v`.

The inner products only depend on the coordinates of `g` along the orthonormal pair `u`,
`w = (v - ⟪u, v⟫ u) / sin θ`, which are independent standard Gaussians
(`Orthonormal.map_inner_stdGaussian`). In the plane, the event is a cone, so its Gaussian measure
is the uniform measure of an arc of the circle
(`TauCeti.Probability.stdGaussian_eq_uniformSphereMeasure_of_smul_mem`), and a uniform angle lies
in an arc of length `θ` with probability `θ / (2π)`
(`TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle`). The cases `v = u` and `v = -u`,
where the two vectors span a line, are treated directly. The unit-norm hypotheses are needed: for
`u = 0` the signs differ almost surely while `arccos 0 / π = 1 / 2`.

## Main results

* `TauCeti.Probability.stdGaussian_inner_neg_and_inner_nonneg`: the event
  `⟪g, u⟫ < 0 ≤ ⟪g, v⟫` has probability `arccos ⟪u, v⟫ / (2π)`.
* `TauCeti.Probability.stdGaussian_sign_inner_ne`: the signs of `⟪g, u⟫` and `⟪g, v⟫` differ with
  probability `arccos ⟪u, v⟫ / π`.
* `TauCeti.Probability.measureReal_stdGaussian_inner_neg_and_inner_nonneg`,
  `TauCeti.Probability.measureReal_stdGaussian_sign_inner_ne`: the same statements for real-valued
  measures.

## References

* W. F. Sheppard, *On the application of the theory of error to cases of normal distribution and
  normal correlation*, Phil. Trans. R. Soc. Lond. A **192** (1899), 101–167.
* M. X. Goemans and D. P. Williamson, *Improved approximation algorithms for maximum cut and
  satisfiability problems using semidefinite programming*, J. ACM **42** (1995), 1115–1145,
  Lemma 3.2.
* D. P. Williamson and D. B. Shmoys, *The design of approximation algorithms*, Cambridge
  University Press, 2011, Fact 6.4, Corollary 6.6 and Lemma 6.7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

local instance factTwoPiPosSheppard : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- On `(-π/2, 3π/2]`, the arc where `cos t < 0 ≤ cos (t - θ)` lies between `(π/2, π/2 + θ)` and
`[π/2, π/2 + θ]`. -/
private theorem Ioo_subset_setOf_cos_neg_and_cos_sub_nonneg_subset_Icc {θ : ℝ} (h₀ : 0 ≤ θ)
    (hπ : θ ≤ π) :
    Ioo (π / 2) (π / 2 + θ) ⊆ {t | cos t < 0 ∧ 0 ≤ cos (t - θ)} ∩ Ioc (-(π / 2)) (-(π / 2) + 2 * π)
      ∧ {t | cos t < 0 ∧ 0 ≤ cos (t - θ)} ∩ Ioc (-(π / 2)) (-(π / 2) + 2 * π) ⊆
        Icc (π / 2) (π / 2 + θ) := by
  refine ⟨fun t ⟨ht₁, ht₂⟩ ↦ ⟨⟨cos_neg_of_pi_div_two_lt_of_lt ht₁ (by linarith),
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le⟩, by linarith, by linarith⟩,
    fun t ⟨⟨hcos, hcos'⟩, ht₁, ht₂⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra! h
    exact (cos_nonneg_of_mem_Icc ⟨ht₁.le, h.le⟩).not_gt hcos
  · by_contra! h
    rcases lt_or_ge (t - θ) (π + π / 2) with h' | h'
    · exact (cos_neg_of_pi_div_two_lt_of_lt (by linarith) h').not_ge hcos'
    · have ht : t = π / 2 + π := by linarith
      simp [ht, cos_add_pi] at hcos

/-- The planar cone `x 0 < 0 ≤ a · x 0 + b · x 1` is measurable. -/
private theorem measurableSet_euclideanSpace_fin_two_cone (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0 ∧ 0 ≤ a * x 0 + b * x 1} :=
  (measurableSet_lt (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (by fun_prop)
    measurable_const).inter (measurableSet_le (g := fun x : EuclideanSpace ℝ (Fin 2) ↦
      a * x 0 + b * x 1) measurable_const (by fun_prop))

/-- **The planar case.** The standard Gaussian measure of the planar cone
`x 0 < 0 ≤ cos θ · x 0 + sin θ · x 1` is `θ / (2π)` for `0 ≤ θ ≤ π`. -/
private theorem stdGaussian_euclideanSpace_fin_two_cone {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ ≤ π) :
    stdGaussian (EuclideanSpace ℝ (Fin 2)) {x | x 0 < 0 ∧ 0 ≤ cos θ * x 0 + sin θ * x 1} =
      ENNReal.ofReal (θ / (2 * π)) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0 ∧ 0 ≤ cos θ * x 0 + sin θ * x 1}
  have hS : MeasurableSet S := measurableSet_euclideanSpace_fin_two_cone _ _
  have hcone : ∀ x ∈ S, ∀ c : ℝ, 0 < c → c • x ∈ S := fun x ⟨hx₁, hx₂⟩ c hc ↦
    ⟨by simpa using mul_neg_of_pos_of_neg hc hx₁, by
      simpa [mul_left_comm _ c, ← mul_add] using mul_nonneg hc.le hx₂⟩
  set A : Set (AddCircle (2 * π)) := circleSphereHomeomorph ⁻¹' ((↑) ⁻¹' S)
  have hA : MeasurableSet A :=
    (hS.preimage measurable_subtypeVal).preimage circleSphereHomeomorph.measurable
  -- The angles of the arc are `t` with `cos t < 0 ≤ cos (t - θ)`.
  have hpre : QuotientAddGroup.mk ⁻¹' A = {t : ℝ | cos t < 0 ∧ 0 ≤ cos (t - θ)} := by
    ext t
    simp [A, S, cos_sub, mul_comm]
  obtain ⟨hlow, hup⟩ := Ioo_subset_setOf_cos_neg_and_cos_sub_nonneg_subset_Icc h₀ hπ
  have hvol : volume A = ENNReal.ofReal θ := by
    rw [AddCircle.add_projection_respects_measure (2 * π) (-(π / 2)) hA, hpre]
    refine le_antisymm ((measure_mono hup).trans_eq ?_) (le_of_eq_of_le ?_ (measure_mono hlow))
    all_goals simp
  rw [stdGaussian_eq_uniformSphereMeasure_of_smul_mem hS (by simp [S]) hcone,
    ← map_circleSphereHomeomorph_haarAddCircle,
    Measure.map_apply circleSphereHomeomorph.measurable (hS.preimage measurable_subtypeVal),
    ENNReal.ofReal_div_of_pos two_pi_pos,
    ENNReal.eq_div_iff (by simp [pi_pos]) ENNReal.ofReal_ne_top]
  rwa [AddCircle.volume_eq_smul_haarAddCircle, _root_.smul_apply, smul_eq_mul] at hvol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For unit vectors `u` and `v` with `⟪u, v⟫ ≠ ±1`, the vector `w = (v - ⟪u, v⟫ u) / sin θ`,
where `θ = arccos ⟪u, v⟫`, completes `u` to an orthonormal pair with `v = cos θ u + sin θ w`. -/
private theorem exists_orthonormal_eq_smul_add_sin_arccos_smul {u v : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (h₁ : ⟪u, v⟫ ≠ 1) (h₂ : ⟪u, v⟫ ≠ -1) :
    ∃ w : E, Orthonormal ℝ ![u, w] ∧ v = ⟪u, v⟫ • u + sin (arccos ⟪u, v⟫) • w := by
  set c := ⟪u, v⟫ with hc_def
  have hc : |c| ≤ 1 := (abs_real_inner_le_norm u v).trans (by simp [hu, hv])
  have hc₁ : -1 ≤ c := (abs_le.1 hc).1
  have hc₂ : c ≤ 1 := (abs_le.1 hc).2
  have hsin : sin (arccos c) = √(1 - c ^ 2) := sin_arccos c
  set s := sin (arccos c)
  have hs : 0 < s := by
    rw [hsin]
    exact sqrt_pos.2 (by nlinarith [lt_of_le_of_ne hc₁ h₂.symm, lt_of_le_of_ne hc₂ h₁])
  set w := s⁻¹ • (v - c • u)
  have huw : ⟪u, w⟫ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, ← hc_def, hu]
  have hw : ‖w‖ = 1 := by
    have hs2 : s ^ 2 = 1 - c ^ 2 := by rw [hsin, sq_sqrt (by nlinarith)]
    have hnorm : ‖v - c • u‖ ^ 2 = s ^ 2 := by
      rw [@norm_sub_sq_real, norm_smul, real_inner_smul_right, hu, hv, real_inner_comm, ← hc_def,
        hs2, mul_one, norm_eq_abs, sq_abs]
      ring
    rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos hs,
      (sq_eq_sq₀ (norm_nonneg _) hs.le).1 hnorm, inv_mul_cancel₀ hs.ne']
  refine ⟨w, orthonormal_iff_ite.2 fun i j ↦ ?_, by simp [w, smul_smul, hs.ne']⟩
  fin_cases i <;> fin_cases j <;> simp [hu, hw, huw, real_inner_comm u w]

/-- **One side of a random hyperplane.** For unit vectors `u` and `v`, a standard Gaussian vector
`g` satisfies `⟪g, u⟫ < 0 ≤ ⟪g, v⟫` with probability `arccos ⟪u, v⟫ / (2π)`. -/
theorem stdGaussian_inner_neg_and_inner_nonneg {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    stdGaussian E {g | ⟪g, u⟫ < 0 ∧ 0 ≤ ⟪g, v⟫} = ENNReal.ofReal (arccos ⟪u, v⟫ / (2 * π)) := by
  set c := ⟪u, v⟫
  have hc : |c| ≤ 1 := (abs_real_inner_le_norm u v).trans (by simp [hu, hv])
  -- The case `v = u`: the event is empty.
  rcases eq_or_ne c 1 with h₁ | h₁
  · obtain rfl : u = v := (inner_eq_one_iff_of_norm_eq_one hu hv).1 h₁
    have hempty : {g : E | ⟪g, u⟫ < 0 ∧ 0 ≤ ⟪g, u⟫} = ∅ :=
      eq_empty_of_forall_notMem fun g h ↦ h.1.not_ge h.2
    rw [h₁, arccos_one, zero_div, ENNReal.ofReal_zero, hempty, measure_empty]
  -- The case `v = -u`: the event is a half-space.
  rcases eq_or_ne c (-1) with h₂ | h₂
  · obtain rfl : u = -v := (inner_eq_neg_one_iff_of_norm_eq_one hu hv).1 h₂
    have hset : {g : E | ⟪g, -v⟫ < 0 ∧ 0 ≤ ⟪g, v⟫} = (fun g ↦ ⟪g, -v⟫) ⁻¹' Iio 0 := by
      ext g
      simpa [inner_neg_right] using fun h : 0 < ⟪g, v⟫ ↦ h.le
    rw [h₂, arccos_neg_one, hset, ← Measure.map_apply (by fun_prop) measurableSet_Iio,
      map_inner_stdGaussian_of_norm_eq_one (by rwa [norm_neg]),
      gaussianReal_zero_Iio_zero one_ne_zero,
      div_mul_cancel_right₀ pi_pos.ne', ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  -- The general case: `v = c u + sin θ w` for a unit vector `w` orthogonal to `u`.
  have hc₁ : -1 ≤ c := (abs_le.1 hc).1
  have hc₂ : c ≤ 1 := (abs_le.1 hc).2
  obtain ⟨w, hon, hvw⟩ := exists_orthonormal_eq_smul_add_sin_arccos_smul hu hv h₁ h₂
  set s := sin (arccos c)
  have hgv (g : E) : ⟪g, v⟫ = c * ⟪g, u⟫ + s * ⟪g, w⟫ := by
    conv_lhs => rw [hvw]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 < 0 ∧ 0 ≤ cos (arccos c) * x 0 + s * x 1}
  have hS : MeasurableSet S := measurableSet_euclideanSpace_fin_two_cone _ _
  have hset : {g : E | ⟪g, u⟫ < 0 ∧ 0 ≤ ⟪g, v⟫} =
      (fun g ↦ WithLp.toLp 2 fun i ↦ ⟪g, ![u, w] i⟫) ⁻¹' S := by
    ext g
    simp [S, hgv, cos_arccos hc₁ hc₂]
  rw [hset, ← Measure.map_apply (by fun_prop) hS, hon.map_inner_stdGaussian,
    stdGaussian_euclideanSpace_fin_two_cone (arccos_nonneg c) (arccos_le_pi c)]

/-- **Sheppard's formula.** For unit vectors `u` and `v`, the signs of `⟪g, u⟫` and `⟪g, v⟫`
differ with probability `arccos ⟪u, v⟫ / π` under the standard Gaussian: a random hyperplane
separates `u` and `v` with probability proportional to their angle. -/
theorem stdGaussian_sign_inner_ne {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    stdGaussian E {g | SignType.sign ⟪g, u⟫ ≠ SignType.sign ⟪g, v⟫} =
      ENNReal.ofReal (arccos ⟪u, v⟫ / π) := by
  set D := {g : E | SignType.sign ⟪g, u⟫ ≠ SignType.sign ⟪g, v⟫}
  set A₁ := {g : E | ⟪g, u⟫ < 0 ∧ 0 ≤ ⟪g, v⟫}
  set A₂ := {g : E | ⟪g, v⟫ < 0 ∧ 0 ≤ ⟪g, u⟫}
  set Z := {g : E | ⟪g, u⟫ = 0} ∪ {g : E | ⟪g, v⟫ = 0}
  have hZ : stdGaussian E Z = 0 := measure_union_null
    (stdGaussian_setOf_inner_eq_zero (norm_ne_zero_iff.1 (hu ▸ one_ne_zero)))
    (stdGaussian_setOf_inner_eq_zero (norm_ne_zero_iff.1 (hv ▸ one_ne_zero)))
  have hA₂ : MeasurableSet A₂ := by measurability
  have hsub : A₁ ∪ A₂ ⊆ D := by
    rintro g (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> simp only [D, mem_ofPred_eq, sign_neg h₁] <;>
      exact fun h ↦ h₂.not_gt (sign_eq_neg_one_iff.1 (by rw [h]))
  -- Off the null set `Z`, the two signs differ exactly when one inner product is negative and
  -- the other positive.
  have hsup : D ⊆ (A₁ ∪ A₂) ∪ Z := by
    intro g hg
    simp only [D, A₁, A₂, Z, mem_union, mem_ofPred_eq] at hg ⊢
    rcases lt_trichotomy ⟪g, u⟫ 0 with ha | ha | ha <;>
      rcases lt_trichotomy ⟪g, v⟫ 0 with hb | hb | hb <;>
      simp_all [sign_neg, sign_pos, le_of_lt]
  have hD : stdGaussian E D = stdGaussian E (A₁ ∪ A₂) :=
    le_antisymm ((measure_mono hsup).trans ((measure_union_le _ _).trans (by rw [hZ, add_zero])))
      (measure_mono hsub)
  have hdisj : Disjoint A₁ A₂ := disjoint_left.2 fun g h₁ h₂ ↦ h₁.1.not_ge h₂.2
  rw [hD, measure_union hdisj hA₂, stdGaussian_inner_neg_and_inner_nonneg hu hv,
    stdGaussian_inner_neg_and_inner_nonneg hv hu, real_inner_comm,
    ← ENNReal.ofReal_add (div_nonneg (arccos_nonneg _) two_pi_pos.le)
      (div_nonneg (arccos_nonneg _) two_pi_pos.le)]
  congr 1
  field_simp
  ring

/-- **One side of a random hyperplane**, for the real-valued measure. -/
theorem measureReal_stdGaussian_inner_neg_and_inner_nonneg {u v : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    (stdGaussian E).real {g | ⟪g, u⟫ < 0 ∧ 0 ≤ ⟪g, v⟫} = arccos ⟪u, v⟫ / (2 * π) := by
  rw [measureReal_def, stdGaussian_inner_neg_and_inner_nonneg hu hv,
    ENNReal.toReal_ofReal (div_nonneg (arccos_nonneg _) two_pi_pos.le)]

/-- **Sheppard's formula**, for the real-valued measure. -/
theorem measureReal_stdGaussian_sign_inner_ne {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (stdGaussian E).real {g | SignType.sign ⟪g, u⟫ ≠ SignType.sign ⟪g, v⟫} =
      arccos ⟪u, v⟫ / π := by
  rw [measureReal_def, stdGaussian_sign_inner_ne hu hv,
    ENNReal.toReal_ofReal (div_nonneg (arccos_nonneg _) pi_pos.le)]

end TauCeti.Probability
