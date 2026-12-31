/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.Moments.SecondOrder
import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.Positive.Determinant
import TauCeti.MeasureTheory.Measure.Haar.AffineEquiv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Moments.IsotropicPosition

/-!
# Isotropic position of convex bodies

A set `K` in a finite-dimensional real inner product space `E` is in *isotropic position* with
constant `L > 0`, in Bourgain's normalization (`TauCeti.IsInIsotropicPosition K L`), when it has
volume `1`, its barycenter is `0` and its covariance is `L² • id`:
`∫ x in K, ⟪u, x⟫ ⟪v, x⟫ = L² ⟪u, v⟫` for all `u`, `v`. Then `∫ x in K, ‖x‖² = n L²`, where `n` is
the dimension, and `L` is determined by `K` when `n ≥ 1`. For a convex body `K` this `L` is the
isotropic constant `L_K`, and isotropic position is the normalization under which the slicing
problem and the thin-shell estimates for uniform measures are studied.

Every convex body with nonempty interior, and more generally every set of positive volume with a
finite second moment, has an affine image in isotropic position, and this image is unique up to a
linear isometry. Both statements are transported from the isotropic position of probability
measures (`TauCeti.exists_affineEquiv_isCenteredWithCovariance_id_iff`,
`TauCeti.IsCenteredWithCovariance.comp_affineEquiv_id_iff`) along two facts. The uniform
probability measure `volume[|K]` of `K` is carried by an affine bijection `T` to the uniform
probability measure of `T '' K` (`MeasureTheory.Measure.map_cond_affineEquiv`). A dilation by `s`
multiplies volumes by `sⁿ` and covariances by `s²`, which turns the identity covariance of the
uniform measure into volume `1` and covariance `L² • id`.

Isotropic position minimizes the second moment among volume-preserving affine images
(Milman–Pajor): if `K` is in isotropic position and `T '' K` has volume `1`, then
`∫ x in K, ‖x‖² ≤ ∫ x in T '' K, ‖x‖²`. Writing `T x = T 0 + A x`, the right side is
`L² tr (A† A) + ‖T 0‖²`, `det (A† A) = (det A)² = 1`, and the arithmetic–geometric mean inequality
for the eigenvalues of `A† A` gives `tr (A† A) ≥ n`. No barycenter condition on `T '' K` is
needed: a translation only adds `‖T 0‖²`.

## Main definitions

* `TauCeti.IsInIsotropicPosition K L`: `K` has volume `1`, barycenter `0` and covariance
  `L² • id`, with `L > 0`.

## Main results

* `TauCeti.isInIsotropicPosition_iff`: isotropic position in terms of volume, barycenter and second
  moments.
* `TauCeti.IsInIsotropicPosition.unique`: in positive dimension the constant `L` is determined by
  the set.
* `TauCeti.exists_affineEquiv_isInIsotropicPosition`: a set of positive volume with a finite
  second moment has an affine image in isotropic position.
* `ConvexBody.exists_affineEquiv_isInIsotropicPosition`: so does every convex body with nonempty
  interior.
* `TauCeti.IsInIsotropicPosition.exists_linearIsometryEquiv_eq`: an affine bijection that keeps a
  set in isotropic position is a linear isometry; conversely, linear isometries do
  (`TauCeti.IsInIsotropicPosition.image_linearIsometryEquiv`).
* `TauCeti.IsInIsotropicPosition.exists_linearIsometryEquiv_comp_eq`: two affine bijections
  putting `K` in isotropic position differ by a linear isometry.
* `TauCeti.IsInIsotropicPosition.integral_norm_sq`: `∫ x in K, ‖x‖² = n L²`.
* `TauCeti.IsInIsotropicPosition.integral_norm_sq_le`: isotropic position minimizes
  `∫ x in T '' K, ‖x‖²` over volume-preserving affine images (Milman–Pajor).

## References

* V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit
  ball of a normed n-dimensional space*, in *Geometric Aspects of Functional Analysis (1987–88)*,
  Lecture Notes in Mathematics 1376, Springer, 1989, pp. 64–104.
* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Section 2.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E} {L : ℝ}

/-- **Isotropic position of a set (Bourgain's normalization).** `K` is in isotropic position with
constant `L` when it has volume `1`, `L > 0`, and, under the uniform measure `volume.restrict K`,
the identity is centred with covariance `L² • id`: the barycenter `∫ x in K, x` is `0` and
`∫ x in K, ⟪u, x⟫ ⟪v, x⟫ = L² ⟪u, v⟫` for all `u`, `v`. -/
structure IsInIsotropicPosition (K : Set E) (L : ℝ) : Prop where
  /-- The set has volume one. -/
  volume_eq_one : volume K = 1
  /-- The constant is positive. -/
  pos : 0 < L
  /-- Under the uniform measure on `K`, the identity is centred with covariance `L² • id`. -/
  isCenteredWithCovariance :
    IsCenteredWithCovariance id (L ^ 2 • LinearMap.id) (volume.restrict K)

namespace IsInIsotropicPosition

/-- The uniform measure of a set in isotropic position is a probability measure. -/
theorem isProbabilityMeasure (h : IsInIsotropicPosition K L) :
    IsProbabilityMeasure (volume.restrict K) :=
  ⟨by rw [Measure.restrict_apply_univ, h.volume_eq_one]⟩

/-- A set in isotropic position has barycenter `0`. -/
theorem integral_id (h : IsInIsotropicPosition K L) : ∫ x in K, x = 0 := by
  have := h.isProbabilityMeasure
  exact integral_eq_zero_of_forall_integral_inner_eq_zero ℝ id
    (h.isCenteredWithCovariance.memLp.integrable one_le_two)
    h.isCenteredWithCovariance.integral_inner

/-- The second moments of a set in isotropic position:
`∫ x in K, ⟪u, x⟫ ⟪v, x⟫ = L² ⟪u, v⟫`. -/
theorem integral_inner_mul_inner (h : IsInIsotropicPosition K L) (u v : E) :
    ∫ x in K, ⟪u, x⟫ * ⟪v, x⟫ = L ^ 2 * ⟪u, v⟫ := by
  simpa [inner_smul_right] using h.isCenteredWithCovariance.integral_inner_mul_inner u v

/-- The second moment of a set in isotropic position with constant `L` in dimension `n` is
`∫ x in K, ‖x‖² = n L²`. -/
theorem integral_norm_sq (h : IsInIsotropicPosition K L) :
    ∫ x in K, ‖x‖ ^ 2 = finrank ℝ E * L ^ 2 := by
  have := h.isProbabilityMeasure
  simpa [mul_comm] using h.isCenteredWithCovariance.integral_norm_sq

/-- In positive dimension, the constant of isotropic position is determined by the set. -/
theorem unique [Nontrivial E] {L' : ℝ} (h : IsInIsotropicPosition K L)
    (h' : IsInIsotropicPosition K L') : L = L' := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hsq : L ^ 2 * ⟪u, u⟫ = L' ^ 2 * ⟪u, u⟫ := by
    rw [← h.integral_inner_mul_inner, h'.integral_inner_mul_inner]
  exact (pow_left_inj₀ h.pos.le h'.pos.le two_ne_zero).1
    (mul_right_cancel₀ (inner_self_ne_zero.2 hu) hsq)

end IsInIsotropicPosition

/-- `K` is in isotropic position with constant `L` exactly when it has volume `1`, `L > 0`, a finite
second moment, barycenter `0`, and second moments `∫ x in K, ⟪u, x⟫ ⟪v, x⟫ = L² ⟪u, v⟫`. -/
theorem isInIsotropicPosition_iff :
    IsInIsotropicPosition K L ↔ volume K = 1 ∧ 0 < L ∧ MemLp id 2 (volume.restrict K) ∧
      ∫ x in K, x = 0 ∧ ∀ u v : E, ∫ x in K, ⟪u, x⟫ * ⟪v, x⟫ = L ^ 2 * ⟪u, v⟫ := by
  refine ⟨fun h ↦ ⟨h.volume_eq_one, h.pos, h.isCenteredWithCovariance.memLp, h.integral_id,
    h.integral_inner_mul_inner⟩, fun ⟨hvol, hL, h2, hbar, hcov⟩ ↦ ⟨hvol, hL, h2, fun u ↦ ?_,
    fun u v ↦ by simpa [inner_smul_right] using hcov u v⟩⟩
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 (by simp [hvol])
  rw [integral_inner (h2.integrable one_le_two)]
  simp [hbar]

/-- A set on which the identity has a finite `p`-th moment, `0 < p < ∞`, has finite measure, for a
measure that is finite on balls: `s` lies in `ball 0 1 ∪ {1 ≤ ‖x‖}`, and Chebyshev's inequality
bounds the measure of the second part. -/
private theorem measure_ne_top_of_memLp_id {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    [MeasurableSpace F] {μ : Measure F} [IsFiniteMeasureOnCompacts μ] {s : Set F} {p : ℝ≥0∞}
    (hp : p ≠ 0) (hp' : p ≠ ∞) (h : MemLp id p (μ.restrict s)) : μ s ≠ ∞ := by
  have h1 := h.meas_ge_lt_top hp hp' (ε := 1) one_ne_zero
  have h3 : μ.restrict s (Metric.ball (0 : F) 1) < ∞ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top
  rw [← Measure.restrict_apply_univ]
  refine ne_top_of_le_ne_top (measure_union_lt_top h1 h3).ne (measure_mono fun x _ ↦ ?_)
  by_cases hx : (1 : NNReal) ≤ ‖x‖₊
  · exact Or.inl hx
  · exact Or.inr (mem_ball_zero_iff.2 (by exact_mod_cast not_le.1 hx))

/-- Rescaling by `c⁻¹` turns covariance `c² • S` into `S`. -/
private theorem IsCenteredWithCovariance.inv_smul_of_sq_smul {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : Measure Ω} {X : Ω → F} {S : F →ₗ[ℝ] F}
    {c : ℝ} (h : IsCenteredWithCovariance X (c ^ 2 • S) P) (hc : c ≠ 0) :
    IsCenteredWithCovariance (c⁻¹ • X) S P := by
  simpa [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc)] using h.const_smul c⁻¹

/-- **Existence of isotropic position.** A set `K` of positive volume with a finite second moment
has an affine image in isotropic position. -/
theorem exists_affineEquiv_isInIsotropicPosition (h0 : volume K ≠ 0)
    (h2 : MemLp id 2 (volume.restrict K)) :
    ∃ (T : E ≃ᵃ[ℝ] E) (L : ℝ), IsInIsotropicPosition (T '' K) L := by
  have htop : volume K ≠ ∞ := measure_ne_top_of_memLp_id two_ne_zero ENNReal.ofNat_ne_top h2
  set P := volume[|K]
  have : IsProbabilityMeasure P := cond_isProbabilityMeasure_of_finite h0 htop
  have hP2 : MemLp id 2 P := h2.smul_measure (ENNReal.inv_ne_top.2 h0)
  -- The uniform probability measure on `K` has an isotropic affine image.
  obtain ⟨T₀, hT₀⟩ := (exists_affineEquiv_isCenteredWithCovariance_id_iff hP2).2 fun u hu ↦
    variance_inner_pos_of_absolutelyContinuous (IsProbabilityMeasure.ne_zero P) aemeasurable_id
      (ρ := volume) (by rw [Measure.map_id]; exact cond_absolutelyContinuous) hu (hP2.const_inner u)
  -- Dilate it by `s = (V⁻¹) ^ (1 / n)`, `V` the volume of `T₀ '' K`, to get volume one.
  set V := volume (T₀ '' K)
  have hV : V = _ := Measure.addHaar_image_affineEquiv volume T₀ K
  have hV0 : V ≠ 0 := by
    rw [hV]
    exact mul_ne_zero (by simpa using T₀.linear.isUnit_det'.ne_zero) h0
  have hVtop : V ≠ ∞ := by
    rw [hV]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  set s : ℝ := V⁻¹.toReal ^ (finrank ℝ E : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hVtop) (ENNReal.inv_ne_top.2 hV0)) _
  set T : E ≃ᵃ[ℝ] E := T₀.trans (LinearEquiv.smulOfNeZero ℝ E s hs.ne').toAffineEquiv
  have hTK : T '' K = s • (T₀ '' K) := by
    rw [← Set.image_smul, Set.image_image]
    exact Set.image_congr fun x _ ↦ by simp [T]
  have hvol : volume (T '' K) = 1 := by
    rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
    · have := finrank_zero_iff.1 hn
      exact volume_eq_one_of_subsingleton ((nonempty_of_measure_ne_zero h0).image T)
    have hsn : s ^ finrank ℝ E = V⁻¹.toReal :=
      Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn.ne'
    rw [hTK, Measure.addHaar_smul, abs_of_pos (pow_pos hs _), hsn,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hV0)]
    exact ENNReal.inv_mul_cancel hV0 hVtop
  -- The dilated image has covariance `s² • id` under the uniform measure of `T '' K`.
  have hcov : IsCenteredWithCovariance (fun x ↦ T x) (s ^ 2 • LinearMap.id) P := by
    convert hT₀.const_smul s using 1
    ext x
    simp [T]
  have hmap : P.map T = volume.restrict (T '' K) := by
    rw [Measure.map_cond_affineEquiv, ProbabilityTheory.cond, hvol, inv_one, one_smul]
  refine ⟨T, s, hvol, hs, ?_⟩
  rw [← hmap]
  exact (isCenteredWithCovariance_id_map_iff T.continuous_of_finiteDimensional.aemeasurable).2 hcov

/-- **Isotropic position of a convex body.** Every convex body with nonempty interior has an affine
image in isotropic position. -/
theorem _root_.ConvexBody.exists_affineEquiv_isInIsotropicPosition (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    ∃ (T : E ≃ᵃ[ℝ] E) (L : ℝ), IsInIsotropicPosition (T '' K) L := by
  have : IsFiniteMeasure (volume.restrict (K : Set E)) :=
    isFiniteMeasure_restrict.2 K.isCompact.measure_ne_top
  obtain ⟨C, hC⟩ := K.isCompact.isBounded.exists_norm_le
  exact TauCeti.exists_affineEquiv_isInIsotropicPosition
    (Measure.measure_pos_of_nonempty_interior volume hK).ne'
    (MemLp.of_bound aestronglyMeasurable_id C
      (ae_restrict_of_forall_mem K.isCompact.measurableSet hC))

namespace IsInIsotropicPosition

/-- A linear isometry keeps a set in isotropic position, with the same constant. -/
theorem image_linearIsometryEquiv (h : IsInIsotropicPosition K L) (U : E ≃ₗᵢ[ℝ] E) :
    IsInIsotropicPosition (U '' K) L := by
  have hU := U.measurePreserving.restrict_image_emb U.toHomeomorph.measurableEmbedding K
  have hvol : volume (U '' K) = 1 := by
    rw [← Measure.restrict_apply_univ, ← hU.map_eq, Measure.map_apply hU.measurable .univ,
      Set.preimage_univ, Measure.restrict_apply_univ, h.volume_eq_one]
  refine ⟨hvol, h.pos, ?_⟩
  rw [← hU.map_eq, isCenteredWithCovariance_id_map_iff U.continuous.aemeasurable]
  have hUU : (U.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ (L ^ 2 • LinearMap.id) ∘ₗ
      (U.toLinearEquiv : E →ₗ[ℝ] E).adjoint = L ^ 2 • LinearMap.id := by
    rw [U.adjoint_toLinearMap_eq_symm]
    ext x
    simp
  have hc := h.isCenteredWithCovariance.comp (U.toLinearEquiv : E →ₗ[ℝ] E)
  rw [hUU] at hc
  exact hc

/-- **Uniqueness of isotropic position.** An affine bijection `T` that keeps a set in isotropic
position, with any constant, is a linear isometry. -/
theorem exists_linearIsometryEquiv_eq (h : IsInIsotropicPosition K L) {T : E ≃ᵃ[ℝ] E} {L' : ℝ}
    (hT : IsInIsotropicPosition (T '' K) L') : ∃ U : E ≃ₗᵢ[ℝ] E, ⇑T = U := by
  have := h.isProbabilityMeasure
  have hdet := Measure.abs_det_linear_eq_one_of_measure_image_eq volume (by simp [h.volume_eq_one])
    (by simp [h.volume_eq_one]) (hT.volume_eq_one.trans h.volume_eq_one.symm)
  have hmap := Measure.map_restrict_affineEquiv_of_abs_det_eq_one volume hdet K
  have hL : L ≠ 0 := h.pos.ne'
  have hL' : L' ≠ 0 := hT.pos.ne'
  -- Under the uniform measure of `K`, `L⁻¹ • x` is isotropic, and so is `L'⁻¹ • T x`.
  have hX : IsCenteredWithCovariance (fun x ↦ L⁻¹ • x) LinearMap.id (volume.restrict K) :=
    h.isCenteredWithCovariance.inv_smul_of_sq_smul hL
  have hTc : IsCenteredWithCovariance (fun x ↦ L'⁻¹ • T x) LinearMap.id (volume.restrict K) :=
    ((isCenteredWithCovariance_id_map_iff T.continuous_of_finiteDimensional.aemeasurable).1
      (hmap ▸ hT.isCenteredWithCovariance)).inv_smul_of_sq_smul hL'
  -- The affine bijection `y ↦ L'⁻¹ • T (L • y)` maps the first to the second, so it is a linear
  -- isometry `U`, and `T = (L' / L) • U`.
  set T₁ : E ≃ᵃ[ℝ] E := ((LinearEquiv.smulOfNeZero ℝ E L hL).toAffineEquiv.trans T).trans
    (LinearEquiv.smulOfNeZero ℝ E L'⁻¹ (inv_ne_zero hL')).toAffineEquiv
  obtain ⟨U, hU⟩ := (hX.comp_affineEquiv_id_iff T₁).1 (by
    convert hTc using 3 with x
    simp [T₁, smul_smul, inv_mul_cancel₀ hL])
  have hTU (x : E) : T x = (L' / L) • U x := by
    have hx := congrFun hU (L⁻¹ • x)
    simp only [T₁, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      LinearEquiv.smulOfNeZero_apply, smul_smul, mul_inv_cancel₀ hL, one_smul] at hx
    rw [map_smul] at hx
    calc T x = L' • (L'⁻¹ • T x) := by rw [smul_smul, mul_inv_cancel₀ hL', one_smul]
      _ = (L' / L) • U x := by rw [hx, smul_smul, div_eq_mul_inv]
  refine ⟨U, funext fun x ↦ ?_⟩
  rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
  · have := finrank_zero_iff.1 hn
    exact Subsingleton.elim _ _
  -- Volume preservation forces `(L' / L) ^ n = 1`, so `L' / L = 1`.
  have hlin : (T.linear : E →ₗ[ℝ] E) = (L' / L) • (U.toLinearEquiv : E →ₗ[ℝ] E) := by
    ext y
    have hy : T y = T 0 + T.linear y := by simpa [add_comm] using T.map_vadd 0 y
    have h0 : T 0 = 0 := by rw [hTU, map_zero, smul_zero]
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [← hTU, hy, h0, zero_add]
  have hc : L' / L = 1 := by
    have hq : 0 < L' / L := div_pos hT.pos h.pos
    have hU1 : |LinearMap.det (U.toLinearEquiv : E →ₗ[ℝ] E)| = 1 := by
      rw [← LinearMap.normDet_eq_abs_det]
      exact U.toLinearIsometry.normDet_eq_one
    have hpow : (L' / L) ^ finrank ℝ E = 1 := by
      simpa [hlin, LinearMap.det_smul, abs_mul, hU1, abs_pow, abs_of_pos hq] using hdet
    exact (pow_eq_one_iff_of_nonneg hq.le hn.ne').1 hpow
  rw [hTU, hc, one_smul]

/-- **Isotropic position is unique up to a linear isometry.** If two affine bijections `T₁` and
`T₂` both put `K` in isotropic position, then `T₂ = U ∘ T₁` for a linear isometry `U`. -/
theorem exists_linearIsometryEquiv_comp_eq {T₁ T₂ : E ≃ᵃ[ℝ] E} {L₁ L₂ : ℝ}
    (h₁ : IsInIsotropicPosition (T₁ '' K) L₁) (h₂ : IsInIsotropicPosition (T₂ '' K) L₂) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ⇑T₂ = U ∘ T₁ := by
  have himage : (T₁.symm.trans T₂) '' (T₁ '' K) = T₂ '' K := by
    rw [Set.image_image]
    simp
  obtain ⟨U, hU⟩ := h₁.exists_linearIsometryEquiv_eq (himage ▸ h₂)
  exact ⟨U, funext fun x ↦ by simpa using congrFun hU (T₁ x)⟩

/-- **Isotropic position minimizes the second moment (Milman–Pajor).** If `K` is in isotropic
position, then every affine image `T '' K` of volume `1` has at least the same second moment:
`∫ x in K, ‖x‖² ≤ ∫ x in T '' K, ‖x‖²`. -/
theorem integral_norm_sq_le (h : IsInIsotropicPosition K L) (T : E ≃ᵃ[ℝ] E)
    (hT : volume (T '' K) = 1) : ∫ x in K, ‖x‖ ^ 2 ≤ ∫ x in T '' K, ‖x‖ ^ 2 := by
  have := h.isProbabilityMeasure
  have hdet := Measure.abs_det_linear_eq_one_of_measure_image_eq volume (by simp [h.volume_eq_one])
    (by simp [h.volume_eq_one]) (hT.trans h.volume_eq_one.symm)
  have hmap := Measure.map_restrict_affineEquiv_of_abs_det_eq_one volume hdet K
  set A : E →ₗ[ℝ] E := (T.linear : E →ₗ[ℝ] E)
  have hTx (x : E) : T x = T 0 + A x := by simpa [A, add_comm] using T.map_vadd 0 x
  -- `∫ ‖T x‖² = L² tr (A A†) + ‖T 0‖²` under the uniform measure of `K`.
  have hmoment := (h.isCenteredWithCovariance.comp A).integral_inner_apply_add LinearMap.id (T 0)
  simp only [id_eq, LinearMap.id_apply, LinearMap.id_comp, real_inner_self_eq_norm_sq,
    ← hTx] at hmoment
  rw [← hmap, integral_map T.continuous_of_finiteDimensional.aemeasurable (by fun_prop), hmoment,
    h.integral_norm_sq]
  have htr : LinearMap.trace ℝ E (A ∘ₗ (L ^ 2 • LinearMap.id) ∘ₗ A.adjoint) =
      L ^ 2 * LinearMap.trace ℝ E (A.adjoint ∘ₗ A) := by
    rw [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, map_smul, smul_eq_mul,
      LinearMap.trace_comp_comm']
  -- `det (A† A) = |det A|² = 1`, so the AM–GM inequality gives `tr (A† A) ≥ n`.
  have hpos : (A.adjoint ∘ₗ A).IsPositive := A.isPositive_adjoint_comp_self
  have hdetP : (A.adjoint ∘ₗ A).det = 1 := by
    rw [← LinearMap.normDet_sq, LinearMap.normDet_eq_abs_det, hdet]
    simp
  have hn := hpos.finrank_le_trace_of_det_eq_one hdetP
  rw [htr]
  nlinarith [sq_nonneg L, norm_nonneg (T 0)]

end IsInIsotropicPosition

end TauCeti
