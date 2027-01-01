/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.Moments.SecondOrder
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import TauCeti.MeasureTheory.Measure.Haar.AffineEquiv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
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
probability measure of `T '' K` (`AffineEquiv.map_cond_addHaar`). A dilation by `s`
multiplies volumes by `sⁿ` and covariances by `s²`, which turns the identity covariance of the
uniform measure into volume `1` and covariance `L² • id`.

Isotropic position minimizes the second moment among volume-preserving affine images
(Milman–Pajor): if `K` is in isotropic position and `T '' K` has volume `1`, then
`∫ x in K, ‖x‖² ≤ ∫ x in T '' K, ‖x‖²`, with equality only when `T` is a linear isometry. This is
the case of the uniform measure of `K` in the minimality of scalar covariance
(`TauCeti.IsCenteredWithCovariance.integral_norm_sq_le_integral_norm_sq_comp_affineMap`). No
barycenter condition on `T '' K` is needed. Conversely, this minimum property characterizes
isotropic position among sets of volume `1` with a finite second moment, in particular among convex
bodies of volume `1`.

In the uniqueness and minimality statements the affine bijections may take values in another inner
product space `F`, for instance `EuclideanSpace ℝ (Fin n)`.

## Main definitions

* `TauCeti.IsInIsotropicPosition K L`: `K` has volume `1`, barycenter `0` and covariance
  `L² • id`, with `L > 0`.

## Main results

* `TauCeti.isInIsotropicPosition_iff`: isotropic position in terms of volume, barycenter and second
  moments; `TauCeti.isInIsotropicPosition_iff_covarianceBilin` uses Mathlib's covariance bilinear
  form instead.
* `TauCeti.exists_isInIsotropicPosition_iff`: a set of volume `1` is in isotropic position for some
  `L > 0` as soon as it is centred with covariance `L² • id` for some real `L`.
* `TauCeti.IsInIsotropicPosition.unique`: in positive dimension the constant `L` is determined by
  the set.
* `TauCeti.exists_affineEquiv_isInIsotropicPosition`: a set of positive volume with a finite
  second moment has an affine image in isotropic position.
* `ConvexBody.exists_affineEquiv_isInIsotropicPosition`: so does every convex body with nonempty
  interior.
* `TauCeti.IsInIsotropicPosition.exists_linearIsometryEquiv_eq`: an affine bijection that keeps a
  set in isotropic position is a linear isometry; conversely, linear isometries do
  (`TauCeti.IsInIsotropicPosition.image_linearIsometryEquiv`). The equivalence is
  `TauCeti.IsInIsotropicPosition.image_affineEquiv_iff`.
* `TauCeti.IsInIsotropicPosition.exists_linearIsometryEquiv_comp_eq`: two affine bijections
  putting `K` in isotropic position differ by a linear isometry.
* `TauCeti.IsInIsotropicPosition.integral_norm_sq`: `∫ x in K, ‖x‖² = n L²`.
* `TauCeti.IsInIsotropicPosition.integral_norm_sq_le`: isotropic position minimizes
  `∫ x in T '' K, ‖x‖²` over volume-preserving affine images (Milman–Pajor), with equality only for
  linear isometries (`TauCeti.IsInIsotropicPosition.integral_norm_sq_image_eq_iff`).
* `TauCeti.exists_isInIsotropicPosition_iff_forall_integral_norm_sq_le`,
  `ConvexBody.exists_isInIsotropicPosition_iff_forall_integral_norm_sq_le`: this minimum property
  characterizes isotropic position.

## References

* V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit
  ball of a normed n-dimensional space*, in *Geometric Aspects of Functional Analysis (1987–88)*,
  Lecture Notes in Mathematics 1376, Springer, 1989, pp. 64–104.
* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Sections 2.1 and 2.3.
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

/-- The uniform probability measure of a set in isotropic position is Lebesgue measure on it. -/
theorem cond_eq_restrict (h : IsInIsotropicPosition K L) : volume[|K] = volume.restrict K := by
  rw [ProbabilityTheory.cond, h.volume_eq_one, inv_one, one_smul]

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

/-- `K` is in isotropic position with constant `L` exactly when it has volume `1`, `L > 0`, a finite
second moment, barycenter `0`, and the covariance bilinear form of Lebesgue measure on `K` is `L²`
times the inner product. -/
theorem isInIsotropicPosition_iff_covarianceBilin :
    IsInIsotropicPosition K L ↔ volume K = 1 ∧ 0 < L ∧ MemLp id 2 (volume.restrict K) ∧
      ∫ x in K, x = 0 ∧ ∀ u v : E, covarianceBilin (volume.restrict K) u v = L ^ 2 * ⟪u, v⟫ := by
  have key (h1 : volume K = 1) :
      IsCenteredWithCovariance id (L ^ 2 • LinearMap.id) (volume.restrict K) ↔
        MemLp id 2 (volume.restrict K) ∧ ∫ x in K, x = 0 ∧
          ∀ u v, covarianceBilin (volume.restrict K) u v = L ^ 2 * ⟪u, v⟫ := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [h1]⟩
    simp [isCenteredWithCovariance_iff_covarianceBilin, inner_smul_right]
  exact ⟨fun h ↦ ⟨h.volume_eq_one, h.pos, (key h.volume_eq_one).1 h.isCenteredWithCovariance⟩,
    fun ⟨h1, hL, h⟩ ↦ ⟨h1, hL, (key h1).2 h⟩⟩

/-- A set is in isotropic position for some constant exactly when it has volume `1` and its
covariance is `L² • id` for some real `L`, with barycenter `0`: the constant can then be chosen
positive. -/
theorem exists_isInIsotropicPosition_iff :
    (∃ L : ℝ, IsInIsotropicPosition K L) ↔ volume K = 1 ∧
      ∃ L : ℝ, IsCenteredWithCovariance id (L ^ 2 • LinearMap.id) (volume.restrict K) := by
  refine ⟨fun ⟨L, h⟩ ↦ ⟨h.volume_eq_one, L, h.isCenteredWithCovariance⟩, fun ⟨h1, L, hL⟩ ↦ ?_⟩
  have : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ, h1]⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, h1, one_pos,
      by rwa [Subsingleton.elim ((1 : ℝ) ^ 2 • LinearMap.id) (L ^ 2 • .id)]⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hvar := variance_inner_pos_of_absolutelyContinuous (ρ := volume)
    (IsProbabilityMeasure.ne_zero (volume.restrict K)) aemeasurable_id
    (by rw [Measure.map_id]; exact Measure.restrict_le_self.absolutelyContinuous) hu
    (hL.memLp_inner u)
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hvar.ne' (by simpa using hL.variance_inner u)
  exact ⟨|L|, h1, abs_pos.2 hL0, by rwa [sq_abs]⟩

/-- The image of a set `K` in a finite-dimensional real normed space under an affine bijection `T`
is in isotropic position with constant `L` exactly when it has volume `1`, `L > 0`, and `T`, as a
random vector on `K` with its uniform probability measure, is centred with covariance `L² • id`. The
uniform probability measure is that of any additive Haar measure `μ`. -/
theorem _root_.AffineEquiv.isInIsotropicPosition_image_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] (T : V ≃ᵃ[ℝ] E) (μ : Measure V)
    [μ.IsAddHaarMeasure] {K : Set V} :
    IsInIsotropicPosition (T '' K) L ↔ volume (T '' K) = 1 ∧ 0 < L ∧
      IsCenteredWithCovariance T (L ^ 2 • LinearMap.id) μ[|K] := by
  have : FiniteDimensional ℝ V := T.symm.linear.finiteDimensional
  have key (h1 : volume (T '' K) = 1) :
      IsCenteredWithCovariance id (L ^ 2 • LinearMap.id) (volume.restrict (T '' K)) ↔
        IsCenteredWithCovariance T (L ^ 2 • LinearMap.id) μ[|K] := by
    have hcond : volume.restrict (T '' K) = μ[|K].map T := by
      rw [T.map_cond_addHaar μ volume, ProbabilityTheory.cond, h1, inv_one, one_smul]
    rw [hcond, isCenteredWithCovariance_id_map_iff
      T.measurableEmbedding_of_finiteDimensional.measurable.aemeasurable]
  exact ⟨fun h ↦ ⟨h.volume_eq_one, h.pos, (key h.volume_eq_one).1 h.isCenteredWithCovariance⟩,
    fun ⟨h1, hL, h⟩ ↦ ⟨h1, hL, (key h1).2 h⟩⟩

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
  -- Dilate it by `s = V ^ (-1 / n)`, `V` the volume of `T₀ '' K`, to get volume one.
  have hV : volume (T₀ '' K) = _ := Measure.addHaar_image_affineEquiv volume T₀ K
  have hV0 : volume (T₀ '' K) ≠ 0 := by
    rw [hV]
    exact mul_ne_zero (by simpa using T₀.linear.isUnit_det'.ne_zero) h0
  have hVtop : volume (T₀ '' K) ≠ ∞ := by
    rw [hV]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  have hVpos : 0 < volume.real (T₀ '' K) := ENNReal.toReal_pos hV0 hVtop
  set s : ℝ := (volume.real (T₀ '' K) ^ (finrank ℝ E : ℝ)⁻¹)⁻¹
  have hs : 0 < s := inv_pos.2 (Real.rpow_pos_of_pos hVpos _)
  set T : E ≃ᵃ[ℝ] E := T₀.trans (LinearEquiv.smulOfNeZero ℝ E s hs.ne').toAffineEquiv
  have hTK : T '' K = s • (T₀ '' K) := by
    rw [← Set.image_smul, Set.image_image]
    exact Set.image_congr fun x _ ↦ by simp [T]
  have hvol : volume (T '' K) = 1 := by
    rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
    · have := finrank_zero_iff.1 hn
      exact volume_eq_one_of_subsingleton ((nonempty_of_measure_ne_zero h0).image T)
    rw [hTK]
    exact addHaar_inv_measureReal_rpow_smul_eq_one hn.ne' hVpos
  -- The dilated image has covariance `s² • id` under the uniform measure of `T '' K`.
  have hcov : IsCenteredWithCovariance (fun x ↦ T x) (s ^ 2 • LinearMap.id) P := by
    convert hT₀.const_smul s using 1
    ext x
    simp [T]
  exact ⟨T, s, (T.isInIsotropicPosition_image_iff volume).2 ⟨hvol, hs, hcov⟩⟩

/-- **Isotropic position of a convex body.** Every convex body with nonempty interior has an affine
image in isotropic position. -/
theorem _root_.ConvexBody.exists_affineEquiv_isInIsotropicPosition (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    ∃ (T : E ≃ᵃ[ℝ] E) (L : ℝ), IsInIsotropicPosition (T '' K) L := by
  exact TauCeti.exists_affineEquiv_isInIsotropicPosition
    (Measure.measure_pos_of_nonempty_interior volume hK).ne'
    (continuous_id.memLp_restrict_of_isBounded K.isBounded 2)

namespace IsInIsotropicPosition

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A linear isometry keeps a set in isotropic position, with the same constant. -/
theorem image_linearIsometryEquiv (h : IsInIsotropicPosition K L) (U : E ≃ₗᵢ[ℝ] F) :
    IsInIsotropicPosition (U '' K) L := by
  have hU := U.measurePreserving.restrict_image_emb U.toHomeomorph.measurableEmbedding K
  refine ⟨?_, h.pos, ?_⟩
  · simpa [h.volume_eq_one] using (hU.measure_preimage MeasurableSet.univ.nullMeasurableSet).symm
  rw [← hU.map_eq, isCenteredWithCovariance_id_map_iff U.continuous.aemeasurable]
  exact h.isCenteredWithCovariance.comp_linearIsometryEquiv U

/-- **Uniqueness of isotropic position.** An affine bijection `T` that keeps a set in isotropic
position, with any constant, is a linear isometry. -/
theorem exists_linearIsometryEquiv_eq (h : IsInIsotropicPosition K L) {T : E ≃ᵃ[ℝ] F} {L' : ℝ}
    (hT : IsInIsotropicPosition (T '' K) L') : ∃ U : E ≃ₗᵢ[ℝ] F, ⇑T = U := by
  have := h.isProbabilityMeasure
  have hmap := T.map_restrict_addHaar_of_image_eq (by simp [h.volume_eq_one])
    (hT.volume_eq_one.trans h.volume_eq_one.symm)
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
  set T₁ : E ≃ᵃ[ℝ] F := ((LinearEquiv.smulOfNeZero ℝ E L hL).toAffineEquiv.trans T).trans
    (LinearEquiv.smulOfNeZero ℝ F L'⁻¹ (inv_ne_zero hL')).toAffineEquiv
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
    have := T.symm.injective.subsingleton
    exact Subsingleton.elim _ _
  -- Volume preservation forces `(L' / L) ^ n = 1`, so `L' / L = 1`.
  have hq : 0 < L' / L := div_pos hT.pos h.pos
  have hTK : T '' K = (L' / L) • (U '' K) := by
    rw [← Set.image_smul, Set.image_image]
    exact Set.image_congr fun x _ ↦ hTU x
  have hvol := hT.volume_eq_one
  rw [hTK, Measure.addHaar_smul, (h.image_linearIsometryEquiv U).volume_eq_one, mul_one,
    ENNReal.ofReal_eq_one, abs_of_pos (pow_pos hq _),
    pow_eq_one_iff_of_nonneg hq.le (U.toLinearEquiv.finrank_eq ▸ hn.ne')] at hvol
  rw [hTU, hvol, one_smul]

/-- An affine bijection `T` sends a set in isotropic position to a set in isotropic position, with
any constant, if and only if `T` is a linear isometry. -/
theorem image_affineEquiv_iff (h : IsInIsotropicPosition K L) (T : E ≃ᵃ[ℝ] F) :
    (∃ L' : ℝ, IsInIsotropicPosition (T '' K) L') ↔ ∃ U : E ≃ₗᵢ[ℝ] F, ⇑T = U :=
  ⟨fun ⟨_, hT⟩ ↦ h.exists_linearIsometryEquiv_eq hT,
    fun ⟨U, hU⟩ ↦ ⟨L, hU ▸ h.image_linearIsometryEquiv U⟩⟩

/-- **Isotropic position is unique up to a linear isometry.** If two affine bijections `T₁` and
`T₂` both put `K` in isotropic position, then `T₂ = U ∘ T₁` for a linear isometry `U`. The set `K`
lies in a real affine space without a norm or a measure. -/
theorem exists_linearIsometryEquiv_comp_eq {V P F' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F'] {K : Set P} {T₁ : P ≃ᵃ[ℝ] F} {T₂ : P ≃ᵃ[ℝ] F'}
    {L₁ L₂ : ℝ} (h₁ : IsInIsotropicPosition (T₁ '' K) L₁)
    (h₂ : IsInIsotropicPosition (T₂ '' K) L₂) : ∃ U : F ≃ₗᵢ[ℝ] F', ⇑T₂ = U ∘ T₁ := by
  have himage : (T₁.symm.trans T₂) '' (T₁ '' K) = T₂ '' K := by
    rw [Set.image_image]
    simp
  obtain ⟨U, hU⟩ := h₁.exists_linearIsometryEquiv_eq (himage ▸ h₂)
  exact ⟨U, funext fun x ↦ by simpa using congrFun hU (T₁ x)⟩

/-- An affine bijection which sends a set in isotropic position to a set of volume `1` preserves
Lebesgue measure. -/
theorem measurePreserving_affineEquiv (h : IsInIsotropicPosition K L) {T : E ≃ᵃ[ℝ] F}
    (hT : volume (T '' K) = 1) : MeasurePreserving T :=
  T.measurePreserving_of_addHaar_image_eq (by simp [h.volume_eq_one]) (by simp [h.volume_eq_one])
    (hT.trans h.volume_eq_one.symm)

/-- An affine bijection `T` from the space of a set `K` in isotropic position to another space, with
`T '' K` of volume `1`, becomes an affine map of determinant `±1` after composition with a linear
isometry between the two spaces. -/
private theorem exists_linearIsometryEquiv_abs_det_eq_one (h : IsInIsotropicPosition K L)
    {T : E ≃ᵃ[ℝ] F} (hT : volume (T '' K) = 1) :
    ∃ V : F ≃ₗᵢ[ℝ] E,
      |LinearMap.det (T.trans V.toLinearEquiv.toAffineEquiv).toAffineMap.linear| = 1 := by
  let V : F ≃ₗᵢ[ℝ] E := .ofFinrankEq T.linear.finrank_eq.symm
  let S : E ≃ᵃ[ℝ] E := T.trans V.toLinearEquiv.toAffineEquiv
  have hVT : ⇑S = V ∘ T := funext fun x ↦ by simp [S]
  have hS : MeasurePreserving S :=
    hVT ▸ V.measurePreserving.comp (h.measurePreserving_affineEquiv hT)
  have hSK : volume (S '' K) = volume K := by
    rw [← hS.measure_preimage_emb S.measurableEmbedding_of_finiteDimensional,
      Set.preimage_image_eq K S.injective]
  exact ⟨V, S.toAffineMap.abs_det_linear_eq_one_of_addHaar_image_eq (by simp [h.volume_eq_one])
    (by simp [h.volume_eq_one]) hSK⟩

/-- **Isotropic position minimizes the second moment (Milman–Pajor).** If `K` is in isotropic
position, then every affine image `T '' K` of volume `1` has at least the same second moment:
`∫ x in K, ‖x‖² ≤ ∫ x in T '' K, ‖x‖²`. -/
theorem integral_norm_sq_le (h : IsInIsotropicPosition K L) (T : E ≃ᵃ[ℝ] F)
    (hT : volume (T '' K) = 1) : ∫ x in K, ‖x‖ ^ 2 ≤ ∫ x in T '' K, ‖x‖ ^ 2 := by
  have := h.isProbabilityMeasure
  obtain ⟨V, hV⟩ := h.exists_linearIsometryEquiv_abs_det_eq_one hT
  rw [(h.measurePreserving_affineEquiv hT).setIntegral_image_emb
    T.measurableEmbedding_of_finiteDimensional]
  simpa using
    h.isCenteredWithCovariance.integral_norm_sq_le_integral_norm_sq_comp_affineMap hV.ge

/-- **Equality in the minimality of isotropic position.** If `K` is in isotropic position and `T` is
an affine bijection, possibly to another space, such that `T '' K` has volume `1`, then
`∫ x in T '' K, ‖x‖² = ∫ x in K, ‖x‖²` if and only if `T` is a linear isometry. -/
theorem integral_norm_sq_image_eq_iff (h : IsInIsotropicPosition K L) {T : E ≃ᵃ[ℝ] F}
    (hT : volume (T '' K) = 1) :
    ∫ x in T '' K, ‖x‖ ^ 2 = ∫ x in K, ‖x‖ ^ 2 ↔ ∃ U : E ≃ₗᵢ[ℝ] F, ⇑T = U := by
  have := h.isProbabilityMeasure
  obtain ⟨V, hV⟩ := h.exists_linearIsometryEquiv_abs_det_eq_one hT
  rw [(h.measurePreserving_affineEquiv hT).setIntegral_image_emb
    T.measurableEmbedding_of_finiteDimensional]
  refine ⟨fun heq ↦ ?_, fun ⟨U, hU⟩ ↦ by simp [hU]⟩
  obtain ⟨U, hU⟩ := (h.isCenteredWithCovariance.integral_norm_sq_comp_affineMap_eq_iff h.pos.ne'
    hV.ge).1 (by simpa using heq)
  exact ⟨U.trans V.symm, funext fun x ↦ by simp [← hU]⟩

end IsInIsotropicPosition

/-- The image of a set under a surjective linear isometry is in isotropic position with constant `L`
if and only if the set is. -/
@[simp]
theorem _root_.LinearIsometryEquiv.isInIsotropicPosition_image_iff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (U : E ≃ₗᵢ[ℝ] F) :
    IsInIsotropicPosition (U '' K) L ↔ IsInIsotropicPosition K L :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image_linearIsometryEquiv U.symm,
    fun h ↦ h.image_linearIsometryEquiv U⟩

/-- **The Milman–Pajor characterization of isotropic position.** A set `K` of volume `1` with a
finite second moment is in isotropic position, for some constant, if and only if it has the least
second moment among its images of volume `1` under affine bijections. -/
theorem exists_isInIsotropicPosition_iff_forall_integral_norm_sq_le (h1 : volume K = 1)
    (h2 : MemLp id 2 (volume.restrict K)) :
    (∃ L : ℝ, IsInIsotropicPosition K L) ↔ ∀ T : E ≃ᵃ[ℝ] E, volume (T '' K) = 1 →
      ∫ x in K, ‖x‖ ^ 2 ≤ ∫ x in T '' K, ‖x‖ ^ 2 := by
  refine ⟨fun ⟨_, hK⟩ T hT ↦ hK.integral_norm_sq_le T hT, fun hmin ↦ ?_⟩
  obtain ⟨T, L, hT⟩ := exists_affineEquiv_isInIsotropicPosition (by simp [h1]) h2
  -- `K` is an image of the isotropic set `T '' K` with the same second moment.
  have hsymm : T.symm '' (T '' K) = K := by simp [Set.image_image]
  have hvol : volume (T.symm '' (T '' K)) = 1 := by rw [hsymm, h1]
  have heq := (hT.integral_norm_sq_image_eq_iff hvol).1
    (le_antisymm (by rw [hsymm]; exact hmin T hT.volume_eq_one) (hT.integral_norm_sq_le _ hvol))
  exact hsymm ▸ (hT.image_affineEquiv_iff T.symm).2 heq

/-- **The Milman–Pajor characterization of isotropic position.** A convex body `K` of volume `1` is
in isotropic position, for some constant, if and only if
`∫ x in K, ‖x‖² ≤ ∫ x in T '' K, ‖x‖²` for every affine bijection `T` which preserves its volume. -/
theorem _root_.ConvexBody.exists_isInIsotropicPosition_iff_forall_integral_norm_sq_le
    (K : ConvexBody E) (h1 : volume (K : Set E) = 1) :
    (∃ L : ℝ, IsInIsotropicPosition (K : Set E) L) ↔
      ∀ T : E ≃ᵃ[ℝ] E, volume (T '' (K : Set E)) = 1 →
        ∫ x in (K : Set E), ‖x‖ ^ 2 ≤ ∫ x in T '' (K : Set E), ‖x‖ ^ 2 :=
  TauCeti.exists_isInIsotropicPosition_iff_forall_integral_norm_sq_le h1
    (continuous_id.memLp_restrict_of_isBounded K.isBounded 2)

end TauCeti
