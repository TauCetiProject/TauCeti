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
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.AffineImage
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Moments.IsotropicPosition

/-!
# Isotropic position of convex bodies

A set `K` in a finite-dimensional real inner product space `E` is in *isotropic position*, in
Bourgain's normalization, when it has volume `1`, barycenter `0`, and covariance operator a multiple
`L² • id` of the identity (`Set.IsInIsotropicPosition`). This is the usual normalization of convex
bodies in the study of volumes of their hyperplane sections. In positive dimension `|L|` is
determined by `K`, and it is the isotropic constant of `K`; in dimension `0` every `L` satisfies the
condition. This notion differs from isotropic position of a probability measure, where the
covariance is the identity: here the volume is normalized, and the covariance is only required to be
a multiple of the identity.

Every convex body with nonempty interior has an affine image in isotropic position
(`ConvexBody.exists_affineEquiv_isInIsotropicPosition_image`), and this image is unique up to a
surjective linear isometry (`Set.IsInIsotropicPosition.exists_linearIsometryEquiv_comp_eq`). Milman
and Pajor characterized isotropic position by a minimum property: a convex body `K` of volume `1` is
in isotropic position if and only if `∫_K ‖x‖² dx ≤ ∫_{T K} ‖x‖² dx` for every affine bijection `T`
which preserves its volume
(`ConvexBody.isInIsotropicPosition_iff_forall_setIntegral_norm_sq_le`). The barycenter of `T K` need
not be `0`.

Convexity plays no role in these statements beyond the finiteness of the second moment, and they are
proved for arbitrary sets of positive volume with a finite second moment.

## Main definitions

* `Set.IsInIsotropicPosition K`: the set `K` has volume `1`, barycenter `0` and covariance operator
  `L² • id` for some real `L`.

## Main results

* `Set.isInIsotropicPosition_iff_covarianceBilin`: the definition in terms of the barycenter and of
  Mathlib's covariance bilinear form.
* `LinearIsometryEquiv.isInIsotropicPosition_image_iff`: invariance under surjective
  linear isometries.
* `Set.exists_affineEquiv_isInIsotropicPosition_image`,
  `ConvexBody.exists_affineEquiv_isInIsotropicPosition_image`: existence of isotropic position.
* `Set.IsInIsotropicPosition.image_affineEquiv_iff`,
  `Set.IsInIsotropicPosition.exists_linearIsometryEquiv_comp_eq`: uniqueness up to a
  surjective linear isometry.
* `Set.IsInIsotropicPosition.setIntegral_norm_sq_le_image`,
  `Set.IsInIsotropicPosition.setIntegral_norm_sq_image_eq_iff`: isotropic position minimizes
  `∫_{T K} ‖x‖² dx`, with equality only for linear isometries `T`.
* `Set.isInIsotropicPosition_iff_forall_setIntegral_norm_sq_le`,
  `ConvexBody.isInIsotropicPosition_iff_forall_setIntegral_norm_sq_le`: this minimum property
  characterizes isotropic position.

## References

* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Section 2.3.
* V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit ball
  of a normed n-dimensional space*, GAFA Seminar 1987–88, Lecture Notes in Mathematics 1376,
  Springer, 1989, 64–104.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module TauCeti
open scoped ENNReal Pointwise RealInnerProductSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

namespace Set

variable {K : Set E}

/-- A set `K` in a finite-dimensional real inner product space is in **isotropic position**, in
Bourgain's normalization, when it has volume `1`, barycenter `0`, and covariance operator
`L ^ 2 • id` for some real number `L`: `∫_K ⟪u, x⟫ ⟪v, x⟫ dx = L ^ 2 * ⟪u, v⟫` for all `u`, `v`. -/
structure IsInIsotropicPosition (K : Set E) : Prop where
  /-- The set has volume one. -/
  volume_eq_one : volume K = 1
  /-- The set has a finite second moment, its barycenter is `0`, and its covariance operator is a
  nonnegative multiple of the identity. -/
  exists_isCenteredWithCovariance :
    ∃ L : ℝ, IsCenteredWithCovariance id (L ^ 2 • LinearMap.id) (volume.restrict K)

/-- A set is in isotropic position exactly when it has volume `1` and a finite second moment, its
barycenter is `0`, and the covariance bilinear form of Lebesgue measure on it is `L ^ 2` times the
inner product for some real `L`. -/
theorem isInIsotropicPosition_iff_covarianceBilin :
    K.IsInIsotropicPosition ↔ volume K = 1 ∧ MemLp id 2 (volume.restrict K) ∧
      ∫ x in K, x = 0 ∧
        ∃ L : ℝ, ∀ u v, covarianceBilin (volume.restrict K) u v = L ^ 2 * ⟪u, v⟫ := by
  have key (h1 : volume K = 1) (L : ℝ) :
      IsCenteredWithCovariance id (L ^ 2 • LinearMap.id) (volume.restrict K) ↔
        MemLp id 2 (volume.restrict K) ∧ ∫ x in K, x = 0 ∧
          ∀ u v, covarianceBilin (volume.restrict K) u v = L ^ 2 * ⟪u, v⟫ := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [h1]⟩
    simp [isCenteredWithCovariance_iff_covarianceBilin, inner_smul_right]
  constructor
  · rintro ⟨h1, L, hL⟩
    obtain ⟨h2, h0, hcov⟩ := (key h1 L).1 hL
    exact ⟨h1, h2, h0, L, hcov⟩
  · rintro ⟨h1, h2, h0, L, hcov⟩
    exact ⟨h1, L, (key h1 L).2 ⟨h2, h0, hcov⟩⟩

end Set

/-- The image of a set `K` in a finite-dimensional real normed space under an affine bijection `T`
is in isotropic position exactly when it has volume `1` and `T`, as a random vector on `K` with its
uniform probability measure, is centred with covariance operator a multiple `L ^ 2 • id` of the
identity. The uniform probability measure is that of any additive Haar measure `μ`. -/
theorem AffineEquiv.isInIsotropicPosition_image_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (T : V ≃ᵃ[ℝ] F)
    (μ : Measure V) [μ.IsAddHaarMeasure] {K : Set V} :
    (T '' K).IsInIsotropicPosition ↔ volume (T '' K) = 1 ∧
      ∃ L : ℝ, IsCenteredWithCovariance T (L ^ 2 • LinearMap.id) μ[|K] := by
  have key (h1 : volume (T '' K) = 1) (L : ℝ) :
      IsCenteredWithCovariance id (L ^ 2 • LinearMap.id) (volume.restrict (T '' K)) ↔
        IsCenteredWithCovariance T (L ^ 2 • LinearMap.id) μ[|K] := by
    have hcond : volume.restrict (T '' K) = μ[|K].map T := by
      rw [T.map_cond_addHaar μ volume, ProbabilityTheory.cond, h1, inv_one, one_smul]
    rw [hcond, isCenteredWithCovariance_id_map_iff
      T.measurableEmbedding_of_finiteDimensional.measurable.aemeasurable]
  exact ⟨fun ⟨h1, L, hL⟩ ↦ ⟨h1, L, (key h1 L).1 hL⟩, fun ⟨h1, L, hL⟩ ↦ ⟨h1, L, (key h1 L).2 hL⟩⟩

namespace Set

variable {K : Set E}

/-- **Existence of isotropic position.** A set of positive volume with a finite second moment has
an image under an affine bijection which is in isotropic position. The volume of the set is then
finite. -/
theorem exists_affineEquiv_isInIsotropicPosition_image (h0 : volume K ≠ 0)
    (h2 : MemLp id 2 (volume.restrict K)) :
    ∃ T : E ≃ᵃ[ℝ] E, (T '' K).IsInIsotropicPosition := by
  have htop : volume K ≠ ∞ := isFiniteMeasure_restrict.1 (h2.isFiniteMeasure_of_id two_ne_zero)
  have hP : IsProbabilityMeasure volume[|K] := cond_isProbabilityMeasure_of_finite h0 htop
  have h2P : MemLp id 2 volume[|K] := h2.smul_measure (ENNReal.inv_ne_top.2 h0)
  -- An affine bijection `T₀` makes the covariance of the uniform measure the identity.
  obtain ⟨T₀, hT₀⟩ := (exists_affineEquiv_isCenteredWithCovariance_id_iff h2P).2 fun u hu ↦
    variance_inner_pos_of_absolutelyContinuous (ρ := volume) (IsProbabilityMeasure.ne_zero _)
      aemeasurable_id (by rw [Measure.map_id]; exact cond_absolutelyContinuous) hu
      (h2P.const_inner u)
  -- A dilation normalizes the volume.
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, c ≠ 0 ∧ volume (c • (T₀ '' K)) = 1 := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact ⟨1, one_ne_zero, volume_eq_one_of_subsingleton
        (((nonempty_of_measure_ne_zero h0).image T₀).smul_set)⟩
    have hv : 0 < volume.real (T₀ '' K) := by
      rw [measureReal_def, Measure.addHaar_image_affineEquiv]
      exact ENNReal.toReal_pos (mul_ne_zero (by simpa using T₀.linear.isUnit_det'.ne_zero) h0)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop)
    exact ⟨_, (inv_pos.2 (Real.rpow_pos_of_pos hv _)).ne',
      addHaar_inv_measureReal_rpow_smul_eq_one finrank_pos.ne' hv⟩
  let T : E ≃ᵃ[ℝ] E := T₀.trans (LinearEquiv.smulOfNeZero ℝ E c hc0).toAffineEquiv
  have hT : ⇑T = c • ⇑T₀ := by ext x; simp [T]
  have hTK : T '' K = c • (T₀ '' K) := by rw [hT, Pi.smul_def, ← image_smul, image_image]
  exact ⟨T, (T.isInIsotropicPosition_image_iff volume).2
    ⟨hTK ▸ hc, c, hT ▸ hT₀.const_smul c⟩⟩

namespace IsInIsotropicPosition

/-- Lebesgue measure on a set in isotropic position is a probability measure. -/
theorem isProbabilityMeasure_restrict (hK : K.IsInIsotropicPosition) :
    IsProbabilityMeasure (volume.restrict K) :=
  ⟨by rw [Measure.restrict_apply_univ, hK.volume_eq_one]⟩

/-- A set in isotropic position has a finite second moment. -/
theorem memLp_id (hK : K.IsInIsotropicPosition) : MemLp id 2 (volume.restrict K) :=
  hK.exists_isCenteredWithCovariance.choose_spec.memLp

/-- The barycenter of a set in isotropic position is `0`. -/
theorem setIntegral_id_eq_zero (hK : K.IsInIsotropicPosition) : ∫ x in K, x = 0 :=
  (isInIsotropicPosition_iff_covarianceBilin.1 hK).2.2.1

/-- The covariance operator of a set in isotropic position is a positive multiple of the
identity. -/
theorem exists_pos_isCenteredWithCovariance (hK : K.IsInIsotropicPosition) :
    ∃ L : ℝ, 0 < L ∧
      IsCenteredWithCovariance id (L ^ 2 • LinearMap.id) (volume.restrict K) := by
  have := hK.isProbabilityMeasure_restrict
  obtain ⟨L, hL⟩ := hK.exists_isCenteredWithCovariance
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, by rwa [Subsingleton.elim ((1 : ℝ) ^ 2 • LinearMap.id) (L ^ 2 • .id)]⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hvar := variance_inner_pos_of_absolutelyContinuous (ρ := volume)
    (IsProbabilityMeasure.ne_zero (volume.restrict K)) aemeasurable_id
    (by rw [Measure.map_id]; exact Measure.restrict_le_self.absolutelyContinuous) hu
    (hL.memLp_inner u)
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact hvar.ne' (by simpa using hL.variance_inner u)
  exact ⟨|L|, abs_pos.2 hL0, by rwa [sq_abs]⟩

/-- An affine bijection which sends a set in isotropic position to a set of volume `1` preserves
Lebesgue measure. -/
theorem measurePreserving_affineEquiv (hK : K.IsInIsotropicPosition) {T : E ≃ᵃ[ℝ] F}
    (hT : volume (T '' K) = 1) : MeasurePreserving T :=
  T.measurePreserving_of_addHaar_image_eq (by simp [hK.volume_eq_one]) (by simp [hK.volume_eq_one])
    (hT.trans hK.volume_eq_one.symm)

/-- An affine bijection `T` from the space of a set `K` in isotropic position to another space, with
`T K` of volume `1`, becomes an affine map of determinant `±1` after composition with a linear
isometry between the two spaces. -/
private theorem exists_linearIsometryEquiv_abs_det_eq_one (hK : K.IsInIsotropicPosition)
    {T : E ≃ᵃ[ℝ] F} (hT : volume (T '' K) = 1) :
    ∃ V : F ≃ₗᵢ[ℝ] E,
      |LinearMap.det (T.trans V.toLinearEquiv.toAffineEquiv).toAffineMap.linear| = 1 := by
  let V : F ≃ₗᵢ[ℝ] E := .ofFinrankEq T.linear.finrank_eq.symm
  let S : E ≃ᵃ[ℝ] E := T.trans V.toLinearEquiv.toAffineEquiv
  have hVT : ⇑S = V ∘ T := funext fun x ↦ by simp [S]
  have hS : MeasurePreserving S :=
    hVT ▸ V.measurePreserving.comp (hK.measurePreserving_affineEquiv hT)
  have hSK : volume (S '' K) = volume K := by
    rw [← hS.measure_preimage_emb S.measurableEmbedding_of_finiteDimensional,
      preimage_image_eq K S.injective]
  exact ⟨V, S.toAffineMap.abs_det_linear_eq_one_of_addHaar_image_eq (by simp [hK.volume_eq_one])
    (by simp [hK.volume_eq_one]) hSK⟩

/-- **Isotropic position minimizes the second moment** (Milman–Pajor). If `K` is in isotropic
position, then `∫_K ‖x‖² dx ≤ ∫_{T K} ‖x‖² dx` for every affine bijection `T`, possibly to another
space, such that `T K` has volume `1`. The barycenter of `T K` is not assumed to be `0`. -/
theorem setIntegral_norm_sq_le_image (hK : K.IsInIsotropicPosition) {T : E ≃ᵃ[ℝ] F}
    (hT : volume (T '' K) = 1) : ∫ x in K, ‖x‖ ^ 2 ≤ ∫ x in T '' K, ‖x‖ ^ 2 := by
  have := hK.isProbabilityMeasure_restrict
  obtain ⟨L, hL⟩ := hK.exists_isCenteredWithCovariance
  obtain ⟨V, hV⟩ := hK.exists_linearIsometryEquiv_abs_det_eq_one hT
  rw [(hK.measurePreserving_affineEquiv hT).setIntegral_image_emb
    T.measurableEmbedding_of_finiteDimensional]
  simpa using hL.integral_norm_sq_le_integral_norm_sq_comp_affineMap hV.ge

/-- **Equality in the minimality of isotropic position.** If `K` is in isotropic position and `T` is
an affine bijection, possibly to another space, such that `T K` has volume `1`, then
`∫_{T K} ‖x‖² dx = ∫_K ‖x‖² dx` if and only if `T` is a linear isometry. -/
theorem setIntegral_norm_sq_image_eq_iff (hK : K.IsInIsotropicPosition) {T : E ≃ᵃ[ℝ] F}
    (hT : volume (T '' K) = 1) :
    ∫ x in T '' K, ‖x‖ ^ 2 = ∫ x in K, ‖x‖ ^ 2 ↔ ∃ U : E ≃ₗᵢ[ℝ] F, ⇑T = U := by
  have := hK.isProbabilityMeasure_restrict
  obtain ⟨L, hL0, hL⟩ := hK.exists_pos_isCenteredWithCovariance
  obtain ⟨V, hV⟩ := hK.exists_linearIsometryEquiv_abs_det_eq_one hT
  rw [(hK.measurePreserving_affineEquiv hT).setIntegral_image_emb
    T.measurableEmbedding_of_finiteDimensional]
  refine ⟨fun heq ↦ ?_, fun ⟨U, hU⟩ ↦ by simp [hU]⟩
  obtain ⟨U, hU⟩ := (hL.integral_norm_sq_comp_affineMap_eq_iff hL0.ne' hV.ge).1 (by simpa using heq)
  exact ⟨U.trans V.symm, funext fun x ↦ by simp [← hU]⟩

/-- The image of a set in isotropic position under a surjective linear isometry is in isotropic
position. -/
theorem image_linearIsometryEquiv (hK : K.IsInIsotropicPosition) (U : E ≃ₗᵢ[ℝ] F) :
    (U '' K).IsInIsotropicPosition := by
  obtain ⟨L, hL⟩ := hK.exists_isCenteredWithCovariance
  have hU := U.measurePreserving.restrict_image_emb U.toHomeomorph.measurableEmbedding K
  refine ⟨?_, L, ?_⟩
  · simpa [hK.volume_eq_one] using (hU.measure_preimage nullMeasurableSet_univ).symm
  · rw [← hU.map_eq, isCenteredWithCovariance_id_map_iff hU.aemeasurable]
    exact hL.comp_linearIsometryEquiv U

/-- **Uniqueness of isotropic position.** An affine bijection `T` sends a set in isotropic position
to a set in isotropic position if and only if `T` is a linear isometry. -/
theorem image_affineEquiv_iff (hK : K.IsInIsotropicPosition) (T : E ≃ᵃ[ℝ] F) :
    (T '' K).IsInIsotropicPosition ↔ ∃ U : E ≃ₗᵢ[ℝ] F, ⇑T = U := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hU⟩ ↦ hU ▸ hK.image_linearIsometryEquiv U⟩
  -- Both `K` and `T K` minimize the second moment, so the two second moments are equal.
  have hsymm : T.symm '' (T '' K) = K := by simp [image_image]
  have hle := h.setIntegral_norm_sq_le_image (T := T.symm) (by rw [hsymm, hK.volume_eq_one])
  rw [hsymm] at hle
  exact (hK.setIntegral_norm_sq_image_eq_iff h.volume_eq_one).1
    (hle.antisymm (hK.setIntegral_norm_sq_le_image h.volume_eq_one))

/-- **Isotropic position is unique up to a linear isometry.** If two affine bijections `T₁` and `T₂`
both put the set `K` in isotropic position, then `T₂ = U ∘ T₁` for a surjective linear isometry `U`.
The set `K` lies in a real affine space without a norm or a measure. -/
theorem exists_linearIsometryEquiv_comp_eq {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {K : Set P} {T₁ : P ≃ᵃ[ℝ] F} {T₂ : P ≃ᵃ[ℝ] G}
    (h₁ : (T₁ '' K).IsInIsotropicPosition) (h₂ : (T₂ '' K).IsInIsotropicPosition) :
    ∃ U : F ≃ₗᵢ[ℝ] G, ⇑T₂ = U ∘ T₁ := by
  have h : (T₁.symm.trans T₂) '' (T₁ '' K) = T₂ '' K := by simp [image_image]
  obtain ⟨U, hU⟩ := (h₁.image_affineEquiv_iff (T₁.symm.trans T₂)).1 (h ▸ h₂)
  exact ⟨U, funext fun x ↦ by simpa using congr_fun hU (T₁ x)⟩

end IsInIsotropicPosition

end Set

/-- The image of a set under a surjective linear isometry is in isotropic position if and only if
the set is. -/
@[simp]
theorem LinearIsometryEquiv.isInIsotropicPosition_image_iff (U : E ≃ₗᵢ[ℝ] F) {K : Set E} :
    (U '' K).IsInIsotropicPosition ↔ K.IsInIsotropicPosition :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image_linearIsometryEquiv U.symm,
    fun h ↦ h.image_linearIsometryEquiv U⟩

namespace Set

variable {K : Set E}

/-- **The Milman–Pajor characterization of isotropic position.** A set `K` of volume `1` with a
finite second moment is in isotropic position if and only if it has the least second moment among
its images of volume `1` under affine bijections. -/
theorem isInIsotropicPosition_iff_forall_setIntegral_norm_sq_le (h1 : volume K = 1)
    (h2 : MemLp id 2 (volume.restrict K)) :
    K.IsInIsotropicPosition ↔ ∀ T : E ≃ᵃ[ℝ] E, volume (T '' K) = 1 →
      ∫ x in K, ‖x‖ ^ 2 ≤ ∫ x in T '' K, ‖x‖ ^ 2 := by
  refine ⟨fun hK T hT ↦ hK.setIntegral_norm_sq_le_image hT, fun hmin ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_affineEquiv_isInIsotropicPosition_image (by simp [h1]) h2
  -- `K` is an image of the isotropic set `T K` with the same second moment.
  have hsymm : T.symm '' (T '' K) = K := by simp [image_image]
  have hvol : volume (T.symm '' (T '' K)) = 1 := by rw [hsymm, h1]
  have hle := hT.setIntegral_norm_sq_le_image hvol
  have heq := (hT.setIntegral_norm_sq_image_eq_iff hvol).1
    (le_antisymm (by rw [hsymm]; exact hmin T hT.volume_eq_one) hle)
  exact hsymm ▸ (hT.image_affineEquiv_iff T.symm).2 heq

end Set

namespace ConvexBody

/-- **Existence of isotropic position for convex bodies.** A convex body with nonempty interior has
an image under an affine bijection which is in isotropic position. By
`Set.IsInIsotropicPosition.exists_linearIsometryEquiv_comp_eq` it is unique up to a
surjective linear isometry. -/
theorem exists_affineEquiv_isInIsotropicPosition_image {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    ∃ T : E ≃ᵃ[ℝ] E, (T '' (K : Set E)).IsInIsotropicPosition :=
  Set.exists_affineEquiv_isInIsotropicPosition_image
    (Measure.measure_pos_of_nonempty_interior volume hK).ne'
    (continuous_id.memLp_restrict_of_isBounded K.isBounded 2)

/-- **The Milman–Pajor characterization of isotropic position.** A convex body `K` of volume `1` is
in isotropic position if and only if `∫_K ‖x‖² dx ≤ ∫_{T K} ‖x‖² dx` for every affine bijection `T`
which preserves its volume. -/
theorem isInIsotropicPosition_iff_forall_setIntegral_norm_sq_le {K : ConvexBody E}
    (h1 : volume (K : Set E) = 1) :
    (K : Set E).IsInIsotropicPosition ↔ ∀ T : E ≃ᵃ[ℝ] E, volume (T '' (K : Set E)) = 1 →
      ∫ x in (K : Set E), ‖x‖ ^ 2 ≤ ∫ x in T '' (K : Set E), ‖x‖ ^ 2 :=
  Set.isInIsotropicPosition_iff_forall_setIntegral_norm_sq_le h1
    (continuous_id.memLp_restrict_of_isBounded K.isBounded 2)

end ConvexBody
