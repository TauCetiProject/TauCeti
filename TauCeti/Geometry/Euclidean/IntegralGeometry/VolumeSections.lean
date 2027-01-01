/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.Flat
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Group.LIntegral

/-!
# Volume as a mean over flat sections, and the kinematic formula for the volume

Let `K` and `M` be subsets of `ℝ^d = EuclideanSpace ℝ (Fin d)`. This file proves the cases of the
integral-geometric formulas that are instances of Fubini's theorem. The set `K` is measurable in the
formula for the sections by flats. In the other two formulas `M` is measurable and `K` is any set.

* **Sections by flats.** For `k ≤ d`, the `k`-dimensional volume of the section of `K` by an affine
  `k`-flat, integrated over all flats, is the volume of `K`. This is the case `j = k` of Crofton's
  formula `∫ V_j(K ∩ F) μ_k(dF) = c^k_j c^{d-k+j}_d V_{d-k+j}(K)`, in which both constants are `1`.
  The `k`-dimensional volume is the Euclidean Hausdorff measure `μHE[k]`. The identity already
  holds for the flats with a fixed rotation `ϑ`, which are the translates `ϑ (L_k + y)`.
* **Translative formula.** The volume of `K ∩ (M + t)`, integrated over the translation vectors
  `t`, is `vol K * vol M`.
* **Kinematic formula.** The volume of `K ∩ g M`, integrated over the rigid motions `g`, is
  `vol K * vol M`.

Each formula is stated first for the lower Lebesgue integral, with the measurability of the
integrand and without a finiteness hypothesis, and then for the Bochner integral, with
integrability, for sets of finite volume (for the integral over translations or motions it is enough
that one of the two sets has finite volume). The latter applies to every convex body, and `vol` is
then the top intrinsic volume `V_d` (`TauCeti.intrinsicVolume_top`).

## Main results

* `TauCeti.lintegral_euclideanHausdorffMeasure_inter_affineFlat_flatMeasure`: the volume of `K` is
  the integral of the `k`-dimensional volumes of its sections by affine `k`-flats.
* `TauCeti.lintegral_euclideanHausdorffMeasure_inter_affineFlat`: the same for the flats with a
  fixed rotation.
* `TauCeti.lintegral_volume_inter_image_add_right`: the translative formula for the volume.
* `TauCeti.lintegral_volume_inter_image_motion`: the kinematic formula for the volume.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 5.1.1,
  p. 172, and Theorem 5.1.2, p. 173.
* M. Kiderlen, *Introduction into integral geometry and stereology*, in E. Spodarev (ed.),
  *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in Mathematics 2068,
  Springer, 2013, Theorem 2.4, p. 27, and Exercise 2.4, p. 26.
-/

public section

noncomputable section

open MeasureTheory Measure Module Set
open Matrix.UnitaryGroup (toLinearIsometryEquiv)
open scoped ENNReal Pointwise

namespace TauCeti

variable {d k : ℕ}

/-! ### Sections by flats -/

/-- The point of `ℝ^d` with coordinates `y` for `i ≥ k` and `x` for `i < k`. -/
private def joinCoord (k : ℕ) (y : {i : Fin d // k ≤ i.val} → ℝ)
    (x : EuclideanSpace ℝ {i : Fin d // ¬k ≤ i.val}) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.sumComplEquivProd ℝ fun i : Fin d ↦ k ≤ i.val).symm (WithLp.toLp 2 y, x)

/-- For fixed `y`, the map `joinCoord k y` is an isometry. -/
private theorem isometry_joinCoord (y : {i : Fin d // k ≤ i.val} → ℝ) :
    Isometry (joinCoord k y) := by
  refine Isometry.of_dist_eq fun x x' ↦ ?_
  have h := EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq
    (p := fun i : Fin d ↦ k ≤ i.val) (joinCoord k y x - joinCoord k y x')
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← h]
  simp [joinCoord]

/-- The range of `joinCoord k y` is the coordinate flat `L_k + y`. -/
private theorem range_joinCoord (y : {i : Fin d // k ≤ i.val} → ℝ) :
    range (joinCoord k y) = standardFlat k y := by
  ext z
  rw [mem_standardFlat]
  refine ⟨?_, fun h ↦ ⟨(EuclideanSpace.sumComplEquivProd ℝ fun i : Fin d ↦ k ≤ i.val) z |>.2, ?_⟩⟩
  · rintro ⟨x, rfl⟩ i
    simp [joinCoord, EuclideanSpace.sumComplEquivProd_symm_apply, i.property]
  · rw [joinCoord, ContinuousLinearEquiv.symm_apply_eq]
    refine Prod.ext ?_ rfl
    ext i
    simp [h i]

/-- Joining the coordinates `i ≥ k` and `i < k` preserves the volume. -/
private theorem measurePreserving_joinCoord : MeasurePreserving
    (fun p : ({i : Fin d // k ≤ i.val} → ℝ) × EuclideanSpace ℝ {i : Fin d // ¬k ≤ i.val} ↦
      joinCoord k p.1 p.2) (volume.prod volume) volume := by
  have h := (PiLp.volume_preserving_toLp (Fin d)).comp
    (((volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) fun i ↦ k ≤ i.val).symm).comp
      ((MeasurePreserving.id (volume : Measure ({i : Fin d // k ≤ i.val} → ℝ))).prod
        (PiLp.volume_preserving_ofLp {i : Fin d // ¬k ≤ i.val})))
  convert h using 1
  ext p i
  simp [joinCoord, EuclideanSpace.sumComplEquivProd_symm_apply,
    MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]

/-- The `k`-dimensional volume of the section of `K` by the flat `ϑ (L_k + y)` is the volume of the
set of coordinates `i < k` of its points. -/
private theorem euclideanHausdorffMeasure_inter_affineFlat (hk : k ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (y : {i : Fin d // k ≤ i.val} → ℝ) :
    μHE[k] (K ∩ affineFlat k g y) =
      volume ((fun x ↦ toLinearIsometryEquiv g (joinCoord k y x)) ⁻¹' K) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ {i : Fin d // ¬k ≤ i.val}) = k := by
    simp [Fintype.card_subtype, Fin.card_filter_val_lt, hk]
  have hvol : (μHE[k] : Measure (EuclideanSpace ℝ {i : Fin d // ¬k ≤ i.val})) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := EuclideanSpace ℝ {i : Fin d // ¬k ≤ i.val})
    rwa [hfin] at h
  have hiso : Isometry fun x ↦ toLinearIsometryEquiv g (joinCoord k y x) :=
    (toLinearIsometryEquiv g).isometry.comp (isometry_joinCoord y)
  rw [affineFlat_def, ← range_joinCoord, ← range_comp', ← image_preimage_eq_inter_range,
    hiso.euclideanHausdorffMeasure_image, hvol]

/-- For `k > d` there are no coordinates `i ≥ k`, and every flat is the whole space. -/
private theorem affineFlat_eq_univ (hk : d < k) (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (y : {i : Fin d // k ≤ i.val} → ℝ) : affineFlat k g y = univ :=
  eq_univ_of_forall fun _ ↦ mem_affineFlat.2 fun i ↦ absurd i.property (by lia)

/-- For a measurable set `K`, the `k`-dimensional volume of the section of `K` by the flat
`ϑ (L_k + y)` depends measurably on the parameters `(ϑ, y)`. -/
theorem measurable_euclideanHausdorffMeasure_inter_affineFlat {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : MeasurableSet K) :
    Measurable fun p : Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ) ↦
      μHE[k] (K ∩ affineFlat k p.1 p.2) := by
  rcases le_or_gt k d with hk | hk
  · simp_rw [euclideanHausdorffMeasure_inter_affineFlat hk]
    have hmap : Measurable fun q : (Matrix.orthogonalGroup (Fin d) ℝ ×
        ({i : Fin d // k ≤ i.val} → ℝ)) × EuclideanSpace ℝ {i : Fin d // ¬k ≤ i.val} ↦
          toLinearIsometryEquiv q.1.1 (joinCoord k q.1.2 q.2) := by
      simp_rw [← motion_zero]
      exact measurable_motion.comp (measurable_fst.fst.prodMk
        ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))).prodMk
          (measurePreserving_joinCoord.measurable.comp
            (measurable_fst.snd.prodMk measurable_snd))))
    exact measurable_measure_prodMk_left (hmap hK)
  · simp [affineFlat_eq_univ hk]

/-- **Volume by parallel sections.** For `k ≤ d` and a fixed rotation `ϑ`, the `k`-dimensional
volumes of the sections of a measurable set `K` by the flats `ϑ (L_k + y)` integrate over `y` to
the volume of `K`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_affineFlat (hk : k ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    ∫⁻ y, μHE[k] (K ∩ affineFlat k g y) = volume K := by
  have h := (toLinearIsometryEquiv g).measurePreserving.comp
    (measurePreserving_joinCoord (d := d) (k := k))
  simp_rw [euclideanHausdorffMeasure_inter_affineFlat hk]
  rw [← h.measure_preimage hK.nullMeasurableSet, Measure.prod_apply (h.measurable hK)]
  simp only [preimage_preimage, Function.comp_apply]

/-- **Volume as the integral of flat sections**, the case `j = k` of Crofton's formula. For
`k ≤ d` and a measurable set `K`, the `k`-dimensional volumes of the sections of `K` by affine
`k`-flats integrate over the flats to the volume of `K`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_affineFlat_flatMeasure (hk : k ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) :
    ∫⁻ p, μHE[k] (K ∩ affineFlat k p.1 p.2) ∂flatMeasure d k = volume K := by
  rw [flatMeasure_def, lintegral_prod _
    (measurable_euclideanHausdorffMeasure_inter_affineFlat hK).aemeasurable]
  simp [lintegral_euclideanHausdorffMeasure_inter_affineFlat hk hK]

/-- For a measurable set `K` of finite volume, the `k`-dimensional volume of the section of `K` by
an affine `k`-flat is an integrable function of the flat. -/
theorem integrable_euclideanHausdorffMeasure_real_inter_affineFlat
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) (hKv : volume K ≠ ∞) :
    Integrable (fun p ↦ μHE[k].real (K ∩ affineFlat k p.1 p.2)) (flatMeasure d k) := by
  rcases le_or_gt k d with hk | hk
  · refine integrable_toReal_of_lintegral_ne_top
      (measurable_euclideanHausdorffMeasure_inter_affineFlat hK).aemeasurable ?_
    rwa [lintegral_euclideanHausdorffMeasure_inter_affineFlat_flatMeasure hk hK]
  · have : IsEmpty {i : Fin d // k ≤ i.val} := ⟨fun i ↦ absurd i.property (by lia)⟩
    have : IsFiniteMeasure (flatMeasure d k) := by
      rw [flatMeasure_def, volume_pi, Measure.pi_of_empty]
      infer_instance
    simp [affineFlat_eq_univ hk]

/-- For `k ≤ d` and a measurable set `K` of finite volume, the `k`-dimensional volumes of the
sections of `K` by affine `k`-flats have Bochner integral the volume of `K`. -/
theorem integral_euclideanHausdorffMeasure_real_inter_affineFlat (hk : k ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) (hKv : volume K ≠ ∞) :
    ∫ p, μHE[k].real (K ∩ affineFlat k p.1 p.2) ∂flatMeasure d k = volume.real K := by
  have hm := measurable_euclideanHausdorffMeasure_inter_affineFlat (k := k) hK
  have h := lintegral_euclideanHausdorffMeasure_inter_affineFlat_flatMeasure hk hK
  rw [measureReal_def, ← h]
  exact integral_toReal hm.aemeasurable (ae_lt_top hm (h ▸ hKv))

/-! ### The translative formula -/

section Translative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K M : Set E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The translate `M + t` in the form used for sets of representations. -/
private theorem image_add_right_eq_vadd_neg_neg (M : Set E) (t : E) :
    (· + t) '' M = t +ᵥ -(-M) := by
  rw [neg_neg, ← image_vadd]
  simp only [vadd_eq_add, add_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The translate of a measurable set is measurable. -/
private theorem measurableSet_image_add_right (hM : MeasurableSet M) (t : E) :
    MeasurableSet ((· + t) '' M) :=
  (measurableEmbedding_addRight t).measurableSet_image.2 hM

/-- For a measurable set `M` and any set `K`, the volume of `K ∩ (M + t)` depends measurably on
`t`. -/
theorem measurable_volume_inter_image_add_right (K : Set E) (hM : MeasurableSet M) :
    Measurable fun t : E ↦ volume (K ∩ (· + t) '' M) := by
  -- `K` may be replaced by a measurable set that contains it.
  simp_rw [← measure_toMeasurable_inter_of_sfinite (measurableSet_image_add_right hM _) K]
  simpa only [image_add_right_eq_vadd_neg_neg] using measurable_measure_inter_vadd_neg
    (ν := volume) (measurableSet_toMeasurable volume K) hM.neg

/-- **Translative formula for the volume.** For a measurable set `M` and any set `K`, the volume of
`K ∩ (M + t)` integrates over the translation vectors `t` to `vol K * vol M`. -/
theorem lintegral_volume_inter_image_add_right (K : Set E) (hM : MeasurableSet M) :
    ∫⁻ t : E, volume (K ∩ (· + t) '' M) = volume K * volume M := by
  simp_rw [← measure_toMeasurable_inter_of_sfinite (measurableSet_image_add_right hM _) K]
  rw [← measure_toMeasurable K]
  simpa only [image_add_right_eq_vadd_neg_neg, Measure.measure_neg] using
    lintegral_measure_inter_vadd_neg (μ := volume) (ν := volume)
      (measurableSet_toMeasurable volume K).nullMeasurableSet hM.neg.nullMeasurableSet

/-- For sets `K` and `M` of finite volume, `M` measurable, the volume of `K ∩ (M + t)` is an
integrable function of `t`. -/
theorem integrable_volume_real_inter_image_add_right (hM : MeasurableSet M)
    (hKv : volume K ≠ ∞) (hMv : volume M ≠ ∞) :
    Integrable fun t : E ↦ volume.real (K ∩ (· + t) '' M) :=
  integrable_toReal_of_lintegral_ne_top (measurable_volume_inter_image_add_right K hM).aemeasurable
    (lintegral_volume_inter_image_add_right K hM ▸ ENNReal.mul_ne_top hKv hMv)

/-- For a measurable set `M` and any set `K`, at least one of them of finite volume, the volume of
`K ∩ (M + t)` has Bochner integral `vol K * vol M` over the translation vectors `t`. If the other
set has infinite volume, both sides are `0`. -/
theorem integral_volume_real_inter_image_add_right (hM : MeasurableSet M)
    (hv : volume K ≠ ∞ ∨ volume M ≠ ∞) :
    ∫ t : E, volume.real (K ∩ (· + t) '' M) = volume.real K * volume.real M := by
  have hlt (t : E) : volume (K ∩ (· + t) '' M) < ∞ := hv.elim
    (fun h ↦ (measure_mono inter_subset_left).trans_lt h.lt_top) fun h ↦
      (measure_mono inter_subset_right).trans_lt
        (by rw [image_add_right, measure_preimage_add_right]; exact h.lt_top)
  simp only [measureReal_def]
  rw [integral_toReal (measurable_volume_inter_image_add_right K hM).aemeasurable (ae_of_all _ hlt),
    lintegral_volume_inter_image_add_right K hM, ENNReal.toReal_mul]

end Translative

/-! ### The kinematic formula -/

variable {K M : Set (EuclideanSpace ℝ (Fin d))}

/-- A rigid motion is a rotation followed by a translation. -/
private theorem image_motion_eq (M : Set (EuclideanSpace ℝ (Fin d)))
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    motion g t '' M = (· + t) '' (toLinearIsometryEquiv g '' M) := by
  simp only [image_image, motion_def]

/-- The image of a measurable set under a rotation is measurable. -/
private theorem measurableSet_image_rotation (hM : MeasurableSet M)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) : MeasurableSet (toLinearIsometryEquiv g '' M) :=
  (toLinearIsometryEquiv g).toHomeomorph.measurableEmbedding.measurableSet_image.2 hM

/-- A rotation does not change the volume of a set. -/
private theorem volume_image_rotation (M : Set (EuclideanSpace ℝ (Fin d)))
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    volume (toLinearIsometryEquiv g '' M) = volume M := by
  rw [LinearIsometryEquiv.image_eq_preimage_symm]
  exact (toLinearIsometryEquiv g).symm.measurePreserving.measure_preimage_emb
    (toLinearIsometryEquiv g).symm.toHomeomorph.measurableEmbedding M

/-- The image of a measurable set under a rigid motion is measurable. -/
private theorem measurableSet_image_motion (hM : MeasurableSet M)
    (p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (motion p.1 p.2 '' M) := by
  rw [image_motion_eq]
  exact measurableSet_image_add_right (measurableSet_image_rotation hM _) _

/-- A rigid motion does not change the volume of a set. -/
private theorem volume_image_motion (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (motion p.1 p.2 '' M) = volume M := by
  rw [image_motion_eq, image_add_right, measure_preimage_add_right, volume_image_rotation]

/-- For a measurable set `M` and any set `K`, the volume of `K ∩ g M` depends measurably on the
parameters of the rigid motion `g`. -/
theorem measurable_volume_inter_image_motion (K : Set (EuclideanSpace ℝ (Fin d)))
    (hM : MeasurableSet M) :
    Measurable fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      volume (K ∩ motion p.1 p.2 '' M) := by
  -- `K` may be replaced by a measurable set that contains it.
  simp_rw [← measure_toMeasurable_inter_of_sfinite (measurableSet_image_motion hM _) K]
  have hK := measurableSet_toMeasurable volume K
  -- The motion `x ↦ ϑ⁻¹ (x - t)` is the inverse of `x ↦ ϑ x + t`.
  have hset (p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) :
      toMeasurable volume K ∩ motion p.1 p.2 '' M =
        {x | x ∈ toMeasurable volume K ∧ motion p.1⁻¹ 0 (x - p.2) ∈ M} := by
    ext x
    refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨_, h, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      rwa [motion_def p.1, add_sub_cancel_right, motion_zero,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply, LinearIsometryEquiv.symm_apply_apply]
    · rw [motion_zero, Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply, motion_def,
        LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
  simp_rw [hset]
  have hmap : Measurable fun q : (Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ motion q.1.1⁻¹ 0 (q.2 - q.1.2) :=
    measurable_motion.comp (measurable_fst.fst.inv.prodMk
      (measurable_const.prodMk (measurable_snd.sub measurable_fst.snd)))
  exact measurable_measure_prodMk_left ((measurable_snd hK).inter (hmap hM))

/-- **Kinematic formula for the volume.** For a measurable set `M` and any set `K`, the volume of
`K ∩ g M` integrates over the rigid motions `g` to `vol K * vol M`. -/
theorem lintegral_volume_inter_image_motion (K : Set (EuclideanSpace ℝ (Fin d)))
    (hM : MeasurableSet M) :
    ∫⁻ p, volume (K ∩ motion p.1 p.2 '' M) ∂motionMeasure d = volume K * volume M := by
  rw [motionMeasure_def, lintegral_prod _ (measurable_volume_inter_image_motion K hM).aemeasurable]
  simp_rw [image_motion_eq, lintegral_volume_inter_image_add_right K
    (measurableSet_image_rotation hM _), volume_image_rotation, lintegral_const,
    measure_univ, mul_one]

/-- For sets `K` and `M` of finite volume, `M` measurable, the volume of `K ∩ g M` is an integrable
function of the rigid motion `g`. -/
theorem integrable_volume_real_inter_image_motion (hM : MeasurableSet M) (hKv : volume K ≠ ∞)
    (hMv : volume M ≠ ∞) :
    Integrable (fun p ↦ volume.real (K ∩ motion p.1 p.2 '' M)) (motionMeasure d) :=
  integrable_toReal_of_lintegral_ne_top (measurable_volume_inter_image_motion K hM).aemeasurable
    (lintegral_volume_inter_image_motion K hM ▸ ENNReal.mul_ne_top hKv hMv)

/-- For a measurable set `M` and any set `K`, at least one of them of finite volume, the volume of
`K ∩ g M` has Bochner integral `vol K * vol M` over the rigid motions `g`. If the other set has
infinite volume, both sides are `0`. -/
theorem integral_volume_real_inter_image_motion (hM : MeasurableSet M)
    (hv : volume K ≠ ∞ ∨ volume M ≠ ∞) :
    ∫ p, volume.real (K ∩ motion p.1 p.2 '' M) ∂motionMeasure d =
      volume.real K * volume.real M := by
  have hlt (p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) :
      volume (K ∩ motion p.1 p.2 '' M) < ∞ := hv.elim
    (fun h ↦ (measure_mono inter_subset_left).trans_lt h.lt_top) fun h ↦
      (measure_mono inter_subset_right).trans_lt (by rw [volume_image_motion]; exact h.lt_top)
  simp only [measureReal_def]
  rw [integral_toReal (measurable_volume_inter_image_motion K hM).aemeasurable (ae_of_all _ hlt),
    lintegral_volume_inter_image_motion K hM, ENNReal.toReal_mul]

end TauCeti
