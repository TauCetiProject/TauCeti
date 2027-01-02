/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.Flat
import TauCeti.MeasureTheory.Group.Translation.Overlap
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Coordinates
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.MeasurableHull
import TauCeti.MeasureTheory.Measure.Prod.NullMeasurable

/-!
# Volume as a mean over flat sections, and the kinematic formula for the volume

Let `K` and `M` be subsets of `ℝ^d = EuclideanSpace ℝ (Fin d)`. This file proves the cases of the
integral-geometric formulas that are instances of Fubini's theorem. The sections formula assumes
that `K` is null-measurable. The kinematic formula allows arbitrary `K` and null-measurable `M`.

* **Sections by flats.** For `k ≤ d`, the `k`-dimensional volume of the section of `K` by an affine
  `k`-flat, integrated over all flats, is the volume of `K`. This is the case `j = k` of Crofton's
  formula `∫ V_j(K ∩ F) μ_k(dF) = c^k_j c^{d-k+j}_d V_{d-k+j}(K)`, in which both constants are `1`.
  The `k`-dimensional volume is the Euclidean Hausdorff measure `μHE[k]`. The identity already
  holds for the flats with a fixed rotation `ϑ`, which are the translates `ϑ (L_k + y)`.
* **Kinematic formula.** The volume of `K ∩ g M`, integrated over the rigid motions `g`, is
  `vol K * vol M`.

For finite volumes the real integrands are integrable. The Bochner identity for motions
requires only one volume to be finite. For convex bodies, volume is the top intrinsic volume
`V_d` (`TauCeti.intrinsicVolume_top`).

## Main results

* `TauCeti.lintegral_euclideanHausdorffMeasure_inter_affineFlat_flatMeasure`: the volume of `K` is
  the integral of the `k`-dimensional volumes of its sections by affine `k`-flats.
* `TauCeti.lintegral_euclideanHausdorffMeasure_inter_affineFlat`: the same for the flats with a
  fixed rotation.
* The kinematic proof uses `MeasureTheory.lintegral_measure_inter_image_add_right`.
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
open scoped ENNReal

variable {d k : ℕ}

namespace TauCeti

/-! ### Sections by flats -/

/-- The point of `ℝ^d` with coordinates `y` for `i ≥ k` and `x` for `i < k`. -/
private def joinCoord (k : ℕ) (y : {i : Fin d // k ≤ i.val} → ℝ)
    (x : EuclideanSpace ℝ {i : Fin d // ¬k ≤ i.val}) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.sumComplEquivProd ℝ fun i : Fin d ↦ k ≤ i.val).symm (WithLp.toLp 2 y, x)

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
  let p := fun i : Fin d ↦ k ≤ i.val
  let e := (EuclideanSpace.sumComplEquivProd ℝ p).toHomeomorph.toMeasurableEquiv
  exact (MeasurePreserving.symm e
    (EuclideanSpace.volume_preserving_sumComplEquivProd p)).comp
      ((PiLp.volume_preserving_toLp {i // p i}).prod
        (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ {i // ¬p i}))))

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
    (toLinearIsometryEquiv g).isometry.comp
      (EuclideanSpace.isometry_sumComplEquivProd_symm_prodMk
        (p := fun i : Fin d ↦ k ≤ i.val) (WithLp.toLp 2 y))
  rw [affineFlat_def, ← range_joinCoord, ← range_comp', ← image_preimage_eq_inter_range,
    hiso.euclideanHausdorffMeasure_image, hvol]

private theorem measurable_rotate_joinCoord :
    Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ ×
        ({i : Fin d // k ≤ i.val} → ℝ) × EuclideanSpace ℝ {i : Fin d // ¬k ≤ i.val} ↦
      toLinearIsometryEquiv q.1 (joinCoord k q.2.1 q.2.2) := by
  simp_rw [← motion_zero]
  exact measurable_motion.comp (measurable_fst.prodMk
    ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))).prodMk
      (measurePreserving_joinCoord.measurable.comp measurable_snd)))

/-- For a measurable set `K`, the `k`-dimensional volume of the section of `K` by the flat
`ϑ (L_k + y)` depends measurably on the parameters `(ϑ, y)`. -/
theorem _root_.MeasurableSet.measurable_euclideanHausdorffMeasure_inter_affineFlat
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : MeasurableSet K) :
    Measurable fun p : Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ) ↦
      μHE[k] (K ∩ affineFlat k p.1 p.2) := by
  rcases le_or_gt k d with hk | hk
  · simp_rw [euclideanHausdorffMeasure_inter_affineFlat hk]
    exact measurable_measure_prodMk_left
      ((measurable_rotate_joinCoord (d := d) (k := k)).comp MeasurableEquiv.prodAssoc.measurable hK)
  · simp [affineFlat_eq_univ hk.le]

/-- **Volume by parallel sections.** For `k ≤ d` and a fixed rotation `ϑ`, the `k`-dimensional
volumes of the sections of a null-measurable set `K` by the flats `ϑ (L_k + y)` integrate over `y`
to the volume of `K`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_affineFlat (hk : k ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : NullMeasurableSet K volume)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    ∫⁻ y, μHE[k] (K ∩ affineFlat k g y) = volume K := by
  have h := (toLinearIsometryEquiv g).measurePreserving.comp
    (measurePreserving_joinCoord (d := d) (k := k))
  simp_rw [euclideanHausdorffMeasure_inter_affineFlat hk]
  rw [← h.measure_preimage hK, Measure.prod_apply₀ (hK.preimage h.quasiMeasurePreserving)]
  simp only [preimage_preimage, Function.comp_apply]

end TauCeti

open TauCeti

/-- For a null-measurable set, section volumes are almost everywhere measurable on flats. -/
theorem MeasureTheory.NullMeasurableSet.aemeasurable_euclideanHausdorffMeasure_inter_affineFlat
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : NullMeasurableSet K volume) :
    AEMeasurable (fun p ↦ μHE[k] (K ∩ affineFlat k p.1 p.2)) (flatMeasure d k) := by
  rcases le_or_gt k d with hk | hk
  · simp_rw [euclideanHausdorffMeasure_inter_affineFlat hk]
    have hq := QuasiMeasurePreserving.prod_of_right (μ := rotationMeasure d)
      (ν := volume.prod volume) (τ := volume)
      (measurable_rotate_joinCoord (d := d) (k := k)).aemeasurable
      (ae_of_all _ fun g ↦ ((toLinearIsometryEquiv g).measurePreserving.comp
        measurePreserving_joinCoord).quasiMeasurePreserving)
    rw [flatMeasure_def]
    exact (hK.preimage (hq.comp (measurePreserving_prodAssoc (rotationMeasure d) volume
      volume).quasiMeasurePreserving)).aemeasurable_measure_prodMk_left
  · simp [affineFlat_eq_univ hk.le]

/-- **Volume as the integral of flat sections**, the case `j = k` of Crofton's formula. For
`k ≤ d` and a null-measurable set `K`, the `k`-dimensional volumes of the sections of `K` by affine
`k`-flats integrate over the flats to the volume of `K`. -/
theorem TauCeti.lintegral_euclideanHausdorffMeasure_inter_affineFlat_flatMeasure (hk : k ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : NullMeasurableSet K volume) :
    ∫⁻ p, μHE[k] (K ∩ affineFlat k p.1 p.2) ∂flatMeasure d k = volume K := by
  have hm := hK.aemeasurable_euclideanHausdorffMeasure_inter_affineFlat (k := k)
  rw [flatMeasure_def] at hm ⊢
  rw [lintegral_prod _ hm]
  simp [lintegral_euclideanHausdorffMeasure_inter_affineFlat hk hK]

namespace MeasureTheory.NullMeasurableSet

/-- For a null-measurable set `K` of finite volume, the `k`-dimensional volume of its section
by an affine `k`-flat is an integrable function of the flat. -/
theorem integrable_euclideanHausdorffMeasure_real_inter_affineFlat_flatMeasure
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : NullMeasurableSet K volume) (hKv : volume K ≠ ∞) :
    Integrable (fun p ↦ μHE[k].real (K ∩ affineFlat k p.1 p.2)) (flatMeasure d k) := by
  rcases le_or_gt k d with hk | hk
  · refine integrable_toReal_of_lintegral_ne_top
      hK.aemeasurable_euclideanHausdorffMeasure_inter_affineFlat ?_
    rwa [lintegral_euclideanHausdorffMeasure_inter_affineFlat_flatMeasure hk hK]
  · have : IsEmpty {i : Fin d // k ≤ i.val} := ⟨fun i ↦ absurd i.property (by lia)⟩
    have : IsFiniteMeasure (flatMeasure d k) := by
      rw [flatMeasure_def, volume_pi, Measure.pi_of_empty]
      infer_instance
    simp [affineFlat_eq_univ hk.le]

end MeasureTheory.NullMeasurableSet

namespace TauCeti

/-- For `k ≤ d` and a null-measurable set `K` of finite volume, the `k`-dimensional volumes of the
sections of `K` by affine `k`-flats have Bochner integral the volume of `K`. -/
theorem integral_euclideanHausdorffMeasure_real_inter_affineFlat_flatMeasure (hk : k ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : NullMeasurableSet K volume) (hKv : volume K ≠ ∞) :
    ∫ p, μHE[k].real (K ∩ affineFlat k p.1 p.2) ∂flatMeasure d k = volume.real K := by
  have hm := hK.aemeasurable_euclideanHausdorffMeasure_inter_affineFlat (k := k)
  have h := lintegral_euclideanHausdorffMeasure_inter_affineFlat_flatMeasure hk hK
  rw [measureReal_def, ← h]
  exact integral_toReal hm (ae_lt_top' hm (h ▸ hKv))

/-! ### The kinematic formula -/

variable {K M : Set (EuclideanSpace ℝ (Fin d))}

/-- For a null-measurable set `M` and any set `K`, the volume of `K ∩ g M` depends measurably on the
parameters of the rigid motion `g`. -/
theorem measurable_volume_inter_image_motion (K : Set (EuclideanSpace ℝ (Fin d)))
    (hM : NullMeasurableSet M volume) :
    Measurable fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      volume (K ∩ motion p.1 p.2 '' M) :=
  Measurable.measure_inter_image
    (f := fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ motion p.1 p.2)
    (measurable_motion.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    (fun p S ↦ volume_image_motion S p.1 p.2) K hM
    (fun p ↦ ((measurableSet_toMeasurable volume M).image_motion p.1 p.2).nullMeasurableSet)

/-- **Kinematic formula for the volume.** For a null-measurable set `M` and any set `K`, the volume
of `K ∩ g M` integrates over the rigid motions `g` to `vol K * vol M`. -/
theorem lintegral_volume_inter_image_motion (K : Set (EuclideanSpace ℝ (Fin d)))
    (hM : NullMeasurableSet M volume) :
    ∫⁻ p, volume (K ∩ motion p.1 p.2 '' M) ∂motionMeasure d = volume K * volume M := by
  rw [motionMeasure_def, lintegral_prod _ (measurable_volume_inter_image_motion K hM).aemeasurable]
  have hrot (g : Matrix.orthogonalGroup (Fin d) ℝ) :
      NullMeasurableSet (toLinearIsometryEquiv g '' M) volume := by
    rw [LinearIsometryEquiv.image_eq_preimage_symm]
    exact hM.preimage (toLinearIsometryEquiv g).symm.measurePreserving.quasiMeasurePreserving
  have hvol (g : Matrix.orthogonalGroup (Fin d) ℝ) :
      volume (toLinearIsometryEquiv g '' M) = volume M :=
    (toLinearIsometryEquiv g).toAffineIsometryEquiv.addHaar_image volume M
  simp_rw [image_motion_eq, lintegral_measure_inter_image_add_right volume K (hrot _),
    hvol, lintegral_const, measure_univ, mul_one]

/-- For sets `K` and `M` of finite volume, `M` null-measurable, the volume of `K ∩ g M` is an
integrable function of the rigid motion `g`. -/
theorem _root_.MeasureTheory.NullMeasurableSet.integrable_volume_real_inter_image_motion
    (hM : NullMeasurableSet M volume)
    (hKv : volume K ≠ ∞) (hMv : volume M ≠ ∞) :
    Integrable (fun p ↦ volume.real (K ∩ motion p.1 p.2 '' M)) (motionMeasure d) :=
  integrable_toReal_of_lintegral_ne_top (measurable_volume_inter_image_motion K hM).aemeasurable
    (lintegral_volume_inter_image_motion K hM ▸ ENNReal.mul_ne_top hKv hMv)

/-- For a null-measurable set `M` and any set `K`, at least one of them of finite volume, the volume
of `K ∩ g M` has Bochner integral `vol K * vol M` over the rigid motions `g`. If the other set has
infinite volume, both sides are `0`. -/
theorem _root_.MeasureTheory.NullMeasurableSet.integral_volume_real_inter_image_motion
    (hM : NullMeasurableSet M volume)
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
