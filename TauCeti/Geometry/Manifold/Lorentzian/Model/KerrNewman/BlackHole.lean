/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Horizon
public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Radii

/-!
# The exterior, the interior and the horizons of a Kerr–Newman black hole

Let `M > 0`, `a² + e² ≤ M²` and `Λ = 0`, with the horizon radii `r_- ≤ r_+` of
`TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Radii`. Kerr is the case `e = 0`. This file
describes two regions of the Kerr–Newman spacetime away from the axis `sin θ = 0`.

* The *exterior* `r > r_+`. Kerr-star coordinates extend it to `r > 0`, across the *event horizon*
  `{r = r_+}`, in the subextremal and in the extremal case.
* The *interior* `r_- < r < r_+`, which is nonempty in the subextremal case. There `-∂_r` is
  future-directed timelike. If `a` and `e` are not both `0`, then `r_- > 0` and Kerr-star
  coordinates extend the interior to `0 < r < r_+`, across the *inner horizon* `{r = r_-}`.

Both horizons are null hypersurfaces of the Kerr-star metric on `r > 0`. For `a = e = 0` the radius
`r_- = 0` is the curvature singularity of the Schwarzschild metric, and there is no extension across
it here.

## Main definitions

* `TauCeti.Manifold.kerrNewmanExteriorRadii`, `TauCeti.Manifold.kerrNewmanInteriorRadii`: the open
  intervals `(r_+, ∞)` and `(r_-, r_+)`.

## Main results

* `TauCeti.Manifold.isExtension_kerrNewmanExteriorRadii` and
  `TauCeti.Manifold.isExtension_kerrNewmanInteriorRadii`: the extensions above.
* `TauCeti.Manifold.frontier_range_kerrNewmanExteriorRadii` and
  `TauCeti.Manifold.frontier_range_kerrNewmanInteriorRadii`: the boundaries of the two regions in
  these extensions are the event horizon and the inner horizon.
* `TauCeti.Manifold.not_isInextendible_kerrNewmanExteriorRadii` and
  `TauCeti.Manifold.not_isInextendible_kerrNewmanInteriorRadii`: neither region is inextendible.
* `TauCeti.Manifold.isNullHypersurface_knadsLevelMap_kerrNewmanOuterRadius` and
  `TauCeti.Manifold.isNullHypersurface_knadsLevelMap_kerrNewmanInnerRadius`: the horizons are null.

## References

* R. H. Boyer, R. W. Lindquist, *Maximal analytic extension of the Kerr metric*,
  J. Math. Phys. **8** (1967), 265–281.
* B. O'Neill, *The Geometry of Kerr Black Holes*, A K Peters (1995), Ch. 2.
-/

public section

noncomputable section

open Real Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-- The radii `r > r_+` of the exterior of a Kerr–Newman black hole. -/
def kerrNewmanExteriorRadii (M a e : ℝ) : Opens ℝ := ⟨Ioi (kerrNewmanOuterRadius M a e), isOpen_Ioi⟩

/-- The radii `r_- < r < r_+` of the interior of a Kerr–Newman black hole. -/
def kerrNewmanInteriorRadii (M a e : ℝ) : Opens ℝ :=
  ⟨Ioo (kerrNewmanInnerRadius M a e) (kerrNewmanOuterRadius M a e), isOpen_Ioo⟩

variable {M a e : ℝ} {T P : ℝ → ℝ} {k l : ℕ∞ω}

@[simp]
theorem mem_kerrNewmanExteriorRadii {r : ℝ} :
    r ∈ kerrNewmanExteriorRadii M a e ↔ kerrNewmanOuterRadius M a e < r :=
  Iff.rfl

@[simp]
theorem mem_kerrNewmanInteriorRadii {r : ℝ} : r ∈ kerrNewmanInteriorRadii M a e ↔
    kerrNewmanInnerRadius M a e < r ∧ r < kerrNewmanOuterRadius M a e :=
  Iff.rfl

/-- For `M > 0` the radii of the exterior are positive. -/
theorem kerrNewmanExteriorRadii_le (hM : 0 < M) (a e : ℝ) :
    kerrNewmanExteriorRadii M a e ≤ ⟨Ioi 0, isOpen_Ioi⟩ :=
  fun _ hr ↦ (kerrNewmanOuterRadius_pos hM a e).trans hr

/-- For `M ≥ 0` the radii of the interior lie between `0` and `r_+`. -/
theorem kerrNewmanInteriorRadii_le (hM : 0 ≤ M) (a e : ℝ) :
    kerrNewmanInteriorRadii M a e ≤ ⟨Ioo 0 (kerrNewmanOuterRadius M a e), isOpen_Ioo⟩ :=
  fun _ hr ↦ ⟨(kerrNewmanInnerRadius_nonneg hM a e).trans_lt hr.1, hr.2⟩

/-- The function `Δ_r` is positive in the exterior. -/
theorem knadsDeltaR_pos_of_mem_kerrNewmanExteriorRadii {r : ℝ}
    (hr : r ∈ kerrNewmanExteriorRadii M a e) : 0 < knadsDeltaR M a e 0 r :=
  knadsDeltaR_zero_cosmological_pos_of_kerrNewmanOuterRadius_lt (mem_kerrNewmanExteriorRadii.mp hr)

/-- The function `Δ_r` is negative in the interior. -/
theorem knadsDeltaR_neg_of_mem_kerrNewmanInteriorRadii {r : ℝ}
    (hr : r ∈ kerrNewmanInteriorRadii M a e) : knadsDeltaR M a e 0 r < 0 :=
  knadsDeltaR_zero_cosmological_neg_iff.mpr hr

/-- Kerr-star primitives exist on the exterior. -/
theorem exists_isKerrStarPrimitive_kerrNewmanExteriorRadii (M a e : ℝ) :
    ∃ T P, IsKerrStarPrimitive M a e 0 (kerrNewmanExteriorRadii M a e) T P :=
  exists_isKerrStarPrimitive (kerrNewmanExteriorRadii M a e).isOpen
    fun _ hr ↦ (knadsDeltaR_pos_of_mem_kerrNewmanExteriorRadii hr).ne'

/-- Kerr-star primitives exist on the interior. -/
theorem exists_isKerrStarPrimitive_kerrNewmanInteriorRadii (M a e : ℝ) :
    ∃ T P, IsKerrStarPrimitive M a e 0 (kerrNewmanInteriorRadii M a e) T P :=
  exists_isKerrStarPrimitive (kerrNewmanInteriorRadii M a e).isOpen
    fun _ hr ↦ (knadsDeltaR_neg_of_mem_kerrNewmanInteriorRadii hr).ne

/-! ### The extensions across the horizons -/

/-- **The extension across the event horizon.** For `M > 0`, Kerr-star coordinates embed the
exterior `r > r_+` isometrically in the region `r > 0` with the Kerr-star metric, which contains the
level set `{r = r_+}`. Kerr-star primitives exist by
`exists_isKerrStarPrimitive_kerrNewmanExteriorRadii`. If `a² + e² ≤ M²` then this level set is a
null hypersurface (`isNullHypersurface_knadsLevelMap_kerrNewmanOuterRadius`), in the extremal case
too. -/
theorem isExtension_kerrNewmanExteriorRadii (hM : 0 < M)
    (h : IsKerrStarPrimitive M a e 0 (kerrNewmanExteriorRadii M a e) T P) :
    (knadsLorentzianMetric (knadsRegion a (kerrNewmanExteriorRadii M a e)) M a e 0 (by simp)
      h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion k).val.IsExtension
        (kerrStarLorentzianMetric (knadsRegion a ⟨Ioi 0, isOpen_Ioi⟩) M a e 0 (by simp)
          (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) l).val
        (kerrStarRegionMap a T P (kerrNewmanExteriorRadii_le hM a e)) :=
  h.isExtension _ (by simp) (kerrNewmanOuterRadius_pos hM a e)
    (fun hr ↦ lt_irrefl _ (mem_kerrNewmanExteriorRadii.mp hr))
    (.inr (kerrNewmanOuterRadius_pos hM a e).ne')

/-- **The extension across the inner horizon.** For `M > 0` and `a`, `e` not both `0`, Kerr-star
coordinates embed the interior `r_- < r < r_+` isometrically in the region `0 < r < r_+` with the
Kerr-star metric, which contains the level set `{r = r_-}`. The interior is nonempty for
`a² + e² < M²`, and then this level set is a null hypersurface
(`isNullHypersurface_knadsLevelMap_kerrNewmanInnerRadius`). -/
theorem isExtension_kerrNewmanInteriorRadii (hM : 0 < M) (hae : a ≠ 0 ∨ e ≠ 0)
    (h : IsKerrStarPrimitive M a e 0 (kerrNewmanInteriorRadii M a e) T P) :
    (knadsLorentzianMetric (knadsRegion a (kerrNewmanInteriorRadii M a e)) M a e 0 (by simp)
      h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion k).val.IsExtension
        (kerrStarLorentzianMetric
          (knadsRegion a ⟨Ioo 0 (kerrNewmanOuterRadius M a e), isOpen_Ioo⟩) M a e 0 (by simp)
          (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) l).val
        (kerrStarRegionMap a T P (kerrNewmanInteriorRadii_le hM.le a e)) :=
  have hpos := (kerrNewmanInnerRadius_pos_iff hM).mpr hae
  h.isExtension (r := kerrNewmanInnerRadius M a e / 2) _ (by simp)
    ⟨half_pos hpos,
      (half_lt_self hpos).trans_le (kerrNewmanInnerRadius_le_kerrNewmanOuterRadius M a e)⟩
    (fun hr ↦ (half_lt_self hpos).not_gt (mem_kerrNewmanInteriorRadii.mp hr).1)
    (.inr (half_pos hpos).ne')

/-- **The event horizon is the boundary of the exterior** in the extension to `r > 0`. -/
theorem frontier_range_kerrNewmanExteriorRadii (hM : 0 < M) :
    frontier (range (kerrStarRegionMap a T P (kerrNewmanExteriorRadii_le hM a e))) =
        range (knadsLevelMap a (J := ⟨Ioi 0, isOpen_Ioi⟩) (kerrNewmanOuterRadius_pos hM a e)) := by
  have hI : frontier (kerrNewmanExteriorRadii M a e : Set ℝ) = {kerrNewmanOuterRadius M a e} :=
    frontier_Ioi
  rw [frontier_range_kerrStarRegionMap, range_knadsLevelMap, hI]
  simp only [mem_singleton_iff]

/-- **The inner horizon is the boundary of the interior** in the extension to `0 < r < r_+`, for
`a² + e² < M²` and `a`, `e` not both `0`. -/
theorem frontier_range_kerrNewmanInteriorRadii (hM : 0 < M) (hae : a ≠ 0 ∨ e ≠ 0)
    (hsub : a ^ 2 + e ^ 2 < M ^ 2) :
    frontier (range (kerrStarRegionMap a T P (kerrNewmanInteriorRadii_le hM.le a e))) =
      range (knadsLevelMap a (r₀ := kerrNewmanInnerRadius M a e)
        (J := ⟨Ioo 0 (kerrNewmanOuterRadius M a e), isOpen_Ioo⟩)
          ⟨(kerrNewmanInnerRadius_pos_iff hM).mpr hae,
            kerrNewmanInnerRadius_lt_kerrNewmanOuterRadius_iff.mpr hsub⟩) := by
  have hI : frontier (kerrNewmanInteriorRadii M a e : Set ℝ) =
      {kerrNewmanInnerRadius M a e, kerrNewmanOuterRadius M a e} :=
    frontier_Ioo (kerrNewmanInnerRadius_lt_kerrNewmanOuterRadius_iff.mpr hsub)
  rw [frontier_range_kerrStarRegionMap, range_knadsLevelMap, hI]
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  exact or_iff_left (mem_knadsRegion.mp x.property).1.2.ne

/-- **The exterior is not inextendible**, in any class `C^l` including the analytic one, for
`M > 0`. For `a² + e² ≤ M²` the exterior is the block outside the event horizon; for `a² + e² > M²`
there is no horizon, and the exterior is the region `r > M`. -/
theorem not_isInextendible_kerrNewmanExteriorRadii (hM : 0 < M) :
    ¬ (knadsLorentzianMetric (knadsRegion a (kerrNewmanExteriorRadii M a e)) M a e 0 (by simp)
      (knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion
        fun _ hr ↦ (knadsDeltaR_pos_of_mem_kerrNewmanExteriorRadii hr).ne')
      k).val.IsInextendible l := by
  obtain ⟨T, P, hTP⟩ := exists_isKerrStarPrimitive_kerrNewmanExteriorRadii M a e
  have hpos := kerrNewmanOuterRadius_pos hM a e
  exact hTP.not_isInextendible (kerrNewmanExteriorRadii_le hM a e) (by simp)
    isPreconnected_Ioi (.inr (lt_irrefl 0)) hpos
    fun hr ↦ lt_irrefl _ (mem_kerrNewmanExteriorRadii.mp hr)

/-- **The interior is not inextendible**, in any class `C^l` including the analytic one, for
`a² + e² < M²`. -/
theorem not_isInextendible_kerrNewmanInteriorRadii (hsub : a ^ 2 + e ^ 2 < M ^ 2) :
    ¬ (knadsLorentzianMetric (knadsRegion a (kerrNewmanInteriorRadii M a e)) M a e 0 (by simp)
      (knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion
        fun _ hr ↦ (knadsDeltaR_neg_of_mem_kerrNewmanInteriorRadii hr).ne)
      k).val.IsInextendible l := by
  obtain ⟨T, P, hTP⟩ := exists_isKerrStarPrimitive_kerrNewmanInteriorRadii M a e
  have hM : M ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg a, sq_nonneg e]
  rcases hM.lt_or_gt with hM | hM
  · -- For `M < 0` both radii are at most `0`, and the extension is across `{r = r_-}`.
    have hout := kerrNewmanOuterRadius_nonpos hM.le a e
    exact hTP.not_isInextendible (J := ⟨Iio 0, isOpen_Iio⟩)
      (fun _ hr ↦ (mem_kerrNewmanInteriorRadii.mp hr).2.trans_le hout)
      (by simp) isPreconnected_Iio (.inr (lt_irrefl 0))
      ((kerrNewmanInnerRadius_lt_kerrNewmanOuterRadius_iff.mpr hsub).trans_le hout)
      fun hr ↦ lt_irrefl _ (mem_kerrNewmanInteriorRadii.mp hr).1
  · exact hTP.not_isInextendible (J := ⟨Ioi 0, isOpen_Ioi⟩)
      (fun _ hr ↦ (kerrNewmanInteriorRadii_le hM.le a e hr).1) (by simp)
      isPreconnected_Ioi (.inr (lt_irrefl 0)) (kerrNewmanOuterRadius_pos hM a e)
      fun hr ↦ lt_irrefl _ (mem_kerrNewmanInteriorRadii.mp hr).2

/-! ### The horizons -/

/-- **The event horizon** `{r = r_+}` is a null hypersurface of the Kerr-star metric on `r > 0`, for
`M > 0` and `a² + e² ≤ M²`. -/
theorem isNullHypersurface_knadsLevelMap_kerrNewmanOuterRadius (hM : 0 < M)
    (h : a ^ 2 + e ^ 2 ≤ M ^ 2) :
    (kerrStarLorentzianMetric (knadsRegion a ⟨Ioi 0, isOpen_Ioi⟩) M a e 0 (by simp)
      (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) k).val.IsNullHypersurface
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (knadsLevelMap a (J := ⟨Ioi 0, isOpen_Ioi⟩) (kerrNewmanOuterRadius_pos hM a e)) :=
  (isNullHypersurface_knadsLevelMap_iff _ _ (.inr (kerrNewmanOuterRadius_pos hM a e).ne')).mpr
    ((knadsDeltaR_zero_cosmological_eq_zero_iff_of_le h).mpr (.inr rfl))

/-- **The inner horizon** `{r = r_-}` is a null hypersurface of the Kerr-star metric on `r > 0`, for
`M > 0`, `a² + e² ≤ M²` and `a`, `e` not both `0`. -/
theorem isNullHypersurface_knadsLevelMap_kerrNewmanInnerRadius (hM : 0 < M)
    (h : a ^ 2 + e ^ 2 ≤ M ^ 2) (hae : a ≠ 0 ∨ e ≠ 0) :
    (kerrStarLorentzianMetric (knadsRegion a ⟨Ioi 0, isOpen_Ioi⟩) M a e 0 (by simp)
      (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) k).val.IsNullHypersurface
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (knadsLevelMap a (J := ⟨Ioi 0, isOpen_Ioi⟩)
          ((kerrNewmanInnerRadius_pos_iff hM).mpr hae)) :=
  (isNullHypersurface_knadsLevelMap_iff _ _
    (.inr ((kerrNewmanInnerRadius_pos_iff hM).mpr hae).ne')).mpr
      ((knadsDeltaR_zero_cosmological_eq_zero_iff_of_le h).mpr (.inl rfl))

end TauCeti.Manifold
