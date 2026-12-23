/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Slicing.Basic
import TauCeti.Analysis.BoundedVariation.CutByBall.Basic

/-!
# Locally finite perimeter of parallel line sections

Almost every line section of a Lebesgue-measurable set of locally finite perimeter has locally
finite perimeter. The exceptional set of transverse points is chosen once for all compact
subsets of the line. Neither the volume nor the total perimeter of the ambient set needs to be
finite, so the result applies, for example, to unbounded half-spaces.

The local finiteness is stated in the compact-neighbourhood form used by the one-dimensional
structure theory: every compact set has an open neighbourhood of finite perimeter. It permits
that theory to be applied to parallel sections of sets with locally finite perimeter.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.11 (slicing of functions of bounded variation).
* A. Cianchi, N. Fusco, F. Maggi, A. Pratelli, *On the isoperimetric deficit in Gauss space*,
  Amer. J. Math. 133 (2011), Theorem 4.2.
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Almost every parallel line section of a Lebesgue-measurable set of locally finite
perimeter has locally finite perimeter. For each fixed unit direction, one exceptional
transverse null set works for all compact subsets of the line. -/
theorem ae_locallyFinite_perimeter_lineSection {s : Set E} (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → ∃ U : Opens E, K ⊆ (U : Set E) ∧ perimeter volume U s ≠ ∞)
    (e : E) (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ K : Set ℝ, IsCompact K →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
        perimeter volume U {t : ℝ | (y : E) + t • e ∈ s} ≠ ∞ := by
  have hcut := ae_perimeter_inter_ball_lt_top_of_locallyFinite hs hfin (0 : E)
  have hex (n : ℕ) : ∃ r ∈ Ioo (n : ℝ) (n + 1),
      perimeter volume ⊤ (s ∩ ball (0 : E) r) < ∞ := by
    have : (ae (volume.restrict (Ioo (n : ℝ) (n + 1)))).NeBot :=
      ae_restrict_neBot.2 (by simp)
    exact ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hcut)).exists
  choose r hr hP using hex
  have hline (n : ℕ) := ae_perimeter_lineSection_lt_top
    (hs.inter measurableSet_ball.nullMeasurableSet)
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne) (hP n).ne e he
  filter_upwards [ae_all_iff.2 hline] with y hy K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (‖(y : E)‖ + R)
  refine ⟨⟨ball 0 R, isOpen_ball⟩, hKR, ?_⟩
  have hagree : {t : ℝ | (y : E) + t • e ∈ s} ∩ ball 0 R =
      {t : ℝ | (y : E) + t • e ∈ s ∩ ball 0 (r n)} ∩ ball 0 R := by
    ext t
    have hball (ht : t ∈ ball (0 : ℝ) R) : (y : E) + t • e ∈ ball 0 (r n) := by
      rw [mem_ball, dist_zero_right]
      calc ‖(y : E) + t • e‖ ≤ ‖(y : E)‖ + ‖t • e‖ := norm_add_le _ _
        _ = ‖(y : E)‖ + ‖t‖ := by rw [norm_smul, he, mul_one]
        _ < ‖(y : E)‖ + R := by
          have : ‖t‖ < R := by simpa only [mem_ball, dist_zero_right] using ht
          linarith
        _ < r n := hn.trans (hr n).1
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨h.1, hball h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [perimeter_congr_of_inter_eq hagree]
  exact ne_top_of_le_ne_top (hy n).ne (perimeter_mono le_top)

end TauCeti
