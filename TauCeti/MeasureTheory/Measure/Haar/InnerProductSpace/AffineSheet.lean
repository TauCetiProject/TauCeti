/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.Projection.Ball
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Horizontal Haar marginals and one-sheet rigidity for plane-invariant measures

Let a measure be invariant under translations along a finite-dimensional plane. On each normal
strip where its horizontal marginal is finite on compact sets, that marginal is a (possibly zero)
multiple of the volume of the plane. This applies to each bounded strip if the measure is finite
on balls. If the normal projection of a point lies in the interior of the strip, and arbitrarily
small positive-radius balls about that point have mass at least the volume of a ball of the same
radius in the plane, the marginal dominates the volume of the plane. Two separated strips would
force global growth at least twice that of the plane. The ambient space may be
infinite-dimensional.
-/

public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The horizontal marginal of a measure restricted to a bounded normal strip is finite on compact
sets if the measure is finite on balls. -/
theorem isFiniteMeasureOnCompacts_map_restrict_preimage_orthogonalProjectionOnto_orthogonal
    (S : Submodule ℝ V) [S.HasOrthogonalProjection] (μ : Measure V)
    (hμ : ∀ R, μ (ball (0 : V) R) ≠ ∞) {D : Set Sᗮ} (hD : Bornology.IsBounded D) :
    IsFiniteMeasureOnCompacts
      ((μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map S.orthogonalProjectionOnto) := by
  refine ⟨fun K hK ↦ ?_⟩
  have hp := S.orthogonalProjectionOnto.continuous.measurable
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨B, hB⟩ := hD.subset_closedBall 0
  rw [Measure.map_apply hp hK.measurableSet, Measure.restrict_apply (hp hK.measurableSet)]
  exact (measure_mono ((inter_subset_inter_left _ (preimage_mono hR)).trans
    (S.preimage_orthogonalProjectionOnto_ball_inter_preimage_subset_ball hB))).trans_lt
      (hμ (R + B)).lt_top

/-- The horizontal marginal of a measure restricted to a normal strip is a multiple of horizontal
volume if the measure is invariant under horizontal translations and the marginal is finite on
compact sets. -/
theorem exists_map_restrict_preimage_orthogonalProjectionOnto_orthogonal_eq_smul_volume
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] (μ : Measure V)
    (hμ : ∀ v : S, μ.map ((v : V) + ·) = μ) (D : Set Sᗮ)
    [IsFiniteMeasureOnCompacts
      ((μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map S.orthogonalProjectionOnto)] :
    ∃ c : ℝ≥0,
      (μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map S.orthogonalProjectionOnto =
        c • (volume : Measure S) := by
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  let ν := (μ.restrict (q ⁻¹' D)).map p
  have hp : Measurable p := p.continuous.measurable
  have hν {K : Set S} (hK : MeasurableSet K) : ν K = μ (p ⁻¹' K ∩ q ⁻¹' D) := by
    rw [Measure.map_apply hp hK, Measure.restrict_apply (hp hK)]
  have : ν.IsAddLeftInvariant := ⟨fun v ↦ Measure.ext fun K hK ↦ by
    have hv : Measurable (v + ·) := measurable_const_add v
    have he : p ⁻¹' ((v + ·) ⁻¹' K) ∩ q ⁻¹' D =
        MeasurableEquiv.addLeft (v : V) ⁻¹' (p ⁻¹' K ∩ q ⁻¹' D) := by
      ext x
      have hpv : p (v + x) = v + p x := by
        rw [map_add, S.orthogonalProjectionOnto_mem_subspace_eq_self]
      have hqv : q (v + x) = q x := by
        rw [map_add, S.orthogonalProjectionOnto_orthogonal_apply_eq_zero v.property, zero_add]
      simp only [mem_inter_iff, mem_preimage, MeasurableEquiv.coe_addLeft, hpv, hqv]
    rw [Measure.map_apply hv hK, hν (hv hK), hν hK, he, ← MeasurableEquiv.map_apply,
      MeasurableEquiv.coe_addLeft, hμ v]⟩
  exact ⟨ν.addHaarScalarFactor volume, ν.isAddLeftInvariant_eq_smul volume⟩

/-- Let `μ` be invariant under translations along the plane `S`. If the projection of `x` onto `Sᗮ`
lies in the interior of a normal strip on which the horizontal marginal of `μ` is finite on compact
sets, and `μ (ball x ε)` is at least the plane volume of a radius-`ε` ball for arbitrarily small
`ε > 0`, then that marginal dominates the volume of the plane. -/
theorem volume_le_map_restrict_preimage_orthogonalProjectionOnto_orthogonal_of_frequently_le
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] (μ : Measure V)
    (hμ : ∀ v : S, μ.map ((v : V) + ·) = μ) {D : Set Sᗮ}
    [IsFiniteMeasureOnCompacts
      ((μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map S.orthogonalProjectionOnto)]
    {x : V} (hx : Sᗮ.orthogonalProjectionOnto x ∈ interior D)
    (hlower : ∃ᶠ ε in 𝓝[>] 0, (volume : Measure S) (ball (0 : S) ε) ≤ μ (ball x ε)) :
    (volume : Measure S) ≤ (μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map
      S.orthogonalProjectionOnto := by
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  obtain ⟨c, hc⟩ :=
    exists_map_restrict_preimage_orthogonalProjectionOnto_orthogonal_eq_smul_volume S μ hμ D
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨ε, hlower, hε, hεδ⟩ := (hlower.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  have hεD : ball (q x) ε ⊆ D := (ball_subset_ball hεδ.le).trans hδD
  have hproj (T : Submodule ℝ V) [T.HasOrthogonalProjection] :
      MapsTo T.orthogonalProjectionOnto (ball x ε) (ball (T.orthogonalProjectionOnto x) ε) := by
    simpa only [NNReal.coe_one, one_mul] using
      T.lipschitzWith_orthogonalProjectionOnto.mapsTo_ball one_ne_zero x ε
  have hsub : ball x ε ⊆ p ⁻¹' ball (p x) ε ∩ q ⁻¹' D :=
    fun z hz ↦ ⟨hproj S hz, hεD (hproj Sᗮ hz)⟩
  have hv : (volume : Measure S) (ball (p x) ε) ≤ (c : ℝ≥0∞) * volume (ball (p x) ε) := by
    calc
      _ = volume (ball (0 : S) ε) := Measure.addHaar_ball_center volume _ _
      _ ≤ μ (ball x ε) := hlower
      _ ≤ μ (p ⁻¹' ball (p x) ε ∩ q ⁻¹' D) := measure_mono hsub
      _ = (c : ℝ≥0∞) * volume (ball (p x) ε) := by
        rw [← Measure.restrict_apply (p.continuous.measurable measurableSet_ball),
          ← Measure.map_apply p.continuous.measurable measurableSet_ball, hc,
          Measure.coe_nnreal_smul_apply]
  have hc' : (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by
    have hvol : (1 : ℝ≥0∞) * volume (ball (p x) ε) ≤ (c : ℝ≥0∞) * volume (ball (p x) ε) := by
      simpa only [one_mul] using hv
    exact (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (p x) hε).ne'
      measure_ball_lt_top.ne).mp hvol
  rw [hc]
  refine Measure.le_iff'.2 fun A ↦ ?_
  rw [Measure.coe_nnreal_smul_apply]
  calc
    volume A = 1 * volume A := (one_mul _).symm
    _ ≤ (c : ℝ≥0∞) * volume A := by gcongr

private theorem not_disjoint_of_ball_growth_lt_two (S : Submodule ℝ V) [FiniteDimensional ℝ S]
    (μ : Measure V) {D E : Set Sᗮ} (hE : MeasurableSet E) (hdis : Disjoint D E) {B : ℝ} {m : ℝ≥0}
    (hDB : D ⊆ closedBall 0 B) (hEB : E ⊆ closedBall 0 B)
    (hlowD : (volume : Measure S) ≤
      (μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map S.orthogonalProjectionOnto)
    (hlowE : (volume : Measure S) ≤
      (μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' E)).map S.orthogonalProjectionOnto)
    (hm : m < 2)
    (hupper : ∃ᶠ R in atTop, μ (ball (0 : V) R) ≤ (m : ℝ≥0∞) * volume (ball (0 : S) R)) :
    False := by
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  have hshift : Tendsto (fun r : ℝ ↦ r - B) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-B) tendsto_id
  obtain ⟨r, hr, hsmall⟩ := (hupper.and_eventually (hshift.eventually
    ((volume : Measure S).eventually_mul_addHaar_ball_add_lt_mul_addHaar_ball 0 hm B))).exists
  let R := r - B
  apply not_le_of_gt hsmall
  let A := p ⁻¹' ball (0 : S) R ∩ q ⁻¹' D
  let C := p ⁻¹' ball (0 : S) R ∩ q ⁻¹' E
  have hAC : Disjoint A C := (hdis.preimage q).mono inter_subset_right inter_subset_right
  have hC : MeasurableSet C := (p.continuous.measurable measurableSet_ball).inter
    (q.continuous.measurable hE)
  have hAvol := Measure.le_iff'.mp hlowD (ball (0 : S) R)
  have hCvol := Measure.le_iff'.mp hlowE (ball (0 : S) R)
  rw [Measure.map_apply p.continuous.measurable measurableSet_ball,
    Measure.restrict_apply (p.continuous.measurable measurableSet_ball)] at hAvol hCvol
  calc
    2 * volume (ball (0 : S) R) = volume (ball (0 : S) R) + volume (ball (0 : S) R) := two_mul _
    _ ≤ μ A + μ C := add_le_add hAvol hCvol
    _ = μ (A ∪ C) := (measure_union hAC hC).symm
    _ ≤ μ (ball (0 : V) (R + B)) := measure_mono <|
      union_subset (S.preimage_orthogonalProjectionOnto_ball_inter_preimage_subset_ball hDB)
        (S.preimage_orthogonalProjectionOnto_ball_inter_preimage_subset_ball hEB)
    _ ≤ _ := by simpa only [R, sub_add_cancel] using hr

/-- Let `μ` be invariant under translations along the plane `S`, and suppose that, at arbitrarily
large radii, the mass of the ball about the origin is at most `m` times the volume of the ball of
the same radius in `S`, for a fixed `m < 2`. If the balls about each of two points have, at
arbitrarily small positive radii, mass at least the volume of the ball of the same radius in `S`,
then the projections of the two points onto `Sᗮ` coincide. -/
theorem orthogonalProjectionOnto_orthogonal_eq_of_growth_lt_two_of_frequently_le_measure_ball
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] (μ : Measure V)
    (hμ : ∀ v : S, μ.map ((v : V) + ·) = μ) {m : ℝ≥0} (hm : m < 2)
    (hupper : ∃ᶠ R in atTop, μ (ball (0 : V) R) ≤ (m : ℝ≥0∞) * volume (ball (0 : S) R))
    {x y : V} (hx : ∃ᶠ ε in 𝓝[>] 0, volume (ball (0 : S) ε) ≤ μ (ball x ε))
    (hy : ∃ᶠ ε in 𝓝[>] 0, volume (ball (0 : S) ε) ≤ μ (ball y ε)) :
    Sᗮ.orthogonalProjectionOnto x = Sᗮ.orthogonalProjectionOnto y := by
  by_contra hxy
  -- The growth bound makes the measure finite on balls.
  have hfin (R : ℝ) : μ (ball (0 : V) R) ≠ ∞ := by
    obtain ⟨R', hR', hle⟩ := (hupper.and_eventually (eventually_ge_atTop R)).exists
    exact ((measure_mono (ball_subset_ball hle)).trans_lt (hR'.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top))).ne
  -- Separate the two normal projections by disjoint closed balls.
  let q := Sᗮ.orthogonalProjectionOnto
  let ε := dist (q x) (q y) / 3
  have hε : 0 < ε := div_pos (dist_pos.mpr hxy) (by norm_num)
  let D := closedBall (q x) ε
  let E := closedBall (q y) ε
  have :=
    S.isFiniteMeasureOnCompacts_map_restrict_preimage_orthogonalProjectionOnto_orthogonal μ hfin
      (isBounded_closedBall : Bornology.IsBounded D)
  have :=
    S.isFiniteMeasureOnCompacts_map_restrict_preimage_orthogonalProjectionOnto_orthogonal μ hfin
      (isBounded_closedBall : Bornology.IsBounded E)
  have hdis : Disjoint D E := closedBall_disjoint_closedBall (by
    have hp : 0 < dist (q x) (q y) := dist_pos.mpr hxy
    dsimp only [ε]
    linarith)
  let B := max ‖q x‖ ‖q y‖ + ε
  -- Both normal strips fit in one bounded normal ball.
  have hfit (z : Sᗮ) (hz : ‖z‖ ≤ max ‖q x‖ ‖q y‖) : closedBall z ε ⊆ closedBall 0 B :=
    closedBall_subset_closedBall' (by
      simpa only [B, dist_zero_right, add_comm] using add_le_add_right hz ε)
  -- The small-radius lower bounds supply one copy of horizontal volume in each strip.
  have hxD : q x ∈ interior D := ball_subset_interior_closedBall (mem_ball_self hε)
  have hyE : q y ∈ interior E := ball_subset_interior_closedBall (mem_ball_self hε)
  have hlowD :=
    S.volume_le_map_restrict_preimage_orthogonalProjectionOnto_orthogonal_of_frequently_le
      μ hμ hxD hx
  have hlowE :=
    S.volume_le_map_restrict_preimage_orthogonalProjectionOnto_orthogonal_of_frequently_le
      μ hμ hyE hy
  exact not_disjoint_of_ball_growth_lt_two S μ measurableSet_closedBall hdis
    (hfit (q x) (le_max_left ..)) (hfit (q y) (le_max_right ..)) hlowD hlowE hm hupper

end Submodule
