/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Single-sheet rigidity for zero-tilt limits

A measure invariant under translations along a plane has Haar horizontal marginal
on each compact normal strip. If the strip contains the normal projection of a
point with lower density at least one, its marginal dominates the volume of the
plane. Two separated strips would force global growth at least twice that of the
plane. The argument applies to any locally finite measure with horizontal
translation invariance and the two ball mass estimates.
-/

public noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem dist_orthogonalProjectionOnto_le (S : Submodule ℝ V) (x y : V) :
    dist (S.orthogonalProjectionOnto x) (S.orthogonalProjectionOnto y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact S.norm_starProjection_apply_le (x - y)

/-- The horizontal marginal of a measure restricted to a compact normal strip is a multiple of
horizontal volume if the original measure is invariant under horizontal translations. -/
theorem exists_map_restrict_normalStrip_eq_smul_volume (S : Submodule ℝ V)
    (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ v : S, μ.map ((v : V) + ·) = μ) {D : Set Sᗮ} (hD : IsCompact D) :
    ∃ c : ℝ≥0∞,
      (μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map S.orthogonalProjectionOnto =
        c • (volume : Measure S) := by
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  let μ' := μ.restrict (q ⁻¹' D)
  let ν := μ'.map p
  have hp : Measurable p := p.continuous.measurable
  have hD' : MeasurableSet (q ⁻¹' D) := q.continuous.measurable hD.measurableSet
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    change μ'.map p K < ∞
    rw [Measure.map_apply hp hK.measurableSet, Measure.restrict_apply (hp hK.measurableSet)]
    have he : p ⁻¹' K ∩ q ⁻¹' D = S.orthogonalDecomposition ⁻¹'
        (WithLp.ofLp ⁻¹' (K ×ˢ D)) := by ext x; simp [p, q]
    rw [he]
    apply IsCompact.measure_lt_top
    exact S.orthogonalDecomposition.toHomeomorph.isCompact_preimage.mpr
      ((WithLp.homeomorphProd 2 S Sᗮ).isCompact_preimage.mpr (hK.prod hD))⟩
  have hrestrict (v : S) : μ'.map ((v : V) + ·) = μ' := by
    have hv : Measurable ((v : V) + ·) := by fun_prop
    have he : ((v : V) + ·) ⁻¹' (q ⁻¹' D) = q ⁻¹' D := by
      ext x
      change q ((v : V) + x) ∈ D ↔ q x ∈ D
      rw [map_add, S.orthogonalProjectionOnto_orthogonal_apply_eq_zero v.property, zero_add]
    dsimp only [μ']
    conv_lhs => rw [← he, ← Measure.restrict_map hv hD', hμ v]
  have : ν.IsAddLeftInvariant := ⟨fun v ↦ by
    have hv : Measurable ((v : V) + ·) := by fun_prop
    have hv' : Measurable (v + ·) := by fun_prop
    have he : (v + ·) ∘ p = p ∘ ((v : V) + ·) := by
      funext x
      dsimp only [Function.comp_apply]
      rw [map_add, S.orthogonalProjectionOnto_mem_subspace_eq_self]
    dsimp only [ν]
    rw [Measure.map_map hv' hp, he, ← Measure.map_map hp hv, hrestrict]⟩
  exact ⟨ν.addHaarScalarFactor volume, ν.isAddLeftInvariant_eq_smul volume⟩

/-- If the normal strip includes the projection of a point with lower density at least one,
then the horizontal marginal dominates the volume of the plane. -/
theorem volume_le_map_restrict_normalStrip_of_ball_mass (S : Submodule ℝ V)
    (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ v : S, μ.map ((v : V) + ·) = μ) {D : Set Sᗮ} (hD : IsCompact D)
    {x : V} (hx : Sᗮ.orthogonalProjectionOnto x ∈ interior D)
    (hlower : ∀ ε > 0, (volume : Measure S) (ball (0 : S) ε) ≤ μ (ball x ε)) :
    (volume : Measure S) ≤ (μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map
      S.orthogonalProjectionOnto := by
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  obtain ⟨c, hc⟩ := exists_map_restrict_normalStrip_eq_smul_volume S μ hμ hD
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hsub : ball x ε ⊆ p ⁻¹' ball (p x) ε ∩ q ⁻¹' D := by
    intro z hz
    have hz' := mem_ball.mp hz
    exact ⟨mem_ball.mpr ((dist_orthogonalProjectionOnto_le S z x).trans_lt hz'),
      hεD (mem_ball.mpr ((dist_orthogonalProjectionOnto_le Sᗮ z x).trans_lt hz'))⟩
  have hv : (volume : Measure S) (ball (p x) ε) ≤ c * volume (ball (p x) ε) := by
    calc
      _ = volume (ball (0 : S) ε) := Measure.addHaar_ball_center volume _ _
      _ ≤ μ (ball x ε) := hlower ε hε
      _ ≤ μ (p ⁻¹' ball (p x) ε ∩ q ⁻¹' D) := measure_mono hsub
      _ = c * volume (ball (p x) ε) := by
        rw [← Measure.restrict_apply (p.continuous.measurable measurableSet_ball),
          ← Measure.map_apply p.continuous.measurable measurableSet_ball, hc,
          smul_apply, smul_eq_mul]
  have hc' : 1 ≤ c := by
    have hvol : (1 : ℝ≥0∞) * volume (ball (p x) ε) ≤ c * volume (ball (p x) ε) := by
      simpa only [one_mul] using hv
    exact (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (p x) hε).ne'
      measure_ball_lt_top.ne).mp hvol
  rw [hc]
  refine Measure.le_iff'.2 fun A ↦ ?_
  rw [smul_apply, smul_eq_mul]
  calc
    volume A = 1 * volume A := (one_mul _).symm
    _ ≤ c * volume A := by gcongr

private theorem exists_pos_two_mul_pow_lt_of_lt_two (n : ℕ) {m B : ℝ} (hm : m < 2) :
    ∃ t > 0, m * (1 + B * t) ^ n < 2 := by
  have hc : Continuous fun t : ℝ ↦ m * (1 + B * t) ^ n := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, m * (1 + B * t) ^ n < 2 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hm)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε / 2, by positivity, hball ?_⟩
  rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
private theorem normal_cylinder_subset_ball (S : Submodule ℝ V) {D : Set Sᗮ} {R B : ℝ}
    (hD : D ⊆ closedBall 0 B) :
    S.orthogonalProjectionOnto ⁻¹' ball (0 : S) R ∩ Sᗮ.orthogonalProjectionOnto ⁻¹' D ⊆
      ball (0 : V) (R + B) := by
  intro z hz
  have hp := mem_ball_zero_iff.mp hz.1
  have hq := mem_closedBall_zero_iff.mp (hD hz.2)
  apply mem_ball_zero_iff.mpr
  rw [← S.starProjection_add_starProjection_orthogonal z]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hp hq)

/-- Below twice the growth of a plane, a measure invariant along the plane cannot have two
points of lower density at least one with different normal projections. -/
theorem orthogonalProjectionOnto_eq_of_ball_mass_of_growth_lt_two (S : Submodule ℝ V)
    (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ v : S, μ.map ((v : V) + ·) = μ) {m : ℝ} (hm₀ : 0 ≤ m) (hm : m < 2)
    (hupper : ∀ R > 0, μ (ball (0 : V) R) ≤ ENNReal.ofReal m * volume (ball (0 : S) R))
    {x y : V} (hx : ∀ ε > 0, volume (ball (0 : S) ε) ≤ μ (ball x ε))
    (hy : ∀ ε > 0, volume (ball (0 : S) ε) ≤ μ (ball y ε)) :
    Sᗮ.orthogonalProjectionOnto x = Sᗮ.orthogonalProjectionOnto y := by
  by_contra hxy
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  let ε := dist (q x) (q y) / 3
  have hε : 0 < ε := div_pos (dist_pos.mpr hxy) (by norm_num)
  let D := closedBall (q x) ε
  let E := closedBall (q y) ε
  have hD : IsCompact D := isCompact_closedBall _ _
  have hE : IsCompact E := isCompact_closedBall _ _
  have hdis : Disjoint D E := closedBall_disjoint_closedBall (by
    have hp : 0 < dist (q x) (q y) := dist_pos.mpr hxy
    dsimp only [ε]
    linarith)
  let B := max ‖q x‖ ‖q y‖ + ε
  have hB : 0 ≤ B := add_nonneg ((norm_nonneg (q x)).trans (le_max_left ..)) hε.le
  have hDB : D ⊆ closedBall 0 B := by
    intro z hz
    have hb := (dist_triangle z (q x) 0).trans
      (add_le_add (mem_closedBall.mp hz) (show dist (q x) 0 ≤ max ‖q x‖ ‖q y‖ by simp))
    exact mem_closedBall.mpr (by simpa only [B, add_comm] using hb)
  have hEB : E ⊆ closedBall 0 B := by
    intro z hz
    have hb := (dist_triangle z (q y) 0).trans
      (add_le_add (mem_closedBall.mp hz) (show dist (q y) 0 ≤ max ‖q x‖ ‖q y‖ by simp))
    exact mem_closedBall.mpr (by simpa only [B, add_comm] using hb)
  have hlowD := volume_le_map_restrict_normalStrip_of_ball_mass S μ hμ hD
    (show q x ∈ interior D from ball_subset_interior_closedBall (mem_ball_self hε)) hx
  have hlowE := volume_le_map_restrict_normalStrip_of_ball_mass S μ hμ hE
    (show q y ∈ interior E from ball_subset_interior_closedBall (mem_ball_self hε)) hy
  obtain ⟨t, ht, hsmall⟩ := exists_pos_two_mul_pow_lt_of_lt_two (finrank ℝ S) (B := B) hm
  let R := t⁻¹
  have hR : 0 < R := inv_pos.mpr ht
  let A := p ⁻¹' ball (0 : S) R ∩ q ⁻¹' D
  let C := p ⁻¹' ball (0 : S) R ∩ q ⁻¹' E
  have hAC : Disjoint A C := (hdis.preimage q).mono inter_subset_right inter_subset_right
  have hC : MeasurableSet C := (p.continuous.measurable measurableSet_ball).inter
    (q.continuous.measurable hE.measurableSet)
  have hAvol := Measure.le_iff'.mp hlowD (ball (0 : S) R)
  have hCvol := Measure.le_iff'.mp hlowE (ball (0 : S) R)
  rw [Measure.map_apply p.continuous.measurable measurableSet_ball,
    Measure.restrict_apply (p.continuous.measurable measurableSet_ball)] at hAvol hCvol
  have hvol : 2 * volume (ball (0 : S) R) ≤
      ENNReal.ofReal m * volume (ball (0 : S) (R + B)) := by
    calc
      _ = volume (ball (0 : S) R) + volume (ball (0 : S) R) := two_mul _
      _ ≤ μ A + μ C := add_le_add hAvol hCvol
      _ = μ (A ∪ C) := (measure_union hAC hC).symm
      _ ≤ μ (ball (0 : V) (R + B)) := measure_mono <|
        union_subset (normal_cylinder_subset_ball S hDB) (normal_cylinder_subset_ball S hEB)
      _ ≤ _ := hupper _ (add_pos_of_pos_of_nonneg hR hB)
  have hRB := add_pos_of_pos_of_nonneg hR hB
  simp only [Measure.addHaar_ball_of_pos volume (0 : S) hR,
    Measure.addHaar_ball_of_pos volume (0 : S) hRB, ← mul_assoc] at hvol
  have hcancel := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : S) one_pos).ne'
    measure_ball_lt_top.ne).mp hvol
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul hm₀] at hcancel
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  have heq : R + B = R * (1 + B * t) := by dsimp only [R]; field_simp
  rw [heq, mul_pow, mul_left_comm m] at hle
  have hbad : 2 ≤ m * (1 + B * t) ^ finrank ℝ S :=
    le_of_mul_le_mul_left
      (show R ^ finrank ℝ S * 2 ≤ _ from (mul_comm _ _).le.trans hle) (pow_pos hR _)
  exact (not_le_of_gt hsmall) hbad

end TauCeti
