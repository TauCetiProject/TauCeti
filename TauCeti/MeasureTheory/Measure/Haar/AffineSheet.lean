/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.Projection.Ball

/-!
# Single-sheet rigidity for zero-tilt limits

A measure invariant under translations along a plane has Haar horizontal marginal
on each compact normal strip. If the normal projection of a point lies in the
interior of the strip, and every positive-radius ball about that point has mass
at least the volume of a ball of the same radius in the plane, the marginal
dominates the volume of the plane. Two separated strips would force global growth
at least twice that of the plane. The argument applies to any locally finite measure with horizontal
translation invariance and the two ball mass estimates.
-/

public noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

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
    dsimp only [ν]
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
      simp only [mem_preimage]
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

/-- If the normal projection of `x` lies in the interior of a compact normal strip, and
`μ (ball x ε)` is at least the plane volume of a radius-`ε` ball for every `ε > 0`, then the
horizontal marginal on that strip dominates the volume of the plane. -/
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
    have hpz : dist (p z) (p x) ≤ dist z x := by
      simpa only [NNReal.coe_one, one_mul] using
        S.lipschitzWith_orthogonalProjectionOnto.dist_le_mul z x
    have hqz : dist (q z) (q x) ≤ dist z x := by
      simpa only [NNReal.coe_one, one_mul] using
        Sᗮ.lipschitzWith_orthogonalProjectionOnto.dist_le_mul z x
    exact ⟨mem_ball.mpr (hpz.trans_lt hz'), hεD (mem_ball.mpr (hqz.trans_lt hz'))⟩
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

-- Two disjoint strip marginals give a doubled ball bound. This contradicts a global
-- growth coefficient below two, since the fixed normal radius disappears at large scales.
private theorem not_two_ball_growth (S : Submodule ℝ V) {m B : ℝ}
    (hm₀ : 0 ≤ m) (hm : m < 2) (hB : 0 ≤ B)
    (hvol : ∀ R > 0, 2 * volume (ball (0 : S) R) ≤
      ENNReal.ofReal m * volume (ball (0 : S) (R + B))) : False := by
  -- Choose a small reciprocal radius using continuity of the normalized growth factor.
  have hc : Continuous fun t : ℝ ↦ m * (1 + B * t) ^ finrank ℝ S := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, m * (1 + B * t) ^ finrank ℝ S < 2 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hm)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  let t := ε / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  have hsmall : m * (1 + B * t) ^ finrank ℝ S < 2 := by
    apply hball
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg ht.le]
    dsimp only [t]
    linarith
  let R := t⁻¹
  have hR : 0 < R := inv_pos.mpr ht
  have hRB := add_pos_of_pos_of_nonneg hR hB
  have hbound := hvol R hR
  -- Cancel the finite positive unit-ball volume, then the positive power of R.
  simp only [Measure.addHaar_ball_of_pos volume (0 : S) hR,
    Measure.addHaar_ball_of_pos volume (0 : S) hRB, ← mul_assoc] at hbound
  have hcancel := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : S) one_pos).ne'
    measure_ball_lt_top.ne).mp hbound
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul hm₀] at hcancel
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  have heq : R + B = R * (1 + B * t) := by dsimp only [R]; field_simp
  rw [heq, mul_pow, mul_left_comm m] at hle
  have hle' : R ^ finrank ℝ S * 2 ≤ R ^ finrank ℝ S * (m * (1 + B * t) ^ finrank ℝ S) := by
    simpa only [mul_comm, mul_assoc, mul_left_comm] using hle
  exact (not_le_of_gt hsmall) (le_of_mul_le_mul_left hle' (pow_pos hR _))

private theorem not_disjoint_normalStrips (S : Submodule ℝ V) (μ : Measure V)
    {D E : Set Sᗮ} (hE : MeasurableSet E) (hdis : Disjoint D E) {B m : ℝ}
    (hB : 0 ≤ B) (hDB : D ⊆ closedBall 0 B) (hEB : E ⊆ closedBall 0 B)
    (hlowD : (volume : Measure S) ≤
      (μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' D)).map S.orthogonalProjectionOnto)
    (hlowE : (volume : Measure S) ≤
      (μ.restrict (Sᗮ.orthogonalProjectionOnto ⁻¹' E)).map S.orthogonalProjectionOnto)
    (hm₀ : 0 ≤ m) (hm : m < 2)
    (hupper : ∀ R > 0, μ (ball (0 : V) R) ≤ ENNReal.ofReal m * volume (ball (0 : S) R)) :
    False := by
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  apply not_two_ball_growth S hm₀ hm hB
  intro R hR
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
      union_subset (S.normal_cylinder_subset_ball hDB) (S.normal_cylinder_subset_ball hEB)
    _ ≤ _ := hupper _ (add_pos_of_pos_of_nonneg hR hB)

/-- If an invariant measure has mass at least the plane ball volume at every positive radius
about each of two points, their normal projections coincide whenever the mass of every
positive-radius ball about the origin is bounded by a fixed coefficient below two times the
plane ball volume. -/
theorem orthogonalProjectionOnto_eq_of_ball_mass_of_growth_lt_two (S : Submodule ℝ V)
    (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ v : S, μ.map ((v : V) + ·) = μ) {m : ℝ} (hm₀ : 0 ≤ m) (hm : m < 2)
    (hupper : ∀ R > 0, μ (ball (0 : V) R) ≤ ENNReal.ofReal m * volume (ball (0 : S) R))
    {x y : V} (hx : ∀ ε > 0, volume (ball (0 : S) ε) ≤ μ (ball x ε))
    (hy : ∀ ε > 0, volume (ball (0 : S) ε) ≤ μ (ball y ε)) :
    Sᗮ.orthogonalProjectionOnto x = Sᗮ.orthogonalProjectionOnto y := by
  by_contra hxy
  -- Separate the two normal projections by disjoint compact balls.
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
  -- Both compact normal strips fit in one bounded normal ball.
  have hDB : D ⊆ closedBall 0 B := closedBall_subset_closedBall' (by
    simpa only [B, dist_zero_right, add_comm] using
      add_le_add_right (le_max_left ‖q x‖ ‖q y‖) ε)
  have hEB : E ⊆ closedBall 0 B := closedBall_subset_closedBall' (by
    simpa only [B, dist_zero_right, add_comm] using
      add_le_add_right (le_max_right ‖q x‖ ‖q y‖) ε)
  -- The all-radius lower bounds supply one copy of horizontal volume in each strip.
  have hxD : q x ∈ interior D := ball_subset_interior_closedBall (mem_ball_self hε)
  have hyE : q y ∈ interior E := ball_subset_interior_closedBall (mem_ball_self hε)
  have hlowD := S.volume_le_map_restrict_normalStrip_of_ball_mass μ hμ hD hxD hx
  have hlowE := S.volume_le_map_restrict_normalStrip_of_ball_mass μ hμ hE hyE hy
  exact not_disjoint_normalStrips S μ hE.measurableSet hdis hB hDB hEB hlowD hlowE hm₀ hm hupper

end Submodule
