/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Analysis.PDE.Regularity.Harnack.Classical
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Chart.DivergenceForm
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.EuclideanCoordinates
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Restrict.Chain.Pointwise

/-!
# The weak Harnack inequality for the Laplace-Beltrami operator on a compact manifold

Let `M` be a compact connected Riemannian manifold without boundary, with a `C¹` metric. There is a
constant `C`, depending only on `M`, such that every nonnegative `C²` function `u` with `Δ u ≤ A`
satisfies

`∫ u dV ≤ C (u x + A)` for every `x`.

In particular `u` is bounded in `L¹` by a multiple of `A` if it vanishes somewhere. In a chart,
`Δ` multiplied by the volume density is an elliptic operator in divergence form
(`TauCeti.Manifold.eqOn_chartWeighted_laplaceBeltrami_divMatrixGradient`), and Moser's weak Harnack
inequality at exponent one gives the estimate on a coordinate ball. The estimates chain over `M`
because it is compact and connected.

## Main results

* `TauCeti.Manifold.exists_integral_riemannianVolume_le_mul_add_of_laplaceBeltrami_le`: the
  inequality.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.18.
-/

public section

open Bundle MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The weak Harnack inequality for the Laplace-Beltrami operator in a coordinate ball, for the
Lebesgue measure of the coordinates. -/
private theorem exists_setIntegral_comp_chartInvMap_le_mul_add_of_laplaceBeltrami_le
    (z : M) {z₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))} {R : ℝ} (hR : 0 < R)
    (hRt : MapsTo (finBasis ℝ E).euclideanEquivL.symm (closedBall z₀ (2 * R))
      (extChartAt I z).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : M → ℝ} {A : ℝ}, ContMDiff I 𝓘(ℝ) 2 u → (∀ x, 0 ≤ u x) →
      0 ≤ A → (∀ x, laplaceBeltrami I u x ≤ A) → ∀ y ∈ ball z₀ R,
        ∫ x in ball z₀ R, u (chartInvMap (I := I) z x) ≤
          C * (u (chartInvMap (I := I) z y) + A) := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨(finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I z).target,
      (isOpen_extChartAt_target z).preimage (finBasis ℝ E).euclideanEquivL.symm.continuous⟩
  have hUt : MapsTo (finBasis ℝ E).euclideanEquivL.symm U (extChartAt I z).target := fun _ hy ↦ hy
  -- On the closed ball the coefficients are uniformly elliptic and the density is continuous.
  have hK := isCompact_closedBall z₀ (2 * R)
  let ρ := fun y ↦ chartVolumeDensity (I := I) z (chartInvMap (I := I) z y)
  have hρ : ContinuousOn ρ _ := continuousOn_chartVolumeDensity_chartInvMap z hRt
  obtain ⟨lam, Lam, hell⟩ := PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef hK
    (SobolevH1.continuousOn_chartMatrix (I := I) z hRt)
    fun y hy ↦ SobolevH1.posDef_chartMatrix z (hRt hy)
  -- The exponent of the datum is any `p > n / 2` with `p ≥ 1`.
  set p : ℝ≥0 := finrank ℝ E + 1
  obtain ⟨C, hC, hH⟩ := PDE.exists_pos_setAverage_rpow_rpow_inv_le_mul_add_of_divMatrixGradient_le
    (ι := Fin (finrank ℝ E)) (μ := volume) lam Lam (p := p) (by simp [p])
    (by simp only [Fintype.card_fin, p]; push_cast; linarith [(finrank ℝ E).cast_nonneg (α := ℝ)])
    one_pos
    (by simp only [Fintype.card_fin]; linarith)
  set L := (eLpNorm ρ p (volume.restrict (ball z₀ (2 * R)))).toReal
  set N := R ^ (2 - (Fintype.card (Fin (finrank ℝ E)) : ℝ) / p) * L / lam
  have hN : 0 ≤ N := by have := hell.pos; positivity
  refine ⟨volume.real (ball z₀ R) * (C * (1 + N)), by positivity, fun {u A} hu hu₀ hA hle y hy ↦ ?_⟩
  -- The coordinate reading of `u` is a supersolution of `div(a ∇g) ≤ A ρ`.
  have key := hH (U := U) (g := fun y ↦ u (chartInvMap (I := I) z y)) hRt
    (SobolevH1.contDiffOn_chartMatrix (I := I) (k := 1) z hUt)
    (hu.comp_contMDiffOn (contMDiffOn_chartInvMap z hUt)).contDiffOn
    (hell.mono_set ball_subset_closedBall) (f := (-A) • ρ)
    (ContinuousOn.memLp_restrict_of_subset_isCompact (hρ.const_smul (-A)) hK measurableSet_ball
      ball_subset_closedBall _) (.of_forall fun y ↦ hu₀ _)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
      have hyU := hRt (ball_subset_closedBall hy)
      rw [← Manifold.eqOn_chartWeighted_laplaceBeltrami_divMatrixGradient z U.isOpen hUt
        (fun _ _ ↦ hu.contMDiffAt) hyU, chartWeighted_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
        neg_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hle _) (chartVolumeDensity_pos z
        (mapsTo_chartInvMap_baseSet z hUt hyU)).le) y hy
  have hnorm : (eLpNorm ((-A) • ρ) p
      (volume.restrict (ball z₀ (2 * R)))).toReal = A * L := by
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_neg, Real.norm_of_nonneg hA]
  simp only [Real.rpow_one, inv_one, hnorm] at key
  have hvol : 0 < volume.real (ball z₀ R) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hR).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol] at key
  refine key.trans ?_
  rw [mul_assoc, mul_assoc C]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC.le) hvol.le
  calc _ = u (chartInvMap (I := I) z y) + N * A := by simp only [N]; ring
    _ ≤ (1 + N) * (u (chartInvMap (I := I) z y) + A) := by
        nlinarith [mul_nonneg hN (hu₀ (chartInvMap (I := I) z y))]

/-- The weak Harnack inequality for the Laplace-Beltrami operator near a point. -/
private theorem exists_mem_nhds_setIntegral_le_mul_add_of_laplaceBeltrami_le [LindelofSpace M]
    (z : M) :
    ∃ V ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : M → ℝ} {A : ℝ}, ContMDiff I 𝓘(ℝ) 2 u → (∀ x, 0 ≤ u x) →
      0 ≤ A → (∀ x, laplaceBeltrami I u x ≤ A) →
      ∀ x ∈ V, ∫ y in V, u y ∂riemannianVolume I M ≤ C * (u x + A) := by
  let e := (finBasis ℝ E).euclideanEquivL
  set z₀ := e (extChartAt I z z)
  obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1
    (((isOpen_extChartAt_target (I := I) z).preimage e.symm.continuous).mem_nhds
      (show z₀ ∈ e.symm ⁻¹' (extChartAt I z).target by simp [z₀]))
  obtain ⟨R, hR, rfl⟩ : ∃ R : ℝ, 0 < R ∧ 2 * R = ε := ⟨ε / 2, by positivity, by ring⟩
  let B : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨ball z₀ R, isOpen_ball⟩
  have hBs : (B : Set _) ⊆ closedBall z₀ (2 * R) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hK := isCompact_closedBall z₀ (2 * R)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_chartVolumeDensity_chartInvMap (I := I) z hεt)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD z₀ (mem_closedBall_self (by positivity)))
  obtain ⟨C, hC, h⟩ :=
    exists_setIntegral_comp_chartInvMap_le_mul_add_of_laplaceBeltrami_le (I := I) z hR hεt
  refine ⟨chartSet (I := I) z B, (isOpen_chartSet z B).mem_nhds
    (mem_chartSet_self z (mem_ball_self hR)), D * C, by positivity,
    fun {u A} hu hu₀ hA hle x hx ↦ ?_⟩
  have key := h hu hu₀ hA hle _ (mapsTo_euclideanEquivL_extChartAt_chartSet z B hx)
  rw [chartInvMap_euclideanEquivL_extChartAt (chartSet_subset_source z B hx)] at key
  rw [setIntegral_chartSet_riemannianVolume_eq_setIntegral_chartWeighted z
    (fun _ hy ↦ hεt (hBs hy)) u, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key hD₀)
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun y hy ↦ ?_
  · exact ((continuousOn_chartWeighted z hεt
      hu.continuous.continuousOn).integrableOn_compact hK).mono_set hBs
  · exact (((hu.continuous.comp_continuousOn (continuousOn_chartInvMap z hεt)).integrableOn_compact
      hK).mono_set hBs).const_mul D
  · rw [chartWeighted_apply]
    exact mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans (hD y (hBs hy))) (hu₀ _)

/-- **The weak Harnack inequality for the Laplace-Beltrami operator on a compact connected
manifold.** For a `C¹` Riemannian metric on a compact connected manifold `M` without boundary there
is a constant `C > 0` such that every nonnegative `C²` function `u` with `Δ u ≤ A` satisfies
`∫ u dV ≤ C (u x + A)` at every point `x`. Here `A ≥ 0` automatically, since `Δ u ≥ 0` at a minimum
of `u`. -/
theorem exists_integral_riemannianVolume_le_mul_add_of_laplaceBeltrami_le [CompactSpace M]
    [PreconnectedSpace M] :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ} {A : ℝ}, ContMDiff I 𝓘(ℝ) 2 u → (∀ x, 0 ≤ u x) →
      (∀ x, laplaceBeltrami I u x ≤ A) →
      ∀ x, ∫ y, u y ∂riemannianVolume I M ≤ C * (u x + A) := by
  have : IsManifold I 1 M := .of_le (n := 2) one_le_two
  obtain ⟨C, hC, h⟩ := exists_integral_le_mul_add_of_locally (μ := riemannianVolume I M)
    (ι := {q : (M → ℝ) × ℝ // ContMDiff I 𝓘(ℝ) 2 q.fst ∧ (∀ x, 0 ≤ q.fst x) ∧ 0 ≤ q.snd ∧
      ∀ x, laplaceBeltrami I q.fst x ≤ q.snd})
    (u := fun q ↦ q.val.fst) (N := fun q ↦ q.val.snd)
    (fun ⟨_, _, hu₀, _⟩ ↦ hu₀) (fun ⟨_, _, _, hA, _⟩ ↦ hA) fun z ↦ by
      obtain ⟨V, hV, C, hC, h⟩ :=
        exists_mem_nhds_setIntegral_le_mul_add_of_laplaceBeltrami_le (I := I) z
      exact ⟨V, hV, C, hC, fun ⟨_, hu, hu₀, hA, hle⟩ ↦ h hu hu₀ hA hle⟩
  refine ⟨C, hC, fun {u A} hu hu₀ hle x ↦ ?_⟩
  have : Nonempty M := ⟨x⟩
  obtain ⟨x₀, -, hx₀⟩ := exists_forall_le_and_laplaceBeltrami_nonneg hu
  exact h ⟨(u, A), hu, hu₀, hx₀.trans (hle x₀), hle⟩ x

end TauCeti.Manifold
