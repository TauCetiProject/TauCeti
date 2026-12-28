/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Annulus.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Annular competitors from `C¹` loops in the same free homotopy class

Suppose the target extended distance is bounded above by the intrinsic Riemannian extended
distance. Freely homotopic `C¹` loops on the unit sphere of a real inner product plane are then
the traces of a Lipschitz annulus of any inner radius in `(0, 1)`, with finite Dirichlet energy.
In particular, their annular filling area is finite.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 19.15.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {F E H M : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section Radial

private def annulusFromHomotopy (K : sphere (0 : F) 1 × ℝ → M)
    (w : sphere (0 : F) 1) (r : ℝ) (z : F) : M :=
  K (sphereDirection w z, (‖z‖ - r) / (1 - r))

private theorem annulusFromHomotopy_smul (K : sphere (0 : F) 1 × ℝ → M)
    (w : sphere (0 : F) 1) (r : ℝ) {s : ℝ} (hs : 0 < s) (z : sphere (0 : F) 1) :
    annulusFromHomotopy K w r (s • (z : F)) = K (z, (s - r) / (1 - r)) := by
  rw [annulusFromHomotopy, sphereDirection_smul_of_pos w hs z, norm_smul_of_mem_sphere hs.le z]

variable [Fact (finrank ℝ F = 1 + 1)] [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiffOn_annulusFromHomotopy {K : sphere (0 : F) 1 × ℝ → M}
    (hK : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) I 1 K) (w : sphere (0 : F) 1) (r : ℝ) :
    ContMDiffOn 𝓘(ℝ, F) I 1 (annulusFromHomotopy K w r) (puncturedSpace F) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  let p : puncturedSpace F := ⟨z, hz⟩
  apply (contMDiffAt_subtype_iff (x := p)).1
  have hn : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 1
      (fun v : F ↦ (‖v‖ - r) / (1 - r)) z :=
    (((contDiffAt_norm ℝ (mem_puncturedSpace.mp hz)).sub contDiffAt_const).div_const _).contMDiffAt
  have h := hK.contMDiffAt.comp p
    ((normalizeSphereMap (n := 1) (m := 1)).contMDiff.contMDiffAt.prodMk
      (hn.comp p contMDiff_subtypeVal.contMDiffAt))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  have hd : sphereDirection w (v : F) = normalizeSphereMap (n := 1) (m := 1) v := by
    apply Subtype.ext
    rw [coe_sphereDirection_of_ne_zero w (mem_puncturedSpace.mp v.property),
      coe_normalizeSphereMap_apply]
  simp only [annulusFromHomotopy, hd, Function.comp_apply]

end Radial

section Plane

variable [Fact (finrank ℝ F = 1 + 1)]

local instance instFiniteDimensionalPlane : FiniteDimensional ℝ F :=
  Module.finite_of_finrank_eq_succ (n := 1) Fact.out

variable [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E]
  [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {γ₀ γ₁ : C(sphere (0 : F) 1, M)}

/-- If the target extended distance is bounded above by the intrinsic Riemannian extended
distance, a free homotopy of `C¹` loops gives a Lipschitz annulus of every prescribed positive inner
radius less than one, with the original parametrized traces and finite Dirichlet energy. -/
theorem _root_.ContinuousMap.Homotopy.exists_isLipschitzAnnulus_mapDirichletEnergyOn_lt_top
    (H : γ₀.Homotopy γ₁)
    (hDist : ∀ x y : M, edist x y ≤ riemannianEDist I x y)
    (h₀ : ContMDiff (𝓡 1) I 1 γ₀) (h₁ : ContMDiff (𝓡 1) I 1 γ₁)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ a : F → M, IsLipschitzAnnulus γ₀ γ₁ r a ∧
      mapDirichletEnergyOn I a {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} < ⊤ := by
  obtain ⟨K, hK, hK₀, hK₁⟩ := H.exists_contMDiff_homotopy_of_isCompact_closure_range
    (isCompact_range H.continuous).closure 1 h₀ h₁
  have hF : finrank ℝ F = 2 := Fact.out
  let : Nontrivial F := Module.finrank_pos_iff.1 (by rw [hF]; decide)
  obtain ⟨w, hw⟩ := NormedSpace.sphere_nonempty (x := (0 : F)) (r := 1) |>.2 zero_le_one
  let a := annulusFromHomotopy K ⟨w, hw⟩ r
  let A := {z : F | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hA : IsCompact A :=
    by simpa only [A, sub_zero] using isCompact_setOf_le_norm_sub_le (0 : F) r 1
  have hAV : A ⊆ puncturedSpace F := fun _ hz ↦
    mem_puncturedSpace.mpr (norm_pos_iff.1 (hr.trans_le hz.1))
  have ha := (contMDiffOn_annulusFromHomotopy hK ⟨w, hw⟩ r).contMDiffOnSubset
    ((puncturedSpace F).is_open'.mem_nhdsSet.2 hAV)
  have hAc : IsPreconnected A := by
    have hdim : 1 < Module.rank ℝ F := by
      rw [← Module.finrank_eq_rank, hF]
      norm_num
    simpa only [A, sub_zero] using isPreconnected_setOf_le_norm_sub_le hdim (0 : F) r 1
  have hAE : A =ᵐ[volume] interior A := by
    simpa only [A, sub_zero] using
      (volume : Measure F).addHaar_setOf_le_norm_sub_le_ae_eq_interior 0 r 1
  obtain ⟨L, hL, hEnergy⟩ : ∃ L : ℝ≥0, (∀ x ∈ A, ∀ y ∈ A,
      riemannianEDist I (a x) (a y) ≤ L * edist x y) ∧ mapDirichletEnergyOn I a A < ⊤ := by
    let : EMetricSpace M := .ofRiemannianMetric I M
    obtain ⟨L, hL⟩ := ha.exists_lipschitzWith_of_isCompact_isPreconnected hA hAc
    have hLip := lipschitzOnWith_iff_restrict.2 hL
    exact ⟨L, fun x hx y hy ↦
      (IsRiemannianManifold.out (I := I) (a x) (a y)).symm.trans_le (hLip hx hy),
      (mapDirichletEnergyOn_le_sq_mul_volume
      ((stdOrthonormalBasis ℝ F).reindex (finCongr hF)) hAE hLip).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hA.measure_lt_top)⟩
  have hLip : LipschitzOnWith L a A := fun x hx y hy ↦ (hDist (a x) (a y)).trans (hL x hx y hy)
  refine ⟨a, ⟨hr, hr₁, ⟨L, hLip⟩, ?_, ?_⟩, hEnergy⟩
  · intro z
    simpa only [a, annulusFromHomotopy_smul K ⟨w, hw⟩ r hr z, sub_self, zero_div] using hK₀ z
  · intro z
    have h := annulusFromHomotopy_smul K ⟨w, hw⟩ r zero_lt_one z
    rw [one_smul, div_self (sub_ne_zero.mpr hr₁.ne')] at h
    exact h.trans (hK₁ z)

/-- Freely homotopic `C¹` loops in `M` parametrized by the unit circle of a real inner product
plane have finite annular filling area if the extended distance on `M` is bounded above by the
intrinsic Riemannian extended distance. -/
theorem _root_.ContinuousMap.Homotopy.annularFillingArea_lt_top (H : γ₀.Homotopy γ₁)
    (hDist : ∀ x y : M, edist x y ≤ riemannianEDist I x y)
    (h₀ : ContMDiff (𝓡 1) I 1 γ₀) (h₁ : ContMDiff (𝓡 1) I 1 γ₁) :
    annularFillingArea I γ₀ γ₁ < ⊤ := by
  obtain ⟨a, ha, hfin⟩ := H.exists_isLipschitzAnnulus_mapDirichletEnergyOn_lt_top
    hDist h₀ h₁ (r := 1 / 2) (by norm_num) (by norm_num)
  exact (annularFillingArea_le_mapDirichletEnergyOn Fact.out ha).trans_lt hfin

end Plane

end TauCeti
