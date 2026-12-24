/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.Ramp.Winding
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Cylinder

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Modulus bounds for annuli with nonzero winding

For a fixed circle radius, winding gives a lower bound on every core length of a
cylindrical annulus. Disjoint boundary sets, one compact and the other closed, give a lower bound
on every transverse distance. Together with a common Dirichlet energy bound, these confine the
heights of the annuli to a compact subinterval of `(0, ∞)` independently of the boundary labels.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 19.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold TauCeti TauCeti.RoundCircle

namespace Bundle.ContMDiffRiemannianMetric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M]

variable [IsManifold I 1 M] [RegularSpace M] {n : ℕ∞ω}

/-- The heights of annuli that are `C¹` on a neighborhood of the closed cylinder lie in a single
compact interval bounded away from zero. The initial boundary lies in a fixed compact set `K₀`
and the terminal boundary lies in a disjoint closed set `K₁`. The initial core has degree `k ≠ 0`
and the Dirichlet energy in the ramp metric `circleRampBundle g hr` of radius `r` is at most `B`.
Each annulus can choose its own boundary parametrizations. -/
theorem exists_pos_forall_mem_Icc_of_mapDirichletEnergyOn_le
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {r B : ℝ} (hr : 0 < r) {k : ℤ} (hk : k ≠ 0) {K₀ K₁ : Set (Circle × M)}
    (hK₀ : IsCompact K₀) (hK₁ : IsClosed K₁) (hdisj : Disjoint K₀ K₁) (hB : 0 < B) :
    letI := circleRampBundle g hr
    ∃ m : ℝ, 0 < m ∧ ∀ {d : ℝ} (hd : 0 < d)
      (F : ℝ × Circle → Circle × M) {V : Set ℝ}, IsOpen V →
      ∀ (hsub : Icc 0 d ⊆ V)
        (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) ((𝓡 1).prod I) 1 F (V ×ˢ univ)),
        MapsTo (fun θ ↦ F (0, θ)) univ K₀ → MapsTo (fun θ ↦ F (d, θ)) univ K₁ →
        (⟨fun θ ↦ (F (0, θ)).1, continuous_fst.comp (hF.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_id)
          (fun θ ↦ ⟨hsub (left_mem_Icc.mpr hd.le), mem_univ θ⟩))⟩ :
          C(Circle, Circle)).circleDegree = k →
        mapDirichletEnergyOn ((𝓡 1).prod I)
          (fun z : Plane ↦ F (z 1, Circle.exp (z 0)))
          (euclideanPlaneEquivProd ⁻¹' (Icc 0 (2 * Real.pi) ×ˢ Icc 0 d)) ≤ ENNReal.ofReal B →
        d ∈ Icc m (2 * (2 * Real.pi) * B / (2 * Real.pi * r * |(k : ℝ)|) ^ 2) := by
  let := circleRampBundle g hr
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1) × E)
      (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle (circleRampMetric g hr).toContinuousRiemannianMetric
  let : PseudoEMetricSpace (Circle × M) := .ofRiemannianMetric ((𝓡 1).prod I) _
  obtain ⟨δ, hδ, hsep⟩ := Metric.exists_pos_forall_lt_edist hK₀ hK₁ hdisj
  have hδr : 0 < (δ : ℝ) := hδ
  have hp : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine ⟨(2 * Real.pi) * (δ : ℝ) ^ 2 / (2 * B), by positivity, ?_⟩
  intro d hd F V hV hsub hF h₀ h₁ hdeg hE
  let q : Plane → ℝ × Circle := fun z ↦ (z 1, Circle.exp (z 0))
  have hq : ContMDiff 𝓘(ℝ, Plane) (𝓘(ℝ).prod (𝓡 1)) 1 q :=
    ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contMDiff).prodMk
      ((contMDiff_circleExp (m := 1)).comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contMDiff)
  have hO : IsOpen (q ⁻¹' (V ×ˢ univ)) := (hV.prod isOpen_univ).preimage hq.continuous
  have hrect : euclideanPlaneEquivProd ⁻¹' (Icc 0 (2 * Real.pi) ×ˢ Icc 0 d) ⊆
      q ⁻¹' (V ×ˢ univ) := by
    intro z hz
    have hy := hsub (mem_prod.mp (mem_preimage.mp hz)).2
    exact ⟨by simpa only [q, euclideanPlaneEquivProd_apply] using hy, mem_univ _⟩
  have hf := hF.comp hq.contMDiffOn (mapsTo_preimage q (V ×ˢ univ))
  have hE' := ENNReal.toReal_le_of_le_ofReal hB.le hE
  suffices d - 0 ∈ Icc ((2 * Real.pi - 0) * (δ : ℝ) ^ 2 / (2 * B))
      (2 * (2 * Real.pi - 0) * B / (2 * Real.pi * r * |(k : ℝ)|) ^ 2) by
    simpa only [sub_zero] using this
  refine mem_Icc_of_mapDirichletEnergyOn_rectangle_toReal_le hp.le hd.le
    (mul_pos (mul_pos hp hr) (abs_pos.mpr hk')) hδr.le hO hrect hf ?_ ?_ hE'
  · intro y hy
    let G : C(Icc (0 : ℝ) d × Circle, Circle × M) :=
      ⟨fun p ↦ F (p.1, p.2), hF.continuousOn.comp_continuous
        (continuous_subtypeVal.prodMap continuous_id)
        (fun p ↦ ⟨hsub p.1.property, mem_univ p.2⟩)⟩
    let : PreconnectedSpace (Icc (0 : ℝ) d) := Subtype.preconnectedSpace isPreconnected_Icc
    let γ := G.curry ⟨y, hy⟩
    have hslice : ContMDiff (𝓡 1) ((𝓡 1).prod I) 1 γ := by
      rw [← contMDiffOn_univ]
      exact hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        (fun θ _ ↦ ⟨hsub hy, mem_univ θ⟩)
    have hydeg : (ContinuousMap.fst.comp γ).circleDegree = k :=
      ((ContinuousMap.continuous_circleDegree.comp
        (ContinuousMap.fst.comp G).curry.continuous).isConst_of_preconnectedSpace
        ⟨y, hy⟩ ⟨0, left_mem_Icc.mpr hd.le⟩).trans hdeg
    simpa [hydeg, Function.comp_def, γ, G, q] using
      ofReal_mul_abs_circleDegree_fst_le_pathELength_circleRampBundle g hr γ hslice 0
  · intro x _
    have h := (hsep _ (h₀ (mem_univ (Circle.exp x))) _ (h₁ (mem_univ (Circle.exp x)))).le
    simpa [q] using h

end Bundle.ContMDiffRiemannianMetric
