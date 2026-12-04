/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.AnnulusGluing
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Lipschitz

/-!
# Area of a disk with an attached annulus

A Lipschitz annulus with boundary maps `u` on the inner sphere of radius `r` and
`v` on the unit sphere gives `fillingArea v ≤ fillingArea u + area(annulus)`.
The proof rescales a disk filling `u`, glues it to the annulus, and uses the
area splitting law across the common sphere.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set
open scoped ENNReal Manifold NNReal Pointwise Topology

namespace ContinuousMap

open TauCeti

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [IsManifold I 1 M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- An annulus connecting two parametrized unit spheres bounds the increase in filling area
by its own parametric area. Its inner sphere of radius `r` is identified by inverse dilation. -/
theorem fillingArea_le_add_parametricAreaOn_annulus
    {u v : C(sphere (0 : F) 1, M)} {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    {g : F → M} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (closedBall 0 1 ∩ {x | r ≤ ‖x‖}))
    (hu : ∀ x : sphere (0 : F) 1, g (r • (x : F)) = u x)
    (hv : ∀ x : sphere (0 : F) 1, g x = v x) :
    v.fillingArea I ≤ u.fillingArea I +
      parametricAreaOn I g (closedBall 0 1 ∩ {x | r ≤ ‖x‖}) := by
  classical
  rw [← tsub_le_iff_right, le_fillingArea_iff]
  intro f K hf hfu
  rw [tsub_le_iff_right]
  have hfglue (x : F) (hx : x ∈ sphere 0 r) : f (r⁻¹ • x) = g x := by
    have hy : r⁻¹ • x ∈ sphere (0 : F) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mem_sphere_zero_iff_norm.mp hx,
        inv_mul_cancel₀ hr.ne']
    rw [hfu ⟨r⁻¹ • x, hy⟩, ← hu ⟨r⁻¹ • x, hy⟩, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let Fglue := (closedBall (0 : F) r).piecewise (fun x ↦ f (r⁻¹ • x)) g
  have hF := hf.piecewise_closedBall_inv_smul hr hg hfglue
  have hFv (x : sphere (0 : F) 1) : Fglue x = v x := by
    have hx := mem_sphere_zero_iff_norm.mp x.property
    by_cases hb : (x : F) ∈ closedBall 0 r
    · have he : ‖(x : F)‖ = r := le_antisymm (mem_closedBall_zero_iff.mp hb) (by rw [hx]; exact hr₁)
      simp only [Fglue, piecewise_eq_of_mem _ _ _ hb,
        hfglue _ (mem_sphere_zero_iff_norm.mpr he), hv]
    · exact (piecewise_eq_of_notMem _ _ _ hb).trans (hv x)
  apply (fillingArea_le hF hFv).trans
  rw [parametricAreaOn_piecewise_closedBall 0 r,
    inter_eq_left.mpr (closedBall_subset_closedBall hr₁)]
  have hscale := parametricAreaOn_comp_smul_closedBall (I := I) (r := r)
    (inv_pos.mpr hr) (f := f)
  rw [inv_mul_cancel₀ hr.ne'] at hscale
  have harea := hscale (fun _ _ ↦ ⟨K, _, self_mem_nhdsWithin, hf⟩)
  -- The inner branch is expressed pointwise, while the area identity is stated for composition.
  rw [show (fun x ↦ f (r⁻¹ • x)) = f ∘ (r⁻¹ • ·) from rfl, harea]
  have hann : (closedBall (0 : F) r)ᶜ ∩ closedBall 0 1 ⊆ closedBall 0 1 ∩ {x | r ≤ ‖x‖} := by
    intro x hx
    exact ⟨hx.2, le_of_not_ge (fun h ↦ hx.1 (mem_closedBall_zero_iff.mpr h))⟩
  exact add_le_add_right (parametricAreaOn_mono (I := I) g hann) _

end ContinuousMap
