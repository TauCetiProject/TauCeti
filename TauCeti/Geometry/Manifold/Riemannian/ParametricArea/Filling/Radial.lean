/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Radial contraction through fillings of bounded area

A Lipschitz filling gives a path from a constant boundary map to its prescribed boundary map.
At positive radii the scaled filling has exactly the parametric area of the corresponding
smaller ball. Thus every intermediate boundary map has filling area at most the area of the
original filling.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Function MeasureTheory Metric Set
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {F M : Type*} [NormedAddCommGroup F] [PseudoEMetricSpace M]
  {γ : C(sphere (0 : F) 1, M)} {g : F → M}

section Path

variable [NormedSpace ℝ F]

namespace IsLipschitzFilling

/-- Follow the filling on concentric spheres to get a path from the constant map at the
centre of the filling to the prescribed boundary map. -/
def radialPath (hg : IsLipschitzFilling γ g) :
    Path (ContinuousMap.const _ (g 0)) γ where
  toContinuousMap :=
    (⟨fun p : unitInterval × sphere (0 : F) 1 ↦ g ((p.1 : ℝ) • (p.2 : F)), by
      obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith
      have hc : Continuous (fun p : unitInterval × sphere (0 : F) 1 ↦
          (p.1 : ℝ) • (p.2 : F)) :=
        (continuous_subtypeVal.comp continuous_fst).smul
          (continuous_subtypeVal.comp continuous_snd)
      exact hK.continuousOn.comp_continuous hc fun p ↦
        (convex_closedBall (0 : F) 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one)
          (sphere_subset_closedBall p.2.property) p.1.property⟩ :
      C(unitInterval × sphere (0 : F) 1, M)).curry
  source' := by ext x; simp
  target' := by ext x; simpa using hg.apply_eq x

/-- The radial path is obtained by evaluating the original filling at scaled points. -/
@[simp]
theorem radialPath_apply (hg : IsLipschitzFilling γ g) (t : unitInterval)
    (x : sphere (0 : F) 1) : hg.radialPath t x = g ((t : ℝ) • (x : F)) := by
  simp only [radialPath, Path.coe_mk', ContinuousMap.curry_apply, ContinuousMap.coe_mk]

/-- Rescaling the argument of the original filling fills the boundary at any stage of
the radial path. -/
theorem isLipschitzFilling_radialPath (hg : IsLipschitzFilling γ g) (t : unitInterval) :
    IsLipschitzFilling (hg.radialPath t) (fun x ↦ g ((t : ℝ) • x)) := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith
  exact ⟨⟨_, hK.comp (lipschitzWith_smul (t : ℝ)).lipschitzOnWith
      (fun _ hx ↦ (convex_closedBall (0 : F) 1).smul_mem_of_zero_mem
        (mem_closedBall_self zero_le_one) hx t.property)⟩, fun x ↦ (hg.radialPath_apply t x).symm⟩

end IsLipschitzFilling

end Path

section Area

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Every slice of a radial contraction has filling area bounded by the
area of the original filling restricted to the ball at that radius. -/
theorem IsLipschitzFilling.fillingArea_radialPath_le_closedBall
    (hg : IsLipschitzFilling γ g) (t : unitInterval) :
    fillingArea I (hg.radialPath t) ≤ parametricAreaOn I g (closedBall 0 (t : ℝ)) := by
  rcases t.property.1.eq_or_lt with ht | ht
  · have ht' : t = 0 := Subtype.ext ht.symm
    subst t
    rw [Path.source]
    rcases subsingleton_or_nontrivial F with hF | hF
    · have hball : closedBall (0 : F) (0 : ℝ) = closedBall 0 1 := by
        rw [Metric.closedBall_zero, Metric.closedBall_eq_singleton_of_subsingleton zero_le_one]
      rw [Set.Icc.coe_zero, hball]
      exact fillingArea_le (I := I) ⟨hg.exists_lipschitzOnWith, fun x ↦
        congrArg g (Subsingleton.elim (x : F) 0)⟩
    · exact (fillingArea_const _).trans_le bot_le
  have hpre : (fun x : F ↦ (t : ℝ) • x) ⁻¹' closedBall 0 (t : ℝ) = closedBall 0 1 := by
    simpa only [zero_add, abs_of_pos ht, mul_one] using
      preimage_add_smul_closedBall (0 : F) ht.ne' 1
  rw [← parametricAreaOn_comp_smul ht.ne', hpre]
  exact fillingArea_le (I := I) (hg.isLipschitzFilling_radialPath t)

/-- No loop along the radial path has filling area greater than the area of the
original filling. -/
theorem IsLipschitzFilling.fillingArea_radialPath_le
    (hg : IsLipschitzFilling γ g) (t : unitInterval) :
    fillingArea I (hg.radialPath t) ≤ parametricAreaOn I g (closedBall 0 1) :=
  (hg.fillingArea_radialPath_le_closedBall t).trans
    (parametricAreaOn_mono g (closedBall_subset_closedBall t.property.2))

end Area

end TauCeti
