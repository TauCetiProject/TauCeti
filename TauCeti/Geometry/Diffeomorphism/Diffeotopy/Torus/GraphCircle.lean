/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Torus
public import TauCeti.Topology.Instances.AddCircle.GraphCircle

/-!
# Shearing graphs in the unit two-torus

The vertical torus shear by a smooth function `k` sends the graph of `g` to the graph of
`g + t k` at time `t`. When `h - g` is smooth, the shear by `h - g` carries the graph of `g`
to the graph of `h` at time one. The torus check in TeichmullerGeometry §5.5 uses this move
from a graph of smooth height to the constant half-period graph. The latter is disjoint
from the horizontal straight circle by `TauCeti.range_graphCircleMap_const_inter_straightCircle`.

## Main results

* `TauCeti.torusShearDiffeotopy_apply_graphCircleMap` computes the vertical shear on a graph.
* `TauCeti.exists_diffeotopy_final_graphCircleMap_eq` gives an ambient diffeotopy that carries
  one parametrized graph to another when their height difference is smooth.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

/-- At time `t` the vertical shear by `k` sends the graph point of `g` over `θ` to the
graph point of `g + t k` over the same `θ`. -/
theorem torusShearDiffeotopy_apply_graphCircleMap (g : UnitAddCircle → ℝ)
    (k : C^∞⟮𝓘(ℝ), UnitAddCircle; ℝ⟯) (t : unitInterval) (θ : UnitAddCircle) :
    torusShearDiffeotopy (fun _ : Fin 2 ↦ 1) ![0, 1] (i := 0) (by simp) k
        (t, graphCircleMap g θ) =
      graphCircleMap (fun x ↦ g x + (t : ℝ) * k x) θ := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [torusShearDiffeotopy_apply_self, graphCircleMap_apply_zero]
  · simpa only [torusShearDiffeotopy_apply, Pi.add_apply, graphCircleMap_apply_zero,
      graphCircleMap_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] using
      (AddCircle.coe_add 1 (g θ) ((t : ℝ) * k θ)).symm

/-- When the height difference `h - g` is smooth, a smooth ambient diffeotopy carries
the graph of `g` to the graph of `h` at time one, with the same parametrization. -/
theorem exists_diffeotopy_final_graphCircleMap_eq {g h : UnitAddCircle → ℝ}
    (hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x ↦ h x - g x)) :
    ∃ Φ : Diffeotopy (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) ∞ (UnitAddTorus (Fin 2)),
      ∀ θ, Φ.final (graphCircleMap g θ) = graphCircleMap h θ := by
  let k : C^∞⟮𝓘(ℝ), UnitAddCircle; ℝ⟯ := ⟨fun x ↦ h x - g x, hs⟩
  refine ⟨torusShearDiffeotopy (fun _ : Fin 2 ↦ 1) ![0, 1] (i := 0) (by simp) k, ?_⟩
  intro θ
  rw [Diffeotopy.final_apply]
  simpa [k] using torusShearDiffeotopy_apply_graphCircleMap g k 1 θ

end TauCeti
