/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Sets.Opens
import Mathlib.Logic.Function.Basic

/-! # Inverse source-chart coordinates

A comparison `G` sends points of the limit space to the source space. In a limit chart
restricted to `W`, we read `G` in the source chart `e`. Restricting the limit chart preserves
the readout on shared coordinates, even before the image is known to lie in the source chart.
This lets the overlap correction use smaller domains than the final comparison.

## References

* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

open Set TopologicalSpace

namespace TauCeti.SourceEmbedding

variable {E : Type*} [TopologicalSpace E] {U : Opens E}

/-- For `u ∈ W`, read `G (i u)` in the chart `e`. This gives the unique inverse coordinate
when `e` is injective and the image belongs to its range. A missed image gives an arbitrary
point of `U`. Outside the image of `W` in `E`, the readout is the identity. -/
public noncomputable def inverseChartReadout {D N : Type*} {W : Set U} (i : W → D)
    (e : U → N) (G : D → N) (x : E) : E :=
  Function.extend (fun u : W ↦ ((u : U) : E)) (fun u ↦
    letI : Nonempty U := ⟨u⟩
    ((Function.invFun e (G (i u)) : U) : E)) id x

/-- On a coordinate where the comparison lies in the source chart, its readout is the unique
inverse coordinate. -/
public theorem inverseChartReadout_apply {D N : Type*} {W : Set U} (i : W → D)
    {e : U → N} {G : D → N} (he : Function.Injective e) (x : W) (y : U)
    (hG : G (i x) = e y) : inverseChartReadout i e G (x : U) = (y : E) := by
  have hi : Function.Injective (fun u : W ↦ ((u : U) : E)) :=
    Subtype.val_injective.comp Subtype.val_injective
  rw [inverseChartReadout, hi.extend_apply]
  have : Nonempty U := ⟨y⟩
  rw [hG]
  exact congrArg Subtype.val (Function.leftInverse_invFun he y)

/-- Outside the restricted coordinate domain the readout fixes the input. -/
public theorem inverseChartReadout_of_notMem {D N : Type*} {W : Set U} (i : W → D)
    (e : U → N) (G : D → N) {x : E} (hx : x ∉ Subtype.val '' W) :
    inverseChartReadout i e G x = x := by
  unfold inverseChartReadout
  apply Function.extend_apply'
  rintro ⟨u, rfl⟩
  exact hx ⟨u, u.property, rfl⟩

/-- Two restrictions give the same readout at a shared coordinate when they insert the
same point. No injectivity or range hypothesis is needed for this agreement. -/
public theorem inverseChartReadout_congr {D N : Type*} {W W' : Set U} (i : W → D) (j : W' → D)
    (e : U → N) (G : D → N) (x : W) (y : W') (hxy : (x : U) = (y : U)) (h : i x = j y) :
    inverseChartReadout i e G (x : U) = inverseChartReadout j e G (x : U) := by
  have hi : Function.Injective (fun u : W ↦ ((u : U) : E)) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hj : Function.Injective (fun u : W' ↦ ((u : U) : E)) :=
    Subtype.val_injective.comp Subtype.val_injective
  rw [inverseChartReadout, hi.extend_apply, inverseChartReadout, hxy, hj.extend_apply, h]

end TauCeti.SourceEmbedding
