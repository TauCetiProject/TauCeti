/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation

/-!
# The cylinder over an orbit

Let `φ` be a flow of `ℝ` on a space `X`. The orbit `s ↦ φ (ε s) x` of a point, run at speed `ε` and
read as the map `(s, t) ↦ φ (ε s) x` on the plane, is the **cylinder over the orbit**
(`Flow.orbitCylinder`). It depends continuously on `x`, for the compact-open topology, and `x` is
its value at the origin, so that `x ↦ φ.orbitCylinder ε x` embeds `X` in the space of maps
(`Flow.isEmbedding_orbitCylinder`). This embedding takes `φ`, run at speed `ε`, to the translation
flow in the first variable (`Flow.translationFlow_orbitCylinder`).

These are the maps that negative gradient lines of a function `f` become as solutions of the Floer
equation of the Hamiltonian `-ε f`.

## Main definitions

* `Flow.orbitCylinder`: the cylinder over the orbit of a point.

## Main results

* `Flow.isEmbedding_orbitCylinder`: the cylinder over the orbit of a point embeds the space.
* `Flow.translationFlow_orbitCylinder`: translating the cylinder flows the point.
-/

public section

open Topology TauCeti

namespace Flow

variable {X : Type*} [TopologicalSpace X] (φ : _root_.Flow ℝ X) (ε : ℝ)

/-- **The cylinder over the orbit** of `x`, run at speed `ε`: the map `(s, t) ↦ φ (ε s) x`. -/
def orbitCylinder : C(X, C(ℝ × ℝ, X)) :=
  .curry ⟨fun p ↦ φ (ε * p.2.1) p.1, φ.continuous (by fun_prop) continuous_fst⟩

/-- The cylinder over an orbit, as a function. -/
theorem coe_orbitCylinder (x : X) : ⇑(φ.orbitCylinder ε x) = fun z ↦ φ (ε * z.1) x :=
  (rfl)

/-- The value of the cylinder over an orbit. -/
@[simp]
theorem orbitCylinder_apply (x : X) (z : ℝ × ℝ) : φ.orbitCylinder ε x z = φ (ε * z.1) x :=
  (rfl)

/-- **The cylinders over the orbits embed the space**: a point is the value at the origin of the
cylinder over its orbit. -/
theorem isEmbedding_orbitCylinder : IsEmbedding (φ.orbitCylinder ε) :=
  Function.LeftInverse.isEmbedding (f := fun u : C(ℝ × ℝ, X) ↦ u (0, 0)) (fun x ↦ by simp)
    (ContinuousEvalConst.continuous_eval_const _) (map_continuous _)

/-- **Translating the cylinder** over an orbit by `t` in the first variable flows the point for the
time `ε t`. -/
@[simp]
theorem translationFlow_orbitCylinder (t : ℝ) (x : X) :
    translationFlow ((1, 0) : ℝ × ℝ) t (φ.orbitCylinder ε x) =
      φ.orbitCylinder ε (φ (ε * t) x) :=
  ContinuousMap.ext fun z ↦ by simp [mul_add, Flow.map_add]

end Flow
