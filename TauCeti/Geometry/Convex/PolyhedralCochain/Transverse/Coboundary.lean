/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Coboundary
public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Basic

/-!
# Coboundaries of transverse polyhedral cochains

Each facet direction is contained in the direction of its cell. The signed coboundary
therefore restricts to cochains transverse to any fixed real vector. This restriction
lets one sweep a coboundary in the same integral direction as its source.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Transverse/Differential.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

namespace OrientedCell

/-- A transverse cell's signed boundary is a transverse cochain in the same direction. -/
theorem cellCoboundary_mem_transverseSubmodule (σ : OrientedCell h k) {v : V}
    (hv : v ∉ (affineSpan ℝ σ.carrier).direction) (c : E) :
    σ.cellCoboundary (R := R) c ∈ PolyhedralCochain.transverseSubmodule v := by
  rw [cellCoboundary_apply]
  exact Submodule.sum_mem _ fun τ hτ => PolyhedralCochain.mk_mem_transverseSubmodule v τ
    (σ.notMem_direction_of_mem_boundaryFacets hτ hv) c

end OrientedCell

namespace PolyhedralCochain

/-- The coboundary of a cochain transverse to a vector is transverse to that same vector. -/
theorem coboundary_mem_transverseSubmodule {v : V} {x : PolyhedralCochain R h E k}
    (hx : x ∈ transverseSubmodule v) : coboundary x ∈ transverseSubmodule v := by
  refine transverse_induction_on v (p := fun y => coboundary y ∈ transverseSubmodule v) x hx
    (by simp) ?_ ?_
  · intro y z hy hz
    rw [map_add]
    exact add_mem hy hz
  · intro σ hv c
    rw [coboundary_mk]
    exact σ.cellCoboundary_mem_transverseSubmodule hv c

/-- The signed coboundary restricted to the submodule transverse to a fixed vector. -/
def transverseCoboundary (v : V) :
    transverseSubmodule (R := R) (h := h) (E := E) (k := k) v →ₗ[R]
      transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) v :=
  coboundary.restrict fun _ hx => coboundary_mem_transverseSubmodule hx

/-- Forgetting transversality recovers the ordinary coboundary. -/
@[simp]
theorem coe_transverseCoboundary {v : V}
    (x : transverseSubmodule (R := R) (h := h) (E := E) (k := k) v) :
    (transverseCoboundary v x : PolyhedralCochain R h E (k + 1)) =
      coboundary (x : PolyhedralCochain R h E k) := (rfl)

/-- The restricted coboundary of a transverse generator is its signed facet sum. -/
@[simp]
theorem transverseCoboundary_mk {v : V} (σ : OrientedCell h k)
    (hv : v ∉ (affineSpan ℝ σ.carrier).direction) (c : E) :
    transverseCoboundary v ⟨mk (R := R) σ c, mk_mem_transverseSubmodule v σ hv c⟩ =
      ⟨σ.cellCoboundary c, σ.cellCoboundary_mem_transverseSubmodule hv c⟩ := by
  apply Subtype.ext
  simp only [coe_transverseCoboundary, coboundary_mk]

/-- The restricted coboundary squares to zero. -/
@[simp]
theorem transverseCoboundary_transverseCoboundary {v : V}
    (x : transverseSubmodule (R := R) (h := h) (E := E) (k := k) v) :
    transverseCoboundary v (transverseCoboundary v x) = 0 := by
  apply Subtype.ext
  simp

/-- The restricted coboundary is natural in the coefficient module. -/
@[simp]
theorem transverseMap_transverseCoboundary {E' : Type*} [AddCommGroup E'] [Module R E']
    (f : E →ₗ[R] E') {v : V}
    (x : transverseSubmodule (R := R) (h := h) (E := E) (k := k) v) :
    transverseMap f v (transverseCoboundary v x) =
      transverseCoboundary v (transverseMap f v x) := by
  apply Subtype.ext
  simp

end PolyhedralCochain

end TauCeti
