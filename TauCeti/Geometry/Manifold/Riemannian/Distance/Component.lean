/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Riemannian distances within connected components

On a manifold with a continuous Riemannian metric, the Riemannian distance between two points is
finite exactly when they lie in the same connected component
(`TauCeti.Manifold.riemannianEDist_lt_top_iff_mem_connectedComponent`). This file proves a
quantitative bound on distances inside one component.

On a compact manifold the connected components have uniformly bounded Riemannian diameter: there
is a constant `D` with `d(x, y) ≤ D` whenever `y` lies in the connected component of `x`
(`TauCeti.Manifold.exists_riemannianEDist_le_of_mem_connectedComponent`). Finitely many unit
Riemannian balls cover the manifold, and the triangle inequality bounds `d(x, y)` by `2` plus the
largest finite distance between their centres. Different components remain at infinite distance,
so the bound is only asserted inside a component.

A `C¹` map `f` into a real normed space whose differential stretches tangent vectors by at most `C`
satisfies `‖f x - f y‖ ≤ C d(x, y)` whenever `d(x, y)` is finite
(`TauCeti.Manifold.norm_sub_le_mul_toReal_riemannianEDist`), so together with that estimate the
bound controls the oscillation of `f` on every component by `C D`. For instance, this bounds the
primitives of a one-form whose pointwise norm is at most `C` on a compact manifold.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7 §2 (the Riemannian distance).
-/

public section

open Bundle Manifold Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **The connected components of a compact Riemannian manifold have bounded diameter.** There
is a constant `D` such that any two points of a common connected component are at Riemannian
distance at most `D`. Points of different components are at infinite distance, so no bound holds
between them. -/
theorem exists_riemannianEDist_le_of_mem_connectedComponent [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M] :
    ∃ D : ℝ≥0, ∀ x : M, ∀ y ∈ connectedComponent x, riemannianEDist I x y ≤ D := by
  -- Finitely many centres `t` whose unit Riemannian balls cover `M`.
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := M)).elim_nhds_subcover
    (fun a ↦ {y | riemannianEDist I a y < 1}) fun a _ ↦ eventually_riemannianEDist_lt I a one_pos
  set S : ℝ≥0 := (t ×ˢ t).sup fun p ↦ (riemannianEDist I p.1 p.2).toNNReal
  refine ⟨2 + S, fun x y hy ↦ ?_⟩
  obtain ⟨a, ha, hax⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  obtain ⟨b, hb, hby⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  replace hax : riemannianEDist I x a < 1 := by rwa [riemannianEDist_comm]
  replace hby : riemannianEDist I b y < 1 := hby
  have hxy := (riemannianEDist_lt_top_iff_mem_connectedComponent I).2 hy
  -- The centres `a` and `b` are at finite distance, through `x` and `y`.
  have hab : riemannianEDist I a b ≤ S := by
    have hfin : riemannianEDist I a b ≠ ⊤ := by
      have h : riemannianEDist I a b ≤
          riemannianEDist I a x + (riemannianEDist I x y + riemannianEDist I y b) :=
        (riemannianEDist_triangle (y := x)).trans (by gcongr; exact riemannianEDist_triangle)
      refine ne_top_of_le_ne_top ?_ h
      rw [riemannianEDist_comm (x := a), riemannianEDist_comm (x := y)]
      exact ENNReal.add_ne_top.2 ⟨(hax.trans ENNReal.one_lt_top).ne,
        ENNReal.add_ne_top.2 ⟨hxy.ne, (hby.trans ENNReal.one_lt_top).ne⟩⟩
    rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe]
    exact Finset.le_sup (f := fun p : M × M ↦ (riemannianEDist I p.1 p.2).toNNReal)
      (Finset.mk_mem_product ha hb)
  calc riemannianEDist I x y
      ≤ riemannianEDist I x a + (riemannianEDist I a b + riemannianEDist I b y) :=
        (riemannianEDist_triangle (y := a)).trans (by gcongr; exact riemannianEDist_triangle)
    _ ≤ 1 + (S + 1) := by gcongr
    _ = ((2 + S : ℝ≥0) : ℝ≥0∞) := by
        push_cast
        ring

end TauCeti.Manifold
