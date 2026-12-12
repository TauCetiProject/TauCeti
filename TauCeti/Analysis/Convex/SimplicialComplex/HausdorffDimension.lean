/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Insert
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FunProp

/-!
# Hausdorff dimension of a one-dimensional simplicial carrier with a real parameter

The complete carrier of a countable geometric complex whose faces have at most two vertices,
with any real parameter set, has Hausdorff dimension at most two. Each face cylinder lies in
the range of an actual affine map from ℝ²; no finite-dimensional ambient space is required.
This supplies the domain bound for geometric core families before applying the native
Hausdorff-dimension bounds for differentiable images. It does not bound a moving ribbon
surface or coupon sweep, or assert a framed isotopy/movie theorem.
-/

public section

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A countable one-dimensional geometric simplicial carrier, together with any real parameter
set, has Hausdorff dimension at most two. -/
theorem dimH_space_prod_le_two (K : SimplicialComplex ℝ E) (hK : K.faces.Countable)
    (hcore : ∀ s ∈ K.faces, s.card ≤ 2) (t : Set ℝ) :
    dimH (K.space ×ˢ t) ≤ 2 := by
  classical
  let _ : Countable K.faces := hK.to_subtype
  have hpair (s : K.faces) : ∃ a b : E, (s.val : Set E) = {a, b} := by
    have hs := K.nonempty_of_mem_faces s.property
    have hcard := hcore s.val s.property
    rcases lt_or_eq_of_le hcard with hlt | h
    · have hone : s.val.card = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt)
        (Nat.succ_le_of_lt (Finset.card_pos.mpr hs))
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
      exact ⟨a, a, by simp only [ha, Finset.coe_singleton, Set.pair_eq_singleton]⟩
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h
      exact ⟨a, b, by simp only [hab, Finset.coe_pair]⟩
  choose a b hab using hpair
  let g (s : K.faces) (p : ℝ × ℝ) : E × ℝ :=
    ((1 - p.1) • a s + p.1 • b s, p.2)
  have hg (s : K.faces) : Differentiable ℝ (g s) := by
    dsimp only [g]
    fun_prop
  have hcover : K.space ×ˢ t ⊆ ⋃ s : K.faces, range (g s) := by
    rintro ⟨x, u⟩ ⟨hx, _⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    let σ : K.faces := ⟨s, hs⟩
    change x ∈ convexHull ℝ (σ.val : Set E) at hxs
    rw [hab σ, convexHull_pair, segment_eq_image_lineMap] at hxs
    obtain ⟨v, _, hvx⟩ := hxs
    refine mem_iUnion.mpr ⟨σ, (v, u), Prod.ext ?_ rfl⟩
    simpa only [g, AffineMap.lineMap_apply_module] using hvx
  calc
    dimH (K.space ×ˢ t) ≤ dimH (⋃ s : K.faces, range (g s)) := dimH_mono hcover
    _ = ⨆ s : K.faces, dimH (range (g s)) := dimH_iUnion _
    _ ≤ 2 := iSup_le fun s => by
      simpa using (hg s).dimH_range_le

end Geometry.SimplicialComplex
