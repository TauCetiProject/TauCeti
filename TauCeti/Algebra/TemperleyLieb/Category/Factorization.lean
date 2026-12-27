/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category
public import TauCeti.Combinatorics.PlanarMatching.Factorization

/-!
# Glued diagrams in the linear Temperley–Lieb category

A planar matching of `n + m` points glued from half-diagrams `t` on `n` points and `s` on `m`
points with `k` defects factors through its `k` through strands
(`TauCeti.TLDiagram.mk_glue_id_comp_mk_id_glue`). This file reads that factorization in the
linear Temperley–Lieb category `TauCeti.TLCat R δ`.

## Main results

* `TauCeti.TLCat.diagBasis_glue_id_comp_diagBasis_id_glue`: the glued basis morphism is the
  string-surjective basis morphism of the bottom half followed by the string-injective basis
  morphism of the top half.
* `TauCeti.TLCat.diagBasis_glue_comp_linearize_map`: stacking a diagram on a glued basis morphism
  keeps its bottom half when the through strands survive.
* `TauCeti.TLCat.diagBasis_glue_comp_linearize_map_mem_span`: otherwise the stack lies in the
  span of the diagrams with fewer through strands.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R} {n m p k : ℕ}

/-- The basis morphism of a diagram glued from half-diagrams, stacked under a diagram `D`, is the
linearized composite of the two diagrams. -/
private theorem diagBasis_glue_comp_linearize_map_eq (t : HalfDiagram n k) (s : HalfDiagram m k)
    (D : TLDiagram m p) :
    diagBasis (of n) (of m) (t.glue s) ≫
        (linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of m ⟶ .of p) =
      (linearize R δ).map
        (TLDiagCat.Hom.mk ((⟨t.glue s, 0⟩ : TLDiagram n m).comp D) : TLDiagCat.of n ⟶ .of p) := by
  rw [diagBasis_eq_linearize_map, ← Functor.map_comp]
  exact congrArg _ (TLDiagCat.hom_ext (TLDiagCat.diagram_comp _ _))

/-- **Stacking on a glued diagram keeps its bottom half.** Let `t` and `s` be half-diagrams with
`k` defects. If the reflection `s† : k → m` of `s` followed by the diagram `D : m → p` is
`δ ^ e` times the reflection of a half-diagram `u`, then the diagram glued from `t` below and `s`
above, followed by `D`, is `δ ^ e` times the diagram glued from `t` below and `u` above. -/
theorem diagBasis_glue_comp_linearize_map (t : HalfDiagram n k) (s : HalfDiagram m k)
    {D : TLDiagram m p} {u : HalfDiagram p k} {e : ℕ}
    (h : (⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k m).comp D =
      ⟨(HalfDiagram.id k).glue u, e⟩) :
    diagBasis (of n) (of m) (t.glue s) ≫
        (linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of m ⟶ .of p) =
      δ ^ e • diagBasis (of n) (of p) (t.glue u) := by
  rw [diagBasis_glue_comp_linearize_map_eq, ← TLDiagram.mk_glue_id_comp_mk_id_glue_zero t s,
    TLDiagram.comp_assoc, h, TLDiagram.mk_glue_id_comp_mk_id_glue, zero_add, linearize_map_mk]

/-- **Stacking on a glued diagram lowers the through strands.** Let `t` and `s` be half-diagrams
with `k` defects. If the reflection `s† : k → m` of `s` followed by the diagram `D : m → p` has
fewer than `k` through strands, then the diagram glued from `t` below and `s` above, followed by
`D`, lies in the span of the diagrams with fewer than `k` through strands. -/
theorem diagBasis_glue_comp_linearize_map_mem_span (t : HalfDiagram n k) (s : HalfDiagram m k)
    {D : TLDiagram m p}
    (h : ((⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k m).comp D).through < k) :
    diagBasis (of n) (of m) (t.glue s) ≫
        (linearize R δ).map (TLDiagCat.Hom.mk D : TLDiagCat.of m ⟶ .of p) ∈
      Submodule.span R (diagBasis (of n) (of p) '' {x | (TLDiagram.mk x 0).through < k}) := by
  rw [diagBasis_glue_comp_linearize_map_eq, linearize_map]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  -- The stack has at most as many through strands as its upper part `s† ≫ D`.
  have hle := TLDiagram.through_comp_le_right (⟨t.glue (HalfDiagram.id k), 0⟩ : TLDiagram n k)
    ((⟨(HalfDiagram.id k).glue s, 0⟩ : TLDiagram k m).comp D)
  rw [← TLDiagram.comp_assoc, TLDiagram.mk_glue_id_comp_mk_id_glue_zero] at hle
  rw [Set.mem_ofPred_eq]
  -- Stored circles do not affect the through strands.
  refine (TLDiagram.through_eq_of_matching_eq ?_).trans_lt (hle.trans_lt h)
  rfl

/-- The basis morphism glued from half-diagrams `B` below and `T` above is the string-surjective
basis morphism with bottom half `B` followed by the string-injective one with top half `T`. -/
theorem diagBasis_glue_id_comp_diagBasis_id_glue (B : HalfDiagram n k) (T : HalfDiagram m k) :
    diagBasis (of n : TLCat R δ) (of k) (B.glue (HalfDiagram.id k)) ≫
        diagBasis (of k) (of m) ((HalfDiagram.id k).glue T) =
      diagBasis (of n) (of m) (B.glue T) := by
  rw [diagBasis_eq_linearize_map (X := of k), diagBasis_glue_comp_linearize_map_eq,
    TLDiagram.mk_glue_id_comp_mk_id_glue_zero, ← diagBasis_eq_linearize_map]

end TLCat

end TauCeti
