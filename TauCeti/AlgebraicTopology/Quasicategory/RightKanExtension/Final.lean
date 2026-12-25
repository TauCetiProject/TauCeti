/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Comma

/-!
# Pointwise cones and coinitial comma simplicial sets

Let `i : A ⟶ B` and `G : B ⟶ C` be maps to quasicategories and let `b` be a vertex of `B`. The
pointwise cone of `G` at `b` is the restriction, along `A ×_B B_{b/} ⟶ B_{b/}`, of a cone with apex
`G b` over `B_{b/} ⟶ B ⟶ C`. The latter is a limit cone, because the identity of `b` is an initial
vertex of `B_{b/}`. So the pointwise cone of every `G` is a limit cone as soon as
`A ×_B B_{b/} ⟶ B_{b/}` is coinitial, that is, its opposite is final. No limits in `C` are assumed.

## Main results

* `SSet.comma.isLimit_pointwiseCone_of_isFinal_op`: the coinitiality criterion.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.1.1.8 and §4.3.2.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

namespace comma

variable {A B C : SSet.{u}} {i : A ⟶ B} {b : B _⦋0⦌} {F : A ⟶ C}

/-- **Pointwise cones over coinitial comma simplicial sets are limit cones.** Let `B` and `C` be
quasicategories, and let `b` be a vertex of `B` such that the opposite of
`A ×_B B_{b/} ⟶ B_{b/}` is final. Then for every `G : B ⟶ C` with `i ≫ G = F` the pointwise cone of
`G` at `b` is a limit cone. -/
theorem isLimit_pointwiseCone_of_isFinal_op [Quasicategory B] [Quasicategory C]
    (hb : IsFinal (opFunctor.map (toCoslice i b))) (G : B ⟶ C) (h : i ≫ G = F) :
    slice.IsLimit (π i b ≫ F) (pointwiseCone i b G h) := by
  -- The cone with apex `G b` over the whole coslice `B_{b/}`.
  let τ : join Δ[0] (coslice (const b : Δ[0] ⟶ B)) ⟶ B := (coslice.homEquiv (𝟙 _)).val
  let c : (slice (coslice.π (const b : Δ[0] ⟶ B) ≫ G)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨τ ≫ G, by
      rw [← Category.assoc, ← coslice.comp_π, Category.id_comp]⟩
  have hcτ : (slice.objEquiv c).val = τ ≫ G :=
    congrArg Subtype.val (Equiv.apply_symm_apply slice.objEquiv _)
  have hτ {Y : SSet.{u}} (f : Y ⟶ coslice (const b : Δ[0] ⟶ B)) :
      join.map (𝟙 Δ[0]) f ≫ τ = (coslice.homEquiv f).val := by
    rw [← coslice.homEquiv_comp_coe, Category.comp_id]
  -- The identity of `b` is an initial vertex of `B_{b/}`, so `c` is a limit cone.
  have hc : slice.IsLimit _ c := by
    obtain ⟨x, hx⟩ := coslice.exists_isColimit_const b
    rw [((coslice.isColimit_iff _).1 hx).isLimit_iff_isEquivalence_edge]
    have hxe := (coslice.isColimit_iff_isEquivalence_edge x (stdSimplex.obj₀Equiv.symm 0)).1 hx
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hxe.map G)
    rw [Edge.map_edge, slice.edge_edge, coslice.edge_edge, hcτ, reassoc_of% hτ,
      coslice.objEquiv_apply,
      stdSimplex.isTerminalObj₀.hom_ext (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[0]),
      join.map_id, Category.id_comp, yonedaEquiv_symm_zero, ← Category.assoc]
    simp only [yonedaEquiv_comp]
  have w : toCoslice i b ≫ (coslice.π (const b : Δ[0] ⟶ B) ≫ G) ≫ 𝟙 C = π i b ≫ F := by
    rw [Category.comp_id, ← (isPullback i b).w_assoc, h]
  have e : (slice.map (toCoslice i b) (𝟙 C) w).app _ c = pointwiseCone i b G h := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [slice.objEquiv_map_app_coe, hcτ, objEquiv_pointwiseCone_coe, Category.comp_id,
      reassoc_of% hτ, homEquiv_toCoslice]
  rw [← e]
  exact (slice.isLimit_map_iff_of_isFinal_op hb w c).2 hc

end comma

end SSet
