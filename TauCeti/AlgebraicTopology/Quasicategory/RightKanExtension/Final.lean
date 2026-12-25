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

/-- An edge whose underlying simplex is constant is an equivalence. -/
private lemma Edge.isEquivalence_of_edge_eq_const {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y)
    (z : X _⦋0⦌) (he : e.edge = yonedaEquiv (const z : Δ[1] ⟶ X)) : e.IsEquivalence := by
  have hz : yonedaEquiv (const z : Δ[1] ⟶ X) = (Edge.id z).edge := by
    simp [σ_zero_eq_yonedaEquiv_const]
  rw [hz] at he
  obtain rfl : x = z := by rw [← e.src_eq, he, (Edge.id z).src_eq]
  obtain rfl : y = x := by rw [← e.tgt_eq, he, (Edge.id x).tgt_eq]
  rw [Edge.ext he]
  exact isEquivalence_id _

namespace coslice

variable {B : SSet.{u}} (b : B _⦋0⦌)

/-- The vertex of the coslice `B_{b/}` given by the degenerate edge at `b`. -/
private noncomputable def idVertex : (coslice (const b : Δ[0] ⟶ B)) _⦋0⦌ :=
  objEquiv.symm ⟨const b, by simp⟩

private lemma objEquiv_idVertex : (objEquiv (idVertex b)).val = const b := by
  simp [idVertex]

private lemma homEquiv_const_idVertex :
    (homEquiv (const (idVertex b) : Δ[0] ⟶ coslice (const b : Δ[0] ⟶ B))).val = const b := by
  have h : (homEquiv (yonedaEquiv.symm (idVertex b))).val = const b :=
    (congrArg Subtype.val (objEquiv_apply (idVertex b))).symm.trans (objEquiv_idVertex b)
  rwa [yonedaEquiv_symm_zero] at h

/-- The degenerate edge at `b` is an initial vertex of `B_{b/}`. -/
private lemma isInitialVertex_idVertex [Quasicategory B] :
    (coslice (const b : Δ[0] ⟶ B)).IsInitialVertex (idVertex b) := by
  rw [← isColimit_iff, isColimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine Edge.isEquivalence_of_edge_eq_const _ b ?_
  rw [edge_edge, objEquiv_idVertex, comp_const, comp_const]

end coslice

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
  have hc : slice.IsLimit _ c := by
    rw [(coslice.isInitialVertex_idVertex b).isLimit_iff_isEquivalence_edge]
    refine Edge.isEquivalence_of_edge_eq_const _ (G.app _ b) ?_
    rw [slice.edge_edge, hcτ, reassoc_of% hτ, coslice.homEquiv_const_idVertex, const_comp,
      comp_const]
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
