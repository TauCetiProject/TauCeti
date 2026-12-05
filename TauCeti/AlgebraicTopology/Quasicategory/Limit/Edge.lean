/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice

/-!
# Limits and colimits of diagrams on a vertex

Let `p : K ⟶ C` be a diagram in a simplicial set. A cocone `c` under `p` has, for every vertex `k`
of `K`, an edge `SSet.coslice.edge c k` from `p k` to the cone point of `c`, and a cone over `p` has
an edge `SSet.slice.edge c k` from its cone point to `p k`. If `C` is a quasicategory and `K` is the
point, a cocone is a colimit cocone exactly when its edge is an equivalence
(`SSet.coslice.isColimit_iff_isEquivalence_edge`), and dually for cones
(`SSet.slice.isLimit_iff_isEquivalence_edge`): an object `f : x ⟶ y` of the coslice `C_{x/}` is
initial exactly when `f` is an equivalence. Under the identification of iterated coslices
(`SSet.coslice.iteratedIso`), this says that an edge `f : x ⟶ y` is an equivalence exactly when the
restriction of cocones `C_{f/} ⟶ C_{x/}` is a trivial fibration
(`SSet.Edge.isEquivalence_iff_rlp_coslice_map`, in
`TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian`).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.4.3 and Section 1.2.12.
* J. Lurie, *Kerodon*, Section 4.6.7.
-/

public section

universe u

open CategoryTheory MorphismProperty Opposite Simplicial

namespace SSet

variable {K L C : SSet.{u}}

namespace coslice

variable {p : K ⟶ C}

/-- A cocone `c` under a diagram `p : Δ[0] ⟶ C` on a vertex of a quasicategory is a colimit cocone
exactly when the edge from the vertex to the cone point of `c` is an equivalence. -/
theorem isColimit_iff_isEquivalence_edge [Quasicategory C] {p : Δ[0] ⟶ C} (c : (coslice p) _⦋0⦌)
    (k : Δ[0] _⦋0⦌) : IsColimit p c ↔ (edge c k).IsEquivalence := by
  have hk : (const k : Δ[0] ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  -- The coslice of `C_{p/}` under `c` is the coslice of `C` under the edge of `c`.
  have he : (join.stdSimplexIso 0 0).inv ≫ (homEquiv (yonedaEquiv.symm c)).val ≫ 𝟙 C =
      yonedaEquiv.symm (edge c k).edge := by
    rw [edge_edge, Equiv.symm_apply_apply, hk, join.map_id, Category.id_comp, Category.comp_id,
      objEquiv_apply]
  have h₀ : join.inl Δ[0] Δ[0] ≫ (homEquiv (yonedaEquiv.symm c)).val ≫ 𝟙 C = p := by
    rw [Category.comp_id, (homEquiv (yonedaEquiv.symm c)).property]
  have hp : stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge c k).edge ≫ 𝟙 C = p := by
    rw [← he, Category.comp_id, Category.comp_id, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
      (homEquiv (yonedaEquiv.symm c)).property]
  have h₁ : map (join.stdSimplexIso 0 0).inv (𝟙 C) he ≫ map (stdSimplex.δ 1) (𝟙 C) hp =
      map (join.inl Δ[0] Δ[0]) (𝟙 C) h₀ := by
    simp [map_comp, join.δ_one_comp_stdSimplexIso_inv]
  rw [isColimit_iff, isInitialVertex_iff_rlp_monomorphisms_π, ← iteratedIso_hom_map_inl,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp, ← h₁,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp,
    Edge.isEquivalence_iff_rlp_coslice_map,
    ← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _
      (map (𝟙 _) (𝟙 C) (by simpa using hp) :
        coslice (stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge c k).edge) ⟶ coslice p), map_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- The cocone obtained by restricting a cocone `c` along a vertex `x` of `K` is a colimit cocone
exactly when the edge of `c` at `x` is an equivalence. -/
theorem isColimit_map_const_iff_isEquivalence_edge [Quasicategory C] (x : K _⦋0⦌) {r : Δ[0] ⟶ C}
    (h : const x ≫ p ≫ 𝟙 C = r) (c : (coslice p) _⦋0⦌) :
    IsColimit r ((map (const x) (𝟙 C) h).app _ c) ↔ (edge c x).IsEquivalence := by
  rw [isColimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine Edge.isEquivalence_iff_of_edge_eq ((edge_map_app (const x) (𝟙 C) h c _).trans ?_)
  simp

/-- Every diagram `Δ[0] ⟶ C` on a vertex `x` of a quasicategory has a colimit cocone, given by the
identity of `x`. -/
lemma exists_isColimit_const [Quasicategory C] (x : C _⦋0⦌) :
    ∃ c, IsColimit (const x : Δ[0] ⟶ C) c := by
  let e := (join.coneEdgeEquiv x x).symm (.id x)
  let c : (coslice (const x : Δ[0] ⟶ C)) _⦋0⦌ := objEquiv.symm ⟨e.val, e.property.1⟩
  have hc : (edge c (stdSimplex.obj₀Equiv.symm 0)).edge = (Edge.id x).edge := by
    rw [edge_edge, stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 Δ[0]), join.map_id]
    simp [c, e]
  exact ⟨c, (isColimit_iff_isEquivalence_edge c _).2
    ((Edge.isEquivalence_iff_of_edge_eq hc).2 (Edge.isEquivalence_id x))⟩

/-- The coslice of a quasicategory under a vertex is weakly contractible. -/
instance isWeaklyContractible_const [Quasicategory C] (x : C _⦋0⦌) :
    IsWeaklyContractible (coslice (const x : Δ[0] ⟶ C)) :=
  let ⟨c, hc⟩ := exists_isColimit_const x
  ((isColimit_iff c).1 hc).isWeaklyContractible

end coslice

namespace slice

variable {p : K ⟶ C}

/-- A cone `c` over a diagram `p : Δ[0] ⟶ C` on a vertex of a quasicategory is a limit cone exactly
when the edge from the cone point of `c` to the vertex is an equivalence. -/
theorem isLimit_iff_isEquivalence_edge [Quasicategory C] {p : Δ[0] ⟶ C} (c : (slice p) _⦋0⦌)
    (k : Δ[0] _⦋0⦌) : IsLimit p c ↔ (edge c k).IsEquivalence := by
  have hk : (const k : Δ[0] ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  -- The slice of `C_{/p}` over `c` is the slice of `C` over the edge of `c`.
  have hc : (homEquiv (yonedaEquiv.symm c)).val = (objEquiv c).val := by
    have h := objEquiv_app_coe (yonedaEquiv.symm c) (yonedaEquiv (𝟙 Δ[0]))
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      join.map_id, Category.id_comp] at h
    exact h.symm
  have he : (join.stdSimplexIso 0 0).inv ≫ (homEquiv (yonedaEquiv.symm c)).val ≫ 𝟙 C =
      yonedaEquiv.symm (edge c k).edge := by
    rw [edge_edge, Equiv.symm_apply_apply, hk, join.map_id, Category.id_comp, Category.comp_id,
      hc]
  have h₀ : join.inr Δ[0] Δ[0] ≫ (homEquiv (yonedaEquiv.symm c)).val ≫ 𝟙 C = p := by
    rw [Category.comp_id, (homEquiv (yonedaEquiv.symm c)).property]
  have hp : stdSimplex.δ 0 ≫ yonedaEquiv.symm (edge c k).edge ≫ 𝟙 C = p := by
    rw [← he, Category.comp_id, Category.comp_id, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
      (homEquiv (yonedaEquiv.symm c)).property]
  have h₁ : map (join.stdSimplexIso 0 0).inv (𝟙 C) he ≫ map (stdSimplex.δ 0) (𝟙 C) hp =
      map (join.inr Δ[0] Δ[0]) (𝟙 C) h₀ := by
    simp [map_comp, join.δ_zero_comp_stdSimplexIso_inv]
  rw [isLimit_iff, isTerminalVertex_iff_rlp_monomorphisms_π, ← iteratedIso_hom_map_inr,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp, ← h₁,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp,
    Edge.isEquivalence_iff_rlp_slice_map,
    ← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _
      (map (𝟙 _) (𝟙 C) (by simpa using hp) :
        slice (stdSimplex.δ 0 ≫ yonedaEquiv.symm (edge c k).edge) ⟶ slice p), map_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- The cone obtained by restricting a cone `c` along a vertex `x` of `K` is a limit cone
exactly when the edge of `c` at `x` is an equivalence. -/
theorem isLimit_map_const_iff_isEquivalence_edge [Quasicategory C] (x : K _⦋0⦌) {r : Δ[0] ⟶ C}
    (h : const x ≫ p ≫ 𝟙 C = r) (c : (slice p) _⦋0⦌) :
    IsLimit r ((map (const x) (𝟙 C) h).app _ c) ↔ (edge c x).IsEquivalence := by
  rw [isLimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine Edge.isEquivalence_iff_of_edge_eq ((edge_map_app (const x) (𝟙 C) h c _).trans ?_)
  simp

/-- Every diagram `Δ[0] ⟶ C` on a vertex `x` of a quasicategory has a limit cone, given by the
identity of `x`. -/
lemma exists_isLimit_const [Quasicategory C] (x : C _⦋0⦌) :
    ∃ c, IsLimit (const x : Δ[0] ⟶ C) c := by
  let e := (join.coneEdgeEquiv x x).symm (.id x)
  let c : (slice (const x : Δ[0] ⟶ C)) _⦋0⦌ := objEquiv.symm ⟨e.val, e.property.2⟩
  have hc : (edge c (stdSimplex.obj₀Equiv.symm 0)).edge = (Edge.id x).edge := by
    rw [edge_edge, stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 Δ[0]), join.map_id]
    simp [c, e]
  exact ⟨c, (isLimit_iff_isEquivalence_edge c _).2
    ((Edge.isEquivalence_iff_of_edge_eq hc).2 (Edge.isEquivalence_id x))⟩

/-- The slice of a quasicategory over a vertex is weakly contractible. -/
instance isWeaklyContractible_const [Quasicategory C] (x : C _⦋0⦌) :
    IsWeaklyContractible (slice (const x : Δ[0] ⟶ C)) :=
  let ⟨c, hc⟩ := exists_isLimit_const x
  ((isLimit_iff c).1 hc).isWeaklyContractible

end slice

end SSet
