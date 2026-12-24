/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join

/-!
# Identity vertices of comma simplicial sets

Let `i : A ⟶ B` be a map of simplicial sets and `a` a vertex of `A`. The comma simplicial set
`A ×_B B_{i a/}` has a vertex given by `a` and the identity of `i a`. If the projection to the
coslice lifts against boundary inclusions of positive dimension, for instance if `i` is the
inclusion of a full subcategory, then this vertex is initial. In this case the pointwise cone at
`i a` of every map out of `B` is a limit cone, and restricting cones over the comma diagram to the
identity vertex is a trivial fibration.

## Main definitions

* `SSet.comma.idVertex`: the identity vertex of a comma simplicial set.
* `SSet.comma.restrictIdVertex`: the restriction of cones over a comma diagram to the identity
  vertex.

## Main results

* `SSet.comma.isInitialVertex_idVertex`, `SSet.comma.rlp_restrictIdVertex`,
  `SSet.comma.isLimit_pointwiseCone_app`: the identity vertex is initial, with the two consequences
  above.
* `SSet.comma.rlp_map_toCoslice`: if the pointwise cone of `G` at `b` is a limit cone, then
  restricting cones from the coslice under `b` to the comma simplicial set is a trivial fibration.

## References

* J. Lurie, *Higher Topos Theory*, Section 4.3.2.
-/

public section

universe u

open CategoryTheory MorphismProperty Opposite Simplicial

namespace SSet

variable {A B C : SSet.{u}}

namespace comma

variable (i : A ⟶ B) (a : A _⦋0⦌)

/-- The vertex of `A ×_B B_{i a/}` given by the vertex `a` of `A` and the identity of `i a`. -/
noncomputable def idVertex : (comma i (i.app _ a)) _⦋0⦌ :=
  yonedaEquiv (lift (const a) (const (i.app _ a)) (comp_const ..) (by rw [comp_const, const_comp]))

/-- The map classifying the identity vertex is given by two constant maps. -/
lemma const_idVertex : (const (idVertex i a) : Δ[0] ⟶ _) =
    lift (const a) (const (i.app _ a)) (comp_const ..) (by rw [comp_const, const_comp]) := by
  rw [← yonedaEquiv_symm_zero, idVertex, Equiv.symm_apply_apply]

@[simp]
lemma π_app_idVertex : (π i _).app _ (idVertex i a) = a := by
  rw [idVertex, ← yonedaEquiv_comp, lift_π, yonedaEquiv_const]

@[simp]
lemma toCoslice_app_idVertex :
    (toCoslice i _).app _ (idVertex i a) = coslice.idVertex (i.app _ a) := by
  rw [idVertex, ← yonedaEquiv_comp, lift_toCoslice, ← coslice.const_idVertex,
    yonedaEquiv_const]

/-- The tautological cone restricts to a constant map over the identity vertex. -/
@[reassoc]
lemma map_const_idVertex_coneMap :
    join.map (𝟙 _) (const (idVertex i a) : Δ[0] ⟶ _) ≫ coneMap i _ = const (i.app _ a) := by
  rw [const_idVertex, map_lift_coneMap]

/-- The edge of a pointwise cone at the identity vertex is an identity, hence an equivalence. -/
lemma isEquivalence_edge_pointwiseCone_idVertex {F : A ⟶ C} (G : B ⟶ C) (h : i ≫ G = F) :
    (slice.edge (pointwiseCone i _ G h) (idVertex i a)).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (G.app _ (i.app _ a)))
  rw [slice.edge_edge, objEquiv_pointwiseCone_coe, map_const_idVertex_coneMap_assoc, const_comp,
    comp_const, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]

/-- The restriction of cones over the comma diagram of `F : A ⟶ C` at `i a` to the identity
vertex. -/
noncomputable abbrev restrictIdVertex (F : A ⟶ C) :
    slice (π i (i.app _ a) ≫ F) ⟶ slice (const (F.app _ a) : Δ[0] ⟶ C) :=
  slice.map (const (idVertex i a)) (𝟙 C) (by
    rw [Category.comp_id, const_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
      π_app_idVertex])

/-- If the comparison from `A ×_B B_{i a/}` to the coslice lifts against boundary inclusions of
positive dimension, then the identity vertex is initial. -/
lemma isInitialVertex_idVertex [Quasicategory B]
    (h : ∀ n : ℕ, HasLiftingProperty ∂Δ[n + 1].ι (toCoslice i (i.app _ a))) :
    (comma i (i.app _ a)).IsInitialVertex (idVertex i a) := by
  have hx := coslice.isInitialVertex_idVertex (i.app _ a)
  rw [isInitialVertex_iff] at hx ⊢
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx (σ ≫ toCoslice i _) (by simp [hσ])
  have sq : CommSq σ ∂Δ[n + 1].ι (toCoslice i _) τ := ⟨hτ⟩
  exact ⟨sq.lift, sq.fac_left.symm⟩

/-- If the comparison from `A ×_B B_{i a/}` to the coslice lifts against boundary inclusions of
positive dimension, then restricting cones over the comma diagram at `i a` to the identity vertex is
a trivial fibration. -/
lemma rlp_restrictIdVertex [Quasicategory B] [Quasicategory C]
    (h : ∀ n : ℕ, HasLiftingProperty ∂Δ[n + 1].ι (toCoslice i (i.app _ a))) (F : A ⟶ C) :
    (monomorphisms SSet.{u}).rlp (restrictIdVertex i a F) :=
  (slice.map_mem_iff _ _ _).2 (slice.rlp_map_of_leftAnodyneExtensions _
    (isInitialVertex_idVertex i a h).leftAnodyneExtensions_const)

/-- If the comparison from `A ×_B B_{i a/}` to the coslice lifts against boundary inclusions of
positive dimension, then the pointwise cone at `i a` of every map `G : B ⟶ C` is a limit cone. -/
lemma isLimit_pointwiseCone_app [Quasicategory B] [Quasicategory C]
    (h : ∀ n : ℕ, HasLiftingProperty ∂Δ[n + 1].ι (toCoslice i (i.app _ a))) (G : B ⟶ C) :
    slice.IsLimit _ (pointwiseCone i (i.app _ a) G rfl) := by
  rw [slice.isLimit_iff,
    ← isTerminalVertex_iff_of_rlp_monomorphisms (rlp_restrictIdVertex i a h (i ≫ G)),
    ← slice.isLimit_iff, slice.isLimit_map_const_iff_isEquivalence_edge]
  exact isEquivalence_edge_pointwiseCone_idVertex i a G rfl

variable {i}

/-- If the pointwise cone of `G : B ⟶ C` at `b` along `i` is a limit cone, then restricting cones
from the coslice `B_{b/}` to `A ×_B B_{b/}` is a trivial fibration. -/
lemma rlp_map_toCoslice [Quasicategory B] [Quasicategory C] [Mono i] {b : B _⦋0⦌} {G : B ⟶ C}
    (hG : slice.IsLimit _ (pointwiseCone i b G rfl)) :
    (monomorphisms SSet.{u}).rlp (slice.map (toCoslice i b) (𝟙 C)
      (by rw [Category.comp_id, ← (isPullback i b).w_assoc]) :
        slice (coslice.π (const b : Δ[0] ⟶ B) ≫ G) ⟶ slice (π i b ≫ i ≫ G)) := by
  have : Mono (toCoslice i b) :=
    (monomorphisms SSet.{u}).of_isPullback (isPullback i b) ‹Mono i›
  -- The tautological cone over the coslice, with apex `b`.
  let θ : join Δ[0] (coslice (const b : Δ[0] ⟶ B)) ⟶ B := (coslice.homEquiv (𝟙 _)).val
  have hθ : join.inr _ _ ≫ θ = coslice.π _ := by rw [← coslice.comp_π, Category.id_comp]
  have hθ' {X : SSet.{u}} (f : X ⟶ coslice (const b : Δ[0] ⟶ B)) :
      join.map (𝟙 _) f ≫ θ = (coslice.homEquiv f).val := by
    rw [← coslice.homEquiv_comp_coe, Category.comp_id]
  let c : (slice (coslice.π (const b : Δ[0] ⟶ B) ≫ G)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨θ ≫ G, by rw [reassoc_of% hθ]⟩
  have hcθ : (slice.objEquiv c).val = θ ≫ G :=
    congrArg Subtype.val (Equiv.apply_symm_apply slice.objEquiv _)
  -- It is a limit cone, since its edge at the initial vertex of the coslice is an identity.
  have hc : slice.IsLimit _ c := by
    rw [(coslice.isInitialVertex_idVertex b).isLimit_iff_isEquivalence_edge]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (G.app _ b))
    rw [slice.edge_edge, Equiv.apply_symm_apply, reassoc_of% hθ', coslice.const_idVertex,
      Equiv.apply_symm_apply, const_comp, comp_const, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  have hπ : toCoslice i b ≫ coslice.π _ = π i b ≫ i := (isPullback i b).w.symm
  have hr : join.inr _ _ ≫ join.map (𝟙 _) (toCoslice i b) ≫ θ ≫ G = π i b ≫ i ≫ G := by
    rw [join.inr_map_assoc, reassoc_of% hθ, reassoc_of% hπ]
  rw [slice.isLimit_iff_rlp_map_inr] at hc hG
  have h₁ := (slice.rlp_map_iff_of_eq (q' := coslice.π _ ≫ G) _ _ hcθ _
    (by rw [Category.comp_id, reassoc_of% hθ])).1 hc
  have h₂ := (slice.rlp_map_iff_of_eq (p' := join.map (𝟙 _) (toCoslice i b) ≫ θ ≫ G)
    (q' := π i b ≫ i ≫ G) _ _ (by
      rw [objEquiv_pointwiseCone_coe, reassoc_of% hθ', homEquiv_toCoslice]) _
      (by rw [Category.comp_id, hr])).1 hG
  have h₃ := slice.rlp_map_comp (p := θ ≫ G) (by simp) (by rw [Category.comp_id, hr])
    (by rw [Category.comp_id, Category.assoc, hr])
    ((slice.map_mem_iff _ _ (by simp)).2 (slice.rlp_map_of_leftAnodyneExtensions _
      (join.leftAnodyneExtensions_map_id_stdSimplex_zero (toCoslice i b)))) h₂
  simp only [join.inr_map] at h₃
  exact slice.rlp_map_of_comp_left _ _ (by
    rw [Category.comp_id, Category.assoc, reassoc_of% hθ, reassoc_of% hπ]) h₁ h₃

end comma

end SSet
