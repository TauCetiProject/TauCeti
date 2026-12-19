/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice

/-!
# Cocones at a terminal vertex

For a diagram `p : L ⟶ C` indexed by a simplicial set with a terminal vertex `x`, we construct
a cocone with cone point `p x` and degenerate leg at `x`. We choose a section of the slice
projection `L_{/x} ⟶ L` taking `x` to its identity edge. The choice depends only on the index
and its terminal vertex, so the resulting cocones commute strictly with postcomposition.

For a split augmented simplicial diagram this construction at the augmentation index supplies
the cocone to restrict to the simplicial degrees.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial

namespace SSet.IsTerminalVertex

variable {L C D : SSet.{u}} {x : L _⦋0⦌}

/-- The identity on `L` extends over the right cone on `L` with cone point `x` and constant
restriction to the edge from `x` to the cone point. -/
theorem exists_join_contraction (hx : L.IsTerminalVertex x) :
    ∃ τ : join L Δ[0] ⟶ L, join.inl _ _ ≫ τ = 𝟙 L ∧ join.inr _ _ ≫ τ = const x ∧
      join.map (const x : Δ[0] ⟶ L) (𝟙 _) ≫ τ = const x := by
  have hπ := (isTerminalVertex_iff_rlp_monomorphisms_π x).1 hx
  rw [yonedaEquiv_symm_zero] at hπ
  have : Mono (const x : Δ[0] ⟶ L) := stdSimplex.isTerminalObj₀.mono_from _
  have := hπ _ (monomorphisms.infer_property (const x : Δ[0] ⟶ L))
  -- Specify the identity edge over the vertex before lifting the whole diagram.
  let a : Δ[0] ⟶ slice (const x : Δ[0] ⟶ L) :=
    slice.homEquiv.symm ⟨const x, by rw [comp_const]⟩
  have ha : (slice.homEquiv a).val = const x := by
    simp only [a, Equiv.apply_symm_apply]
  have sq : CommSq a (const x) (slice.π (const x : Δ[0] ⟶ L)) (𝟙 L) :=
    ⟨by rw [slice.comp_π, ha, comp_const, Category.comp_id]⟩
  refine ⟨(slice.homEquiv sq.lift).val, ?_, (slice.homEquiv sq.lift).property, ?_⟩
  · rw [← slice.comp_π, sq.fac_right]
  · rw [← slice.homEquiv_comp_coe, sq.fac_left, ha]

variable (hx : L.IsTerminalVertex x)

/-- The cocone under `p` obtained by composing a fixed contraction of its index with `p`. -/
noncomputable def cocone (p : L ⟶ C) : (coslice p) _⦋0⦌ :=
  coslice.objEquiv.symm ⟨hx.exists_join_contraction.choose ≫ p, by
    rw [← Category.assoc, hx.exists_join_contraction.choose_spec.1, Category.id_comp]⟩

/-- The cone point is the value of the diagram at the terminal vertex. -/
@[simp high]
lemma π_app_cocone (p : L ⟶ C) : (coslice.π p).app _ (hx.cocone p) = p.app _ x := by
  rw [coslice.π_app, cocone, Equiv.apply_symm_apply, ← Category.assoc,
    hx.exists_join_contraction.choose_spec.2.1, const_comp, yonedaEquiv_const]

/-- The leg of the cocone at the terminal vertex is the identity edge. -/
lemma cocone_leg (p : L ⟶ C) :
    join.map (const x : Δ[0] ⟶ L) (𝟙 _) ≫ (coslice.objEquiv (hx.cocone p)).val =
      const (p.app _ x) := by
  rw [cocone, Equiv.apply_symm_apply, ← Category.assoc,
    hx.exists_join_contraction.choose_spec.2.2, const_comp]

/-- Postcomposition takes the chosen cocone to the chosen cocone of the composite. -/
@[simp]
lemma map_app_cocone (p : L ⟶ C) (g : C ⟶ D) :
    (coslice.map (𝟙 L) g (Category.id_comp (p ≫ g))).app _ (hx.cocone p) =
      hx.cocone (p ≫ g) := by
  apply coslice.objEquiv.injective
  apply Subtype.ext
  refine (coslice.objEquiv_map_app_coe (n := ⦋0⦌) (𝟙 L) g (Category.id_comp (p ≫ g))
    (hx.cocone p)).trans ?_
  rw [join.map_id, Category.id_comp]
  simp only [cocone, Equiv.apply_symm_apply, Category.assoc]

end SSet.IsTerminalVertex
