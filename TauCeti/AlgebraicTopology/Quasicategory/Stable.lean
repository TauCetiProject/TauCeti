/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.ZeroVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn.Flip
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Op
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Finite

/-!
# Pullback squares, pushout squares and stable quasicategories

A *square* in a simplicial set `X` is a map `σ : Δ[1] ⊗ Δ[1] ⟶ X`. Through the identification of
`Δ[1] ⊗ Δ[1]` with the cone `Δ[0] ⋆ Λ[2, 2]` (`SSet.square.coneIso`), the square is a cone
(`SSet.square.cone σ`) over its cospan `σ(1, 0) ⟶ σ(1, 1) ⟵ σ(0, 1)` (`SSet.square.cospan σ`), with
cone point `σ(0, 0)`, and it is a *pullback square* (`SSet.IsPullbackSquare`) if this is a limit
cone. Dually, through `Δ[1] ⊗ Δ[1] ≅ Λ[2, 0] ⋆ Δ[0]` (`SSet.square.coconeIso`), the square is a
cocone (`SSet.square.cocone σ`) under its span `σ(1, 0) ⟵ σ(0, 0) ⟶ σ(0, 1)`
(`SSet.square.span σ`), with cone point `σ(1, 1)`, and it is a *pushout square*
(`SSet.IsPushoutSquare`) if this is a colimit cocone. The edges of the cospan and the span are
edges of the square (`SSet.square.ι_zero_comp_cospan`, `SSet.square.ι_one_comp_cospan`,
`SSet.square.ι_two_comp_span`, `SSet.square.ι_one_comp_span`; for the images of the two edges of
`Λ[2, 2]`, `SSet.square.edge₀₂_map_cospan_edge` and `SSet.square.edge₁₂_map_cospan_edge`), so that
the cospan only depends on the two edges into `(1, 1)` (`SSet.square.cospan_eq_of_edge_eq`). The
legs of the cone at the vertices `0` and `1` of the cospan are the edges of the square from `(0, 0)`
to `(1, 0)` and to `(0, 1)` (`SSet.square.edge_cone_horn_const_zero`,
`SSet.square.leg_horn_const_zero_edge`, `SSet.square.leg_horn_const_one_edge`, and
`SSet.square.leg_edge_eq_edgeFst`, `SSet.square.leg_edge_eq_edgeSnd` for these vertices written as
the sources of the two edges of the cospan). Every limit cone over a cospan
`Λ[2, 2] ⟶ X` is a pullback square with that cospan (`SSet.exists_isPullbackSquare_of_isLimit`),
and every colimit cocone under a span `Λ[2, 0] ⟶ X` a pushout square with that span
(`SSet.exists_isPushoutSquare_of_isColimit`). In particular, if all spans have colimits, two edges
with a common source are the edges out of `(0, 0)` of a pushout square
(`SSet.Edge.exists_isPushoutSquare`), and dually for cospans and pullback squares
(`SSet.Edge.exists_isPullbackSquare`). A square with the same cospan as a pullback square `σ`
factors through `σ`: there is an edge into `σ(0, 0)` whose composites with the edges of `σ` are the
edges of the square (`SSet.IsPullbackSquare.exists_compStruct`), the image of a morphism of cones
(`SSet.square.exists_compStruct_of_edge`). A square with corners
`p : ∂Δ[1] ⟶ X` is a cocone under its span read as a cone over `p` (`SSet.square.toUnder`).

A square is a pushout square exactly when restricting cocones from the square to its span is a
trivial fibration (`SSet.square.isPushoutSquare_iff_rlp_span`), and a pullback square exactly when
restricting cones from the square to its cospan is one
(`SSet.square.isPullbackSquare_iff_rlp_cospan`). Reversing both coordinates exchanges the pushout
squares in `X` with the pullback squares in `Xᵒᵖ`
(`SSet.square.isPushoutSquare_iff_isPullbackSquare_op`) and the pullback squares in `X` with the
pushout squares in `Xᵒᵖ` (`SSet.square.isPullbackSquare_iff_isPushoutSquare_op`). Both notions are
invariant under transposing the square (`SSet.square.isPushoutSquare_flip_iff`,
`SSet.square.isPullbackSquare_flip_iff`) and under isomorphisms of the target
(`SSet.square.isPushoutSquare_comp_iff`, `SSet.square.isPullbackSquare_comp_iff`). The span and the
cospan of a monomorphic square are monomorphisms (`SSet.square.mono_span`,
`SSet.square.mono_cospan`).

A quasicategory is *stable* (`SSet.IsStable`) if it is pointed (`SSet.HasZeroVertex`), has
limits and colimits of all diagrams indexed by finite simplicial sets, and a square in it is a
pullback square exactly when it is a pushout square. This is the characterization of Lurie's
stable ∞-categories in *Higher Algebra*, Proposition 1.1.3.4; the conditions of Definition 1.1.1.9
(fibres, cofibres, and the agreement of fibre and cofibre sequences) are its special cases with a
zero corner. In a stable quasicategory every cospan is the cospan of a square that is both a
pullback and a pushout square (`SSet.IsStable.exists_isPullbackSquare`), and dually every span
(`SSet.IsStable.exists_isPushoutSquare`). A stable quasicategory has a chosen zero vertex
(`SSet.IsStable.zeroVertex`). Conversely, finite limits and colimits are built from a zero vertex,
pullbacks and pushouts, so a pointed quasicategory with pullbacks and pushouts in which pullback
squares and pushout squares agree is stable
(`SSet.IsStable.of_exists_isLimit_of_exists_isColimit`). The motivating example, not treated
here, is the dg nerve of cochain complexes, whose suspension and cofibres are the shift and the
mapping cone (Lurie, *Higher Algebra*, §1.3.2). Its homotopy category is the homotopy category of
complexes; the derived ∞-category is obtained from it by restricting to fibrant (for instance
K-injective) complexes.

The point `Δ[0]` is stable (`SSet.stdSimplex.isStable_zero`), since every cone and cocone in it is
a limit; the interval `Δ[1]` is not (`SSet.stdSimplex.not_isStable_one`), since it has no zero
vertex, and neither is an empty simplicial set (`SSet.not_isStable_of_not_nonempty`). In `Δ[1]`,
the square sending `(0, 0)` to `0` and the other vertices to `1` is not a pullback square
(`SSet.stdSimplex.not_isPullbackSquare_coneIso_inv_comp_π`): the limit of its cospan, constant at
`1`, is `1`. Dually, the square sending `(1, 1)` to `1` and the other vertices to `0` is not a
pushout square (`SSet.stdSimplex.not_isPushoutSquare_coconeIso_inv_comp_π`).

## References

* J. Lurie, *Higher Algebra*, Definition 1.1.1.9, Proposition 1.1.3.4 and §1.3.2.
* J. Lurie, *Higher Topos Theory*, §1.2.13, §4.4.2 and Corollary 4.4.2.4.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

variable {X : SSet.{u}}

namespace square

/-- The cospan `σ(1, 0) ⟶ σ(1, 1) ⟵ σ(0, 1)` of a square `σ` in a simplicial set: its restriction
to the base of the cone `Δ[0] ⋆ Λ[2, 2] ≅ Δ[1] ⊗ Δ[1]`. -/
noncomputable def cospan (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (Λ[2, 2] : SSet.{u}) ⟶ X :=
  join.inr _ _ ≫ coneIso.hom ≫ σ

/-- The cospan of a square is its restriction to the base of the cone `Δ[0] ⋆ Λ[2, 2]`. -/
lemma cospan_def (σ : Δ[1] ⊗ Δ[1] ⟶ X) : cospan σ = join.inr _ _ ≫ coneIso.hom ≫ σ := by
  rw [cospan]

/-- The cospan of a monomorphic square is a monomorphism. -/
instance mono_cospan (σ : Δ[1] ⊗ Δ[1] ⟶ X) [Mono σ] : Mono (cospan σ) := by
  rw [cospan_def]
  infer_instance

/-- The edge of the cospan of `σ` from `1` to `2` is the edge of `σ` from `(0, 1)` to `(1, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_zero_comp_cospan (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    horn.ι 2 0 (by decide) ≫ cospan σ =
      CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 1 _)) ≫ σ := by
  rw [cospan_def, ι_zero_comp_inr_comp_coneIso_hom_assoc]

/-- The edge of the cospan of `σ` from `0` to `2` is the edge of `σ` from `(1, 0)` to `(1, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_one_comp_cospan (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    horn.ι 2 1 (by decide) ≫ cospan σ =
      CartesianMonoidalCategory.lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ≫ σ := by
  rw [cospan_def, ι_one_comp_inr_comp_coneIso_hom_assoc]

/-- The cospan of `σ` sends the edge of `Λ[2, 2]` from `0` to `2` to the edge of `σ` from `(1, 0)`
to `(1, 1)`. -/
lemma edge₀₂_map_cospan_edge (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    (horn₂₂.edge₀₂.map (cospan σ)).edge = (edgeSnd σ 1).edge := by
  rw [Edge.map_edge, horn₂₂.edge₀₂_edge, ← yonedaEquiv_comp, ι_one_comp_cospan, edgeSnd_edge]

/-- The cospan of `σ` sends the edge of `Λ[2, 2]` from `1` to `2` to the edge of `σ` from `(0, 1)`
to `(1, 1)`. -/
lemma edge₁₂_map_cospan_edge (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    (horn₂₂.edge₁₂.map (cospan σ)).edge = (edgeFst σ 1).edge := by
  rw [Edge.map_edge, horn₂₂.edge₁₂_edge, ← yonedaEquiv_comp, ι_zero_comp_cospan, edgeFst_edge]

/-- A square `σ`, as a cone over its cospan with cone point `σ(0, 0)`: a vertex of the slice over
`SSet.square.cospan σ`. -/
noncomputable def cone (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (slice (cospan σ)) _⦋0⦌ :=
  slice.objEquiv.symm ⟨coneIso.hom ≫ σ, rfl⟩

/-- The cone of a square is the square, read on `Δ[0] ⋆ Λ[2, 2] ≅ Δ[1] ⊗ Δ[1]`. -/
@[simp]
lemma objEquiv_cone (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (slice.objEquiv (cone σ)).val = coneIso.hom ≫ σ := by
  rw [cone, Equiv.apply_symm_apply]

/-- A cone over a cospan whose underlying map `Δ[0] ⋆ Λ[2, 2] ⟶ X` is a square `σ`, such as the cone
`SSet.square.cone σ`, has as its leg at the vertex `0` of the cospan the edge of `σ` from `(0, 0)`
to `(1, 0)`. -/
lemma leg_horn_const_zero_edge {q : (Λ[2, 2] : SSet.{u}) ⟶ X} {c : (slice q) _⦋0⦌}
    {σ : Δ[1] ⊗ Δ[1] ⟶ X} (hc : (slice.objEquiv c).val = coneIso.hom ≫ σ) :
    (slice.leg c (horn.const 0 2 0 _)).edge = (edgeFst σ 0).edge := by
  rw [slice.leg_edge, hc, edgeFst_edge, yonedaEquiv_symm_zero, horn₂₂.const_horn_const_zero,
    ← stdSimplexIso_inv_comp_map_comp_coneIso_hom]
  simp only [Category.assoc]

/-- The leg of the cone of a square `σ` at the vertex `0` of its cospan is the edge of `σ` from
`(0, 0)` to `(1, 0)`. -/
lemma edge_cone_horn_const_zero (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    (slice.edge (cone σ) (horn.const 0 2 0 _)).edge = (edgeFst σ 0).edge := by
  rw [slice.edge_edge, ← yonedaEquiv_symm_zero, ← slice.leg_edge]
  exact leg_horn_const_zero_edge (objEquiv_cone σ)

/-- A cone over a cospan whose underlying map `Δ[0] ⋆ Λ[2, 2] ⟶ X` is a square `σ`, such as the cone
`SSet.square.cone σ`, has as its leg at the vertex `1` of the cospan the edge of `σ` from `(0, 0)`
to `(0, 1)`. -/
lemma leg_horn_const_one_edge {q : (Λ[2, 2] : SSet.{u}) ⟶ X} {c : (slice q) _⦋0⦌}
    {σ : Δ[1] ⊗ Δ[1] ⟶ X} (hc : (slice.objEquiv c).val = coneIso.hom ≫ σ) :
    (slice.leg c (horn.const 0 2 1 _)).edge = (edgeSnd σ 0).edge := by
  rw [slice.leg_edge, hc, edgeSnd_edge, yonedaEquiv_symm_zero, horn₂₂.const_horn_const_one,
    ← stdSimplexIso_inv_comp_map_ι₁₂_comp_coneIso_hom]
  simp only [Category.assoc]

/-- `SSet.square.leg_horn_const_zero_edge` with the vertex `0` of the cospan written as the source
of its edge from `0` to `2`, as in the type of `SSet.horn₂₂.edge₀₂`. -/
lemma leg_edge_eq_edgeFst {q : (Λ[2, 2] : SSet.{u}) ⟶ X} {c : (slice q) _⦋0⦌}
    {σ : Δ[1] ⊗ Δ[1] ⟶ X} (hc : (slice.objEquiv c).val = coneIso.hom ≫ σ) :
    (slice.leg c ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv horn₂₂.ι₀₂))).edge =
      (edgeFst σ 0).edge := by
  rw [horn₂₂.δ_one_yonedaEquiv_ι₀₂]
  exact leg_horn_const_zero_edge hc

/-- `SSet.square.leg_horn_const_one_edge` with the vertex `1` of the cospan written as the source
of its edge from `1` to `2`, as in the type of `SSet.horn₂₂.edge₁₂`. -/
lemma leg_edge_eq_edgeSnd {q : (Λ[2, 2] : SSet.{u}) ⟶ X} {c : (slice q) _⦋0⦌}
    {σ : Δ[1] ⊗ Δ[1] ⟶ X} (hc : (slice.objEquiv c).val = coneIso.hom ≫ σ) :
    (slice.leg c ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv horn₂₂.ι₁₂))).edge =
      (edgeSnd σ 0).edge := by
  rw [horn₂₂.δ_one_yonedaEquiv_ι₁₂]
  exact leg_horn_const_one_edge hc

/-- The cospan of a square only depends on its two edges into the vertex `(1, 1)`. -/
lemma cospan_eq_of_edge_eq {σ τ : Δ[1] ⊗ Δ[1] ⟶ X}
    (h₁ : (edgeFst σ 1).edge = (edgeFst τ 1).edge) (h₂ : (edgeSnd σ 1).edge = (edgeSnd τ 1).edge) :
    cospan σ = cospan τ := by
  refine horn₂₂.isPushout.hom_ext ?_ ?_
  · rw [ι_one_comp_cospan, ι_one_comp_cospan]
    rw [edgeSnd_edge, edgeSnd_edge] at h₂
    exact yonedaEquiv.injective h₂
  · rw [ι_zero_comp_cospan, ι_zero_comp_cospan]
    rw [edgeFst_edge, edgeFst_edge] at h₁
    exact yonedaEquiv.injective h₁

/-- The span `σ(1, 0) ⟵ σ(0, 0) ⟶ σ(0, 1)` of a square `σ` in a simplicial set: its restriction to
the base of the cocone `Λ[2, 0] ⋆ Δ[0] ≅ Δ[1] ⊗ Δ[1]`. -/
noncomputable def span (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (Λ[2, 0] : SSet.{u}) ⟶ X :=
  join.inl _ _ ≫ coconeIso.hom ≫ σ

/-- The span of a square is its restriction to the base of the cocone `Λ[2, 0] ⋆ Δ[0]`. -/
lemma span_def (σ : Δ[1] ⊗ Δ[1] ⟶ X) : span σ = join.inl _ _ ≫ coconeIso.hom ≫ σ := by
  rw [span]

/-- The span of a monomorphic square is a monomorphism. -/
instance mono_span (σ : Δ[1] ⊗ Δ[1] ⟶ X) [Mono σ] : Mono (span σ) := by
  rw [span_def]
  infer_instance

/-- The edge of the span of `σ` from `0` to `1` is the edge of `σ` from `(0, 0)` to `(1, 0)`. -/
@[reassoc (attr := simp)]
lemma ι_two_comp_span (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    horn.ι 0 2 (by decide) ≫ span σ =
      CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ := by
  rw [span_def, ι_two_comp_inl_comp_coconeIso_hom_assoc]

/-- The edge of the span of `σ` from `0` to `2` is the edge of `σ` from `(0, 0)` to `(0, 1)`. -/
@[reassoc (attr := simp)]
lemma ι_one_comp_span (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    horn.ι 0 1 (by decide) ≫ span σ =
      CartesianMonoidalCategory.lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ := by
  rw [span_def, ι_one_comp_inl_comp_coconeIso_hom_assoc]

/-- A square `σ`, as a cocone under its span with cone point `σ(1, 1)`: a vertex of the coslice
under `SSet.square.span σ`. -/
noncomputable def cocone (σ : Δ[1] ⊗ Δ[1] ⟶ X) : (coslice (span σ)) _⦋0⦌ :=
  coslice.objEquiv.symm ⟨coconeIso.hom ≫ σ, rfl⟩

/-- The cocone of a square is the square, read on `Λ[2, 0] ⋆ Δ[0] ≅ Δ[1] ⊗ Δ[1]`. -/
@[simp]
lemma objEquiv_cocone (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    (coslice.objEquiv (cocone σ)).val = coconeIso.hom ≫ σ := by
  rw [cocone, Equiv.apply_symm_apply]

section

open CartesianMonoidalCategory

/-- Reversing both coordinates of the square, and the vertices of the horns, exchanges the inclusion
of its span with the inclusion of its cospan. -/
@[reassoc]
lemma opFunctor_map_span_comp_opIso_hom :
    opFunctor.map (span (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u}))) ≫
      (prodStdSimplex.opIso 1 1).hom = (horn.opIso 2 0).hom ≫ cospan (𝟙 _) := by
  have h₀ : (0 : Fin 2).rev = 1 := by decide
  have h₁ : (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map horn₂₀.ι₀₁ ≫
      (horn.opIso 2 0).hom = horn₂₂.ι₁₂ := by
    apply (cancel_mono (horn.opIso.{u} 2 0).inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simpa using (horn.map_ι_comp_opIso_inv (i := (0 : Fin 3))
      (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) 2 (by decide) 0 (by decide)
      (by decide)).symm
  have h₂ : (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map horn₂₀.ι₀₂ ≫
      (horn.opIso 2 0).hom = horn₂₂.ι₀₂ := by
    apply (cancel_mono (horn.opIso.{u} 2 0).inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simpa using (horn.map_ι_comp_opIso_inv (i := (0 : Fin 3))
      (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) 1 (by decide) 1 (by decide)
      (by decide)).symm
  apply (opFunctor.{u}.map_isPushout horn₂₀.isPushout).hom_ext
  · apply (cancel_epi (stdSimplex.opIso ⦋1⦌).inv).1
    simp only [reassoc_of% h₁, ← Functor.map_comp_assoc, ι_two_comp_span,
      Category.comp_id, ι_zero_comp_cospan]
    -- The two legs are reversed, and the fixed coordinate becomes 1.
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_fst, lift_fst,
        ← CategoryTheory.Functor.map_comp_assoc,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_snd, lift_snd,
        ← CategoryTheory.Functor.map_comp_assoc,
        stdSimplex.opFunctor_map_const_comp_opIso_hom, comp_const, h₀]
  · apply (cancel_epi (stdSimplex.opIso ⦋1⦌).inv).1
    simp only [reassoc_of% h₂, ← Functor.map_comp_assoc, ι_one_comp_span,
      Category.comp_id, ι_one_comp_cospan]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_fst, lift_fst,
        ← CategoryTheory.Functor.map_comp_assoc,
        stdSimplex.opFunctor_map_const_comp_opIso_hom, comp_const, h₀]
    · simp only [Category.assoc, prodStdSimplex.opIso_hom_snd, lift_snd,
        ← CategoryTheory.Functor.map_comp_assoc,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- Interchanging the legs of the span of a square transposes the square. -/
@[reassoc]
lemma flipIso_hom_comp_span : horn₂₀.flipIso.{u}.hom ≫ span (𝟙 _) =
    span (𝟙 _) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  apply horn₂₀.isPushout.hom_ext
  · rw [horn₂₀.ι₀₁_comp_flipIso_hom_assoc, ι_one_comp_span, ι_two_comp_span_assoc,
      Category.comp_id, Category.id_comp, lift_braiding_hom]
  · rw [horn₂₀.ι₀₂_comp_flipIso_hom_assoc, ι_two_comp_span, ι_one_comp_span_assoc,
      Category.comp_id, Category.id_comp, lift_braiding_hom]

end

end square

/-- A square `σ : Δ[1] ⊗ Δ[1] ⟶ X` is a *pullback square* if, read as a cone over its cospan
`σ(1, 0) ⟶ σ(1, 1) ⟵ σ(0, 1)`, it is a limit cone. -/
def IsPullbackSquare (σ : Δ[1] ⊗ Δ[1] ⟶ X) : Prop :=
  slice.IsLimit (square.cospan σ) (square.cone σ)

lemma isPullbackSquare_iff (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare σ ↔ slice.IsLimit (square.cospan σ) (square.cone σ) :=
  Iff.rfl

/-- A square `σ : Δ[1] ⊗ Δ[1] ⟶ X` is a *pushout square* if, read as a cocone under its span
`σ(1, 0) ⟵ σ(0, 0) ⟶ σ(0, 1)`, it is a colimit cocone. -/
def IsPushoutSquare (σ : Δ[1] ⊗ Δ[1] ⟶ X) : Prop :=
  coslice.IsColimit (square.span σ) (square.cocone σ)

lemma isPushoutSquare_iff (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPushoutSquare σ ↔ coslice.IsColimit (square.span σ) (square.cocone σ) :=
  Iff.rfl

/-- A square `σ` is a pullback square exactly when the cone `Δ[0] ⋆ Λ[2, 2] ⟶ X` it defines is a
limit cone over `q`, for any diagram `q` equal to the cospan of `σ`. -/
lemma isPullbackSquare_iff_isLimit {σ : Δ[1] ⊗ Δ[1] ⟶ X} {q : (Λ[2, 2] : SSet.{u}) ⟶ X}
    (h : square.cospan σ = q) :
    IsPullbackSquare σ ↔ slice.IsLimit q
      (slice.objEquiv.symm ⟨square.coneIso.hom ≫ σ, (square.cospan_def σ).symm.trans h⟩) := by
  subst h
  rfl

/-- A square `σ` is a pushout square exactly when the cocone `Λ[2, 0] ⋆ Δ[0] ⟶ X` it defines is a
colimit cocone under `q`, for any diagram `q` equal to the span of `σ`. -/
lemma isPushoutSquare_iff_isColimit {σ : Δ[1] ⊗ Δ[1] ⟶ X} {q : (Λ[2, 0] : SSet.{u}) ⟶ X}
    (h : square.span σ = q) :
    IsPushoutSquare σ ↔ coslice.IsColimit q
      (coslice.objEquiv.symm ⟨square.coconeIso.hom ≫ σ, (square.span_def σ).symm.trans h⟩) := by
  subst h
  rfl

/-- The image of a square `σ` under a map `f` is a pullback square exactly when the image under `f`
of the cone of `σ` is a limit cone over the image of its cospan. -/
lemma isPullbackSquare_comp_iff_isLimit {Y : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ X) (f : X ⟶ Y) :
    IsPullbackSquare (σ ≫ f) ↔ slice.IsLimit (square.cospan σ ≫ f)
      ((slice.map (𝟙 _) f (Category.id_comp _)).app _ (square.cone σ)) := by
  refine slice.isLimit_iff_of_val_eq ?_
  rw [square.objEquiv_cone, slice.objEquiv_map_app_coe, square.objEquiv_cone]
  simp

/-- The image of a square `σ` under a map `f` is a pushout square exactly when the image under `f`
of the cocone of `σ` is a colimit cocone under the image of its span. -/
lemma isPushoutSquare_comp_iff_isColimit {Y : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ X) (f : X ⟶ Y) :
    IsPushoutSquare (σ ≫ f) ↔ coslice.IsColimit (square.span σ ≫ f)
      ((coslice.map (𝟙 _) f (Category.id_comp _)).app _ (square.cocone σ)) := by
  refine coslice.isColimit_iff_of_val_eq ?_
  rw [square.objEquiv_cocone, coslice.objEquiv_map_app_coe, square.objEquiv_cocone]
  simp

/-- Every limit cone over a cospan `q : Λ[2, 2] ⟶ X` is a pullback square with cospan `q`. -/
lemma exists_isPullbackSquare_of_isLimit {q : (Λ[2, 2] : SSet.{u}) ⟶ X} {c : (slice q) _⦋0⦌}
    (hc : slice.IsLimit q c) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ X, square.cospan σ = q ∧ IsPullbackSquare σ := by
  have h : square.cospan (square.coneIso.inv ≫ (slice.objEquiv c).val) = q := by
    rw [square.cospan_def, Iso.hom_inv_id_assoc, (slice.objEquiv c).property]
  -- The cone defined by this square is `c` itself.
  have hc' : slice.objEquiv.symm ⟨_, (square.cospan_def _).symm.trans h⟩ = c :=
    (Equiv.symm_apply_eq _).2 (Subtype.ext (Iso.hom_inv_id_assoc _ _))
  exact ⟨_, h, (isPullbackSquare_iff_isLimit h).2 (by rw [hc']; exact hc)⟩

/-- Every colimit cocone under a span `q : Λ[2, 0] ⟶ X` is a pushout square with span `q`. -/
lemma exists_isPushoutSquare_of_isColimit {q : (Λ[2, 0] : SSet.{u}) ⟶ X} {c : (coslice q) _⦋0⦌}
    (hc : coslice.IsColimit q c) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ X, square.span σ = q ∧ IsPushoutSquare σ := by
  have h : square.span (square.coconeIso.inv ≫ (coslice.objEquiv c).val) = q := by
    rw [square.span_def, Iso.hom_inv_id_assoc, (coslice.objEquiv c).property]
  -- The cocone defined by this square is `c` itself.
  have hc' : coslice.objEquiv.symm ⟨_, (square.span_def _).symm.trans h⟩ = c :=
    (Equiv.symm_apply_eq _).2 (Subtype.ext (Iso.hom_inv_id_assoc _ _))
  exact ⟨_, h, (isPushoutSquare_iff_isColimit h).2 (by rw [hc']; exact hc)⟩

/-- If every span in `X` has a colimit, two edges with the same source are the edges out of `(0, 0)`
of a pushout square. -/
lemma Edge.exists_isPushoutSquare {x y z : X _⦋0⦌} (f : X.Edge x y) (g : X.Edge x z)
    (h : ∀ q : (Λ[2, 0] : SSet.{u}) ⟶ X, ∃ c, coslice.IsColimit q c) :
    ∃ τ : Δ[1] ⊗ Δ[1] ⟶ X, (square.edgeFst τ 0).edge = f.edge ∧
      (square.edgeSnd τ 0).edge = g.edge ∧ IsPushoutSquare τ := by
  have w : stdSimplex.δ 1 ≫ yonedaEquiv.symm f.edge = stdSimplex.δ 1 ≫ yonedaEquiv.symm g.edge := by
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, f.src_eq, g.src_eq]
  obtain ⟨c, hc⟩ := h (horn₂₀.isPushout.desc _ _ w)
  obtain ⟨τ, hτ, hp⟩ := exists_isPushoutSquare_of_isColimit hc
  refine ⟨τ, ?_, ?_, hp⟩
  · rw [square.edgeFst_edge, ← square.ι_two_comp_span, hτ, horn₂₀.isPushout.inl_desc,
      Equiv.apply_symm_apply]
  · rw [square.edgeSnd_edge, ← square.ι_one_comp_span, hτ, horn₂₀.isPushout.inr_desc,
      Equiv.apply_symm_apply]

/-- If every cospan in `X` whose edge from `1` to `2` is `f` has a limit, for instance if every
cospan has a limit, then `f` and any edge `g` with the same target are the edges into `(1, 1)` of a
pullback square. -/
lemma Edge.exists_isPullbackSquare {x y z : X _⦋0⦌} (g : X.Edge y z) (f : X.Edge x z)
    (h : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ X, yonedaEquiv (horn₂₂.ι₁₂ ≫ q) = f.edge →
      ∃ c, slice.IsLimit q c) :
    ∃ τ : Δ[1] ⊗ Δ[1] ⟶ X, (square.edgeSnd τ 1).edge = g.edge ∧
      (square.edgeFst τ 1).edge = f.edge ∧ IsPullbackSquare τ := by
  have w : stdSimplex.δ 0 ≫ yonedaEquiv.symm g.edge = stdSimplex.δ 0 ≫ yonedaEquiv.symm f.edge := by
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, f.tgt_eq, g.tgt_eq]
  obtain ⟨c, hc⟩ := h (horn₂₂.isPushout.desc _ _ w)
    (by rw [horn₂₂.isPushout.inr_desc, Equiv.apply_symm_apply])
  obtain ⟨τ, hτ, hp⟩ := exists_isPullbackSquare_of_isLimit hc
  refine ⟨τ, ?_, ?_, hp⟩
  · rw [square.edgeSnd_edge, ← square.ι_one_comp_cospan, hτ, horn₂₂.isPushout.inl_desc,
      Equiv.apply_symm_apply]
  · rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hτ, horn₂₂.isPushout.inr_desc,
      Equiv.apply_symm_apply]

/-- A morphism `η` from a cone over a cospan with underlying square `τ` to one with underlying
square `σ` gives an edge `e`, its image in `X`, from `τ(0, 0)` to `σ(0, 0)` whose composites with
the two edges of `σ` out of `(0, 0)` are the corresponding edges of `τ`, as witnessed by
`2`-simplices. -/
lemma square.exists_compStruct_of_edge {q : (Λ[2, 2] : SSet.{u}) ⟶ X} {c d : (slice q) _⦋0⦌}
    (η : (slice q).Edge d c) {σ τ : Δ[1] ⊗ Δ[1] ⟶ X}
    (hc : (slice.objEquiv c).val = square.coneIso.hom ≫ σ)
    (hd : (slice.objEquiv d).val = square.coneIso.hom ≫ τ)
    {v w a b : X _⦋0⦌} {u : X.Edge v a} {u' : X.Edge v b} {p : X.Edge w a} {p' : X.Edge w b}
    (hu : (square.edgeFst τ 0).edge = u.edge) (hu' : (square.edgeSnd τ 0).edge = u'.edge)
    (hp : (square.edgeFst σ 0).edge = p.edge) (hp' : (square.edgeSnd σ 0).edge = p'.edge) :
    ∃ e : X.Edge v w, e.edge = (η.map (slice.π _)).edge ∧
      Nonempty (Edge.CompStruct e p u) ∧ Nonempty (Edge.CompStruct e p' u') := by
  have hd₀ := square.leg_horn_const_zero_edge hd
  have hc₀ := square.leg_horn_const_zero_edge hc
  have hv : (slice.π _).app _ d = v := by
    rw [← (slice.leg d (horn.const 0 2 0 _)).src_eq, hd₀, hu, u.src_eq]
  have hw : (slice.π _).app _ c = w := by
    rw [← (slice.leg c (horn.const 0 2 0 _)).src_eq, hc₀, hp, p.src_eq]
  exact ⟨(η.map (slice.π _)).ofEq hv hw, rfl,
    ⟨(slice.legCompStruct η (horn.const 0 2 0 _)).ofEq rfl (hc₀.trans hp) (hd₀.trans hu)⟩,
    ⟨(slice.legCompStruct η (horn.const 0 2 1 _)).ofEq rfl
      ((square.leg_horn_const_one_edge hc).trans hp')
      ((square.leg_horn_const_one_edge hd).trans hu')⟩⟩

/-- **Morphisms into a pullback**: let `σ` be a pullback square and `τ` a square with the same edges
into `(1, 1)`, hence a cone over the same cospan. There is an edge `e` from `τ(0, 0)` to `σ(0, 0)`
whose composites with the two edges of `σ` out of `(0, 0)` are the corresponding edges of `τ`, as
witnessed by `2`-simplices. -/
lemma IsPullbackSquare.exists_compStruct {σ τ : Δ[1] ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ)
    (h₁ : (square.edgeFst τ 1).edge = (square.edgeFst σ 1).edge)
    (h₂ : (square.edgeSnd τ 1).edge = (square.edgeSnd σ 1).edge)
    {v w a b : X _⦋0⦌} {u : X.Edge v a} {u' : X.Edge v b} {p : X.Edge w a} {p' : X.Edge w b}
    (hu : (square.edgeFst τ 0).edge = u.edge) (hu' : (square.edgeSnd τ 0).edge = u'.edge)
    (hp : (square.edgeFst σ 0).edge = p.edge) (hp' : (square.edgeSnd σ 0).edge = p'.edge) :
    ∃ e : X.Edge v w, Nonempty (Edge.CompStruct e p u) ∧ Nonempty (Edge.CompStruct e p' u') := by
  -- `τ` as a cone over the cospan of `σ`, and a morphism of cones to the limit cone `σ`.
  let d : (slice (square.cospan σ)) _⦋0⦌ := slice.objEquiv.symm
    ⟨square.coneIso.hom ≫ τ, (square.cospan_def τ).symm.trans (square.cospan_eq_of_edge_eq h₁ h₂)⟩
  obtain ⟨η⟩ := slice.IsLimit.nonempty_edge hσ d
  obtain ⟨e, -, he⟩ := square.exists_compStruct_of_edge η (square.objEquiv_cone σ)
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) hu hu' hp hp'
  exact ⟨e, he⟩

/-- In a terminal simplicial set, such as `Δ[0]`, every square is a pullback square. -/
lemma isPullbackSquare_of_isTerminal (hX : IsTerminal X) (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare σ :=
  slice.isLimit_of_isTerminal _ hX _

/-- In a terminal simplicial set, such as `Δ[0]`, every square is a pushout square. -/
lemma isPushoutSquare_of_isTerminal (hX : IsTerminal X) (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPushoutSquare σ :=
  coslice.isColimit_of_isTerminal _ hX _

namespace square

open CartesianMonoidalCategory MorphismProperty

variable {C : SSet.{u}}

/-- A square is a pushout exactly when restriction of cocones from the square to its span
is a trivial fibration. -/
lemma isPushoutSquare_iff_rlp_span (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔ (monomorphisms SSet.{u}).rlp
      (coslice.map (span (𝟙 _)) (𝟙 C) (by simp [span_def]) :
        coslice σ ⟶ coslice (span σ)) := by
  calc
    IsPushoutSquare σ ↔ (monomorphisms SSet.{u}).rlp
        (coslice.map (join.inl _ _) (𝟙 C) (by simp [span_def]) :
          coslice (coconeIso.hom ≫ σ) ⟶ coslice (span σ)) := by
      rw [isPushoutSquare_iff, coslice.isColimit_iff_rlp_map_inl]
      exact coslice.rlp_map_iff_of_eq _ _ (objEquiv_cocone σ) _ _
    _ ↔ _ := by
      let a : coslice σ ⟶ coslice (coconeIso.hom ≫ σ) :=
        coslice.map coconeIso.hom (𝟙 C) (by simp)
      have ha : IsIso a := by dsimp [a]; infer_instance
      have e : a ≫ (coslice.map (join.inl _ _) (𝟙 C) (by simp [span_def]) :
          coslice (coconeIso.hom ≫ σ) ⟶ coslice (span σ)) =
          (coslice.map (span (𝟙 _)) (𝟙 C) (by simp [span_def]) :
            coslice σ ⟶ coslice (span σ)) := by
        dsimp [a]
        have hs : join.inl _ _ ≫ coconeIso.hom = span (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) := by
          rw [span_def, Category.comp_id]
        rw [coslice.map_comp]
        simp only [hs, Category.comp_id]
      rw [← e, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]

/-- A square is a pullback exactly when restriction of cones from the square to its cospan
is a trivial fibration. -/
lemma isPullbackSquare_iff_rlp_cospan (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare σ ↔ (monomorphisms SSet.{u}).rlp
      (slice.map (cospan (𝟙 _)) (𝟙 C) (by simp [cospan_def]) :
        slice σ ⟶ slice (cospan σ)) := by
  calc
    IsPullbackSquare σ ↔ (monomorphisms SSet.{u}).rlp
        (slice.map (join.inr _ _) (𝟙 C) (by simp [cospan_def]) :
          slice (coneIso.hom ≫ σ) ⟶ slice (cospan σ)) := by
      rw [isPullbackSquare_iff, slice.isLimit_iff_rlp_map_inr]
      exact slice.rlp_map_iff_of_eq _ _ (objEquiv_cone σ) _ _
    _ ↔ _ := by
      let a : slice σ ⟶ slice (coneIso.hom ≫ σ) := slice.map coneIso.hom (𝟙 C) (by simp)
      have ha : IsIso a := by dsimp [a]; infer_instance
      have e : a ≫ (slice.map (join.inr _ _) (𝟙 C) (by simp [cospan_def]) :
          slice (coneIso.hom ≫ σ) ⟶ slice (cospan σ)) =
          (slice.map (cospan (𝟙 _)) (𝟙 C) (by simp [cospan_def]) :
            slice σ ⟶ slice (cospan σ)) := by
        dsimp [a]
        have hs : join.inr _ _ ≫ coneIso.hom = cospan (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) := by
          rw [cospan_def, Category.comp_id]
        rw [slice.map_comp]
        simp only [hs, Category.comp_id]
      rw [← e, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]

/-- A pushout square in a simplicial set is a pullback square after passage to its opposite
and reversal of both coordinates. -/
lemma isPushoutSquare_iff_isPullbackSquare_op (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔
      IsPullbackSquare ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ) := by
  rw [isPushoutSquare_iff_rlp_span, isPullbackSquare_iff_rlp_cospan]
  let i := span (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u}))
  let j := cospan (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u}))
  let e := prodStdSimplex.opIso.{u} 1 1
  let d := horn.opIso.{u} 2 0
  let τ := e.inv ≫ opFunctor.map σ
  have hcomm : j ≫ e.inv = d.inv ≫ opFunctor.map i := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [opFunctor_map_span_comp_opIso_hom, Iso.inv_hom_id_assoc]
  have hi : span σ = i ≫ σ := by simp [i, span_def]
  have hj : cospan τ = j ≫ τ := by simp [j, cospan_def]
  let a : slice (opFunctor.map σ) ⟶ slice τ := slice.map e.inv (𝟙 _) (by simp [τ])
  let b : slice (opFunctor.map (span σ)) ⟶ slice (cospan τ) :=
    slice.map d.inv (𝟙 _) (by
      simp only [Category.comp_id, hi, hj, Functor.map_comp, τ]
      rw [← Category.assoc, ← hcomm, Category.assoc])
  have ha : IsIso a := by dsimp [a]; infer_instance
  have hb : IsIso b := by dsimp [b]; infer_instance
  have hw : a ≫ (slice.map j (𝟙 _) (by simp [j, cospan_def]) :
      slice τ ⟶ slice (cospan τ)) =
      (slice.map (opFunctor.map i) (𝟙 _) (by simp [i, span_def, ← Functor.map_comp]) :
        slice (opFunctor.map σ) ⟶ slice (opFunctor.map (span σ))) ≫ b := by
    dsimp [a, b]
    simp only [slice.map_comp, hcomm]
  rw [← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp (coslice.opSliceIso σ).inv,
    coslice.opSliceIso_inv_comp_map _ _ _ rfl (CategoryTheory.Functor.map_id _ _),
    cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp, rlp_monomorphisms_opFunctor_map_iff]
  rw [← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ b, ← hw,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]

/-- An isomorphism of simplicial sets preserves and reflects pullback squares. -/
lemma isPullbackSquare_comp_iff {D : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ C)
    (f : C ⟶ D) [IsIso f] :
    IsPullbackSquare (σ ≫ f) ↔ IsPullbackSquare σ := by
  rw [isPullbackSquare_comp_iff_isLimit, slice.isLimit_map_iff_of_isIso, isPullbackSquare_iff]

/-- An isomorphism of simplicial sets preserves and reflects pushout squares. -/
lemma isPushoutSquare_comp_iff {D : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ C)
    (f : C ⟶ D) [IsIso f] :
    IsPushoutSquare (σ ≫ f) ↔ IsPushoutSquare σ := by
  rw [isPushoutSquare_comp_iff_isColimit, coslice.isColimit_map_iff_of_isIso, isPushoutSquare_iff]

/-- A pullback square becomes a pushout square in the opposite simplicial set. -/
lemma isPullbackSquare_iff_isPushoutSquare_op (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare σ ↔
      IsPushoutSquare ((prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ) := by
  rw [isPushoutSquare_iff_isPullbackSquare_op, ← isPullbackSquare_comp_iff _
    (opFunctorCompOpFunctorIso.hom.app C)]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [prodStdSimplex.opIso_inv_comp_opFunctor_map_opIso_inv_assoc]
  have h := opFunctorCompOpFunctorIso.hom.naturality σ
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at h
  rw [h, Iso.inv_hom_id_app_assoc]

/-- Transposing the two coordinates of a pushout square preserves its universal property. -/
@[simp]
lemma isPushoutSquare_flip_iff (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) ↔ IsPushoutSquare σ := by
  rw [isPushoutSquare_iff_rlp_span, isPushoutSquare_iff_rlp_span]
  let τ := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ
  let a : coslice σ ⟶ coslice τ := coslice.map (β_ _ _).hom (𝟙 _) (by simp [τ])
  let b : coslice (span σ) ⟶ coslice (span τ) := coslice.map horn₂₀.flipIso.hom (𝟙 _) (by
    have h := congrArg (· ≫ σ) flipIso_hom_comp_span
    simpa [span_def, τ, Category.assoc] using h)
  have ha : IsIso a := by dsimp [a]; infer_instance
  have hb : IsIso b := by dsimp [b]; infer_instance
  have he : a ≫ (coslice.map (span (𝟙 _)) (𝟙 _) (by simp [span_def]) :
      coslice τ ⟶ coslice (span τ)) =
      (coslice.map (span (𝟙 _)) (𝟙 _) (by simp [span_def]) :
        coslice σ ⟶ coslice (span σ)) ≫ b := by
    dsimp [a, b]
    rw [coslice.map_comp, coslice.map_comp]
    congr 1
    exact flipIso_hom_comp_span.symm
  rw [← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp a, he,
    cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]

/-- Transposing the two coordinates of a pullback square preserves its universal property. -/
@[simp]
lemma isPullbackSquare_flip_iff (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) ↔ IsPullbackSquare σ := by
  have h : (prodStdSimplex.opIso.{u} 1 1).inv ≫
      opFunctor.map (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        (β_ _ _).hom ≫ (prodStdSimplex.opIso 1 1).inv := by
    apply (cancel_mono (prodStdSimplex.opIso 1 1).hom).1
    apply CartesianMonoidalCategory.hom_ext
    · simp [← Functor.map_comp_assoc]
    · simp [← Functor.map_comp_assoc]
  rw [isPullbackSquare_iff_isPushoutSquare_op, isPullbackSquare_iff_isPushoutSquare_op,
    Functor.map_comp, ← Category.assoc, h, Category.assoc, isPushoutSquare_flip_iff]

end square

namespace square

/-! ### Squares as cocones under cones over two points

A square `τ` with corners `p : ∂Δ[1] ⟶ X` is a cocone (`SSet.square.toUnder`) under its span, a
cone over `p` (`SSet.square.toSlice`), and a colimit cocone exactly when it is a pushout square. -/

section

open slice

variable {C : SSet.{u}}

/-- The base of the span of a square, as a cone `Δ[0] ⋆ ∂Δ[1]`, consists of the corners. -/
lemma inr_comp_spanIso_hom_comp_span (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    join.inr _ _ ≫ spanIso.hom ≫ span τ = corners τ := by
  rw [span_def, inr_comp_spanIso_hom_comp_inl_comp_coconeIso_hom_assoc, corners_def]
  refine boundary.hom_ext fun j ↦ ?_
  rw [boundary.ι_descOne_assoc, boundary.ι_descOne]
  fin_cases j <;> simp [const_comp, vertex_def, yonedaEquiv_comp]

/-- The base of the cospan of a square, as a cocone `∂Δ[1] ⋆ Δ[0]`, consists of the corners. -/
lemma inl_comp_cospanIso_hom_comp_cospan (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    join.inl _ _ ≫ cospanIso.hom ≫ cospan τ = corners τ := by
  rw [← inr_comp_spanIso_hom_comp_span, span_def, cospan_def]
  have h := join.inr _ _ ≫= join.inl _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inl_map_assoc, join.inr_inl_associator_hom_assoc, join.inr_map_assoc] at h
  simp only [← reassoc_of% h]

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C} {τ : Δ[1] ⊗ Δ[1] ⟶ C} (h : corners τ = p)

/-- The span of a square `τ` with corners `p`, as a cone over `p` with cone point `τ(0, 0)`. -/
noncomputable def toSlice : (slice p) _⦋0⦌ :=
  slice.objEquiv.symm ⟨spanIso.hom ≫ span τ, (inr_comp_spanIso_hom_comp_span τ).trans h⟩

/-- The cone `SSet.square.toSlice` is the span, read on `Δ[0] ⋆ ∂Δ[1] ≅ Λ[2, 0]`. -/
lemma objEquiv_toSlice : (slice.objEquiv (toSlice h)).val = spanIso.hom ≫ span τ :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The diagram `Δ[0] ⋆ ∂Δ[1] ⟶ C` given by the cone `SSet.square.toSlice` is the span. -/
lemma homEquiv_yonedaEquiv_symm_toSlice :
    (slice.homEquiv (yonedaEquiv.symm (toSlice h))).val = spanIso.hom ≫ span τ :=
  (congrArg Subtype.val (slice.objEquiv_apply _)).symm.trans (objEquiv_toSlice h)

/-- A square `τ` with corners `p`, as a cocone under the cone over `p` given by its span. -/
noncomputable def toUnder : (under (yonedaEquiv.symm (toSlice h))) _⦋0⦌ :=
  (coslice.map spanIso.hom (𝟙 C) (by
    rw [Category.comp_id, homEquiv_yonedaEquiv_symm_toSlice])).app _ (cocone τ)

/-- The cocone `SSet.square.toUnder` is the square, read on `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]`. -/
lemma objEquiv_toUnder : (coslice.objEquiv (toUnder h)).val =
    join.map spanIso.hom (𝟙 _) ≫ coconeIso.hom ≫ τ := by
  rw [toUnder, coslice.objEquiv_map_app_coe, objEquiv_cocone, Category.comp_id]

/-- The cocone under `p` underlying a square is its cospan, read on `∂Δ[1] ⋆ Δ[0] ≅ Λ[2, 2]`. -/
lemma objEquiv_π_toUnder : (coslice.objEquiv ((under.π _).app _ (toUnder h))).val =
    cospanIso.hom ≫ cospan τ := by
  rw [coslice.objEquiv_apply, ← yonedaEquiv_symm_comp, under.homEquiv_comp_π_coe,
    ← coslice.objEquiv_apply, objEquiv_toUnder, map_spanIso_hom_comp_coconeIso_hom_assoc,
    ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc, join.inr_map_assoc, cospan_def]

/-- The cocone `SSet.square.toUnder`, read as a cone over a cocone, is the square read on
`Δ[0] ⋆ (∂Δ[1] ⋆ Δ[0])`. -/
lemma objEquiv_toOver_toUnder : (slice.objEquiv (under.toOver (toUnder h))).val =
    join.map (𝟙 _) cospanIso.hom ≫ coneIso.hom ≫ τ := by
  rw [slice.objEquiv_apply, under.yonedaEquiv_symm_toOver, under.homEquiv_exchange_coe,
    ← coslice.objEquiv_apply, objEquiv_toUnder, map_spanIso_hom_comp_coconeIso_hom_assoc,
    Iso.inv_hom_id_assoc]

/-- A square is a pushout square exactly when it is a colimit cocone under its span, seen as a
cone over the corners. -/
theorem isInitialVertex_toUnder_iff : IsInitialVertex (toUnder h) ↔ IsPushoutSquare τ :=
  (coslice.isColimit_iff _).symm.trans
    ((coslice.isColimit_map_iff_of_isIso _ _ _ _).trans (isPushoutSquare_iff τ).symm)

/-- A square is a pullback square exactly when it is a limit cone over its cospan, seen as a
cocone under the corners. -/
theorem isTerminalVertex_toOver_toUnder_iff :
    IsTerminalVertex (under.toOver (toUnder h)) ↔ IsPullbackSquare τ := by
  have w : cospanIso.hom ≫ cospan τ ≫ 𝟙 C =
      (coslice.homEquiv (yonedaEquiv.symm ((under.π _).app _ (toUnder h)))).val := by
    rw [Category.comp_id, ← coslice.objEquiv_apply, objEquiv_π_toUnder]
  have key : under.toOver (toUnder h) = (slice.map cospanIso.hom (𝟙 C) w).app _ (cone τ) := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [objEquiv_toOver_toUnder, slice.objEquiv_map_app_coe, objEquiv_cone, Category.comp_id]
  rw [key]
  exact (slice.isLimit_iff _).symm.trans
    ((slice.isLimit_map_iff_of_isIso _ _ _ _).trans (isPullbackSquare_iff τ).symm)

/-- The cone point of the span of `τ` is `τ(0, 0)`. -/
lemma π_toSlice : (slice.π p).app _ (toSlice h) =
    vertex τ 0 0 := by
  have h₀ : vertex τ 0 0 = yonedaEquiv
      (CartesianMonoidalCategory.lift (stdSimplex.δ 1) (stdSimplex.δ 1) ≫ τ) := vertex_def τ 0 0
  rw [h₀, slice.π_app, objEquiv_toSlice, span_def, ← inl_comp_coneIso_hom, Category.assoc]
  have h' := join.inl _ _ ≫= join.inl _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inl_map_assoc, join.inl_inl_associator_hom_assoc, Category.id_comp] at h'
  rw [← reassoc_of% h']

/-- The cone point of the cospan of `τ` is `τ(1, 1)`. -/
lemma π_toUnder : (coslice.π p).app _ ((under.π _).app _ (toUnder h)) =
    vertex τ 1 1 := by
  have h₁ : vertex τ 1 1 = yonedaEquiv
      (CartesianMonoidalCategory.lift (stdSimplex.δ 0) (stdSimplex.δ 0) ≫ τ) := vertex_def τ 1 1
  rw [h₁, coslice.π_app, objEquiv_π_toUnder, cospan_def, ← inr_comp_coconeIso_hom, Category.assoc]
  have h' := join.inr _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inr_map_assoc, join.inr_associator_hom_assoc, Category.id_comp] at h'
  rw [reassoc_of% h']

/-- The leg of the span of `τ` at the corner `(1, 0)` is the edge from `(0, 0)` to `(1, 0)`. -/
lemma leg_toSlice_ι_one :
    (leg (toSlice h) (yonedaEquiv (boundary.ι 1))).edge = (edgeFst τ 0).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, objEquiv_toSlice, edgeFst_edge, ← ι_two_comp_span]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_spanIso_hom_assoc 1 _)

/-- The leg of the span of `τ` at the corner `(0, 1)` is the edge from `(0, 0)` to `(0, 1)`. -/
lemma leg_toSlice_ι_zero :
    (leg (toSlice h) (yonedaEquiv (boundary.ι 0))).edge = (edgeSnd τ 0).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, objEquiv_toSlice, edgeSnd_edge, ← ι_one_comp_span]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_spanIso_hom_assoc 0 _)

/-- The leg of the cospan of `τ` at the corner `(1, 0)` is the edge from `(1, 0)` to `(1, 1)`. -/
lemma leg_toUnder_ι_one : (coslice.leg ((under.π _).app _ (toUnder h))
    (yonedaEquiv (boundary.ι 1))).edge = (edgeSnd τ 1).edge := by
  rw [coslice.leg_edge, Equiv.symm_apply_apply, objEquiv_π_toUnder, edgeSnd_edge,
    ← ι_one_comp_cospan]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_cospanIso_hom_assoc 1 _)

/-- The leg of the cospan of `τ` at the corner `(0, 1)` is the edge from `(0, 1)` to `(1, 1)`. -/
lemma leg_toUnder_ι_zero : (coslice.leg ((under.π _).app _ (toUnder h))
    (yonedaEquiv (boundary.ι 0))).edge = (edgeFst τ 1).edge := by
  rw [coslice.leg_edge, Equiv.symm_apply_apply, objEquiv_π_toUnder, edgeFst_edge,
    ← ι_zero_comp_cospan]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_cospanIso_hom_assoc 0 _)

/-- A square whose span is a given cone `x` over `p` has corners `p` and gives back `x`. -/
lemma exists_toSlice_eq (x : (slice p) _⦋0⦌) (hτ : span τ = spanIso.inv ≫ (slice.objEquiv x).val) :
    ∃ h : corners τ = p, toSlice h = x := by
  have h₁ : spanIso.hom ≫ span τ = (slice.objEquiv x).val := by rw [hτ, Iso.hom_inv_id_assoc]
  have h : corners τ = p := by
    rw [← inr_comp_spanIso_hom_comp_span, h₁, (slice.objEquiv x).property]
  exact ⟨h, slice.objEquiv.injective (Subtype.ext ((objEquiv_toSlice h).trans h₁))⟩

/-- A square whose cospan is a given cocone `z` under `p` has corners `p` and gives back `z`. -/
lemma exists_π_toUnder_eq (z : (coslice p) _⦋0⦌)
    (hτ : cospan τ = cospanIso.inv ≫ (coslice.objEquiv z).val) :
    ∃ h : corners τ = p, (under.π _).app _ (toUnder h) = z := by
  have h₁ : cospanIso.hom ≫ cospan τ = (coslice.objEquiv z).val := by rw [hτ, Iso.hom_inv_id_assoc]
  have h : corners τ = p := by
    rw [← inl_comp_cospanIso_hom_comp_cospan, h₁, (coslice.objEquiv z).property]
  exact ⟨h, coslice.objEquiv.injective (Subtype.ext ((objEquiv_π_toUnder h).trans h₁))⟩

end

end square

variable (X) in
/-- A quasicategory `X` is *stable* if it is pointed (has a zero vertex), every diagram in `X`
indexed by a finite simplicial set has a limit and a colimit, and a square in `X` is a pullback
square exactly when it is a pushout square.

This is the characterization of Lurie, *Higher Algebra*, Proposition 1.1.3.4, used as the
definition. His Definition 1.1.1.9 asks for a zero object, for a fibre and a cofibre of every
morphism, and that the fibre sequences are the cofibre sequences; that this implies the present
conditions is not proved here. -/
class IsStable [X.Quasicategory] : Prop where
  /-- A stable quasicategory has a zero object. -/
  hasZeroVertex : X.HasZeroVertex
  /-- Every diagram indexed by a finite simplicial set has a limit. -/
  exists_isLimit {K : SSet.{u}} [K.Finite] (p : K ⟶ X) : ∃ c, slice.IsLimit p c
  /-- Every diagram indexed by a finite simplicial set has a colimit. -/
  exists_isColimit {K : SSet.{u}} [K.Finite] (p : K ⟶ X) : ∃ c, coslice.IsColimit p c
  /-- A square is a pullback square exactly when it is a pushout square. -/
  isPullbackSquare_iff_isPushoutSquare (σ : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsPullbackSquare σ ↔ IsPushoutSquare σ

namespace IsStable

variable [X.Quasicategory] [X.IsStable]

/-- In a stable quasicategory, every cospan `q : Λ[2, 2] ⟶ X` is the cospan of a pullback square,
which is also a pushout square. -/
theorem exists_isPullbackSquare (q : (Λ[2, 2] : SSet.{u}) ⟶ X) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ X, square.cospan σ = q ∧ IsPullbackSquare σ ∧ IsPushoutSquare σ := by
  obtain ⟨c, hc⟩ := exists_isLimit q
  obtain ⟨σ, hσ, h⟩ := exists_isPullbackSquare_of_isLimit hc
  exact ⟨σ, hσ, h, (isPullbackSquare_iff_isPushoutSquare σ).1 h⟩

/-- In a stable quasicategory, every span `q : Λ[2, 0] ⟶ X` is the span of a pushout square, which
is also a pullback square. -/
theorem exists_isPushoutSquare (q : (Λ[2, 0] : SSet.{u}) ⟶ X) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ X, square.span σ = q ∧ IsPullbackSquare σ ∧ IsPushoutSquare σ := by
  obtain ⟨c, hc⟩ := exists_isColimit q
  obtain ⟨σ, hσ, h⟩ := exists_isPushoutSquare_of_isColimit hc
  exact ⟨σ, hσ, (isPullbackSquare_iff_isPushoutSquare σ).2 h, h⟩

variable (X) in
/-- A chosen zero vertex of a stable quasicategory. -/
noncomputable def zeroVertex : X _⦋0⦌ :=
  ((hasZeroVertex_iff (X := X)).1 hasZeroVertex).choose

variable (X) in
/-- The chosen zero vertex of a stable quasicategory is a zero vertex. -/
lemma isZeroVertex_zeroVertex : X.IsZeroVertex (zeroVertex X) :=
  ((hasZeroVertex_iff (X := X)).1 hasZeroVertex).choose_spec

/-- A stable quasicategory is nonempty: it has a zero vertex. -/
lemma nonempty : X.Nonempty :=
  let ⟨x, _⟩ := (hasZeroVertex_iff (X := X)).1 hasZeroVertex
  ⟨x⟩

end IsStable

/-- A pointed quasicategory in which every cospan has a limit, every span has a colimit, and
pullback squares and pushout squares agree is stable. Limits of finite diagrams are built from
pullbacks and a terminal vertex, and colimits of finite diagrams from pushouts and an initial vertex
(Lurie, *Higher Topos Theory*, Corollary 4.4.2.4); a zero vertex is both. -/
theorem IsStable.of_exists_isLimit_of_exists_isColimit [X.Quasicategory] (h₀ : X.HasZeroVertex)
    (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, slice.IsLimit q c)
    (hpush : ∀ q : (Λ[2, 0] : SSet.{u}) ⟶ X, ∃ c, coslice.IsColimit q c)
    (h : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ X, IsPullbackSquare σ ↔ IsPushoutSquare σ) : X.IsStable where
  hasZeroVertex := h₀
  exists_isLimit p :=
    let ⟨x, hx⟩ := hasZeroVertex_iff.1 h₀
    slice.exists_isLimit_of_finite hpull ⟨x, hx.isTerminalVertex⟩ p
  exists_isColimit p :=
    let ⟨x, hx⟩ := hasZeroVertex_iff.1 h₀
    coslice.exists_isColimit_of_finite hpush ⟨x, hx.isInitialVertex⟩ p
  isPullbackSquare_iff_isPushoutSquare := h

/-- An empty simplicial set is not stable, since it has no zero vertex. -/
theorem not_isStable_of_not_nonempty [X.Quasicategory] (hX : ¬ X.Nonempty) : ¬ X.IsStable :=
  fun _ ↦ hX IsStable.nonempty

/-- The point `Δ[0]` is a stable quasicategory: its unique vertex is a zero vertex, and every cone
and every cocone in it is a limit. -/
instance stdSimplex.isStable_zero : (Δ[0] : SSet.{u}).IsStable where
  hasZeroVertex := stdSimplex.hasZeroVertex_zero
  exists_isLimit _ := ⟨slice.objEquiv.symm ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
    slice.isLimit_of_isTerminal _ stdSimplex.isTerminalObj₀ _⟩
  exists_isColimit _ := ⟨coslice.objEquiv.symm ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
    coslice.isColimit_of_isTerminal _ stdSimplex.isTerminalObj₀ _⟩
  isPullbackSquare_iff_isPushoutSquare σ :=
    iff_of_true (isPullbackSquare_of_isTerminal stdSimplex.isTerminalObj₀ σ)
      (isPushoutSquare_of_isTerminal stdSimplex.isTerminalObj₀ σ)

/-- The interval `Δ[1]` is not a stable quasicategory, since it has no zero vertex. -/
lemma stdSimplex.not_isStable_one : ¬ (Δ[1] : SSet.{u}).IsStable :=
  fun h ↦ stdSimplex.not_hasZeroVertex_one h.hasZeroVertex

/-- The square in `Δ[1]` sending `(0, 0)` to `0` and the other three vertices to `1` is not a
pullback square: its cospan is constant at `1`, and the cone over it with cone point `1` has no
morphism to the square, whose cone point is `0`. -/
lemma stdSimplex.not_isPullbackSquare_coneIso_inv_comp_π :
    ¬ IsPullbackSquare (square.coneIso.{u}.inv ≫ join.π _ _) := by
  intro h
  have hd : join.inr _ _ ≫
      (SSet.const (stdSimplex.const 1 1 _) : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ _) =
      square.cospan (square.coneIso.{u}.inv ≫ join.π _ _) := by
    rw [square.cospan_def, Iso.hom_inv_id_assoc, join.inr_π, comp_const]
  obtain ⟨e⟩ := ((isPullbackSquare_iff _).1 h).nonempty_edge (slice.objEquiv.symm ⟨_, hd⟩)
  have key := Nonempty.intro (e.map (slice.π _))
  have h₁ : (slice.π _).app _ (slice.objEquiv.symm ⟨_, hd⟩) =
      stdSimplex.obj₀Equiv.{u}.symm 1 := by
    rw [slice.π_app, Equiv.apply_symm_apply, comp_const, yonedaEquiv_const,
      stdSimplex.obj₀Equiv_symm_apply]
  have h₀ : (slice.π _).app _ (square.cone (square.coneIso.{u}.inv ≫ join.π _ _)) =
      stdSimplex.obj₀Equiv.{u}.symm 0 := by
    rw [slice.π_app, square.objEquiv_cone, Iso.hom_inv_id_assoc, join.inl_π, yonedaEquiv_const,
      stdSimplex.obj₀Equiv_symm_apply]
  rw [h₁, h₀, stdSimplex.nonempty_edge_iff] at key
  exact absurd key (by decide)

/-- The square in `Δ[1]` sending `(1, 1)` to `1` and the other three vertices to `0` is not a
pushout square: its span is constant at `0`, and the cocone under it with cone point `0` has no
morphism from the square, whose cone point is `1`. -/
lemma stdSimplex.not_isPushoutSquare_coconeIso_inv_comp_π :
    ¬ IsPushoutSquare (square.coconeIso.{u}.inv ≫ join.π _ _) := by
  intro h
  have hd : join.inl _ _ ≫
      (SSet.const (stdSimplex.const 1 0 _) : join (Λ[2, 0] : SSet.{u}) Δ[0] ⟶ _) =
      square.span (square.coconeIso.{u}.inv ≫ join.π _ _) := by
    rw [square.span_def, Iso.hom_inv_id_assoc, join.inl_π, comp_const]
  obtain ⟨e⟩ := ((isPushoutSquare_iff _).1 h).nonempty_edge (coslice.objEquiv.symm ⟨_, hd⟩)
  have key := Nonempty.intro (e.map (coslice.π _))
  have h₁ : (coslice.π _).app _ (square.cocone (square.coconeIso.{u}.inv ≫ join.π _ _)) =
      stdSimplex.obj₀Equiv.{u}.symm 1 := by
    rw [coslice.π_app, square.objEquiv_cocone, Iso.hom_inv_id_assoc, join.inr_π,
      yonedaEquiv_const, stdSimplex.obj₀Equiv_symm_apply]
  have h₀ : (coslice.π _).app _ (coslice.objEquiv.symm ⟨_, hd⟩) =
      stdSimplex.obj₀Equiv.{u}.symm 0 := by
    rw [coslice.π_app, Equiv.apply_symm_apply, comp_const, yonedaEquiv_const,
      stdSimplex.obj₀Equiv_symm_apply]
  rw [h₁, h₀, stdSimplex.nonempty_edge_iff] at key
  exact absurd key (by decide)

end SSet
