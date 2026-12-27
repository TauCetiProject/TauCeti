/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.CategoryTheory.MorphismProperty.GeometricSetup
import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Pullback

/-!
# Geometric setups on the nerve of a category

For a class `E` of morphisms of a category `C`, the edges of the nerve of `C` whose morphism lies in
`E` form a geometric setup on the quasicategory `nerve C` (`SSet.IsGeometricSetup`) exactly when `E`
is a geometric setup on `C` (`CategoryTheory.MorphismProperty.IsGeometricSetup`). This is
`CategoryTheory.nerve.isGeometricSetup_iff`.

As an example, the surjections of types do not form a geometric setup on the nerve of the category
of types (`CategoryTheory.nerve.not_isGeometricSetup_epimorphisms_type`), because they are not a
geometric setup on the category of types.
-/

public section

universe v u
open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace CategoryTheory.nerve
open SSet SSet.slice
variable {C : Type u} [Category.{v} C] {E : MorphismProperty C}

/-- The diagonal of an edge in the nerve is the diagonal of its morphism. -/
private lemma diagonal_edge_mem_iff [E.RespectsIso] (F : (Δ[1] : SSet.{max u v}) ⟶ nerve C)
    {c : (slice (square.cospan (square.diagonal F))) _⦋0⦌} (hc : slice.IsLimit _ c)
    (η : (slice (square.cospan (square.diagonal F))).Edge (square.cone (square.diagonal F)) c)
    [HasPullback (homEquiv (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F))))
      (homEquiv (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F))))] :
    E (homEquiv (η.map (slice.π _))) ↔ E (pullback.diagonal
      (homEquiv (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F))))) := by
  have hd := square.objEquiv_cone (square.diagonal F)
  -- A leg of the diagonal square is a constant edge, so its morphism is an isomorphism.
  have key {k : (Λ[2, 2] : SSet.{max u v}) _⦋0⦌} {x : (nerve C) _⦋0⦌}
      (h : (leg (square.cone (square.diagonal F)) k).edge = (Edge.id x).edge) :
      IsIso (homEquiv (η.map (slice.π _)) ≫ homEquiv (leg c k)) := by
    rw [homEquiv_comp (legCompStruct η k)]
    exact (morphismProperty_homEquiv_congr (MorphismProperty.isomorphisms C) h).2
      ((homEquiv_id x).symm ▸ (MorphismProperty.isomorphisms C).id_mem (nerveEquiv x))
  have h₀ := key ((square.leg_edge_eq_edgeFst hd).trans (square.edgeFst_diagonal_zero_edge F))
  have h₁ := key ((square.leg_edge_eq_edgeSnd hd).trans (square.edgeSnd_diagonal_zero_edge F))
  exact MorphismProperty.mem_iff_diagonal_mem_of_isPullback ((isLimit_horn₂₂_iff c).1 hc) _

/-- The `1`-simplex of an edge lies in the class of `E` exactly when its morphism lies in `E`. -/
private lemma edge_mem_iff {x y : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y) :
    e.edge ∈ {s : (nerve C) _⦋1⦌ | E s.hom} ↔ E (homEquiv e) :=
  morphismProperty_edge_hom_iff E (edge_eq_edgeMk_homEquiv e)

private lemma edgeMk_mem_iff {X Y : C} (f : X ⟶ Y) :
    (edgeMk f).edge ∈ {s : (nerve C) _⦋1⦌ | E s.hom} ↔ E f :=
  morphismProperty_edge_hom_iff E rfl

private lemma isMultiplicative_of_isGeometricSetup
    (H : SSet.IsGeometricSetup (nerve C) {s : (nerve C) _⦋1⦌ | E s.hom}) : E.IsMultiplicative where
  id_mem X := (edgeMk_mem_iff _).1
    (H.mem_of_isEquivalence _ ((isEquivalence_edgeMk_iff (𝟙 X)).2 inferInstance))
  comp_mem f g hf hg := (edgeMk_mem_iff _).1
    (H.mem_of_compStruct ((nonempty_compStruct_iff f g _).2 rfl).some
      ((edgeMk_mem_iff f).2 hf) ((edgeMk_mem_iff g).2 hg))

private lemma isStableUnderBaseChange_of_isGeometricSetup
    (H : SSet.IsGeometricSetup (nerve C) {s : (nerve C) _⦋1⦌ | E s.hom}) :
    E.IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} sq hg := by
    obtain ⟨τ, -, -, h₁, h₂, h₃, h₄⟩ := Edge.CompStruct.exists_square
      ((nonempty_compStruct_iff g' f (g' ≫ f)).2 rfl).some
      ((nonempty_compStruct_iff f' g (g' ≫ f)).2 sq.w).some
    have hτ : IsPullbackSquare τ := (isPullbackSquare_iff τ).2
      ((isPullback_homEquiv_congr h₁ h₃ h₂ h₄).2 (by
        simp only [homEquiv_edgeMk]
        exact sq.flip))
    have := H.mem_of_isPullbackSquare hτ (by rw [h₄]; exact (edgeMk_mem_iff g).2 hg)
    rw [h₁] at this
    exact (edgeMk_mem_iff g').1 this

private lemma hasPullbacks_of_isGeometricSetup
    (H : SSet.IsGeometricSetup (nerve C) {s : (nerve C) _⦋1⦌ | E s.hom}) : E.HasPullbacks where
  hasPullback {X Y S f} g hf := by
    obtain ⟨σ, h₀', h₁', hσ⟩ :=
      H.exists_isPullbackSquare_of_mem (edgeMk g) (edgeMk f) ((edgeMk_mem_iff f).2 hf)
    have sq := (isPullbackSquare_iff σ).1 hσ
    have hx : square.vertex σ 0 1 = nerveEquiv.symm X := by
      rw [← (square.edgeFst σ 1).src_eq, h₁', (edgeMk f).src_eq]
    have hy : square.vertex σ 1 0 = nerveEquiv.symm Y := by
      rw [← (square.edgeSnd σ 1).src_eq, h₀', (edgeMk g).src_eq]
    replace sq := (isPullback_homEquiv_congr (a := square.edgeFst σ 0) (b := square.edgeSnd σ 0)
      (f := square.edgeSnd σ 1) (g := square.edgeFst σ 1) (f' := edgeMk g) (g' := edgeMk f)
      (a' := Edge.mk (square.edgeFst σ 0).edge
      (square.edgeFst σ 0).src_eq ((square.edgeFst σ 0).tgt_eq.trans hy))
      (b' := Edge.mk (square.edgeSnd σ 0).edge (square.edgeSnd σ 0).src_eq
        ((square.edgeSnd σ 0).tgt_eq.trans hx)) rfl rfl h₀' h₁').1 sq
    simp only [homEquiv_edgeMk] at sq
    exact sq.flip.hasPullback

private lemma hasOfPostcompProperty_of_isGeometricSetup
    (H : SSet.IsGeometricSetup (nerve C) {s : (nerve C) _⦋1⦌ | E s.hom}) :
    E.HasOfPostcompProperty E where
  of_postcomp f g hg hfg := (edgeMk_mem_iff f).1
    (H.mem_of_postcomp ((nonempty_compStruct_iff f g _).2 rfl).some ((edgeMk_mem_iff g).2 hg)
      ((edgeMk_mem_iff _).2 hfg))

/-- **Geometric setups on the nerve of a category.** The edges of the nerve of `C` whose morphism
lies in `E` form a geometric setup on the quasicategory `nerve C` exactly when `E` is a geometric
setup on the category `C`. -/
theorem isGeometricSetup_iff :
    SSet.IsGeometricSetup (nerve C) {s : (nerve C) _⦋1⦌ | E s.hom} ↔ E.IsGeometricSetup := by
  refine ⟨fun H ↦ ?_, fun _ ↦ ?_⟩
  · have := isMultiplicative_of_isGeometricSetup H
    have := isStableUnderBaseChange_of_isGeometricSetup H
    have := hasPullbacks_of_isGeometricSetup H
    have := hasOfPostcompProperty_of_isGeometricSetup H
    exact .of_hasOfPostcompProperty
  exact
  { mem_of_isEquivalence e he := (edge_mem_iff e).2 (by
      have : IsIso (homEquiv e) := (isEquivalence_edgeMk_iff _).1
        ((Edge.isEquivalence_iff_of_edge_eq (edge_eq_edgeMk_homEquiv e)).1 he)
      exact E.of_isIso _)
    mem_of_compStruct s hf hg := (edge_mem_iff _).2
      (homEquiv_comp s ▸ E.comp_mem _ _ ((edge_mem_iff _).1 hf) ((edge_mem_iff _).1 hg))
    exists_isPullbackSquare q hq := by
      rw [SSet.yonedaEquiv_comp, ← horn₂₂.edge₁₂_edge, ← Edge.map_edge, edge_mem_iff] at hq
      have := MorphismProperty.HasPullbacks.hasPullback
        (homEquiv (horn₂₂.edge₀₂.map q)) hq
      have := hasPullback_symmetry (homEquiv (horn₂₂.edge₁₂.map q)) (homEquiv (horn₂₂.edge₀₂.map q))
      exact exists_isPullbackSquare_of_hasPullback
    mem_of_isPullbackSquare hσ h := (edge_mem_iff _).2
      (E.of_isPullback ((isPullbackSquare_iff _).1 hσ).flip ((edge_mem_iff _).1 h))
    diagonal_mem {f} hf {c} hc η := by
      have hF : (horn₂₂.edge₀₂.map (square.cospan (square.diagonal
          (SSet.yonedaEquiv.symm f)))).edge = f := by
        rw [square.edge₀₂_map_cospan_edge, square.edgeSnd_diagonal_one_edge, Equiv.apply_symm_apply]
      have hm := (edge_mem_iff _).1 (hF.symm ▸ hf)
      have := MorphismProperty.HasPullbacks.hasPullback (P := E) (homEquiv (horn₂₂.edge₀₂.map
        (square.cospan (square.diagonal (SSet.yonedaEquiv.symm f))))) hm
      exact (edge_mem_iff _).2 ((diagonal_edge_mem_iff _ hc η).2
        (MorphismProperty.IsGeometricSetup.diagonal_mem _ hm)) }

/-- The surjections of types do not form a geometric setup on the nerve of the category of types,
because they are not a geometric setup on the category of types. -/
theorem not_isGeometricSetup_epimorphisms_type :
    ¬ SSet.IsGeometricSetup (nerve (Type u))
      {s : (nerve (Type u)) _⦋1⦌ | MorphismProperty.epimorphisms (Type u) s.hom} := fun H ↦
  MorphismProperty.not_isGeometricSetup_epimorphisms_type (isGeometricSetup_iff.1 H)

end CategoryTheory.nerve
