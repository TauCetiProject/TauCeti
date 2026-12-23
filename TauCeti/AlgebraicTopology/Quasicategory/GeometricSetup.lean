/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PullbackEquivalence

/-!
# Geometric setups

A *geometric setup* `(C, E)` is a quasicategory `C` together with a class `E` of edges of `C`, the
morphisms along which an exceptional pushforward will be defined, such that

* `E` contains every equivalence and is closed under composition;
* every cospan `x ⟶ z ⟵ y` whose edge `y ⟶ z` lies in `E` has a pullback, and every pullback of
  an edge of `E` lies in `E`;
* the diagonal `y ⟶ y ×_x y` of every edge `f : y ⟶ x` of `E` lies in `E`.

These are the axioms of Heyer and Mann (Definition 2.1.1 with Lemma 2.1.5): equivalently, the
edges of `E` span a wide subcategory of `C`, stable under base change, admitting fibre products
preserved by the inclusion. The setup `(C, E)` is the input from which the correspondence
quasicategory `Corr(C, E)` and six-functor formalisms on it are built.

The diagonal is a morphism of cones. The *diagonal square* `SSet.square.diagonal f` of an edge
`f : y ⟶ x` is the square `(a, b) ↦ f (a ⊓ b)`, the composite of `f` with the contraction
`SSet.stdSimplex.contraction 1` of `Δ[1]`: its cospan is `y ⟶ x ⟵ y` with both edges `f`
(`SSet.square.edgeFst_diagonal_one_edge`, `SSet.square.edgeSnd_diagonal_one_edge`), and its other
two edges are the identity of `y`. Read as a cone over this cospan, it is the cone `(id, id)`, and
the diagonal of `f` is the image in `C` of a morphism of cones from it to a limit cone, a
pullback `y ×_x y`. Since a limit cone is a terminal cone, such morphisms exist and are unique up to
homotopy; the axiom asks for all of them to lie in `E` (`SSet.IsGeometricSetup.diagonal_mem`).

Membership in `E` only depends on the class of an edge in the homotopy category
(`SSet.IsGeometricSetup.mem_of_homMk_eq`), and `E` is stable under base change along both edges
of a cospan (`SSet.IsGeometricSetup.edgeSnd_mem_of_isPullbackSquare`). The quasicategory with all
of its edges is a geometric setup exactly when every cospan has a pullback
(`SSet.isGeometricSetup_univ_iff`); a smaller class
of edges, containing the equivalences and closed under composition, base change and diagonals, is
a geometric setup as soon as a larger one is (`SSet.IsGeometricSetup.of_subset`), and so is the
intersection of two geometric setups (`SSet.IsGeometricSetup.inter`). The equivalences of any
quasicategory form a geometric setup (`SSet.isGeometricSetup_equivalenceEdges`), the smallest one
(`SSet.IsGeometricSetup.equivalenceEdges_subset`): pullbacks along equivalences exist and are
equivalences, and the diagonal of an equivalence is an equivalence, as a section of the projection
`y ×_x y ⟶ y`, which is an equivalence.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 2.1.1 and
  Lemma 2.1.5.
* J. E. Rodríguez Camargo, *Notes on Solid Geometry*, Definition 6.1.1 and Remark 6.1.2.
* P. Scholze, *Six-Functor Formalisms*, Lecture II.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

namespace square

/-! ### The diagonal square of an edge -/

-- The contraction of `Δ[1]` is the minimum `a ⊓ b` of the two coordinates; its sides `b = 0` and
-- `b = 1` are the two ends of the homotopy, and this is its side `a = 1`.
/-- On the side `a = 1` of the square, the minimum is the second coordinate. -/
@[reassoc]
private lemma lift_const_one_id_comp_contraction_h :
    CartesianMonoidalCategory.lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ≫
      (stdSimplex.contraction.{u} 1).h = 𝟙 _ := by
  -- Checked on the two vertices of `Δ[1]`, where the minimum with `1` is the identity.
  refine stdSimplex.hom_ext fun y ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  ext k
  refine congrArg Fin.val ((stdSimplex.contraction_h_app_apply _ k).trans ?_)
  fin_cases i <;> rfl

variable {C : SSet.{u}}

/-- The *diagonal square* `(a, b) ↦ f (a ⊓ b)` of an edge `f : y ⟶ x`. Its cospan is
`y ⟶ x ⟵ y`, with both edges `f`, and its edges out of `(0, 0)` are the identity of `y`: as a cone
over its cospan it is the cone `(id, id)` inducing the diagonal `y ⟶ y ×_x y`. -/
noncomputable def diagonal (f : Δ[1] ⟶ C) : Δ[1] ⊗ Δ[1] ⟶ C :=
  (stdSimplex.contraction 1).h ≫ f

lemma diagonal_def (f : Δ[1] ⟶ C) : diagonal f = (stdSimplex.contraction 1).h ≫ f :=
  (rfl)

/-- The edge of the diagonal square of `f` from `(0, 1)` to `(1, 1)` is `f`. -/
@[simp]
lemma edgeFst_diagonal_one_edge (f : Δ[1] ⟶ C) : (edgeFst (diagonal f) 1).edge = yonedaEquiv f := by
  rw [edgeFst_edge, diagonal_def]
  exact congrArg yonedaEquiv ((stdSimplex.contraction 1).h₁_assoc f)

/-- The edge of the diagonal square of `f` from `(1, 0)` to `(1, 1)` is `f`. -/
@[simp]
lemma edgeSnd_diagonal_one_edge (f : Δ[1] ⟶ C) : (edgeSnd (diagonal f) 1).edge = yonedaEquiv f := by
  rw [edgeSnd_edge, diagonal_def, lift_const_one_id_comp_contraction_h_assoc]

/-- The edge of the diagonal square of `f` from `(0, 0)` to `(1, 0)` is degenerate, and hence an
equivalence. -/
lemma isEquivalence_edgeFst_diagonal_zero (f : Δ[1] ⟶ C) :
    (edgeFst (diagonal f) 0).IsEquivalence := by
  let x : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((Edge.isEquivalence_id x).map
    (stdSimplex.δ 1 ≫ f))
  have e : (const (stdSimplex.const 1 0 _) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ 1 :=
    stdSimplex.const_const_eq_δ_rev 0
  rw [Edge.map_edge, Edge.id_edge, ← yonedaEquiv.apply_symm_apply ((Δ[0] : SSet.{u}).σ 0 x),
    ← yonedaEquiv_comp, edgeFst_edge, diagonal_def,
    show CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫
      (stdSimplex.contraction 1).h ≫ f = const (stdSimplex.const 1 0 _) ≫ f from
      (stdSimplex.contraction 1).h₀_assoc f, ← e, ← Category.assoc, comp_const]

end square

/-! ### Geometric setups -/

/-- A *geometric setup* `(C, E)`: a class `E` of edges of a simplicial set `C`, typically a
quasicategory, which contains the equivalences, is closed under composition, admits pullbacks
along its edges, is stable under base change, and contains the diagonals of its edges (Heyer–Mann,
Definition 2.1.1). Pullback squares are those of `SSet.IsPullbackSquare`; the diagonal of
`f : y ⟶ x` is the image in `C` of any morphism of cones from the diagonal square of `f`, the cone
`(id, id)` over the cospan `y ⟶ x ⟵ y`, to a limit cone over this cospan. -/
structure IsGeometricSetup (C : SSet.{u}) (E : Set (C _⦋1⦌)) : Prop where
  /-- Every equivalence lies in `E`. -/
  mem_of_isEquivalence {x y : C _⦋0⦌} (e : C.Edge x y) (he : e.IsEquivalence) : e.edge ∈ E
  /-- `E` is closed under composition. -/
  mem_of_compStruct {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (hfg : Edge.CompStruct f g h) (hf : f.edge ∈ E) (hg : g.edge ∈ E) : h.edge ∈ E
  /-- A cospan `x ⟶ z ⟵ y` whose edge `y ⟶ z` lies in `E` has a pullback. -/
  exists_isPullbackSquare (q : (Λ[2, 2] : SSet.{u}) ⟶ C)
    (hq : yonedaEquiv (horn₂₂.ι₁₂ ≫ q) ∈ E) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, square.cospan σ = q ∧ IsPullbackSquare σ
  /-- `E` is stable under base change: in a pullback square whose edge from `(0, 1)` to `(1, 1)`
  lies in `E`, so does the edge from `(0, 0)` to `(1, 0)`. -/
  mem_of_isPullbackSquare {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (h : (square.edgeFst σ 1).edge ∈ E) : (square.edgeFst σ 0).edge ∈ E
  /-- The diagonal of an edge `f : y ⟶ x` of `E`, a morphism from the cone `(id, id)` over
  `y ⟶ x ⟵ y` to a limit cone, lies in `E`. -/
  diagonal_mem {f : C _⦋1⦌} (hf : f ∈ E)
    {c : (slice (square.cospan (square.diagonal (yonedaEquiv.symm f)))) _⦋0⦌}
    (hc : slice.IsLimit _ c)
    (η : (slice (square.cospan (square.diagonal (yonedaEquiv.symm f)))).Edge
      (square.cone (square.diagonal (yonedaEquiv.symm f))) c) :
    (η.map (slice.π _)).edge ∈ E

variable {C : SSet.{u}} {E E' : Set (C _⦋1⦌)}

namespace IsGeometricSetup

/-- In a geometric setup on a quasicategory, membership in `E` only depends on the class of an edge
in the homotopy category. -/
lemma mem_of_homMk_eq [Quasicategory C] (hE : IsGeometricSetup C E) {x y : C _⦋0⦌}
    {e e' : C.Edge x y} (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e')
    (he : e.edge ∈ E) : e'.edge ∈ E :=
  have ⟨s⟩ := (HomotopyCategory.homMk_eq_homMk_iff e e').1 h
  hE.mem_of_compStruct s (hE.mem_of_isEquivalence _ (Edge.isEquivalence_id x)) he

/-- Base change along the other edge of a cospan: in a pullback square whose edge from `(1, 0)` to
`(1, 1)` lies in `E`, so does the edge from `(0, 0)` to `(0, 1)`. -/
lemma edgeSnd_mem_of_isPullbackSquare (hE : IsGeometricSetup C E) {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) (h : (square.edgeSnd σ 1).edge ∈ E) :
    (square.edgeSnd σ 0).edge ∈ E := by
  have := hE.mem_of_isPullbackSquare ((square.isPullbackSquare_flip_iff σ).2 hσ)
    (by rwa [square.edgeFst_flip_edge])
  rwa [square.edgeFst_flip_edge] at this

/-- A class `E'` of edges contained in a geometric setup `E` is a geometric setup as soon as it
contains the equivalences and is closed under composition, base change and diagonals: pullbacks
along edges of `E'` exist because they are edges of `E`. -/
lemma of_subset (hE : IsGeometricSetup C E) (hE' : E' ⊆ E)
    (mem_of_isEquivalence : ∀ {x y : C _⦋0⦌} (e : C.Edge x y), e.IsEquivalence → e.edge ∈ E')
    (mem_of_compStruct : ∀ {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z},
      Edge.CompStruct f g h → f.edge ∈ E' → g.edge ∈ E' → h.edge ∈ E')
    (mem_of_isPullbackSquare : ∀ {σ : Δ[1] ⊗ Δ[1] ⟶ C}, IsPullbackSquare σ →
      (square.edgeFst σ 1).edge ∈ E' → (square.edgeFst σ 0).edge ∈ E')
    (diagonal_mem : ∀ {f : C _⦋1⦌}, f ∈ E' →
      ∀ {c : (slice (square.cospan (square.diagonal (yonedaEquiv.symm f)))) _⦋0⦌},
      slice.IsLimit _ c →
      ∀ η : (slice (square.cospan (square.diagonal (yonedaEquiv.symm f)))).Edge
        (square.cone (square.diagonal (yonedaEquiv.symm f))) c,
      (η.map (slice.π _)).edge ∈ E') :
    IsGeometricSetup C E' where
  mem_of_isEquivalence := mem_of_isEquivalence
  mem_of_compStruct := mem_of_compStruct
  exists_isPullbackSquare q hq := hE.exists_isPullbackSquare q (hE' hq)
  mem_of_isPullbackSquare := mem_of_isPullbackSquare
  diagonal_mem := diagonal_mem

/-- The intersection of two geometric setups is a geometric setup. -/
lemma inter (hE : IsGeometricSetup C E) (hE' : IsGeometricSetup C E') :
    IsGeometricSetup C (E ∩ E') :=
  hE.of_subset Set.inter_subset_left
    (fun e he ↦ ⟨hE.mem_of_isEquivalence e he, hE'.mem_of_isEquivalence e he⟩)
    (fun hfg hf hg ↦ ⟨hE.mem_of_compStruct hfg hf.1 hg.1, hE'.mem_of_compStruct hfg hf.2 hg.2⟩)
    (fun hσ h ↦ ⟨hE.mem_of_isPullbackSquare hσ h.1, hE'.mem_of_isPullbackSquare hσ h.2⟩)
    (fun hf _ hc η ↦ ⟨hE.diagonal_mem hf.1 hc η, hE'.diagonal_mem hf.2 hc η⟩)

end IsGeometricSetup

/-- All the edges of `C` form a geometric setup exactly when every cospan in `C` has a pullback. -/
theorem isGeometricSetup_univ_iff :
    IsGeometricSetup C Set.univ ↔ ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C,
      ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, square.cospan σ = q ∧ IsPullbackSquare σ :=
  ⟨fun h q ↦ h.exists_isPullbackSquare q (Set.mem_univ _), fun h ↦
    { mem_of_isEquivalence _ _ := Set.mem_univ _
      mem_of_compStruct _ _ _ := Set.mem_univ _
      exists_isPullbackSquare q _ := h q
      mem_of_isPullbackSquare _ _ := Set.mem_univ _
      diagonal_mem {_} _ {_} _ _ := Set.mem_univ _ }⟩

variable (C) in
/-- The edges of `C` that are equivalences. -/
def equivalenceEdges : Set (C _⦋1⦌) :=
  {s | (Edge.mk' s).IsEquivalence}

@[simp]
lemma edge_mem_equivalenceEdges_iff {x y : C _⦋0⦌} (e : C.Edge x y) :
    e.edge ∈ equivalenceEdges C ↔ e.IsEquivalence :=
  Edge.isEquivalence_mk'_edge_iff e

/-- Every geometric setup contains the equivalences. -/
lemma IsGeometricSetup.equivalenceEdges_subset (hE : IsGeometricSetup C E) :
    equivalenceEdges C ⊆ E :=
  fun s hs ↦ hE.mem_of_isEquivalence (Edge.mk' s) hs

/-- **The equivalences of a quasicategory form a geometric setup**, the smallest one: pullbacks
along equivalences exist and are equivalences, and the diagonal of an equivalence is an
equivalence. -/
theorem isGeometricSetup_equivalenceEdges [Quasicategory C] :
    IsGeometricSetup C (equivalenceEdges C) where
  mem_of_isEquivalence e he := (edge_mem_equivalenceEdges_iff e).2 he
  mem_of_compStruct hfg hf hg := (edge_mem_equivalenceEdges_iff _).2
    (hfg.isEquivalence₀₂ ((edge_mem_equivalenceEdges_iff _).1 hf)
      ((edge_mem_equivalenceEdges_iff _).1 hg))
  exists_isPullbackSquare q hq := exists_isPullbackSquare_of_isEquivalence q hq
  mem_of_isPullbackSquare {σ} hσ h := (edge_mem_equivalenceEdges_iff _).2
    ((square.isPullbackSquare_iff_isEquivalence σ ((edge_mem_equivalenceEdges_iff _).1 h)).1 hσ)
  diagonal_mem {f} hf c hc η := by
    -- The edge of the cospan of `D` from `1` to `2` is `f`, an equivalence.
    have hq : (Edge.mk' (yonedaEquiv (horn₂₂.ι₁₂ ≫
        square.cospan (square.diagonal (yonedaEquiv.symm f))))).IsEquivalence := by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 hf
      rw [Edge.mk'_edge, Edge.mk'_edge, square.ι_zero_comp_cospan, ← square.edgeFst_edge,
        square.edgeFst_diagonal_one_edge, Equiv.apply_symm_apply]
    have hleg (x : (slice (square.cospan (square.diagonal (yonedaEquiv.symm f)))) _⦋0⦌) :
        (slice.leg x horn₂₂.vertex₀).edge = (slice.edge x horn₂₂.vertex₀).edge := by
      rw [slice.leg_edge, slice.edge_edge, yonedaEquiv_symm_zero]
    -- The legs of both cones at `y` are equivalences, so the diagonal is one by two out of three.
    have hc' : (slice.leg c horn₂₂.vertex₀).IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (hleg c)).2
        ((slice.isLimit_iff_isEquivalence_edge_of_isEquivalence _ hq c).1 hc)
    have hD : (slice.leg (square.cone (square.diagonal (yonedaEquiv.symm f)))
        horn₂₂.vertex₀).IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq
        ((hleg _).trans (square.edge_cone_horn₂₂_vertex₀ _))).2
        (square.isEquivalence_edgeFst_diagonal_zero _)
    exact (edge_mem_equivalenceEdges_iff _).2
      ((slice.legCompStruct η horn₂₂.vertex₀).isEquivalence₀₁ hc' hD)

end SSet
