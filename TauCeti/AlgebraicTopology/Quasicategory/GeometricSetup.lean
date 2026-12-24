/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PullbackEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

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
two edges are the identity of `y` (`SSet.square.edgeFst_diagonal_zero_edge`,
`SSet.square.edgeSnd_diagonal_zero_edge`). Read as a cone over this cospan, it is the cone
`(id, id)`, and the diagonal of `f` is the image in `C` of a morphism of cones from it to a limit
cone, a pullback `y ×_x y`. Since a limit cone is a terminal cone, such morphisms exist and are
unique up to homotopy; the axiom asks for all of them to lie in `E`
(`SSet.IsGeometricSetup.diagonal_mem`).

Membership in `E` only depends on the class of an edge in the homotopy category
(`SSet.IsGeometricSetup.mem_of_homMk_eq`), and `E` is stable under base change along both edges
of a cospan (`SSet.IsGeometricSetup.edgeSnd_mem_of_isPullbackSquare`). The quasicategory with all
of its edges is a geometric setup exactly when every cospan has a pullback
(`SSet.isGeometricSetup_univ_iff`); a smaller class
of edges, containing the equivalences and closed under composition, base change and diagonals, is
a geometric setup as soon as a larger one is (`SSet.IsGeometricSetup.of_subset`), and so is the
intersection of two geometric setups (`SSet.IsGeometricSetup.inter`). The equivalences of any
quasicategory, the edges of its core `SSet.core`, form a geometric setup
(`SSet.isGeometricSetup_core`), the smallest one (`SSet.IsGeometricSetup.core_obj_subset`):
pullbacks along equivalences exist and are equivalences, and the diagonal of an equivalence is an
equivalence, since the diagonal square of an equivalence is itself a pullback square, so that the
diagonal is a morphism between limit cones.

In a geometric setup, an edge of `E` can be pulled back along any edge with the same target
(`SSet.IsGeometricSetup.exists_isPullbackSquare_of_mem`). On a quasicategory, `E` satisfies
*right cancellation* (`SSet.IsGeometricSetup.mem_of_postcomp`, Rodríguez Camargo, Lemma 6.1.3): if
`f : y ⟶ x` and a composite `h : z ⟶ x` of `g : z ⟶ y` with `f` lie in `E`, then so does `g`. The
edge `g` is homotopic to the composite of its graph `z ⟶ z ×_x y` with the projection
`z ×_x y ⟶ y`. The projection is a base change of `h`, and the graph is a base change of the
diagonal `y ⟶ y ×_x y` of `f`, as the left square of a rectangle whose right square is a pullback
square and whose horizontal composites are homotopic to identities. The diagonal axiom cannot be
dropped here: the smooth morphisms of schemes satisfy the other axioms, and the zero section of the
affine line over `Spec ℤ` is not smooth although its composite with the smooth projection is the
identity.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 2.1.1 and
  Lemma 2.1.5.
* J. E. Rodríguez Camargo, *Notes on Solid Geometry*, Definition 6.1.1, Remark 6.1.2 and
  Lemma 6.1.3.
* P. Scholze, *Six-Functor Formalisms*, Lecture II.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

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

/-- Every geometric setup contains the equivalences, the edges of the core of `C`. -/
lemma IsGeometricSetup.core_obj_subset (hE : IsGeometricSetup C E) :
    C.core.obj (Opposite.op ⦋1⦌) ⊆ E :=
  fun s hs ↦ hE.mem_of_isEquivalence (Edge.mk' s) ((Edge.edge_mem_core_iff (Edge.mk' s)).1 hs)

/-- **The equivalences of a quasicategory form a geometric setup**, the smallest one: pullbacks
along equivalences exist and are equivalences, and the diagonal of an equivalence is an
equivalence. -/
theorem isGeometricSetup_core [Quasicategory C] :
    IsGeometricSetup C (C.core.obj (Opposite.op ⦋1⦌)) where
  mem_of_isEquivalence e he := (Edge.edge_mem_core_iff e).2 he
  mem_of_compStruct hfg hf hg := (Edge.edge_mem_core_iff _).2
    (hfg.isEquivalence₀₂ ((Edge.edge_mem_core_iff _).1 hf) ((Edge.edge_mem_core_iff _).1 hg))
  exists_isPullbackSquare q hq :=
    exists_isPullbackSquare_of_isEquivalence q ((Edge.edge_mem_core_iff (Edge.mk' _)).1 hq)
  mem_of_isPullbackSquare {σ} hσ h := (Edge.edge_mem_core_iff _).2
    ((square.isPullbackSquare_iff_isEquivalence σ ((Edge.edge_mem_core_iff _).1 h)).1 hσ)
  diagonal_mem {f} hf c hc η := by
    -- The diagonal square of an equivalence `f` is a pullback square: its edge from `(0, 1)` to
    -- `(1, 1)` is `f` and its edge from `(0, 0)` to `(1, 0)` is an identity.
    have hD : IsPullbackSquare (square.diagonal (yonedaEquiv.symm f)) :=
      (square.isPullbackSquare_iff_isEquivalence _ ((Edge.isEquivalence_iff_of_edge_eq
        (by simp)).2 ((Edge.edge_mem_core_iff (Edge.mk' f)).1 hf))).2
        ((Edge.isEquivalence_iff_of_edge_eq (by simp)).2 (Edge.isEquivalence_id (C.δ 1 f)))
    -- So the diagonal is a morphism between limit cones, an equivalence.
    exact (Edge.edge_mem_core_iff _).2
      ((((isPullbackSquare_iff _).1 hD).isEquivalence hc η).map _)

/-! ### Base change and right cancellation -/

namespace IsGeometricSetup

/-- In a geometric setup, an edge `f` of `E` and any edge `g` with the same target are the edges
into `(1, 1)` of a pullback square, `f` being the edge from `(0, 1)`. -/
lemma exists_isPullbackSquare_of_mem (hE : IsGeometricSetup C E) {x y z : C _⦋0⦌}
    (g : C.Edge y z) (f : C.Edge x z) (hf : f.edge ∈ E) :
    ∃ τ : Δ[1] ⊗ Δ[1] ⟶ C, (square.edgeSnd τ 1).edge = g.edge ∧
      (square.edgeFst τ 1).edge = f.edge ∧ IsPullbackSquare τ :=
  g.exists_isPullbackSquare f fun q hq ↦ by
    obtain ⟨σ, rfl, hσ⟩ := hE.exists_isPullbackSquare q (hq ▸ hf)
    exact ⟨_, (isPullbackSquare_iff σ).1 hσ⟩

open HomotopyCategory

/-- The diagonal of an edge `f : y ⟶ x` of `E`: a pullback square `σ` on the cospan `y ⟶ x ⟵ y`
whose two edges are `f`, with projections `t` and `l` out of `w = σ(0, 0)`, and an edge
`δ : y ⟶ w` of `E` which is a section of both projections in the homotopy category. -/
private lemma exists_diagonal (hE : IsGeometricSetup C E) {x y : C _⦋0⦌} {f : C.Edge y x}
    (hf : f.edge ∈ E) :
    ∃ (w : C _⦋0⦌) (σ : Δ[1] ⊗ Δ[1] ⟶ C) (δ : C.Edge y w) (t l : C.Edge w y),
      IsPullbackSquare σ ∧ (square.edgeFst σ 0).edge = t.edge ∧
      (square.edgeSnd σ 0).edge = l.edge ∧ (square.edgeFst σ 1).edge = f.edge ∧
      (square.edgeSnd σ 1).edge = f.edge ∧ δ.edge ∈ E ∧
      homMk δ ≫ homMk t = 𝟙 _ ∧ homMk δ ≫ homMk l = 𝟙 _ := by
  let D := square.diagonal (yonedaEquiv.symm f.edge)
  have hD₁ : (square.edgeFst D 1).edge = f.edge := by simp [D]
  have hD₁' : (square.edgeSnd D 1).edge = f.edge := by simp [D]
  obtain ⟨σ, hσ, hP⟩ := hE.exists_isPullbackSquare (square.cospan D)
    (by rw [square.ι_zero_comp_cospan, ← square.edgeFst_edge, hD₁]; exact hf)
  -- The pullback square `σ`, as a limit cone over the cospan of the diagonal square.
  let c : (slice (square.cospan D)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨square.coneIso.hom ≫ σ, (square.cospan_def σ).symm.trans hσ⟩
  have hc : (slice.objEquiv c).val = square.coneIso.hom ≫ σ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hlim : slice.IsLimit _ c := (isPullbackSquare_iff_isLimit hσ).1 hP
  obtain ⟨η⟩ := hlim.nonempty_edge (square.cone D)
  -- The legs of the diagonal square are identities.
  have hD₀ := square.leg_horn_const_zero_edge (square.objEquiv_cone D)
  have hD₀' := square.leg_horn_const_one_edge (square.objEquiv_cone D)
  rw [square.edgeFst_diagonal_zero_edge, Equiv.apply_symm_apply, f.src_eq] at hD₀
  rw [square.edgeSnd_diagonal_zero_edge, Equiv.apply_symm_apply, f.src_eq] at hD₀'
  have hy : (slice.π _).app _ (square.cone D) = y := by
    rw [← (slice.leg _ (horn.const 0 2 0 _)).src_eq, hD₀]
    exact (Edge.id y).src_eq
  have hy₀ : (square.cospan D).app _ (horn.const 0 2 0 _) = y := by
    rw [← (slice.leg (square.cone D) (horn.const 0 2 0 _)).tgt_eq, hD₀]
    exact (Edge.id y).tgt_eq
  have hy₁ : (square.cospan D).app _ (horn.const 0 2 1 _) = y := by
    rw [← (slice.leg (square.cone D) (horn.const 0 2 1 _)).tgt_eq, hD₀']
    exact (Edge.id y).tgt_eq
  refine ⟨_, σ, (η.map (slice.π _)).ofEq hy rfl, (slice.leg c (horn.const 0 2 0 _)).ofEq rfl hy₀,
    (slice.leg c (horn.const 0 2 1 _)).ofEq rfl hy₁, hP, (square.leg_horn_const_zero_edge hc).symm,
    (square.leg_horn_const_one_edge hc).symm, ?_, ?_, hE.diagonal_mem hf hlim η, ?_, ?_⟩
  · rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hσ, square.ι_zero_comp_cospan,
      ← square.edgeFst_edge, hD₁]
  · rw [square.edgeSnd_edge, ← square.ι_one_comp_cospan, hσ, square.ι_one_comp_cospan,
      ← square.edgeSnd_edge, hD₁']
  · rw [homMk_comp_homMk ((slice.legCompStruct η _).ofEq (f₀₂ := .id y) rfl rfl hD₀), homMk_id]
  · rw [homMk_comp_homMk ((slice.legCompStruct η _).ofEq (f₀₂ := .id y) rfl rfl hD₀'), homMk_id]

variable [Quasicategory C]

/-- Base change of a section: let `σ` be a pullback square on the cospan `w ⟶ y ⟵ z` with edges `t`
and `g`, and let `δ : y ⟶ w` be an edge of `E` which is a section of `t` in the homotopy category.
The edge `z ⟶ σ(0, 0)` induced by the section `δ ∘ g` of `σ(0, 0) ⟶ z` lies in `E`, being a base
change of `δ`. -/
private lemma exists_mem_of_isPullbackSquare (hE : IsGeometricSetup C E) {y z w v : C _⦋0⦌}
    {g : C.Edge z y} {δ : C.Edge y w} {t : C.Edge w y} {a : C.Edge v z} {k : C.Edge v w}
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) (ha : (square.edgeFst σ 0).edge = a.edge)
    (hk : (square.edgeSnd σ 0).edge = k.edge) (ht : (square.edgeFst σ 1).edge = t.edge)
    (hg : (square.edgeSnd σ 1).edge = g.edge) (hδ : δ.edge ∈ E) (hδt : homMk δ ≫ homMk t = 𝟙 _) :
    ∃ e : C.Edge z v, e.edge ∈ E ∧ homMk e ≫ homMk k = homMk g ≫ homMk δ := by
  obtain ⟨d, ⟨s₁⟩⟩ := g.exists_compStruct δ
  obtain ⟨s₂⟩ := (homMk_comp_homMk_eq_iff d t g).1
    (by rw [← homMk_comp_homMk s₁, Category.assoc, hδt, Category.comp_id])
  -- The square with edges `id z`, `g`, `d` and `t` is a cone over the cospan of `σ`.
  obtain ⟨τ, -, -, h₁, h₂, h₃, h₄⟩ := (Edge.CompStruct.idComp g).exists_square s₂
  obtain ⟨e, ⟨sa⟩, ⟨sk⟩⟩ := hσ.exists_compStruct (h₄.trans ht.symm) (h₂.trans hg.symm) h₁ h₃ ha hk
  -- The square on `e`, `k`, `g` and `δ` is the left square of a rectangle with `σ` on its right,
  -- whose horizontal composites are homotopic to identities.
  obtain ⟨L, -, -, hL₁, hL₂, -, hL₄⟩ := sk.exists_square s₁
  obtain ⟨p, hp₂, hp₀, hs⟩ :=
    rectangle.exists_of_squares_of_compStruct L σ (hL₂.trans hk.symm) hL₁ ha sa
  let r : C.Edge y y := (square.edgeFst (rectangle.face 1 ≫ p) 1).ofEq
    (by rw [rectangle.vertex_face_one_zero, hp₂, ← (square.edgeFst L 1).src_eq, hL₄, δ.src_eq])
    (by rw [rectangle.vertex_face_one_one, hp₀, ← (square.edgeFst σ 1).tgt_eq, ht, t.tgt_eq])
  have hr : homMk r = 𝟙 _ := by
    rw [← homMk_comp_homMk (rectangle.compStruct p 1 (f := δ) (g := t) (h := r) (by rw [hp₂, hL₄])
      (by rw [hp₀, ht]) rfl), hδt]
  have hr' : r.IsEquivalence := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk r).2
    (by rw [hr]; infer_instance)
  -- So the outer square is a pullback square, and hence so is the left square.
  have hO : IsPullbackSquare (rectangle.face 1 ≫ p) :=
    (square.isPullbackSquare_iff_isEquivalence_edgeFst
      ((Edge.isEquivalence_ofEq_iff _ _).1 hr')).2
      ((Edge.isEquivalence_iff_of_edge_eq (by rw [rectangle.edgeFst_face_edge, hs, sa.d₁])).2
        (Edge.isEquivalence_id z))
  have hL : IsPullbackSquare L :=
    hp₂ ▸ (rectangle.isPullbackSquare_paste_horiz_iff p (hp₀ ▸ hσ)).2 hO
  refine ⟨e, ?_, by rw [homMk_comp_homMk sk, homMk_comp_homMk s₁]⟩
  rw [← hL₁]
  exact hE.mem_of_isPullbackSquare hL (by rw [hL₄]; exact hδ)

/-- Base change of a composite: let `σ` be a pullback square on the cospan `w ⟶ y ⟵ z` with edges
`t` and `g`, and `τ` a pullback square on the cospan `y ⟶ x ⟵ y` with edges `f` and `f` whose edge
from `(0, 0)` to `(1, 0)` is `t`. If a composite of `g` and `f` lies in `E`, so does the composite
`σ(0, 0) ⟶ w ⟶ y` of the remaining edges, a base change of it. -/
private lemma exists_mem_homMk_eq (hE : IsGeometricSetup C E) {x y z w v : C _⦋0⦌}
    {g : C.Edge z y} {f : C.Edge y x} {h : C.Edge z x} (s : Edge.CompStruct g f h)
    (hh : h.edge ∈ E) {a : C.Edge v z} {k : C.Edge v w} {t l : C.Edge w y}
    {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) (ha : (square.edgeFst σ 0).edge = a.edge)
    (hk : (square.edgeSnd σ 0).edge = k.edge) (ht : (square.edgeFst σ 1).edge = t.edge)
    (hg : (square.edgeSnd σ 1).edge = g.edge) (hτ : IsPullbackSquare τ)
    (ht' : (square.edgeFst τ 0).edge = t.edge) (hl : (square.edgeSnd τ 0).edge = l.edge)
    (hf : (square.edgeFst τ 1).edge = f.edge) (hf' : (square.edgeSnd τ 1).edge = f.edge) :
    ∃ b : C.Edge v y, b.edge ∈ E ∧ homMk b = homMk k ≫ homMk l := by
  obtain ⟨b, ⟨sb⟩⟩ := k.exists_compStruct l
  -- Paste the transposes of `σ` and `τ` vertically, with the row `0` given by `sb`.
  obtain ⟨p, hp₂, hp₀, hs⟩ := rectangle.exists_of_squares_of_compStruct ((β_ _ _).hom ≫ σ)
    ((β_ _ _).hom ≫ τ) (by rw [square.edgeSnd_flip_edge, square.edgeSnd_flip_edge, ht, ht'])
    (by rw [square.edgeFst_flip_edge, hk]) (by rw [square.edgeFst_flip_edge, hl]) sb
  have hO : IsPullbackSquare (rectangle.face 1 ≫ p) :=
    (rectangle.isPullbackSquare_paste_horiz_iff p
      (hp₀ ▸ (square.isPullbackSquare_flip_iff τ).2 hτ)).1
        (hp₂ ▸ (square.isPullbackSquare_flip_iff σ).2 hσ)
  -- The row `1` of the outer square is homotopic to `h`, so it lies in `E`.
  let r : C.Edge z x := (square.edgeFst (rectangle.face 1 ≫ p) 1).ofEq
    (by rw [rectangle.vertex_face_one_zero, hp₂, square.vertex_flip,
      ← (square.edgeFst σ 0).tgt_eq, ha, a.tgt_eq])
    (by rw [rectangle.vertex_face_one_one, hp₀, square.vertex_flip,
      ← (square.edgeFst τ 1).tgt_eq, hf, f.tgt_eq])
  have hr : homMk h = homMk r := by
    rw [← homMk_comp_homMk (rectangle.compStruct p 1 (f := g) (g := f) (h := r)
      (by rw [hp₂, square.edgeFst_flip_edge, hg]) (by rw [hp₀, square.edgeFst_flip_edge, hf']) rfl),
      homMk_comp_homMk s]
  refine ⟨b, ?_, (homMk_comp_homMk sb).symm⟩
  have hrE : r.edge ∈ E := hE.mem_of_homMk_eq hr hh
  rw [← sb.d₁, ← hs, ← rectangle.edgeFst_face_edge]
  exact hE.mem_of_isPullbackSquare hO hrE

/-- **Right cancellation** in a geometric setup on a quasicategory: if `f : y ⟶ x` and a composite
`h : z ⟶ x` of `g : z ⟶ y` with `f` lie in `E`, then so does `g`. Indeed `g` is the composite of
its graph `z ⟶ z ×_x y`, a base change of the diagonal of `f`, with the projection
`z ×_x y ⟶ y`, a base change of `h`. -/
theorem mem_of_postcomp (hE : IsGeometricSetup C E) {x y z : C _⦋0⦌} {g : C.Edge z y}
    {f : C.Edge y x} {h : C.Edge z x} (s : Edge.CompStruct g f h) (hf : f.edge ∈ E)
    (hh : h.edge ∈ E) : g.edge ∈ E := by
  obtain ⟨w, τ, δ, t, l, hτ, ht, hl, hf₁, hf₁', hδ, hδt, hδl⟩ := exists_diagonal hE hf
  -- The projection `t` is a base change of `f`; pull it back along `g`.
  have htE : t.edge ∈ E := ht ▸ hE.mem_of_isPullbackSquare hτ (hf₁ ▸ hf)
  obtain ⟨σ, hg, ht', hσ⟩ := hE.exists_isPullbackSquare_of_mem g t htE
  let a : C.Edge _ z := (square.edgeFst σ 0).ofEq rfl
    (by rw [← (square.edgeSnd σ 1).src_eq, hg, g.src_eq])
  let k : C.Edge _ w := (square.edgeSnd σ 0).ofEq rfl
    (by rw [← (square.edgeFst σ 1).src_eq, ht', t.src_eq])
  obtain ⟨e, he, hek⟩ :=
    exists_mem_of_isPullbackSquare hE (a := a) (k := k) hσ rfl rfl ht' hg hδ hδt
  obtain ⟨b, hb, hbkl⟩ :=
    exists_mem_homMk_eq hE s hh (a := a) (k := k) hσ rfl rfl ht' hg hτ ht hl hf₁ hf₁'
  -- `g` is homotopic to the composite of `e` and `b`.
  obtain ⟨g', ⟨s'⟩⟩ := e.exists_compStruct b
  refine hE.mem_of_homMk_eq ?_ (hE.mem_of_compStruct s' he hb)
  rw [← homMk_comp_homMk s', hbkl, reassoc_of% hek, hδl, Category.comp_id]

end IsGeometricSetup

end SSet
