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

namespace SSet

namespace square

variable {X : SSet.{u}} {p : (Λ[2, 2] : SSet.{u}) ⟶ X} {d : (slice p) _⦋0⦌} {τ : Δ[1] ⊗ Δ[1] ⟶ X}

/-- The leg at the vertex `0` of a cone given by a square. -/
private lemma leg_edge_eq_edgeFst (hd : (slice.objEquiv d).val = coneIso.hom ≫ τ) :
    (slice.leg d ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv horn₂₂.ι₀₂))).edge =
      (edgeFst τ 0).edge := by
  rw [horn₂₂.δ_one_yonedaEquiv_ι₀₂]
  exact leg_horn_const_zero_edge hd

/-- The leg at the vertex `1` of a cone given by a square. -/
private lemma leg_edge_eq_edgeSnd (hd : (slice.objEquiv d).val = coneIso.hom ≫ τ) :
    (slice.leg d ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv horn₂₂.ι₁₂))).edge =
      (edgeSnd τ 0).edge := by
  rw [horn₂₂.δ_one_yonedaEquiv_ι₁₂]
  exact leg_horn_const_one_edge hd

end square

end SSet

namespace CategoryTheory.nerve
open SSet SSet.slice
variable {C : Type u} [Category.{v} C] {E : MorphismProperty C}

/-- The `1`-simplex of an edge is the `1`-simplex of its morphism. -/
private lemma edge_eq {x y : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y) :
    e.edge = (edgeMk (homEquiv e)).edge := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  rw [homEquiv_edgeMk]
  rfl

/-- The morphism of a constant edge is an isomorphism. -/
private lemma isIso_homEquiv_id (x : (nerve C) _⦋0⦌) : IsIso (homEquiv (Edge.id x)) := by
  have h : IsIso (𝟙 (nerveEquiv x)) := inferInstance
  exact (homEquiv_id x).symm ▸ h

/-- A property of the morphism of an edge only depends on its `1`-simplex. -/
private lemma homEquiv_congr (P : MorphismProperty C) {x y x' y' : (nerve C) _⦋0⦌}
    {e : (nerve C).Edge x y} {e' : (nerve C).Edge x' y'} (h : e.edge = e'.edge) :
    P (homEquiv e) ↔ P (homEquiv e') :=
  (morphismProperty_edge_hom_iff P (edge_eq e)).symm.trans
    (morphismProperty_edge_hom_iff P (h.trans (edge_eq e')))

/-- A morphism to a pullback of `f₀` whose two components are isomorphisms is the diagonal of `f₀`
up to isomorphism. -/
private lemma mem_iff_diagonal [E.RespectsIso] {P X₀ X₁ Y W : C} {a : P ⟶ X₀} {b : P ⟶ X₁}
    {f₀ : X₀ ⟶ Y} {f₁ : X₁ ⟶ Y} (sq : IsPullback a b f₀ f₁) [HasPullback f₀ f₀] (l : W ⟶ P)
    (h₀ : IsIso (l ≫ a)) (h₁ : IsIso (l ≫ b)) : E l ↔ E (pullback.diagonal f₀) := by
  let j : X₀ ⟶ X₁ := inv (l ≫ a) ≫ l ≫ b
  have hj : j ≫ f₁ = f₀ := by
    simp only [j, Category.assoc, ← sq.w]
    rw [← Category.assoc l, IsIso.inv_hom_id_assoc]
  have sq' : IsPullback a (b ≫ inv j) f₀ f₀ :=
    sq.of_iso (Iso.refl _) (Iso.refl _) (asIso j).symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [← hj])
  have hl : l = (l ≫ a) ≫ pullback.diagonal f₀ ≫ sq'.isoPullback.inv := by
    have h : l ≫ b ≫ inv j = l ≫ a := by
      rw [← Category.assoc, IsIso.comp_inv_eq]
      simp [j]
    refine sq'.hom_ext (by simp) ?_
    simp only [h, Category.assoc, sq'.isoPullback_inv_snd, pullback.diagonal_snd, Category.comp_id]
  rw [hl, E.cancel_left_of_respectsIso, E.cancel_right_of_respectsIso]

/-- The diagonal of an edge in the nerve is the diagonal of its morphism. -/
private lemma diagonal_edge_mem_iff [E.RespectsIso] (F : (Δ[1] : SSet.{max u v}) ⟶ nerve C)
    {c : (slice (square.cospan (square.diagonal F))) _⦋0⦌} (hc : slice.IsLimit _ c)
    (η : (slice (square.cospan (square.diagonal F))).Edge (square.cone (square.diagonal F)) c)
    [HasPullback (homEquiv (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F))))
      (homEquiv (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F))))] :
    E (homEquiv (η.map (slice.π _))) ↔ E (pullback.diagonal
      (homEquiv (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F))))) := by
  have hd := square.objEquiv_cone (square.diagonal F)
  refine mem_iff_diagonal ((isLimit_horn₂₂_iff c).1 hc) _ ?_ ?_
  · rw [homEquiv_comp (legCompStruct η _)]
    refine (homEquiv_congr (MorphismProperty.isomorphisms C) (e' := Edge.id _)
      ((square.leg_edge_eq_edgeFst hd).trans (square.edgeFst_diagonal_zero_edge F))).2 ?_
    exact (MorphismProperty.isomorphisms.iff _).2 (isIso_homEquiv_id _)
  · rw [homEquiv_comp (legCompStruct η _)]
    refine (homEquiv_congr (MorphismProperty.isomorphisms C) (e' := Edge.id _)
      ((square.leg_edge_eq_edgeSnd hd).trans (square.edgeSnd_diagonal_zero_edge F))).2 ?_
    exact (MorphismProperty.isomorphisms.iff _).2 (isIso_homEquiv_id _)

private lemma edge₀₂_map_cospan_edge (σ : (Δ[1] ⊗ Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    (horn₂₂.edge₀₂.map (square.cospan σ)).edge = (square.edgeSnd σ 1).edge := by
  rw [Edge.map_edge, horn₂₂.edge₀₂_edge, ← SSet.yonedaEquiv_comp, square.ι_one_comp_cospan,
    square.edgeSnd_edge]

private lemma edge₁₂_map_edge (q : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C) :
    (horn₂₂.edge₁₂.map q).edge = SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ q) := by
  rw [Edge.map_edge, horn₂₂.edge₁₂_edge, ← SSet.yonedaEquiv_comp]

/-- Two morphisms with the same target are a cospan in the nerve. -/
private lemma exists_cospan {X Y S : C} (f : X ⟶ S) (g : Y ⟶ S) :
    ∃ q : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C,
      SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ q) = (edgeMk f).edge ∧
        SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ q) = (edgeMk g).edge := by
  refine ⟨horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm (edgeMk f).edge)
    (SSet.yonedaEquiv.symm (edgeMk g).edge) ?_, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ ((edgeMk f).tgt_eq.trans (edgeMk g).tgt_eq.symm)
  · rw [IsPushout.inl_desc, Equiv.apply_symm_apply]
  · rw [IsPushout.inr_desc, Equiv.apply_symm_apply]

/-- The `1`-simplex of an edge lies in the class of `E` exactly when its morphism lies in `E`. -/
private lemma edge_mem_iff {x y : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y) :
    e.edge ∈ {s : (nerve C) _⦋1⦌ | E s.hom} ↔ E (homEquiv e) :=
  morphismProperty_edge_hom_iff E (edge_eq e)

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
    obtain ⟨q, h₀, h₁⟩ := exists_cospan g f
    obtain ⟨σ, rfl, hσ⟩ := H.exists_isPullbackSquare q (by rw [h₁]; exact (edgeMk_mem_iff f).2 hf)
    have h₀' : (square.edgeSnd σ 1).edge = (edgeMk g).edge := by
      rw [← h₀, square.ι_one_comp_cospan, square.edgeSnd_edge]
    have h₁' : (square.edgeFst σ 1).edge = (edgeMk f).edge := by
      rw [← h₁, square.ι_zero_comp_cospan, square.edgeFst_edge]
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

private lemma diagonal_mem_of_isGeometricSetup
    (H : SSet.IsGeometricSetup (nerve C) {s : (nerve C) _⦋1⦌ | E s.hom})
    {X Y : C} (f : X ⟶ Y) [hff : HasPullback f f] (hf : E f) : E (pullback.diagonal f) := by
  have hb := isStableUnderBaseChange_of_isGeometricSetup H
  have hp := hasPullbacks_of_isGeometricSetup H
  let F : (Δ[1] : SSet.{max u v}) ⟶ nerve C := SSet.yonedaEquiv.symm (edgeMk f).edge
  have hF : (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F))).edge = (edgeMk f).edge := by
    rw [edge₀₂_map_cospan_edge, square.edgeSnd_diagonal_one_edge, Equiv.apply_symm_apply]
  obtain ⟨σ, hσ, hlim⟩ := H.exists_isPullbackSquare (square.cospan (square.diagonal F)) (by
    rw [square.ι_zero_comp_cospan, ← square.edgeFst_edge, square.edgeFst_diagonal_one_edge,
      Equiv.apply_symm_apply]
    exact (edgeMk_mem_iff f).2 hf)
  obtain ⟨c, hc⟩ : ∃ c, slice.IsLimit (square.cospan (square.diagonal F)) c :=
    hσ ▸ ⟨_, (SSet.isPullbackSquare_iff σ).1 hlim⟩
  obtain ⟨η⟩ := hc.nonempty_edge (square.cone (square.diagonal F))
  have hm₀ : E (homEquiv (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F)))) :=
    (homEquiv_congr E hF).2 (by
      simp only [homEquiv_edgeMk]
      exact hf)
  have := hp.hasPullback (homEquiv (horn₂₂.edge₀₂.map (square.cospan (square.diagonal F)))) hm₀
  have hη := (diagonal_edge_mem_iff F hc η).1 ((edge_mem_iff _).1 (H.diagonal_mem
    (f := (edgeMk f).edge) ((edgeMk_mem_iff f).2 hf) hc η))
  let Q : MorphismProperty C := fun _ _ g ↦ ∀ [HasPullback g g], E (pullback.diagonal g)
  have hQ : Q (homEquiv (edgeMk f)) := (homEquiv_congr Q hF).1 hη
  rw [homEquiv_edgeMk] at hQ
  exact @hQ hff

/-- A cospan in the nerve whose edges have a pullback in `C` has a pullback square. -/
private lemma exists_isPullbackSquare_of_hasPullback {q : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C}
    [HasPullback (homEquiv (horn₂₂.edge₀₂.map q)) (homEquiv (horn₂₂.edge₁₂.map q))] :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ nerve C, square.cospan σ = q ∧ IsPullbackSquare σ := by
  have sq := IsPullback.of_hasPullback (homEquiv (horn₂₂.edge₀₂.map q))
    (homEquiv (horn₂₂.edge₁₂.map q))
  obtain ⟨w, hw⟩ := nerveEquiv.surjective (pullback (homEquiv (horn₂₂.edge₀₂.map q))
    (homEquiv (horn₂₂.edge₁₂.map q)))
  have sq' := sq.of_iso (eqToIso hw.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (fst' := eqToHom hw ≫ pullback.fst _ _) (snd' := eqToHom hw ≫ pullback.snd _ _)
    (f' := homEquiv (horn₂₂.edge₀₂.map q)) (g' := homEquiv (horn₂₂.edge₁₂.map q))
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨d, h₀, h₁⟩ := exists_cone_horn₂₂ (p := q)
    (homEquiv.symm (eqToHom hw ≫ pullback.fst _ _))
    (homEquiv.symm (eqToHom hw ≫ pullback.snd _ _)) (by
      simp only [Equiv.apply_symm_apply]
      exact sq'.w)
  refine exists_isPullbackSquare_of_isLimit ((isLimit_horn₂₂_iff d).2
    ((isPullback_homEquiv_congr h₀ h₁ rfl rfl).2 ?_))
  simp only [Equiv.apply_symm_apply]
  exact sq'

/-- **Geometric setups on the nerve of a category.** The edges of the nerve of `C` whose morphism
lies in `E` form a geometric setup on the quasicategory `nerve C` exactly when `E` is a geometric
setup on the category `C`. -/
theorem isGeometricSetup_iff :
    SSet.IsGeometricSetup (nerve C) {s : (nerve C) _⦋1⦌ | E s.hom} ↔ E.IsGeometricSetup := by
  refine ⟨fun H ↦
    { isMultiplicative_of_isGeometricSetup H, isStableUnderBaseChange_of_isGeometricSetup H,
      hasPullbacks_of_isGeometricSetup H with
      diagonal_mem := fun _ _ f _ hf ↦ diagonal_mem_of_isGeometricSetup H f hf }, fun _ ↦ ?_⟩
  exact
  { mem_of_isEquivalence e he := (edge_mem_iff e).2 (by
      have : IsIso (homEquiv e) := (isEquivalence_edgeMk_iff _).1
        ((Edge.isEquivalence_iff_of_edge_eq (edge_eq e)).1 he)
      exact E.of_isIso _)
    mem_of_compStruct s hf hg := (edge_mem_iff _).2
      (homEquiv_comp s ▸ E.comp_mem _ _ ((edge_mem_iff _).1 hf) ((edge_mem_iff _).1 hg))
    exists_isPullbackSquare q hq := by
      rw [← edge₁₂_map_edge, edge_mem_iff] at hq
      have := MorphismProperty.HasPullbacks.hasPullback
        (homEquiv (horn₂₂.edge₀₂.map q)) hq
      have := hasPullback_symmetry (homEquiv (horn₂₂.edge₁₂.map q)) (homEquiv (horn₂₂.edge₀₂.map q))
      exact exists_isPullbackSquare_of_hasPullback
    mem_of_isPullbackSquare hσ h := (edge_mem_iff _).2
      (E.of_isPullback ((isPullbackSquare_iff _).1 hσ).flip ((edge_mem_iff _).1 h))
    diagonal_mem {f} hf {c} hc η := by
      have hF : (horn₂₂.edge₀₂.map (square.cospan (square.diagonal
          (SSet.yonedaEquiv.symm f)))).edge = f := by
        rw [edge₀₂_map_cospan_edge, square.edgeSnd_diagonal_one_edge, Equiv.apply_symm_apply]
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
