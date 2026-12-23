/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Pasting
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Square
import all TauCeti.AlgebraicTopology.Quasicategory.Stable.Suspension
import TauCeti.AlgebraicTopology.Quasicategory.Limit.CompatibleHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.Limit.HomotopyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TwoPoints

/-!
# Natural transformations of cofibre squares

This file studies natural transformations between squares in a quasicategory, that is, homotopies
`SSet.Homotopy τ τ'` of maps `Δ[1] ⊗ Δ[1] ⟶ C`, through the classes of their components in the
homotopy category.

The suspension of a stable quasicategory is defined on its homotopy category, with functoriality
given by compatible morphisms of cones and cocones. The main result compares it with natural
transformations: a natural transformation between pushout squares with zero corners has as its
component at `(1, 1)` the suspension of its component at `(0, 0)`. The proof replaces the given
transformation by one which comes from compatible morphisms and has the same component at `(1, 1)`.
Since the squares are also pullback squares, the two transformations have the same component at
`(0, 0)`.

## Main results

* `SSet.IsPullbackSquare.homMk_vertexComponent_eq`: a natural transformation to a pullback square
  is determined by its component at `(1, 1)` if the corners of its source are initial.
* `SSet.IsPushoutSquare.exists_homotopy_isIso`: two pushout squares on the same edge are
  isomorphic by a transformation which is the identity on the edge.
* `SSet.HomotopyCategory.suspension_map_comp_suspensionIsoOfIsPushoutSquare_hom`: the suspension
  is natural in pushout squares.
* `SSet.IsCofiberSquare.exists_homotopy`: a natural transformation of edges extends to cofibre
  squares.
* `SSet.IsCofiberSquare.suspension_map_comp_suspensionIsoOfAdjacentCofiberSquares_hom`: the
  identification of the second cofibre with the suspension is natural.

## References

* J. Lurie, *Higher Algebra*, §1.1.2, Lemma 1.1.2.9 and the proof of Theorem 1.1.2.14.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory square

variable {C : SSet.{u}}

namespace square

/-- The vertices of the base of the cone `Δ[0] ⋆ Λ[2, 2]` are the points `(1, 0)`, `(0, 1)` and
`(1, 1)` of the square. -/
private lemma inr_comp_coneIso_hom_app_vertex (w : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    (join.inr _ _ ≫ coneIso.hom).app _ w = ![point 1 0, point 0 1, point 1 1] (w.val 0) := by
  have h₁ (a : Fin 2) : (join.inr _ _ ≫ coneIso.hom).app _ ((horn.ι 2 1 (by decide)).app _
      (stdSimplex.obj₀Equiv.symm a)) = point.{u} 1 a := by
    rw [← NatTrans.comp_app_apply, ι_one_comp_inr_comp_coneIso_hom, lift_const_id_app_vertex]
  have h₀ (a : Fin 2) : (join.inr _ _ ≫ coneIso.hom).app _ ((horn.ι 2 0 (by decide)).app _
      (stdSimplex.obj₀Equiv.symm a)) = point.{u} a 1 := by
    rw [← NatTrans.comp_app_apply, ι_zero_comp_inr_comp_coneIso_hom, lift_id_const_app_vertex]
  have hw (i : Fin 3) (z : (Λ[2, 2] : SSet.{u}) _⦋0⦌) (hz : z.val 0 = i) (hi : w.val 0 = i) :
      w = z := by
    apply Subtype.ext
    ext j
    obtain rfl := Fin.fin_one_eq_zero j
    exact congrArg Fin.val (hi.trans hz.symm)
  generalize hi : w.val 0 = i
  fin_cases i
  · exact (congrArg _ (hw 0 _ (by rfl) hi)).trans (h₁ 0)
  · exact (congrArg _ (hw 1 _ (by rfl) hi)).trans (h₀ 0)
  · exact (congrArg _ (hw 2 _ (by rfl) hi)).trans (h₁ 1)

end square

/-- **A natural transformation to a pullback square is determined by its component at `(1, 1)`**
when the vertices `(1, 0)` and `(0, 1)` of its source are initial. -/
theorem IsPullbackSquare.homMk_vertexComponent_eq [Quasicategory C] {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}
    (hτ' : IsPullbackSquare τ') (h₁₀ : C.IsInitialVertex (vertex τ 1 0))
    (h₀₁ : C.IsInitialVertex (vertex τ 0 1)) {H H' : Homotopy τ τ'}
    (h : homMk (H.vertexComponent 1 1) = homMk (H'.vertexComponent 1 1)) (a b : Fin 2) :
    homMk (H.vertexComponent a b) = homMk (H'.vertexComponent a b) := by
  let v : (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
    (horn.ι 2 1 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)
  have hv : (join.inr _ _ ≫ coneIso.hom).app _ v = point 1 1 := inr_comp_coneIso_hom_app_vertex v
  have hpre : ((H.precomp coneIso.hom).precomp (join.inr _ _)).toHom =
      ((H'.precomp coneIso.hom).precomp (join.inr _ _)).toHom := by
    refine Homotopy.toHom_eq_of_homMk_component_eq v (fun n σ hσ ↦ ?_) ?_
    · let w := (Λ[2, 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ
      have hw : (join.inr _ _ ≫ coneIso.hom ≫ τ).app _ w =
          τ.app _ (![point 1 0, point 0 1, point 1 1] (w.val 0)) := by
        rw [← Category.assoc, NatTrans.comp_app_apply, inr_comp_coneIso_hom_app_vertex]
      refine hw ▸ ?_
      -- A simplex starting at the terminal vertex of the cospan is degenerate at that vertex.
      have h₂ : w.val 0 ≠ 2 := fun h₂ ↦ hσ (Subtype.ext (stdSimplex.ext _ _ fun j ↦
        le_antisymm (Fin.le_last _)
          (h₂.ge.trans (stdSimplex.monotone_apply σ.val (Fin.zero_le j)))))
      generalize w.val 0 = i at h₂
      fin_cases i
      · exact (app_point τ 1 0).symm ▸ h₁₀
      · exact (app_point τ 0 1).symm ▸ h₀₁
      · exact absurd rfl h₂
    · refine (Homotopy.homMk_component_precomp_eq_iff _ _ _ rfl).2
        ((Homotopy.homMk_component_precomp_eq_iff _ _ _ ?_).2
          ((Homotopy.homMk_vertexComponent_eq_iff _ _ _ _).1 h))
      rw [← NatTrans.comp_app_apply, hv]
  have key := slice.IsLimit.toHom_eq_of_precomp_inr ((isPullbackSquare_iff τ').1 hτ')
    (objEquiv_cone τ') hpre
  refine (Homotopy.homMk_vertexComponent_eq_iff _ _ _ _).2
    ((Homotopy.homMk_component_precomp_eq_iff _ _ _ ?_).1
      ((Homotopy.homMk_component_eq_iff _ _ (coneIso.inv.app _ (point a b))).2 (by rw [key])))
  rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, ConcreteCategory.id_apply]

/-! ### Natural transformations and the suspension -/

/-- The square as the cocone `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]` under its span. -/
private noncomputable abbrev underIso :
    join (join Δ[0] ∂Δ[1]) Δ[0] ≅ (Δ[1] ⊗ Δ[1] : SSet.{u}) :=
  { hom := join.map spanIso.hom (𝟙 _)
    inv := join.map spanIso.inv (𝟙 _)
    hom_inv_id := by simp [← join.map_comp]
    inv_hom_id := by simp [← join.map_comp] } ≪≫ coconeIso

private lemma inl_comp_inl_comp_underIso_hom : (join.inl _ _ ≫ join.inl _ _) ≫ underIso.hom =
    lift (stdSimplex.δ 1) (stdSimplex.{u}.δ 1) := by
  have h := join.inl _ _ ≫= join.inl _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inl_inl_associator_hom_assoc, join.inl_map_assoc, Category.id_comp,
    inl_comp_coneIso_hom] at h
  simpa using h

private lemma ι_one_comp_inr_comp_inl_comp_underIso_hom :
    (boundary.ι 1 ≫ join.inr _ _ ≫ join.inl _ _) ≫ underIso.hom =
      lift (stdSimplex.δ 0) (stdSimplex.{u}.δ 1) := by
  have h := boundary.ι 1 ≫= inr_comp_spanIso_hom_comp_inl_comp_coconeIso_hom.{u}
  rw [boundary.ι_one_comp_descOne, Equiv.symm_apply_apply] at h
  simpa using h

/-- Compatible morphisms `φ` of the spans and `ψ` of the cospans of two squares with the same
corners are given by a natural transformation of the squares. -/
private lemma exists_homotopy_of_compatible {p : (∂Δ[1] : SSet.{u}) ⟶ C}
    {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C} (h : corners τ = p) (h' : corners τ' = p)
    {φ : mk (toSlice h) ⟶ mk (toSlice h')}
    {ψ : mk ((slice.under.π _).app _ (toUnder h)) ⟶ mk ((slice.under.π _).app _ (toUnder h'))}
    (hc : slice.under.Compatible (toUnder h) (toUnder h') φ ψ) :
    ∃ H : Homotopy τ τ',
      (H.vertexComponent 1 0).edge = (Edge.id (vertex τ 1 0)).edge ∧
      homMk (H.vertexComponent 0 0) = eqToHom (congrArg mk (π_toSlice h).symm) ≫
        (mapHomotopyCategory (slice.π p)).map φ ≫ eqToHom (congrArg mk (π_toSlice h')) ∧
      homMk (H.vertexComponent 1 1) = eqToHom (congrArg mk (π_toUnder h).symm) ≫
        (mapHomotopyCategory (coslice.π p)).map ψ ≫ eqToHom (congrArg mk (π_toUnder h')) := by
  obtain ⟨f, ε, G, rfl, rfl, h₀, hp, h₁⟩ := hc.exists_homotopy
  let H : Homotopy τ τ' := .mk' (underIso.inv ▷ _ ≫ G.h)
    (by rw [ι₀_comp_assoc, G.h₀, objEquiv_toUnder]; exact underIso.inv_hom_id_assoc τ)
    (by rw [ι₁_comp_assoc, G.h₁, objEquiv_toUnder]; exact underIso.inv_hom_id_assoc τ')
  have hG : underIso.hom ▷ _ ≫ H.h = G.h := by
    rw [Homotopy.mk'_h, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  have key₀ : (H.component (point 0 0)).edge = (f.map (slice.π p)).edge := by
    rw [← yonedaEquiv_lift_δ_rev]
    refine H.component_edge_of_whiskerRight_comp _
      ((congrArg (· ▷ _ ≫ H.h) inl_comp_inl_comp_underIso_hom.symm).trans ?_)
    rw [comp_whiskerRight, Category.assoc, hG, h₀]
  have key₁ : (H.component (point 1 1)).edge = (ε.map (coslice.π p)).edge := by
    rw [← yonedaEquiv_lift_δ_rev]
    refine H.component_edge_of_whiskerRight_comp _ ((congrArg (· ▷ _ ≫ H.h)
      (by simp : join.inr _ _ ≫ underIso.hom = _).symm).trans ?_)
    rw [comp_whiskerRight, Category.assoc, hG, h₁]
  have key : (H.component (point 1 0)).edge = (Edge.id (vertex τ 1 0)).edge := by
    rw [← yonedaEquiv_lift_δ_rev]
    refine H.component_edge_of_whiskerRight_comp _
      ((congrArg (· ▷ _ ≫ H.h) ι_one_comp_inr_comp_inl_comp_underIso_hom.symm).trans ?_)
    have hp' : boundary.ι 1 ≫ p = const (vertex τ 1 0) := by
      rw [← h, corners_def, boundary.ι_one_comp_descOne, yonedaEquiv_symm_zero]
    rw [comp_whiskerRight, Category.assoc, hG, comp_whiskerRight, Category.assoc, hp,
      whiskerRight_fst_assoc, hp', Edge.id_edge, σ_zero_eq_yonedaEquiv_const,
      Equiv.symm_apply_apply, comp_const, comp_const]
  refine ⟨H, (H.vertexComponent_edge 1 0).trans key, ?_, ?_⟩
  · simpa using congr_eqToHom_comp_homMk_comp_eqToHom (H.vertexComponent 0 0) (f.map (slice.π p))
      ((H.vertexComponent_edge 0 0).trans key₀) rfl rfl (congrArg _ (π_toSlice h).symm)
      (congrArg _ (π_toSlice h'))
  · simpa using congr_eqToHom_comp_homMk_comp_eqToHom (H.vertexComponent 1 1) (ε.map (coslice.π p))
      ((H.vertexComponent_edge 1 1).trans key₁) rfl rfl (congrArg _ (π_toUnder h).symm)
      (congrArg _ (π_toUnder h'))

/-- An edge with a degenerate underlying `1`-simplex has the class of an identity. -/
private lemma homMk_eq_eqToHom {a b : C _⦋0⦌} {e : C.Edge a b} (h : a = b)
    (he : e.edge = (Edge.id a).edge) : homMk e = eqToHom (congrArg mk h) := by
  subst h
  rw [Edge.ext he, homMk_id, eqToHom_refl]

/-- Vertices with the same image under a trivial fibration `q` of quasicategories are joined by an
equivalence over the degenerate edge. -/
private lemma exists_edge_map_edge_eq_id {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {q : X ⟶ Y} (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) {a b : X _⦋0⦌}
    (h : q.app _ a = q.app _ b) :
    ∃ e : X.Edge a b, (e.map q).edge = (Edge.id (q.app _ a)).edge ∧ IsIso (homMk e) := by
  obtain ⟨e, he⟩ := exists_edge_map_eq_of_rlp_monomorphisms hq ((Edge.id (q.app _ a)).ofEq rfl h)
  have he' : (e.map q).edge = (Edge.id (q.app _ a)).edge := congrArg Edge.edge he
  have : (mapHomotopyCategory q).IsEquivalence :=
    (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨X, ‹_›⟩) (Y := ⟨Y, ‹_›⟩)
      (p := ObjectProperty.homMk q) hq).isEquivalence_mapHomotopyCategory
  have hi : IsIso ((mapHomotopyCategory q).map (homMk e)) := by
    rw [mapHomotopyCategory_map_homMk, homMk_eq_eqToHom h he']
    exact (eqToIso (congrArg mk h)).isIso_hom
  exact ⟨e, he', isIso_of_reflects_iso _ (mapHomotopyCategory q)⟩

/-- The spans of two squares with the same edge from `(0, 0)` to `(1, 0)` and the same terminal
vertex `(0, 1)` are joined by an equivalence of cones over the degenerate edge at the cone
point. -/
private lemma exists_edge_toSlice {y o : C _⦋0⦌} [Quasicategory C] (ho : C.IsTerminalVertex o)
    {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C} (h : corners τ = boundary.descOne y o)
    (h' : corners τ' = boundary.descOne y o) (he : (edgeFst τ 0).edge = (edgeFst τ' 0).edge) :
    ∃ e : (slice _).Edge (toSlice h) (toSlice h'),
      (e.map (slice.π _)).edge = (Edge.id (vertex τ 0 0)).edge ∧ IsIso (homMk e) := by
  have w : boundary.ι 1 ≫ boundary.descOne y o ≫ 𝟙 C = yonedaEquiv.symm y := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  have hl : (slice.leg (toSlice h) (yonedaEquiv (boundary.ι 1))).edge =
      (slice.leg (toSlice h') (yonedaEquiv (boundary.ι 1))).edge :=
    (leg_toSlice_ι_one h).trans (he.trans (leg_toSlice_ι_one h').symm)
  have h₁ := slice.map_id_comp_objEquiv (toSlice h) (yonedaEquiv (boundary.ι 1))
  have h₂ := slice.map_id_comp_objEquiv (toSlice h') (yonedaEquiv (boundary.ι 1))
  rw [Equiv.symm_apply_apply] at h₁ h₂
  have key : (slice.map _ _ w).app _ (toSlice h) = (slice.map _ _ w).app _ (toSlice h') := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, Category.comp_id, Category.comp_id]
    exact h₁.trans ((by rw [hl] : _ = _).trans h₂.symm)
  obtain ⟨e, he, hi⟩ := exists_edge_map_edge_eq_id (slice.rlp_map_ι_one_descOne y ho) key
  refine ⟨e, ?_, hi⟩
  have hπ {n} (t : (slice (boundary.descOne y o)).obj n) : (slice.π (yonedaEquiv.symm y)).app _
      ((slice.map _ _ w).app _ t) = (slice.π (boundary.descOne y o)).app _ t := by
    rw [← NatTrans.comp_app_apply, slice.map_π, Category.comp_id]
  have h₃ := congrArg ((slice.π (yonedaEquiv.symm y)).app _) he
  rw [Edge.map_edge, hπ, ← Edge.map_edge, ← Edge.map_edge, Edge.map_id, hπ] at h₃
  rw [h₃, π_toSlice]

/-- **Two pushout squares on one edge are isomorphic**: for pushout squares with the same edge from
`(0, 0)` to `(1, 0)` and the same terminal vertex `(0, 1)`, there is a natural transformation which
is the identity on the edge and whose component at `(1, 1)` is invertible in the homotopy
category. -/
theorem IsPushoutSquare.exists_homotopy_isIso [Quasicategory C] {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}
    (hτ : IsPushoutSquare τ) (hτ' : IsPushoutSquare τ')
    (he : (edgeFst τ 0).edge = (edgeFst τ' 0).edge) (hv : vertex τ 0 1 = vertex τ' 0 1)
    (ho : C.IsTerminalVertex (vertex τ 0 1)) :
    ∃ H : Homotopy τ τ', (∀ a h, homMk (H.vertexComponent a 0) = eqToHom (congrArg mk h)) ∧
      IsIso (homMk (H.vertexComponent 1 1)) := by
  have hy : vertex τ 1 0 = vertex τ' 1 0 := by
    rw [← (edgeFst τ 0).tgt_eq, he, (edgeFst τ' 0).tgt_eq]
  have h := corners_def τ
  have h' : corners τ' = boundary.descOne (vertex τ 1 0) (vertex τ 0 1) := by
    rw [hy, hv, corners_def]
  obtain ⟨e, he, hi⟩ := exists_edge_toSlice ho h h' he
  obtain ⟨H, h₁₀, h₀₀, h₁₁⟩ := exists_homotopy_of_compatible h h'
    (slice.under.compatible_isoOfIsInitialVertex_hom (asIso (homMk e))
      ((isInitialVertex_toUnder_iff h).2 hτ) ((isInitialVertex_toUnder_iff h').2 hτ'))
  refine ⟨H, fun a hv ↦ ?_, ?_⟩
  · fin_cases a
    · refine h₀₀.trans ?_
      simpa using congr_eqToHom_comp_homMk_comp_eqToHom (e.map (slice.π _))
        (Edge.id (vertex τ 0 0)) he (congrArg mk (π_toSlice h).symm) (congrArg mk (π_toSlice h'))
        rfl (congrArg mk hv)
    · exact homMk_eq_eqToHom hv h₁₀
  · rw [h₁₁]
    exact IsIso.comp_isIso' (eqToIso (congrArg mk (π_toUnder h).symm)).isIso_hom
      (IsIso.comp_isIso' (Functor.map_isIso _ _) (eqToIso (congrArg mk (π_toUnder h'))).isIso_hom)

section

variable {D E : Type*} [Category D] [Category E]

private lemma eqToHom_conj_conj {X Y X₀ Y₀ : D} (hX : X = X₀) (hY : Y = Y₀) (g : X ⟶ Y) :
    eqToHom hX ≫ (eqToHom hX.symm ≫ g ≫ eqToHom hY) ≫ eqToHom hY.symm = g := by
  subst hX hY
  simp

private lemma map_conj_comp_conj (F : D ⥤ E) {X X' X₀ X₀' : D} {Y Y' Y₀ Y₀' : E} (hX : X = X₀)
    (hX' : X₀' = X') (hY : Y₀ = Y) (hY' : Y₀' = Y') {f : X₀ ⟶ X₀'} {g : Y₀ ⟶ Y₀'}
    {i : F.obj X₀ ⟶ Y₀} {i' : F.obj X₀' ⟶ Y₀'} (h : F.map f ≫ i' = i ≫ g) :
    F.map (eqToHom hX ≫ f ≫ eqToHom hX') ≫
        eqToHom (congrArg F.obj hX'.symm) ≫ i' ≫ eqToHom hY' =
      (eqToHom (congrArg F.obj hX) ≫ i ≫ eqToHom hY) ≫
        eqToHom hY.symm ≫ g ≫ eqToHom hY' := by
  subst hX hX' hY hY'
  simpa using h

end

private lemma vertex_eq_of_corners {τ : Δ[1] ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌}
    (h : corners τ = boundary.descOne a b) : vertex τ 1 0 = a ∧ vertex τ 0 1 = b := by
  rw [corners_def] at h
  have h₁ := congr(boundary.ι 1 ≫ $h)
  have h₀ := congr(boundary.ι 0 ≫ $h)
  rw [boundary.ι_one_comp_descOne, boundary.ι_one_comp_descOne] at h₁
  rw [boundary.ι_zero_comp_descOne, boundary.ι_zero_comp_descOne] at h₀
  exact ⟨yonedaEquiv.symm.injective h₁, yonedaEquiv.symm.injective h₀⟩

namespace HomotopyCategory

variable [Quasicategory C] [IsStable C] {o : C _⦋0⦌} (ho : C.IsZeroVertex o)

/-- **The suspension is natural in squares**: for a natural transformation `H` between pushout
squares with both corners `o`, the suspension of the class of its component at `(0, 0)` is the
class of its component at `(1, 1)`. The components of `H` at the two corners are arbitrary. -/
@[reassoc]
theorem suspension_map_comp_suspensionIsoOfIsPushoutSquare_hom {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : corners τ = boundary.descOne o o) (h' : corners τ' = boundary.descOne o o)
    (hτ : IsPushoutSquare τ) (hτ' : IsPushoutSquare τ') (H : Homotopy τ τ') :
    (suspension ho).map (homMk (H.vertexComponent 0 0)) ≫
        (suspensionIsoOfIsPushoutSquare ho h' hτ').hom =
      (suspensionIsoOfIsPushoutSquare ho h hτ).hom ≫ homMk (H.vertexComponent 1 1) := by
  have := isEquivalence_mapHomotopyCategory_coslice_π ho.isInitialVertex ho.isInitialVertex
  have hp' := (IsStable.isPullbackSquare_iff_isPushoutSquare τ').2 hτ'
  -- Lift the component at `(1, 1)` to the cocones under the pair `o`, `o`, and choose a compatible
  -- morphism of cones.
  obtain ⟨ψ, hψ⟩ := (mapHomotopyCategory (coslice.π (boundary.descOne o o))).map_surjective
    (X := mk ((slice.under.π _).app _ (toUnder h))) (Y := mk ((slice.under.π _).app _ (toUnder h')))
    (eqToHom (congrArg mk (π_toUnder h)) ≫ homMk (H.vertexComponent 1 1) ≫
      eqToHom (congrArg mk (π_toUnder h').symm))
  obtain ⟨φ, hφ⟩ := slice.under.exists_compatible_left
    (e := toUnder h) ((isTerminalVertex_toOver_toUnder_iff h').2 hp') ψ
  obtain ⟨H', -, h₀, h₁⟩ := exists_homotopy_of_compatible h h' hφ
  have h₁' : homMk (H'.vertexComponent 1 1) = homMk (H.vertexComponent 1 1) := by
    rw [h₁, hψ]
    exact eqToHom_conj_conj _ _ _
  obtain ⟨hv₁, hv₀⟩ := vertex_eq_of_corners h
  have h₀' := hp'.homMk_vertexComponent_eq (hv₁ ▸ ho.isInitialVertex) (hv₀ ▸ ho.isInitialVertex)
    h₁' 0 0
  rw [← h₀', ← h₁', h₀, h₁]
  exact map_conj_comp_conj _ (congrArg _ (π_toSlice h).symm) (congrArg _ (π_toSlice h'))
    (congrArg _ (π_toUnder h)) (congrArg _ (π_toUnder h'))
    (suspension_map_comp_suspensionObjIso_hom ho ((isInitialVertex_toUnder_iff h).2 hτ)
      ((isInitialVertex_toUnder_iff h').2 hτ') hφ)

end HomotopyCategory

/-! ### Natural transformations of cofibre squares -/

namespace IsCofiberSquare

variable {x y x' y' o : C _⦋0⦌} {f : C.Edge x y} {f' : C.Edge x' y'} {σ σ' : Δ[1] ⊗ Δ[1] ⟶ C}

/-- **Natural transformations of edges extend to cofibre squares**: a natural transformation `K`
from `f` to `f'` extends to a natural transformation from a cofibre square of `f` to any square, for
instance a cofibre square, on `f'` with the same zero vertex `o`. The component of the extension at
`o` is the degenerate edge. -/
theorem exists_homotopy [Quasicategory C] (hs : IsCofiberSquare f σ)
    (hf' : (edgeFst σ' 0).edge = f'.edge) (h₀ : vertex σ 0 1 = o) (h₀' : vertex σ' 0 1 = o)
    (K : Homotopy (yonedaEquiv.symm f.edge) (yonedaEquiv.symm f'.edge)) :
    ∃ H : Homotopy σ σ', lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ H.h = K.h ∧
      (H.vertexComponent 0 1).edge = (Edge.id o).edge := by
  have he {x y : C _⦋0⦌} {f : C.Edge x y} {σ : Δ[1] ⊗ Δ[1] ⟶ C}
      (hf : (edgeFst σ 0).edge = f.edge) :
      yonedaEquiv.symm f.edge = lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ := by
    rw [← hf, edgeFst_edge, Equiv.symm_apply_apply]
  have he' (σ : Δ[1] ⊗ Δ[1] ⟶ C) : yonedaEquiv.symm (edgeSnd σ 0).edge =
      lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ := by
    rw [edgeSnd_edge, Equiv.symm_apply_apply]
  let K' : Homotopy (lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ)
      (lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ') :=
    .mk' K.h (K.h₀.trans (he hs.edgeFst_zero_edge)) (K.h₁.trans (he hf'))
  let a : C.Edge (vertex σ 0 0) (vertex σ' 0 0) :=
    (K'.component (stdSimplex.obj₀Equiv.symm 0)).ofEq
      (by rw [NatTrans.comp_app_apply, lift_id_const_app_vertex, app_point])
      (by rw [NatTrans.comp_app_apply, lift_id_const_app_vertex, app_point])
  let b : C.Edge (vertex σ 0 1) (vertex σ' 0 1) := (Edge.id o).ofEq h₀.symm h₀'.symm
  -- The square formed with the edges to `o` commutes, since `o` is terminal.
  obtain ⟨L, hL₀, hL₁⟩ := Edge.exists_homotopy (f := edgeSnd σ 0) (f' := edgeSnd σ' 0) (a := a)
    (b := b) ((h₀'.trans h₀.symm ▸ hs.isZeroVertex).isTerminalVertex.isTerminalMk.hom_ext _ _)
  let L' : Homotopy (lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ)
      (lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ') :=
    .mk' L.h (L.h₀.trans (he' σ)) (L.h₁.trans (he' σ'))
  obtain ⟨H, hH, hH'⟩ := hs.isPushoutSquare.exists_homotopy K' L' (by
    refine (K'.whiskerRight_comp_h (stdSimplex.δ 1)).trans (Eq.trans ?_ hL₀.symm)
    rw [show yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) = _ from yonedaEquiv_δ_rev 0]
    rfl)
  refine ⟨H, hH, (H.vertexComponent_edge 0 1).trans ?_⟩
  rw [H.component_edge_eq_of_whiskerRight_comp L' _ hH' (lift_const_id_app_vertex 0 1),
    ← yonedaEquiv_δ_rev]
  exact L'.component_edge_of_whiskerRight_comp _ hL₁

variable [Quasicategory C] [IsStable C] {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}

/-- The three squares of a rectangle share their extreme points. -/
private lemma rectangle_face_app_point :
    (rectangle.face.{u} 1).app _ (point 0 0) = (rectangle.face 2).app _ (point 0 0) ∧
      (rectangle.face.{u} 1).app _ (point 1 1) = (rectangle.face 0).app _ (point 1 1) := by
  have h (a b : Fin 2) (i : Fin 3) : (rectangle.face.{u} i).app _ (point a b) =
      yonedaEquiv (lift (stdSimplex.δ a.rev ≫ stdSimplex.δ i) (stdSimplex.δ b.rev)) := by
    rw [← yonedaEquiv_lift_δ_rev, ← yonedaEquiv_comp, rectangle.face_def, lift_map,
      Category.comp_id]
  refine ⟨?_, ?_⟩ <;> rw [h, h] <;> congr 2
  exact (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl).symm

omit [IsStable C] in
/-- Natural transformations `H` and `T` of the left squares and of the transposed right squares of
two rectangles, which agree on the common side, give a natural transformation of the outer
squares. -/
private lemma exists_homotopy_outer {p p' : Δ[2] ⊗ Δ[1] ⟶ C} (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) (hp₁' : rectangle.face 2 ≫ p' = σ')
    (hp₂' : rectangle.face 0 ≫ p' = (β_ _ _).hom ≫ τ') (H : Homotopy σ σ') (T : Homotopy τ τ')
    (h : lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ T.h =
      lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ▷ Δ[1] ≫ H.h) :
    ∃ O : Homotopy (rectangle.face 1 ≫ p) (rectangle.face 1 ≫ p'),
      (O.vertexComponent 0 0).edge = (H.vertexComponent 0 0).edge ∧
        (O.vertexComponent 1 1).edge = (T.vertexComponent 1 1).edge := by
  let H₂ : Homotopy (rectangle.face 2 ≫ p) (rectangle.face 2 ≫ p') :=
    .mk' H.h (H.h₀.trans hp₁.symm) (H.h₁.trans hp₁'.symm)
  let H₀ : Homotopy (rectangle.face 0 ≫ p) (rectangle.face 0 ≫ p') :=
    .mk' (T.precomp (β_ _ _).hom).h ((T.precomp _).h₀.trans hp₂.symm)
      ((T.precomp _).h₁.trans hp₂'.symm)
  have hc : stdSimplex.δ 0 ▷ Δ[1] ▷ Δ[1] ≫ H₂.h = stdSimplex.δ 1 ▷ Δ[1] ▷ Δ[1] ≫ H₀.h := by
    have d₀ : stdSimplex.δ 0 ▷ Δ[1] =
        snd _ _ ≫ lift (const (stdSimplex.const.{u} 1 1 _)) (𝟙 Δ[1]) :=
      (tensorHom_id _ _).symm.trans (δ_rev_tensorHom_id 1)
    have d₁ : stdSimplex.δ 1 ▷ Δ[1] ≫ (β_ _ _).hom =
        snd _ _ ≫ lift (𝟙 Δ[1]) (const (stdSimplex.const.{u} 1 0 _)) := by
      rw [← lift_braiding_hom, ← Category.assoc]
      exact congrArg (· ≫ _) ((tensorHom_id _ _).symm.trans (δ_rev_tensorHom_id 0))
    rw [Homotopy.mk'_h, Homotopy.mk'_h, Homotopy.precomp_h, ← comp_whiskerRight_assoc, d₀, d₁,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, h]
  obtain ⟨R, hR₂, hR₀⟩ := rectangle.exists_homotopy H₂ H₀ hc
  let O := R.precomp (rectangle.face 1)
  refine ⟨O, ?_, ?_⟩
  · rw [O.vertexComponent_edge, H.vertexComponent_edge,
      ← R.component_edge_eq_of_whiskerRight_comp O _ (R.precomp_h _).symm rfl,
      R.component_edge_eq_of_whiskerRight_comp H₂ _ hR₂ rectangle_face_app_point.1.symm,
      Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h]
  · rw [O.vertexComponent_edge, T.vertexComponent_edge,
      ← R.component_edge_eq_of_whiskerRight_comp O _ (R.precomp_h _).symm rfl,
      R.component_edge_eq_of_whiskerRight_comp H₀ _ hR₀ rectangle_face_app_point.2.symm]
    exact (T.component_edge_eq_of_whiskerRight_comp H₀ (β_ _ _).hom (T.precomp_h _).symm
      (w := point 1 1) (by rw [point_def]; rfl)).symm

/-- **The comparison of the second cofibre with the suspension is natural.** Let `H` be a natural
transformation between cofibre squares of `f` and `f'`, and `T` a natural transformation between
cofibre squares of `hs.toCofiber` and `hs'.toCofiber`, which agree on these edges. Then the
suspension of the class of the component of `H` at `(0, 0)` corresponds to the class of the
component of `T` at `(1, 1)`. -/
@[reassoc]
theorem suspension_map_comp_suspensionIsoOfAdjacentCofiberSquares_hom (hs : IsCofiberSquare f σ)
    (hs' : IsCofiberSquare f' σ') (ht : IsCofiberSquare hs.toCofiber τ)
    (ht' : IsCofiberSquare hs'.toCofiber τ') (ho : C.IsZeroVertex o)
    (h₀ : vertex σ 0 1 = o) (h₁ : vertex τ 0 1 = o)
    (h₀' : vertex σ' 0 1 = o) (h₁' : vertex τ' 0 1 = o)
    (p p' : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) (hp₁' : rectangle.face 2 ≫ p' = σ')
    (hp₂' : rectangle.face 0 ≫ p' = (β_ _ _).hom ≫ τ') (H : Homotopy σ σ') (T : Homotopy τ τ')
    (h : lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ T.h =
      lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ▷ Δ[1] ≫ H.h) :
    (suspension ho).map (homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero
          hs'.vertex_zero_zero)) ≫
        (hs'.suspensionIsoOfAdjacentCofiberSquares ht' ho h₀' h₁' p' hp₁' hp₂').hom =
      (hs.suspensionIsoOfAdjacentCofiberSquares ht ho h₀ h₁ p hp₁ hp₂).hom ≫
        homMk (T.vertexComponent 1 1) := by
  obtain ⟨O, hO₀, hO₁⟩ := exists_homotopy_outer hp₁ hp₂ hp₁' hp₂' H T h
  have key := suspension_map_comp_suspensionIsoOfIsPushoutSquare_hom ho
    (rectangle.corners_face_one hp₁ hp₂ h₀ h₁) (rectangle.corners_face_one hp₁' hp₂' h₀' h₁')
    (hs.isPushoutSquare_outer ht hp₁ hp₂) (hs'.isPushoutSquare_outer ht' hp₁' hp₂') O
  have hx := hs.vertex_outer_zero_zero hp₁
  have hx' := hs'.vertex_outer_zero_zero hp₁'
  have hz := rectangle.vertex_face_one_one_one hp₂
  have hz' := rectangle.vertex_face_one_one_one hp₂'
  have e₀ : homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero hs'.vertex_zero_zero) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk (O.vertexComponent 0 0) ≫
        eqToHom (congrArg HomotopyCategory.mk hx') := by
    simpa using congr_eqToHom_comp_homMk_comp_eqToHom
      ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero hs'.vertex_zero_zero)
      (O.vertexComponent 0 0) hO₀.symm rfl rfl (congrArg HomotopyCategory.mk hx.symm)
      (congrArg HomotopyCategory.mk hx')
  have e₁ : homMk (T.vertexComponent 1 1) = eqToHom (congrArg HomotopyCategory.mk hz.symm) ≫
      homMk (O.vertexComponent 1 1) ≫ eqToHom (congrArg HomotopyCategory.mk hz') := by
    simpa using congr_eqToHom_comp_homMk_comp_eqToHom (T.vertexComponent 1 1)
      (O.vertexComponent 1 1) hO₁.symm rfl rfl (congrArg HomotopyCategory.mk hz.symm)
      (congrArg HomotopyCategory.mk hz')
  rw [e₀, e₁, suspensionIsoOfAdjacentCofiberSquares_def, suspensionIsoOfAdjacentCofiberSquares_def]
  exact map_conj_comp_conj _ (congrArg HomotopyCategory.mk hx.symm)
    (congrArg HomotopyCategory.mk hx') (congrArg HomotopyCategory.mk hz)
    (congrArg HomotopyCategory.mk hz') key

end IsCofiberSquare

end SSet
