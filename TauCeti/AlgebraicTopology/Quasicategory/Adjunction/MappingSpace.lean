/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Yoneda

/-!
# Adjunctions of quasicategories and mapping spaces

An adjunction `F ⊣ G` of quasicategories, with `F : C ⟶ D` and `G : D ⟶ C`, is an adjunction
`CategoryTheory.Bicategory.Adjunction F G` in the bicategory `SSet.QCat.bicategory`. We prove that
it induces weak homotopy equivalences of right mapping spaces: for vertices `c` of `C` and `d` of
`D`, the map `Hom^R_D(F c, d) ⟶ Hom^R_C(c, G d)` which applies `G` and then precomposes with an
edge representing the unit at `c` is a weak homotopy equivalence.

## Main results

* `SSet.QCat.exists_homotopy_app_eq_homMk`: a `2`-morphism of quasicategories is represented by a
  homotopy whose edges represent the components of the induced natural transformation of
  homotopy categories.
* `CategoryTheory.Bicategory.Adjunction.exists_homotopy_unit` and
  `CategoryTheory.Bicategory.Adjunction.exists_homotopy_counit`: the unit and the counit of an
  adjunction of quasicategories as homotopies.
* `CategoryTheory.Bicategory.Adjunction.isWeakHomotopyEquivalence_map_comp_precomp`: the map of
  right mapping spaces induced by an adjunction is a weak homotopy equivalence.

## Implementation notes

An inverse up to homotopy applies `F` and then postcomposes with the counit at `d`, realized as a
map of slice models `D_{/F (G d)} ⟶ D_{/d}` over `D`. The two composites are compared with the
identity in the homotopy category of Kan complexes: maps out of a slice model over the same map
are homotopic as soon as they agree at the cone vertex up to homotopy, and the unit and counit
homotopies lift along the right fibrations `C_{/G d} ⟶ C` and `D_{/d} ⟶ D`. The triangle
identities of the adjunction of homotopy categories then close the argument.

## References

* J. Lurie, *Higher Topos Theory*, §5.2.2, the definition of adjunctions by mapping spaces.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

namespace QCat

variable {X Y : QCat.{u}}

/-- **A `2`-morphism of quasicategories is represented by a homotopy.** For a `2`-morphism
`α : f ⟶ f'` of the bicategory of quasicategories there is a homotopy from `f` to `f'` whose edge
at each vertex `x` represents the component at `x` of the natural transformation of homotopy
categories induced by `α`. -/
lemma exists_homotopy_app_eq_homMk {f f' : X ⟶ Y} (α : f ⟶ f') :
    ∃ H : Homotopy f.hom f'.hom, ∀ x : X.obj _⦋0⦌,
      ∃ e : Edge (f.hom.app _ x) (f'.hom.app _ x),
        e.edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h) ∧
        (homotopyCategoryMap₂ α).toNatTrans.app (HomotopyCategory.mk x) =
          HomotopyCategory.homMk e := by
  have := Y.property
  obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective (X := (ihom X.obj).obj Y.obj)
    (eqToHom (homEquiv_eq_mk f).symm ≫ α.base ≫ eqToHom (homEquiv_eq_mk f'))
  have hα : α.base = (eqToHom (homEquiv_eq_mk f) ≫ HomotopyCategory.homMk e) ≫
      eqToHom (homEquiv_eq_mk f').symm :=
    (comp_eqToHom_iff _ _ _).1 ((eqToHom_comp_iff _ _ _).1 he.symm)
  refine ⟨ihomEdgeEquiv _ _ e, fun x ↦ ?_⟩
  let e' := (e.map (evalAt x Y.obj)).ofEq (evalAt_app_ihomObj₀Equiv_symm x f.hom)
    (evalAt_app_ihomObj₀Equiv_symm x f'.hom)
  have he' : e'.edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ (ihomEdgeEquiv _ _ e).h) := by
    rw [← ihomEdgeEquiv_symm_map_evalAt_edge, Equiv.symm_apply_apply]
    rfl
  refine ⟨e', he', ?_⟩
  rw [homotopyCategoryMap₂_toNatTrans, homotopyCategoryFunctor_map, hα]
  -- The quiver instances of the bicategory and of `Cat` differ syntactically.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [NatTrans.comp_app, eqToHom_app, Category.assoc]
  rw [ihomHoFunctor_map_homMk_app]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  refine (HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom _ e' ?_ _ _ rfl rfl).trans
    (by simp)
  have hc : (const x : (ihom X.obj).obj Y.obj ⟶ X.obj).app _ e.edge = X.obj.σ 0 x := by
    rw [const_app, SimplicialObject.σ, SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]
    rfl
  calc _ = ((ihom.ev X.obj).app Y.obj).app _ (X.obj.σ 0 x, e.edge) := rfl
    _ = ((ihom.ev X.obj).app Y.obj).app _
        ((const x : (ihom X.obj).obj Y.obj ⟶ X.obj).app _ e.edge, e.edge) := by rw [hc]
    _ = (lift (const x) (𝟙 _) ≫ (ihom.ev X.obj).app Y.obj).app _ e.edge := rfl
    _ = e'.edge := by rw [← evalAt_eq]; rfl

/-- The underlying simplicial set of an object of the category of quasicategories is a
quasicategory. -/
instance quasicategory_obj (X : QCat.{u}) : X.obj.Quasicategory :=
  X.property

end QCat

/-! ### Auxiliary constructions on slice models -/

namespace rightMappingSpace

open HomotopyCategory

variable {X X' : SSet.{u}} {y : X _⦋0⦌} {y' : X' _⦋0⦌}

/-- The vertex of `Hom^R_X(y, y)` given by the identity edge is the cone vertex of `X_{/y}`. -/
private lemma toSliceModel_app_obj₀Equiv_symm_id (y : X _⦋0⦌) :
    (toSliceModel y y).app _ (obj₀Equiv.symm (Edge.id y)) = sliceModelVertex y := by
  refine Subtype.ext ((toSliceModel_app_val _).trans ?_)
  rw [obj₀Equiv_symm_apply_coe, Edge.id_edge, sliceModelVertex_val, SimplicialObject.σ,
    SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]
  rfl

/-- The image in `X_{/y}` of a vertex of `Hom^R_X(x, y)` lies over `x`. -/
private lemma sliceModelπ_app_toSliceModel_app {x : X _⦋0⦌}
    (s : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    (sliceModelπ X y).app _ ((toSliceModel x y).app _ s) = x := by
  rw [← NatTrans.comp_app_apply, toSliceModel_sliceModelπ, const_app,
    SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- A homotopy `T : a ⟶ b` of maps `X_{/y} ⟶ X'_{/y'}` lying over a homotopy `H : l ⟶ l'` gives
at the cone vertex an edge of `X'_{/y'}` lying over the component of `H` at `y`, so a factorization
of classes in the homotopy category. -/
private lemma homMk_eq_of_homotopy {l l' : X ⟶ X'} (H : Homotopy l l')
    {a b : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y'} (T : Homotopy a b)
    (hT : T.h ≫ sliceModelπ X' y' = sliceModelπ X y ▷ Δ[1] ≫ H.h)
    {s₀ : (X'.rightMappingSpace (l.app _ y) y' : SSet.{u}) _⦋0⦌}
    {s₁ : (X'.rightMappingSpace (l'.app _ y) y' : SSet.{u}) _⦋0⦌}
    (h₀ : (toSliceModel _ _).app _ s₀ = a.app _ (sliceModelVertex y))
    (h₁ : (toSliceModel _ _).app _ s₁ = b.app _ (sliceModelVertex y))
    (e : Edge (l.app _ y) (l'.app _ y))
    (he : e.edge = yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ H.h)) :
    homMk (obj₀Equiv s₀) = homMk e ≫ homMk (obj₀Equiv s₁) := by
  have t₀ : ι₀ ≫ T.h = a := T.h₀
  have t₁ : ι₁ ≫ T.h = b := T.h₁
  let E : Edge ((toSliceModel _ _).app _ s₀) ((toSliceModel _ _).app _ s₁) :=
    Edge.mk (T.h.app _ (verticalEdge (sliceModelVertex y)))
      (by rw [← δ_naturality_apply, δ_one_verticalEdge, ← NatTrans.comp_app_apply, t₀, h₀])
      (by rw [← δ_naturality_apply, δ_zero_verticalEdge, ← NatTrans.comp_app_apply, t₁, h₁])
  refine homMk_eq_homMk_comp_homMk E e ?_
  change (sliceModelπ X' y').app _ (T.h.app _ (verticalEdge (sliceModelVertex y))) = e.edge
  rw [he, yonedaEquiv_comp, yonedaEquiv_lift_const_id, ← NatTrans.comp_app_apply, hT,
    NatTrans.comp_app_apply, whiskerRight_app_verticalEdge, sliceModelπ_app_sliceModelVertex]

/-- Two maps `X_{/y} ⟶ X'_{/y'}` over the same map whose values at the cone vertex have the same
class in the homotopy category are homotopic over that map. -/
private lemma exists_homotopy_of_homMk_eq [X'.Quasicategory] {x' : X' _⦋0⦌}
    {u : (sliceModel X y : SSet.{u}) ⟶ X'} {a b : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y'}
    (ha : a ≫ sliceModelπ X' y' = u) (hb : b ≫ sliceModelπ X' y' = u)
    (hu : u.app _ (sliceModelVertex y) = x') {s₀ s₁ : (X'.rightMappingSpace x' y' : SSet.{u}) _⦋0⦌}
    (h₀ : (toSliceModel _ _).app _ s₀ = a.app _ (sliceModelVertex y))
    (h₁ : (toSliceModel _ _).app _ s₁ = b.app _ (sliceModelVertex y))
    (h : homMk (obj₀Equiv s₀) = homMk (obj₀Equiv s₁)) :
    ∃ H : Homotopy a b, H.h ≫ sliceModelπ X' y' = fst _ _ ≫ u := by
  obtain ⟨E, hE⟩ := exists_edge_toSliceModel_of_homMk_eq h
  exact sliceModel.exists_homotopy_of_edge (sliceModelπ X' y') ha hb (E.ofEq h₀ h₁)
    (hE.trans (by rw [hu]))

/-- **Postcomposition with an edge as a map of slices.** For an edge `ε : z ⟶ y` of a
quasicategory, there is a map `X_{/z} ⟶ X_{/y}` over `X` sending the identity of `z` to a vertex in
the class of `ε`. -/
private lemma exists_sliceModel_postcomp [X.Quasicategory] {z : X _⦋0⦌} (ε : Edge z y) :
    ∃ (κ : (sliceModel X z : SSet.{u}) ⟶ sliceModel X y)
      (s : (X.rightMappingSpace z y : SSet.{u}) _⦋0⦌),
      κ ≫ sliceModelπ X y = sliceModelπ X z ≫ 𝟙 X ∧
        (toSliceModel z y).app _ s = κ.app _ (sliceModelVertex z) ∧
        homMk (obj₀Equiv s) = homMk ε := by
  obtain ⟨κ, E, hκ, hE⟩ := sliceModel.exists_comp_eq_of_mem_fiber (sliceModelπ X y)
    (sliceModelπ X z) ((toSliceModel z y).app _ (obj₀Equiv.symm ε))
    (by rw [sliceModelπ_app_toSliceModel_app, sliceModelπ_app_sliceModelVertex])
  have hz : (sliceModelπ X y).app _ (κ.app _ (sliceModelVertex z)) = z := by
    rw [← NatTrans.comp_app_apply, hκ, sliceModelπ_app_sliceModelVertex]
  obtain ⟨s, hs⟩ := exists_toSliceModel_app_eq _ hz
  refine ⟨κ, s, by rw [hκ, Category.comp_id], hs, ?_⟩
  have := homMk_eq_homMk_comp_homMk (E.ofEq hs.symm rfl) (Edge.id z)
    (hE.trans (by rw [sliceModelπ_app_sliceModelVertex, Edge.id_edge]))
  rw [this, homMk_id, Category.id_comp, Equiv.apply_symm_apply]

/-- A homotopy of maps of slice models over maps of simplicial sets restricts to a homotopy of
the maps induced on right mapping spaces, after their inclusions into the slice model. -/
private noncomputable def homotopyFiberMap {l l' : X ⟶ X'}
    {a b : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y'}
    (ha : a ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l)
    (hb : b ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l') (T : Homotopy a b) (x : X _⦋0⦌) :
    Homotopy (fiberMap x a l ha ≫ toSliceModel _ _) (fiberMap x b l' hb ≫ toSliceModel _ _) :=
  Homotopy.mk' (toSliceModel x y ▷ Δ[1] ≫ T.h)
    (by rw [ι₀_comp_assoc, fiberMap_toSliceModel]; exact congrArg _ T.h₀)
    (by rw [ι₁_comp_assoc, fiberMap_toSliceModel]; exact congrArg _ T.h₁)

private lemma homotopyFiberMap_h {l l' : X ⟶ X'}
    {a b : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y'}
    (ha : a ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l)
    (hb : b ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l') (T : Homotopy a b) (x : X _⦋0⦌) :
    (homotopyFiberMap ha hb T x).h = toSliceModel x y ▷ Δ[1] ≫ T.h :=
  rfl

end rightMappingSpace

end SSet

/-! ### Adjunctions and mapping spaces -/

namespace CategoryTheory.Bicategory.Adjunction

open SSet SSet.QCat SSet.rightMappingSpace

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

/-- The unit of an adjunction of quasicategories is represented by a homotopy from the identity
to `F ≫ G`, whose edge at each vertex represents the component of the unit of the induced
adjunction of homotopy categories. -/
lemma exists_homotopy_unit :
    ∃ H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom), ∀ c : C.obj _⦋0⦌,
      ∃ e : Edge c (G.hom.app _ (F.hom.app _ c)),
        e.edge = SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ H.h) ∧
        adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = HomotopyCategory.homMk e := by
  obtain ⟨H, hH⟩ := exists_homotopy_app_eq_homMk adj.unit
  refine ⟨H, fun c ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := hH c
  refine ⟨e, he, ?_⟩
  rw [mapHomotopyCategory_unit, NatTrans.comp_app]
  -- The quiver instances of the bicategory and of `Cat` differ syntactically.
  have hq : (eqToHom (mapHomotopyCategory_comp F.hom G.hom)).app (HomotopyCategory.mk c) = 𝟙 _ := by
    rw [eqToHom_app]
    rfl
  erw [NatTrans.comp_app, he', eqToHom_app]
  exact (Category.id_comp _).trans
    ((congrArg (HomotopyCategory.homMk e ≫ ·) hq).trans (Category.comp_id _))

/-- The counit of an adjunction of quasicategories is represented by a homotopy from `G ≫ F` to
the identity, whose edge at each vertex represents the component of the counit of the induced
adjunction of homotopy categories. -/
lemma exists_homotopy_counit :
    ∃ H : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj), ∀ d : D.obj _⦋0⦌,
      ∃ e : Edge (F.hom.app _ (G.hom.app _ d)) d,
        e.edge = SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ H.h) ∧
        adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk d) = HomotopyCategory.homMk e := by
  obtain ⟨H, hH⟩ := exists_homotopy_app_eq_homMk adj.counit
  refine ⟨H, fun d ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := hH d
  refine ⟨e, he, ?_⟩
  rw [mapHomotopyCategory_counit, NatTrans.comp_app]
  -- The quiver instances of the bicategory and of `Cat` differ syntactically.
  have hq : (eqToHom (mapHomotopyCategory_id D.obj)).app (HomotopyCategory.mk d) = 𝟙 _ := by
    rw [eqToHom_app]
    rfl
  erw [NatTrans.comp_app, he', eqToHom_app]
  exact (Category.id_comp _).trans
    ((congrArg (HomotopyCategory.homMk e ≫ ·) hq).trans (Category.comp_id _))

/-- A right mapping space of a quasicategory, as a Kan complex. -/
private abbrev space {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) : SpacesΔ.{u} :=
  ⟨(X.rightMappingSpace x y : SSet.{u}), inferInstance⟩

/-- The class in the homotopy category of spaces of a map of right mapping spaces. -/
private noncomputable abbrev cls {X X' : SSet.{u}} [X.Quasicategory] [X'.Quasicategory]
    {x y : X _⦋0⦌} {x' y' : X' _⦋0⦌}
    (φ : (X.rightMappingSpace x y : SSet.{u}) ⟶ (X'.rightMappingSpace x' y' : SSet.{u})) :
    TauCeti.SimplicialHomotopyCategory.of (space x y) ⟶
      TauCeti.SimplicialHomotopyCategory.of (space x' y') :=
  SpacesΔ.homotopyClass φ

private lemma cls_eq {X X' : SSet.{u}} [X.Quasicategory] [X'.Quasicategory]
    {x y : X _⦋0⦌} {x' y' : X' _⦋0⦌}
    {φ ψ : (X.rightMappingSpace x y : SSet.{u}) ⟶ (X'.rightMappingSpace x' y' : SSet.{u})}
    (h : Nonempty (Homotopy φ ψ)) : cls φ = cls ψ :=
  SpacesΔ.homotopyClass_eq_iff.2 h

private lemma cls_comp {X X' X'' : SSet.{u}} [X.Quasicategory] [X'.Quasicategory]
    [X''.Quasicategory] {x y : X _⦋0⦌} {x' y' : X' _⦋0⦌} {x'' y'' : X'' _⦋0⦌}
    (φ : (X.rightMappingSpace x y : SSet.{u}) ⟶ (X'.rightMappingSpace x' y' : SSet.{u}))
    (ψ : (X'.rightMappingSpace x' y' : SSet.{u}) ⟶ (X''.rightMappingSpace x'' y'' : SSet.{u})) :
    cls (φ ≫ ψ) = cls φ ≫ cls ψ :=
  SpacesΔ.homotopyClass_comp (A := space x y) (B := space x' y') (C := space x'' y'') φ ψ

private lemma cls_id {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    cls (𝟙 (X.rightMappingSpace x y : SSet.{u})) = 𝟙 _ :=
  SpacesΔ.homotopyClass_id _

/-- The maps of right mapping spaces induced by `F`, by a map `κ` of slices over `D` and by `G`
compose to the map induced by the composite of the maps of slices. -/
private lemma fiberMap_comp_eq₁ (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj)
    (hm : (sliceModelMap (G.hom.app _ d) F.hom ≫ κ ≫ sliceModelMap d G.hom) ≫
      sliceModelπ C.obj (G.hom.app _ d) = sliceModelπ C.obj (G.hom.app _ d) ≫ F.hom ≫ G.hom) :
    rightMappingSpace.fiberMap c (sliceModelMap (G.hom.app _ d) F.hom ≫ κ ≫
        sliceModelMap d G.hom) (F.hom ≫ G.hom) hm =
      rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
        rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ ≫
          rightMappingSpace.map (F.hom.app _ c) d G.hom := by
  rw [← cancel_mono (toSliceModel _ _)]
  change _ = rightMappingSpace.map c _ F.hom ≫ rightMappingSpace.fiberMap _ κ (𝟙 D.obj) hκ ≫
    rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
      toSliceModel (G.hom.app _ (F.hom.app _ c)) (G.hom.app _ d)
  rw [map_toSliceModel, fiberMap_toSliceModel]
  rw [← map_toSliceModel_assoc, ← fiberMap_toSliceModel_assoc _ κ (𝟙 D.obj) hκ]
  rfl

/-- The maps of right mapping spaces induced by `G`, by `F` and by a map `κ` of slices over `D`
compose to the map induced by the composite of the maps of slices. -/
private lemma fiberMap_comp_eq₂ (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj)
    (hn : (sliceModelMap d G.hom ≫ sliceModelMap (G.hom.app _ d) F.hom ≫ κ) ≫
      sliceModelπ D.obj d = sliceModelπ D.obj d ≫ G.hom ≫ F.hom) :
    rightMappingSpace.fiberMap (F.hom.app _ c) (sliceModelMap d G.hom ≫
        sliceModelMap (G.hom.app _ d) F.hom ≫ κ) (G.hom ≫ F.hom) hn =
      rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
        rightMappingSpace.map (G.hom.app _ (F.hom.app _ c)) (G.hom.app _ d) F.hom ≫
          rightMappingSpace.fiberMap (F.hom.app _ (G.hom.app _ (F.hom.app _ c))) κ (𝟙 D.obj)
            hκ := by
  rw [← cancel_mono (toSliceModel _ _), fiberMap_toSliceModel, Category.assoc, Category.assoc]
  erw [fiberMap_toSliceModel]
  rw [map_toSliceModel_assoc, map_toSliceModel_assoc]

/-- The fibre stage of `comp_eq_id₁`. Let `T` be a homotopy, lying over a homotopy `Hη` from the
identity to `F ≫ G`, from a map `t` of slices `C_{/G d} ⟶ C_{/G d}` over `C` to the composite of
the maps of slices induced by `F`, `κ` and `G`, and let `Y` be a homotopy over `C` from `t` to the
identity. If `η` is homotopic to the component of `Hη` at `c`, then the composite of the maps
of right mapping spaces is the identity in the homotopy category of Kan complexes. -/
private lemma comp_eq_id₁_of_homotopy (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj)
    (η : Edge c (G.hom.app _ (F.hom.app _ c))) (Hη : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom))
    {t : (sliceModel C.obj (G.hom.app _ d) : SSet.{u}) ⟶ sliceModel C.obj (G.hom.app _ d)}
    (ht : t ≫ sliceModelπ C.obj (G.hom.app _ d) = sliceModelπ C.obj _ ≫ 𝟙 C.obj)
    (T : Homotopy t (sliceModelMap (G.hom.app _ d) F.hom ≫ κ ≫ sliceModelMap d G.hom))
    (hT : T.h ≫ sliceModelπ C.obj (G.hom.app _ d) = sliceModelπ C.obj _ ▷ Δ[1] ≫ Hη.h)
    (Y : Homotopy t (𝟙 _))
    (hY : Y.h ≫ sliceModelπ C.obj (G.hom.app _ d) = fst _ _ ≫ sliceModelπ C.obj _)
    (ηc : Edge c (G.hom.app _ (F.hom.app _ c)))
    (hηc : ηc.edge = SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ Hη.h))
    (hηc' : HomotopyCategory.homMk η = HomotopyCategory.homMk ηc) :
    cls (rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
        rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ) ≫
      cls (rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
        rightMappingSpace.precomp (G.hom.app _ d) η) = 𝟙 _ := by
  have hm : (sliceModelMap (G.hom.app _ d) F.hom ≫ κ ≫ sliceModelMap d G.hom) ≫
      sliceModelπ C.obj (G.hom.app _ d) = sliceModelπ C.obj (G.hom.app _ d) ≫ F.hom ≫ G.hom := by
    simp only [Category.assoc, sliceModelMap_sliceModelπ, reassoc_of% hκ,
      sliceModelMap_sliceModelπ_assoc]
  -- Restrict to the fibres over `c`.
  obtain ⟨R₁⟩ := nonempty_homotopy_of_toSliceModel
    (homotopyFiberMap ht (by rw [Category.id_comp, Category.comp_id]) Y c)
    (by rw [homotopyFiberMap_h, Category.assoc, hY, whiskerRight_fst_assoc,
      toSliceModel_sliceModelπ, comp_const]; rfl)
  obtain ⟨R₂⟩ := homotopy_precomp (e := ηc) (homotopyFiberMap ht hm T c)
    (by
      have hw : toSliceModel c (G.hom.app _ d) ▷ Δ[1] ≫ sliceModelπ C.obj (G.hom.app _ d) ▷ Δ[1] =
          snd _ Δ[1] ≫ lift (SSet.const c) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [homotopyFiberMap_h, Category.assoc, hT, ← Category.assoc, hw, hηc,
        Equiv.symm_apply_apply, Category.assoc])
  have e₁ := cls_eq ⟨R₂⟩
  have e₂ := cls_eq ⟨R₁⟩
  have e₃ := cls_eq (homotopy_precomp_of_homMk_eq (y := G.hom.app _ d) hηc')
  rw [fiberMap_id, cls_id] at e₂
  rw [fiberMap_comp_eq₁ c d κ hκ hm, e₂] at e₁
  rw [cls_comp (rightMappingSpace.map _ _ G.hom), e₃, ← cls_comp, ← cls_comp]
  simp only [Category.assoc] at e₁ ⊢
  exact e₁

/-- **`ψ ≫ φ` is homotopic to the identity.** Here `φ : Hom^R_D(F c, d) ⟶ Hom^R_C(c, G d)` applies
`G` and precomposes with the unit, and `ψ : Hom^R_C(c, G d) ⟶ Hom^R_D(F c, d)` applies `F` and
postcomposes with the counit through a map of slices `κ`. Both maps of slices
`C_{/G d} ⟶ C_{/G d}` given by the identity and by `F`, `κ` and `G` are compared through the unit
homotopy, by the uniqueness of maps out of a slice and the triangle identity. -/
private lemma comp_eq_id₁ (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj)
    (sκ : (D.obj.rightMappingSpace (F.hom.app _ (G.hom.app _ d)) d : SSet.{u}) _⦋0⦌)
    (hsκ : (toSliceModel _ _).app _ sκ = κ.app _ (sliceModelVertex _))
    (hsκ' : HomotopyCategory.homMk (obj₀Equiv sκ) =
      adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk d))
    (η : Edge c (G.hom.app _ (F.hom.app _ c)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = HomotopyCategory.homMk η) :
    cls (rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
        rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ) ≫
      cls (rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
        rightMappingSpace.precomp (G.hom.app _ d) η) = 𝟙 _ := by
  obtain ⟨Hη, hHη⟩ := adj.exists_homotopy_unit
  have η₀ : ι₀ ≫ Hη.h = 𝟙 C.obj := Hη.h₀
  have η₁ : ι₁ ≫ Hη.h = F.hom ≫ G.hom := Hη.h₁
  -- The composite of the maps of slices induced by `F`, `κ` and `G`.
  let m := sliceModelMap (G.hom.app _ d) F.hom ≫ κ ≫ sliceModelMap d G.hom
  have hm : m ≫ sliceModelπ C.obj (G.hom.app _ d) =
      sliceModelπ C.obj (G.hom.app _ d) ≫ F.hom ≫ G.hom := by
    simp only [m, Category.assoc, sliceModelMap_sliceModelπ, reassoc_of% hκ,
      sliceModelMap_sliceModelπ_assoc]
  -- Lift the unit homotopy to a homotopy `T : t ⟶ m` of maps of slices.
  obtain ⟨t, T, hT⟩ := RightFibration.exists_homotopy_comp_eq
    (sliceModelπ C.obj (G.hom.app _ d)) (sliceModelπ C.obj _ ▷ Δ[1] ≫ Hη.h) m
    (by rw [hm, ι₁_comp_assoc, η₁])
  have t₀ : ι₀ ≫ T.h = t := T.h₀
  have ht : t ≫ sliceModelπ C.obj (G.hom.app _ d) = sliceModelπ C.obj _ ≫ 𝟙 C.obj := by
    rw [← t₀, Category.assoc, hT, ι₀_comp_assoc, η₀]
  -- By the triangle identity, `t` is homotopic to the identity over `C`.
  obtain ⟨st, hst⟩ := exists_toSliceModel_app_eq (x := G.hom.app _ d)
    (t.app _ (sliceModelVertex (G.hom.app _ d)))
    (by rw [← NatTrans.comp_app_apply, ht, Category.comp_id, sliceModelπ_app_sliceModelVertex])
  obtain ⟨ηg, hηg, hηg'⟩ := hHη (G.hom.app _ d)
  have hsm : (toSliceModel _ _).app _ ((rightMappingSpace.map _ _ G.hom).app _ sκ) =
      m.app _ (sliceModelVertex (G.hom.app _ d)) := by
    rw [← NatTrans.comp_app_apply, map_toSliceModel, NatTrans.comp_app_apply, hsκ]
    simp only [m, NatTrans.comp_app_apply, sliceModelMap_app_sliceModelVertex]
  have hG : HomotopyCategory.homMk (obj₀Equiv ((rightMappingSpace.map _ _ G.hom).app _ sκ)) =
      (SSet.mapHomotopyCategory G.hom).map
        (adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk d)) := by
    rw [← hsκ']
    exact congrArg HomotopyCategory.homMk (obj₀Equiv_map_app G.hom sκ)
  have hst' : HomotopyCategory.homMk (obj₀Equiv st) = 𝟙 _ := by
    rw [homMk_eq_of_homotopy (l := 𝟙 C.obj) (l' := F.hom ≫ G.hom) Hη T hT hst hsm ηg hηg, hG,
      ← hηg']
    exact adj.mapHomotopyCategory.right_triangle_components (HomotopyCategory.mk d)
  obtain ⟨Y, hY⟩ := exists_homotopy_of_homMk_eq (u := sliceModelπ C.obj (G.hom.app _ d))
    (a := t) (b := 𝟙 _) (ht.trans (Category.comp_id _)) (Category.id_comp _)
    (sliceModelπ_app_sliceModelVertex _) hst
    (toSliceModel_app_obj₀Equiv_symm_id _)
    (by rw [hst', Equiv.apply_symm_apply, HomotopyCategory.homMk_id])
  obtain ⟨ηc, hηc, hηc'⟩ := hHη c
  exact comp_eq_id₁_of_homotopy c d κ hκ η Hη ht T hT Y hY ηc hηc (hη.symm.trans hηc')

/-- The fibre stage of `comp_eq_id₂`. Let `T` be a homotopy, lying over a homotopy `Hε` from
`G ≫ F` to the identity, from a map `τ` of slices `D_{/d} ⟶ D_{/d}` to the identity, and let `N`
be a homotopy over `D` to `τ` from the composite of the maps of slices induced by `G`, `F` and
`κ`. If the component `εx` of `Hε` at `F c` is a left inverse of `F η` in the homotopy category,
then the composite of the maps of right mapping spaces is the identity in the homotopy category of
Kan complexes. -/
private lemma comp_eq_id₂_of_homotopy (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj)
    (η : Edge c (G.hom.app _ (F.hom.app _ c))) (Hε : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    {τ : (sliceModel D.obj d : SSet.{u}) ⟶ sliceModel D.obj d}
    (hτ : τ ≫ sliceModelπ D.obj d = sliceModelπ D.obj d ≫ G.hom ≫ F.hom)
    (T : Homotopy τ (𝟙 _)) (hT : T.h ≫ sliceModelπ D.obj d = sliceModelπ D.obj d ▷ Δ[1] ≫ Hε.h)
    (N : Homotopy (sliceModelMap d G.hom ≫ sliceModelMap (G.hom.app _ d) F.hom ≫ κ) τ)
    (hN : N.h ≫ sliceModelπ D.obj d = fst _ _ ≫ sliceModelπ D.obj d ≫ G.hom ≫ F.hom)
    (εx : Edge (F.hom.app _ (G.hom.app _ (F.hom.app _ c))) (F.hom.app _ c))
    (hεx : εx.edge = SSet.yonedaEquiv (lift (SSet.const (F.hom.app _ c)) (𝟙 Δ[1]) ≫ Hε.h))
    (hT₁ : HomotopyCategory.homMk (η.map F.hom) ≫ HomotopyCategory.homMk εx =
      HomotopyCategory.homMk (Edge.id (F.hom.app _ c))) :
    cls (rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
        rightMappingSpace.precomp (G.hom.app _ d) η) ≫
      cls (rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
        rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ) = 𝟙 _ := by
  have hn : (sliceModelMap d G.hom ≫ sliceModelMap (G.hom.app _ d) F.hom ≫ κ) ≫
      sliceModelπ D.obj d = sliceModelπ D.obj d ≫ G.hom ≫ F.hom := by
    simp only [Category.assoc]
    rw [hκ, Category.comp_id, sliceModelMap_sliceModelπ, sliceModelMap_sliceModelπ_assoc]
  -- Restrict to the fibres over `F c`.
  obtain ⟨R₁⟩ := nonempty_homotopy_of_toSliceModel (homotopyFiberMap hn hτ N (F.hom.app _ c))
    (by rw [homotopyFiberMap_h, Category.assoc, hN, whiskerRight_fst_assoc,
      toSliceModel_sliceModelπ_assoc, const_comp, comp_const])
  obtain ⟨R₂⟩ := homotopy_precomp (e := εx)
    (homotopyFiberMap hτ (by rw [Category.id_comp, Category.comp_id]) T (F.hom.app _ c))
    (by
      have hw : toSliceModel (F.hom.app _ c) d ▷ Δ[1] ≫ sliceModelπ D.obj d ▷ Δ[1] =
          snd _ Δ[1] ≫ lift (SSet.const (F.hom.app _ c)) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [homotopyFiberMap_h, Category.assoc, hT, ← Category.assoc, hw, hεx,
        Equiv.symm_apply_apply, Category.assoc])
  -- Naturality of precomposition with respect to `F` and to `κ`.
  obtain ⟨N₁⟩ := homotopy_precomp_fiberMap (sliceModelMap (G.hom.app _ d) F.hom) F.hom
    (sliceModelMap_sliceModelπ _ _) η
  obtain ⟨N₂⟩ := homotopy_precomp_fiberMap κ (𝟙 D.obj) hκ (η.map F.hom)
  rw [fiberMap_sliceModelMap, fiberMap_sliceModelMap] at N₁
  obtain ⟨t⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1 hT₁
  obtain ⟨N₃⟩ := homotopy_precomp_comp d t
  obtain ⟨N₄⟩ := homotopy_precomp_id d (F.hom.app _ c)
  have e₁ := cls_eq ⟨N₁⟩
  have e₂ := cls_eq ⟨N₂⟩
  have e₃ := cls_eq ⟨N₃⟩
  have e₄ := cls_eq ⟨N₄⟩
  have e₅ := cls_eq ⟨R₁⟩
  have e₆ := cls_eq ⟨R₂⟩
  rw [fiberMap_id, Category.id_comp] at e₆
  rw [fiberMap_comp_eq₂ c d κ hκ hn] at e₅
  rw [cls_id] at e₄
  simp only [cls_comp] at e₁ e₂ e₃ e₅ ⊢
  have hηF : (η.map F.hom).map (𝟙 D.obj) = η.map F.hom := rfl
  rw [Category.assoc, ← reassoc_of% e₁, ← e₂, reassoc_of% e₅, ← e₆, hηF, e₃, e₄]

/-- **`φ ≫ ψ` is homotopic to the identity**, for the maps `φ` and `ψ` of `comp_eq_id₁`. The maps of
slices `D_{/d} ⟶ D_{/d}` given by `G`, `F` and `κ` and by lifting the counit homotopy are
homotopic, by the uniqueness of maps out of a slice; on fibres, this identifies `φ ≫ ψ` with
precomposition with the counit followed by precomposition with the image of the unit, which is
homotopic to the identity by the triangle identity. -/
private lemma comp_eq_id₂ (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj)
    (sκ : (D.obj.rightMappingSpace (F.hom.app _ (G.hom.app _ d)) d : SSet.{u}) _⦋0⦌)
    (hsκ : (toSliceModel _ _).app _ sκ = κ.app _ (sliceModelVertex _))
    (hsκ' : HomotopyCategory.homMk (obj₀Equiv sκ) =
      adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk d))
    (η : Edge c (G.hom.app _ (F.hom.app _ c)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = HomotopyCategory.homMk η) :
    cls (rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
        rightMappingSpace.precomp (G.hom.app _ d) η) ≫
      cls (rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
        rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ) = 𝟙 _ := by
  obtain ⟨Hε, hHε⟩ := adj.exists_homotopy_counit
  have ε₀ : ι₀ ≫ Hε.h = G.hom ≫ F.hom := Hε.h₀
  have ε₁ : ι₁ ≫ Hε.h = 𝟙 D.obj := Hε.h₁
  -- The composite of the maps of slices induced by `G`, `F` and `κ`.
  let n := sliceModelMap d G.hom ≫ sliceModelMap (G.hom.app _ d) F.hom ≫ κ
  have hn : n ≫ sliceModelπ D.obj d = sliceModelπ D.obj d ≫ G.hom ≫ F.hom := by
    simp only [n, Category.assoc]
    rw [hκ, Category.comp_id, sliceModelMap_sliceModelπ, sliceModelMap_sliceModelπ_assoc]
  -- Lift the counit homotopy to a homotopy `T : τ ⟶ 𝟙` of maps of slices.
  obtain ⟨τ, T, hT⟩ := RightFibration.exists_homotopy_comp_eq (sliceModelπ D.obj d)
    (sliceModelπ D.obj d ▷ Δ[1] ≫ Hε.h) (𝟙 _)
    (by rw [Category.id_comp, ι₁_comp_assoc, ε₁, Category.comp_id])
  have t₀ : ι₀ ≫ T.h = τ := T.h₀
  have hτ : τ ≫ sliceModelπ D.obj d = sliceModelπ D.obj d ≫ G.hom ≫ F.hom := by
    rw [← t₀, Category.assoc, hT, ι₀_comp_assoc, ε₀]
  -- `n` and `τ` are homotopic over `D`, both sending the identity of `d` to the counit.
  obtain ⟨sτ, hsτ⟩ := exists_toSliceModel_app_eq (x := F.hom.app _ (G.hom.app _ d))
    (τ.app _ (sliceModelVertex d))
    (by rw [← NatTrans.comp_app_apply, hτ, NatTrans.comp_app_apply,
      sliceModelπ_app_sliceModelVertex]; rfl)
  obtain ⟨εd, hεd, hεd'⟩ := hHε d
  have hsτ' : HomotopyCategory.homMk (obj₀Equiv sτ) = HomotopyCategory.homMk (obj₀Equiv sκ) := by
    rw [homMk_eq_of_homotopy (l := G.hom ≫ F.hom) (l' := 𝟙 D.obj)
      (s₁ := obj₀Equiv.symm (Edge.id d)) Hε T hT hsτ (toSliceModel_app_obj₀Equiv_symm_id d) εd hεd,
      Equiv.apply_symm_apply]
    erw [HomotopyCategory.homMk_id, Category.comp_id]
    rw [← hεd', hsκ']
  have hsn : (toSliceModel _ _).app _ sκ = n.app _ (sliceModelVertex d) := by
    simp only [n, NatTrans.comp_app_apply, sliceModelMap_app_sliceModelVertex]
    exact hsκ
  obtain ⟨N, hN⟩ := exists_homotopy_of_homMk_eq (u := sliceModelπ D.obj d ≫ G.hom ≫ F.hom)
    (a := n) (b := τ) hn hτ
    (by rw [NatTrans.comp_app_apply, sliceModelπ_app_sliceModelVertex]; rfl) hsn hsτ hsτ'.symm
  obtain ⟨εx, hεx, hεx'⟩ := hHε (F.hom.app _ c)
  refine comp_eq_id₂_of_homotopy c d κ hκ η Hε hτ T hT N hN εx hεx ?_
  -- The triangle identity.
  rw [HomotopyCategory.homMk_id, ← hεx']
  erw [← adj.mapHomotopyCategory.left_triangle_components (HomotopyCategory.mk c), hη]
  rfl

/-- **Adjunctions of quasicategories induce weak equivalences of mapping spaces.** For an
adjunction `F ⊣ G` of quasicategories, vertices `c` of `C` and `d` of `D`, and an edge
`η : c ⟶ G (F c)` representing the unit at `c`, the map `Hom^R_D(F c, d) ⟶ Hom^R_C(c, G d)` which
applies `G` and then precomposes with `η` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_map_comp_precomp (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (η : Edge c (G.hom.app _ (F.hom.app _ c)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = HomotopyCategory.homMk η) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
      rightMappingSpace.precomp (G.hom.app _ d) η) := by
  obtain ⟨_, hHε⟩ := adj.exists_homotopy_counit
  obtain ⟨εd, -, hεd⟩ := hHε d
  obtain ⟨κ, sκ, hκ, hsκ, hsκ'⟩ := exists_sliceModel_postcomp εd
  rw [← SpacesΔ.isIso_homotopyClass_iff (A := space _ _) (B := space _ _)]
  exact ⟨⟨cls (rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
      rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ),
    comp_eq_id₂ adj c d κ hκ sκ hsκ (hsκ'.trans hεd.symm) η hη,
    comp_eq_id₁ adj c d κ hκ sκ hsκ (hsκ'.trans hεd.symm) η hη⟩⟩

end CategoryTheory.Bicategory.Adjunction
