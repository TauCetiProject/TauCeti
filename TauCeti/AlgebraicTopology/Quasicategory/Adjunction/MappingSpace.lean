/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition

/-!
# Adjunctions of quasicategories and mapping spaces

An adjunction `F ⊣ G` of quasicategories, with `F : C ⟶ D` and `G : D ⟶ C`, is an adjunction
`CategoryTheory.Bicategory.Adjunction F G` in the bicategory `SSet.QCat.bicategory`. We prove that
it induces weak homotopy equivalences of right mapping spaces: for vertices `c` of `C` and `d` of
`D`, the map `Hom^R_D(F c, d) ⟶ Hom^R_C(c, G d)` which applies `G` and then precomposes with an
edge representing the unit at `c` is a weak homotopy equivalence.

## Main results

* `CategoryTheory.Bicategory.Adjunction.exists_homotopy_unit` and
  `CategoryTheory.Bicategory.Adjunction.exists_homotopy_counit`: homotopies whose edges represent
  the components of the unit and the counit of the induced adjunction of homotopy categories.
* `CategoryTheory.Bicategory.Adjunction.exists_homotopyInverse_map_comp_precomp`: the counit
  gives a homotopy inverse to the unit map on right mapping spaces.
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

/-! ### Adjunctions and mapping spaces -/

namespace CategoryTheory.Bicategory.Adjunction

open SSet SSet.QCat SSet.rightMappingSpace

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

/-- For a `2`-morphism `α` of quasicategories there is a homotopy whose edge at each vertex
represents the component of the natural transformation induced by `α`, conjugated by any
identifications of functors. -/
private lemma exists_homotopy_app_eq_eqToHom_comp_homMk {A B : QCat.{u}} {f f' : A ⟶ B}
    (α : f ⟶ f') {P Q : A.obj.HomotopyCategory ⥤ B.obj.HomotopyCategory}
    (h₁ : P = SSet.mapHomotopyCategory f.hom) (h₂ : SSet.mapHomotopyCategory f'.hom = Q) :
    ∃ H : Homotopy f.hom f'.hom, ∀ a : A.obj _⦋0⦌,
      ∃ e : Edge (f.hom.app _ a) (f'.hom.app _ a),
        e.edge = SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H.h) ∧
        (eqToHom h₁ ≫ (homotopyCategoryMap₂ α).toNatTrans ≫ eqToHom h₂).app
            (HomotopyCategory.mk a) =
          eqToHom (Functor.congr_obj h₁ (HomotopyCategory.mk a) :
              P.obj (HomotopyCategory.mk a) = HomotopyCategory.mk (f.hom.app _ a)) ≫
            HomotopyCategory.homMk e ≫ eqToHom (Functor.congr_obj h₂ (HomotopyCategory.mk a) :
              HomotopyCategory.mk (f'.hom.app _ a) = Q.obj (HomotopyCategory.mk a)) := by
  obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
  refine ⟨H, fun a ↦ ⟨H.component a, H.component_edge a, ?_⟩⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  -- The component formula is stated with the quiver instance of `Cat`, so it is applied up to
  -- unfolding.
  exact congrArg (fun t ↦ _ ≫ t ≫ _) (H.homotopyCategoryMap₂_homotopyClass₂_app a)

/-- There is a homotopy from the identity to `F ≫ G` whose edge at each vertex represents the
component at that vertex of the unit of the induced adjunction of homotopy categories. -/
lemma exists_homotopy_unit :
    ∃ H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom), ∀ c : C.obj _⦋0⦌,
      ∃ e : Edge c (G.hom.app _ (F.hom.app _ c)),
        e.edge = SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ H.h) ∧
        adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = HomotopyCategory.homMk e := by
  obtain ⟨H, hH⟩ := exists_homotopy_app_eq_eqToHom_comp_homMk adj.unit _ _
  refine ⟨H, fun c ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := hH c
  refine ⟨e, he, ?_⟩
  rw [mapHomotopyCategory_unit]
  -- Both identifications of functors are the identity on the object `HomotopyCategory.mk c`.
  exact he'.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- There is a homotopy from `G ≫ F` to the identity whose edge at each vertex represents the
component at that vertex of the counit of the induced adjunction of homotopy categories. -/
lemma exists_homotopy_counit :
    ∃ H : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj), ∀ d : D.obj _⦋0⦌,
      ∃ e : Edge (F.hom.app _ (G.hom.app _ d)) d,
        e.edge = SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ H.h) ∧
        adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk d) = HomotopyCategory.homMk e := by
  obtain ⟨H, hH⟩ := exists_homotopy_app_eq_eqToHom_comp_homMk adj.counit _ _
  refine ⟨H, fun d ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := hH d
  refine ⟨e, he, ?_⟩
  rw [mapHomotopyCategory_counit]
  -- Both identifications of functors are the identity on the object `HomotopyCategory.mk d`.
  exact he'.trans ((Category.id_comp _).trans (Category.comp_id _))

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

/-- The composite of the maps of slices induced by `F`, by a map `κ` of slices over `D` and by `G`
lies over `F ≫ G`. -/
private lemma sliceModelMap_comp_comp_sliceModelπ₁ (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj) :
    (sliceModelMap (G.hom.app _ d) F.hom ≫ κ ≫ sliceModelMap d G.hom) ≫
      sliceModelπ C.obj (G.hom.app _ d) = sliceModelπ C.obj (G.hom.app _ d) ≫ F.hom ≫ G.hom := by
  simp only [Category.assoc, sliceModelMap_sliceModelπ, reassoc_of% hκ,
    sliceModelMap_sliceModelπ_assoc]

/-- The composite of the maps of slices induced by `G`, by `F` and by a map `κ` of slices over `D`
lies over `G ≫ F`. -/
private lemma sliceModelMap_comp_comp_sliceModelπ₂ (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj) :
    (sliceModelMap d G.hom ≫ sliceModelMap (G.hom.app _ d) F.hom ≫ κ) ≫
      sliceModelπ D.obj d = sliceModelπ D.obj d ≫ G.hom ≫ F.hom := by
  simp only [Category.assoc]
  rw [hκ, Category.comp_id, sliceModelMap_sliceModelπ, sliceModelMap_sliceModelπ_assoc]

/-- The maps of right mapping spaces induced by `F`, by a map `κ` of slices over `D` and by `G`
compose to the map induced by the composite of the maps of slices. -/
private lemma fiberMap_comp_eq₁ (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj) :
    rightMappingSpace.fiberMap c (sliceModelMap (G.hom.app _ d) F.hom ≫ κ ≫
        sliceModelMap d G.hom) (F.hom ≫ G.hom) (sliceModelMap_comp_comp_sliceModelπ₁ d κ hκ) =
      rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
        rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ ≫
          rightMappingSpace.map (F.hom.app _ c) d G.hom := by
  rw [fiberMap_comp c _ F.hom (sliceModelMap_sliceModelπ _ _) _ G.hom
    (by rw [Category.assoc, sliceModelMap_sliceModelπ, reassoc_of% hκ]),
    fiberMap_sliceModelMap]
  -- The maps `𝟙 ≫ G` and `G` agree only up to unfolding the composite.
  exact congrArg (_ ≫ ·) ((fiberMap_comp _ κ (𝟙 D.obj) hκ _ G.hom
    (sliceModelMap_sliceModelπ _ _)).trans (by rw [fiberMap_sliceModelMap]; rfl))

/-- The maps of right mapping spaces induced by `G`, by `F` and by a map `κ` of slices over `D`
compose to the map induced by the composite of the maps of slices. -/
private lemma fiberMap_comp_eq₂ (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
    (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj) :
    rightMappingSpace.fiberMap (F.hom.app _ c) (sliceModelMap d G.hom ≫
        sliceModelMap (G.hom.app _ d) F.hom ≫ κ) (G.hom ≫ F.hom)
        (sliceModelMap_comp_comp_sliceModelπ₂ d κ hκ) =
      rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
        rightMappingSpace.map (G.hom.app _ (F.hom.app _ c)) (G.hom.app _ d) F.hom ≫
          rightMappingSpace.fiberMap (F.hom.app _ (G.hom.app _ (F.hom.app _ c))) κ (𝟙 D.obj)
            hκ := by
  rw [fiberMap_comp _ _ G.hom (sliceModelMap_sliceModelπ _ _) _ F.hom
    (by rw [Category.assoc, hκ, sliceModelMap_sliceModelπ_assoc, Category.comp_id]),
    fiberMap_sliceModelMap]
  -- The maps `F ≫ 𝟙` and `F` agree only up to unfolding the composite.
  exact congrArg (_ ≫ ·) ((fiberMap_comp _ _ F.hom (sliceModelMap_sliceModelπ _ _) κ (𝟙 D.obj)
    hκ).trans (by rw [fiberMap_sliceModelMap]))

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
  -- Restrict to the fibres over `c`.
  obtain ⟨R₁⟩ := nonempty_homotopy_of_toSliceModel
    (homotopyFiberMap ht (by rw [Category.id_comp, Category.comp_id]) Y c)
    (by
      rw [homotopyFiberMap_h, Category.assoc, hY, whiskerRight_fst_assoc,
        toSliceModel_sliceModelπ, comp_const]
      -- The vertex `(𝟙 C) c` is `c` only up to unfolding the identity.
      rfl)
  obtain ⟨R₂⟩ := homotopy_precomp (e := ηc)
    (homotopyFiberMap ht (sliceModelMap_comp_comp_sliceModelπ₁ d κ hκ) T c)
    (by rw [homotopyFiberMap_h, Category.assoc, hT,
      toSliceModel_whiskerRight_sliceModelπ_whiskerRight_assoc, hηc, Equiv.symm_apply_apply])
  have e₁ := cls_eq ⟨R₂⟩
  have e₂ := cls_eq ⟨R₁⟩
  have e₃ := cls_eq (homotopy_precomp_of_homMk_eq (y := G.hom.app _ d) hηc')
  rw [fiberMap_id, cls_id] at e₂
  rw [fiberMap_comp_eq₁ c d κ hκ, e₂] at e₁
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
      sliceModelπ C.obj (G.hom.app _ d) ≫ F.hom ≫ G.hom :=
    sliceModelMap_comp_comp_sliceModelπ₁ d κ hκ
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
  -- Restrict to the fibres over `F c`.
  obtain ⟨R₁⟩ := nonempty_homotopy_of_toSliceModel
    (homotopyFiberMap (sliceModelMap_comp_comp_sliceModelπ₂ d κ hκ) hτ N (F.hom.app _ c))
    (by rw [homotopyFiberMap_h, Category.assoc, hN, whiskerRight_fst_assoc,
      toSliceModel_sliceModelπ_assoc, const_comp, comp_const])
  obtain ⟨R₂⟩ := homotopy_precomp (e := εx)
    (homotopyFiberMap hτ (by rw [Category.id_comp, Category.comp_id]) T (F.hom.app _ c))
    (by rw [homotopyFiberMap_h, Category.assoc, hT,
      toSliceModel_whiskerRight_sliceModelπ_whiskerRight_assoc, hεx, Equiv.symm_apply_apply])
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
  rw [fiberMap_comp_eq₂ c d κ hκ] at e₅
  rw [cls_id] at e₄
  simp only [cls_comp] at e₁ e₂ e₃ e₅ ⊢
  -- `Edge.map` along the identity leaves the underlying `1`-simplex unchanged.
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
  have hn : n ≫ sliceModelπ D.obj d = sliceModelπ D.obj d ≫ G.hom ≫ F.hom :=
    sliceModelMap_comp_comp_sliceModelπ₂ d κ hκ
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
    (by rw [← NatTrans.comp_app_apply, hτ, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
      sliceModelπ_app_sliceModelVertex])
  obtain ⟨εd, hεd, hεd'⟩ := hHε d
  have hsτ' : HomotopyCategory.homMk (obj₀Equiv sτ) = HomotopyCategory.homMk (obj₀Equiv sκ) := by
    rw [homMk_eq_of_homotopy (l := G.hom ≫ F.hom) (l' := 𝟙 D.obj)
      (s₁ := obj₀Equiv.symm (Edge.id d)) Hε T hT hsτ (toSliceModel_app_obj₀Equiv_symm_id d) εd hεd,
      Equiv.apply_symm_apply]
    -- The target of `εd` is the vertex `(𝟙 D) d`, which is `d` only up to unfolding.
    refine (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans ?_)
    rw [← hεd', hsκ']
  have hsn : (toSliceModel _ _).app _ sκ = n.app _ (sliceModelVertex d) := by
    simp only [n, NatTrans.comp_app_apply, sliceModelMap_app_sliceModelVertex]
    exact hsκ
  obtain ⟨N, hN⟩ := exists_homotopy_of_homMk_eq (u := sliceModelπ D.obj d ≫ G.hom ≫ F.hom)
    (a := n) (b := τ) hn hτ
    (by rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, sliceModelπ_app_sliceModelVertex])
    hsn hsτ hsτ'.symm
  obtain ⟨εx, hεx, hεx'⟩ := hHε (F.hom.app _ c)
  refine comp_eq_id₂_of_homotopy c d κ hκ η Hε hτ T hT N hN εx hεx ?_
  -- The triangle identity.
  rw [HomotopyCategory.homMk_id, ← hεx']
  -- The object `F (HomotopyCategory.mk c)` is `HomotopyCategory.mk (F c)` up to unfolding.
  refine Eq.trans ?_ (adj.mapHomotopyCategory.left_triangle_components (HomotopyCategory.mk c))
  rw [hη]
  rfl

/-- A slice map with cone vertex representing the counit gives both inverse homotopies. -/
theorem homotopyInverse_map_comp_precomp (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (η : Edge c (G.hom.app _ (F.hom.app _ c)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = HomotopyCategory.homMk η)
    (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
      (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj)
      (s : (D.obj.rightMappingSpace (F.hom.app _ (G.hom.app _ d)) d : SSet.{u}) _⦋0⦌)
    (hs : (toSliceModel _ _).app _ s = κ.app _ (sliceModelVertex _))
    (hs' : HomotopyCategory.homMk (obj₀Equiv s) =
      adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk d)) :
    let φ := rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
      rightMappingSpace.precomp (G.hom.app _ d) η
    let ψ := rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
      rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ
    Nonempty (Homotopy (φ ≫ ψ) (𝟙 _)) ∧ Nonempty (Homotopy (ψ ≫ φ) (𝟙 _)) := by
  dsimp only
  constructor
  · apply (SpacesΔ.homotopyClass_eq_iff (A := space _ _) (B := space _ _)).mp
    exact (cls_comp _ _).trans ((comp_eq_id₂ adj c d κ hκ s hs
      hs' η hη).trans (cls_id _ _).symm)
  · apply (SpacesΔ.homotopyClass_eq_iff (A := space _ _) (B := space _ _)).mp
    exact (cls_comp _ _).trans ((comp_eq_id₁ adj c d κ hκ s hs
      hs' η hη).trans (cls_id _ _).symm)

/-- **The counit gives a homotopy inverse to the unit map on right mapping spaces.**
For any edge `ε` representing the counit at `d`, choose a map of slices `κ` representing
postcomposition with `ε`. Applying `F` and then taking the map on fibres of `κ` gives an inverse
up to simplicial homotopy on both sides. -/
theorem exists_homotopyInverse_map_comp_precomp (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌)
    (η : Edge c (G.hom.app _ (F.hom.app _ c)))
    (hη : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk c) = HomotopyCategory.homMk η)
    (ε : Edge (F.hom.app _ (G.hom.app _ d)) d)
    (hε : adj.mapHomotopyCategory.counit.app (HomotopyCategory.mk d) = HomotopyCategory.homMk ε) :
    ∃ (κ : (sliceModel D.obj (F.hom.app _ (G.hom.app _ d)) : SSet.{u}) ⟶ sliceModel D.obj d)
      (hκ : κ ≫ sliceModelπ D.obj d = sliceModelπ D.obj _ ≫ 𝟙 D.obj)
      (s : (D.obj.rightMappingSpace (F.hom.app _ (G.hom.app _ d)) d : SSet.{u}) _⦋0⦌),
      (toSliceModel _ _).app _ s = κ.app _ (sliceModelVertex _) ∧
        HomotopyCategory.homMk (obj₀Equiv s) = HomotopyCategory.homMk ε ∧
        let φ := rightMappingSpace.map (F.hom.app _ c) d G.hom ≫
          rightMappingSpace.precomp (G.hom.app _ d) η
        let ψ := rightMappingSpace.map c (G.hom.app _ d) F.hom ≫
          rightMappingSpace.fiberMap (F.hom.app _ c) κ (𝟙 D.obj) hκ
        Nonempty (Homotopy (φ ≫ ψ) (𝟙 _)) ∧ Nonempty (Homotopy (ψ ≫ φ) (𝟙 _)) := by
  obtain ⟨κ, s, hκ, hs, hs'⟩ := exists_sliceModel_postcomp ε
  exact ⟨κ, hκ, s, hs, hs', adj.homotopyInverse_map_comp_precomp c d η hη κ hκ s hs
    (hs'.trans hε.symm)⟩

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
  obtain ⟨κ, hκ, -, -, -, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    adj.exists_homotopyInverse_map_comp_precomp c d η hη εd hεd
  exact IsWeakHomotopyEquivalence.of_homotopy _ H₁ H₂

end CategoryTheory.Bicategory.Adjunction
