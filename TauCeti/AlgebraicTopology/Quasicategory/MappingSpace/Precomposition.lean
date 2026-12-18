/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.HomotopyPresheaf
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace

/-!
# Precomposition on right mapping spaces

For a vertex `y` of a quasicategory `X`, the right mapping spaces `Hom^R_X(x, y)` are the fibres
of the right fibration `X_{/y} ⟶ X` (`SSet.rightMappingSpace.sliceModelFiberIso`). Transport in
this right fibration along an edge `e : x' ⟶ x` is precomposition with `e`, a map
`Hom^R_X(x, y) ⟶ Hom^R_X(x', y)` well defined up to homotopy.

## Main definitions

* `SSet.rightMappingSpace.fiberMap`: the map of right mapping spaces induced by a map of slice
  models lying over a map of simplicial sets.
* `SSet.rightMappingSpace.precomp`: precomposition with an edge, as a map of right mapping spaces.

## Main results

* `SSet.rightMappingSpace.homotopy_precomp`: a family of edges of `X_{/y}` lying over `e` computes
  precomposition with `e` up to homotopy.
* `SSet.rightMappingSpace.homotopy_precomp_of_homMk_eq`, `homotopy_precomp_id` and
  `homotopy_precomp_comp`: precomposition only depends on the class of the edge in the homotopy
  category, and is functorial up to homotopy.
* `SSet.rightMappingSpace.homotopy_precomp_fiberMap`: precomposition commutes up to homotopy with
  the maps induced by maps of slice models.
* `SSet.rightMappingSpace.homMk_eq_homMk_comp_homMk`: an edge of `X_{/y}` from a morphism
  `f : x₀ ⟶ y` to a morphism `g : x₁ ⟶ y` exhibits `f` as the composite of its image in `X`
  with `g`.

## References

* J. Lurie, *Higher Topos Theory*, §2.1.1 and §1.2.2.
* J. Lurie, *Kerodon*, §5.2.2 (contravariant transport) and §4.6.5 (composition in mapping
  spaces).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

namespace rightMappingSpace

variable {X : SSet.{u}} {x x' y : X _⦋0⦌}

/-! ### Maps induced by maps of slice models -/

section fiberMap

variable {X' : SSet.{u}} {y' : X' _⦋0⦌} (k : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y')
  (l : X ⟶ X') (hk : k ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l)

variable (x) in
/-- A map `k : X_{/y} ⟶ X'_{/y'}` of slice models over a map `l : X ⟶ X'` restricts to maps of
the fibres over `x` and `l x`, that is, to a map `Hom^R_X(x, y) ⟶ Hom^R_{X'}(l x, y')`. -/
noncomputable def fiberMap :
    (X.rightMappingSpace x y : SSet.{u}) ⟶ (X'.rightMappingSpace (l.app _ x) y' : SSet.{u}) :=
  fiber.lift (toSliceModel x y ≫ k) (sliceModelπ X' y') (l.app _ x)
      (by rw [Category.assoc, hk, toSliceModel_sliceModelπ_assoc, const_comp]) ≫
    (sliceModelFiberIso _ y').hom

variable (x) in
/-- The map induced on right mapping spaces is the restriction of the map of slice models. -/
@[reassoc (attr := simp)]
lemma fiberMap_toSliceModel :
    fiberMap x k l hk ≫ toSliceModel (l.app _ x) y' = toSliceModel x y ≫ k := by
  rw [fiberMap, Category.assoc, sliceModelFiberIso_hom_toSliceModel, fiber.lift_ι]

variable (x y) in
/-- The map of slice models induced by a map of simplicial sets induces the map of right mapping
spaces that it induces directly. -/
lemma fiberMap_sliceModelMap :
    fiberMap x (sliceModelMap y l) l (sliceModelMap_sliceModelπ y l) = map x y l := by
  rw [← cancel_mono (toSliceModel _ _), fiberMap_toSliceModel]
  ext ⟨⟨n⟩⟩ s
  change ((sliceModelMap y l).app _ ((toSliceModel x y).app _ s)).val =
    ((toSliceModel _ _).app _ ((map x y l).app _ s)).val
  rw [sliceModelMap_app_val, toSliceModel_app_val, toSliceModel_app_val, map_app_coe]

variable (x y) in
/-- The identity of a slice model induces the identity of right mapping spaces. -/
@[simp]
lemma fiberMap_id :
    fiberMap x (𝟙 (sliceModel X y : SSet.{u})) (𝟙 X) (by rw [Category.id_comp, Category.comp_id]) =
      𝟙 _ := by
  rw [← cancel_mono (toSliceModel _ _), fiberMap_toSliceModel, Category.id_comp, Category.comp_id]
  rfl

variable (x y) in
/-- The map induced on right mapping spaces is the restriction of the map of slice models. -/
@[reassoc (attr := simp)]
lemma map_toSliceModel : map x y l ≫ toSliceModel _ _ = toSliceModel x y ≫ sliceModelMap y l := by
  rw [← fiberMap_sliceModelMap, fiberMap_toSliceModel]

end fiberMap

/-! ### Homotopies of maps into right mapping spaces -/

section homotopy

variable {K : SSet.{u}}

/-- Two families of vertices of `Hom^R_X(x, y)` that are homotopic in `X_{/y}` by a homotopy
lying over the constant map at `x` are homotopic in `Hom^R_X(x, y)`. -/
lemma nonempty_homotopy_of_toSliceModel {a b : K ⟶ (X.rightMappingSpace x y : SSet.{u})}
    (H : Homotopy (a ≫ toSliceModel x y) (b ≫ toSliceModel x y))
    (hH : H.h ≫ sliceModelπ X y = const x) : Nonempty (Homotopy a b) := by
  have h₀ : ι₀ ≫ H.h = a ≫ toSliceModel x y := H.h₀
  have h₁ : ι₁ ≫ H.h = b ≫ toSliceModel x y := H.h₁
  let L := fiber.lift H.h (sliceModelπ X y) x hH ≫ (sliceModelFiberIso x y).hom
  have hL : L ≫ toSliceModel x y = H.h := by
    rw [Category.assoc, sliceModelFiberIso_hom_toSliceModel, fiber.lift_ι]
  refine ⟨Homotopy.mk' L ?_ ?_⟩
  · rw [← cancel_mono (toSliceModel x y), Category.assoc, hL, h₀]
  · rw [← cancel_mono (toSliceModel x y), Category.assoc, hL, h₁]

/-- A family of vertices of a right mapping space, as a family of vertices of the fibre of the
slice model. -/
private lemma toSliceModel_eq (a : K ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    a ≫ toSliceModel x y = (a ≫ (sliceModelFiberIso x y).inv) ≫ (fiber (sliceModelπ X y) x).ι := by
  rw [Category.assoc, sliceModelFiberIso_inv_ι]

end homotopy

/-! ### Precomposition -/

section precomp

variable [X.Quasicategory] {K : SSet.{u}}

variable (y) in
/-- Precomposition with an edge `e : x' ⟶ x` of a quasicategory, a map
`Hom^R_X(x, y) ⟶ Hom^R_X(x', y)`: the transport along `e` in the right fibration `X_{/y} ⟶ X`,
whose fibres are the right mapping spaces with target `y`. It is well defined up to homotopy
(`SSet.rightMappingSpace.homotopy_precomp`). -/
noncomputable def precomp (e : Edge x' x) :
    (X.rightMappingSpace x y : SSet.{u}) ⟶ (X.rightMappingSpace x' y : SSet.{u}) :=
  (sliceModelFiberIso x y).inv ≫ RightFibration.transport (sliceModelπ X y) e ≫
    (sliceModelFiberIso x' y).hom

variable (y) in
/-- Precomposition with `e` is joined to the identity by a family of edges of `X_{/y}` lying over
`e`. -/
lemma exists_homotopy_precomp_toSliceModel (e : Edge x' x) :
    ∃ H : Homotopy (precomp y e ≫ toSliceModel x' y) (toSliceModel x y),
      H.h ≫ sliceModelπ X y = snd _ Δ[1] ≫ yonedaEquiv.symm e.edge := by
  obtain ⟨H, hH⟩ :=
    fiber.hasLiftOver_iff.1 (RightFibration.hasLiftOver_transport (sliceModelπ X y) e)
  have h₀ : ι₀ ≫ H.h = RightFibration.transport (sliceModelπ X y) e ≫
      (fiber (sliceModelπ X y) x').ι := H.h₀
  have h₁ : ι₁ ≫ H.h = 𝟙 _ ≫ (fiber (sliceModelπ X y) x).ι := H.h₁
  refine ⟨Homotopy.mk' ((sliceModelFiberIso x y).inv ▷ Δ[1] ≫ H.h) ?_ ?_, ?_⟩
  · rw [ι₀_comp_assoc, h₀, precomp, Category.assoc, Category.assoc,
      sliceModelFiberIso_hom_toSliceModel]
  · rw [ι₁_comp_assoc, h₁, Category.id_comp, sliceModelFiberIso_inv_ι]
  · rw [Homotopy.mk'_h, Category.assoc, hH, whiskerRight_snd_assoc]

/-- **A family of edges of `X_{/y}` over `e` computes precomposition with `e`.** If families
`a` of vertices of `Hom^R_X(x', y)` and `b` of vertices of `Hom^R_X(x, y)` are joined by a family
of edges of `X_{/y}` lying over `e : x' ⟶ x`, then `b` followed by precomposition with `e` is
homotopic to `a`. -/
lemma homotopy_precomp {e : Edge x' x} {a : K ⟶ (X.rightMappingSpace x' y : SSet.{u})}
    {b : K ⟶ (X.rightMappingSpace x y : SSet.{u})}
    (H : Homotopy (a ≫ toSliceModel x' y) (b ≫ toSliceModel x y))
    (hH : H.h ≫ sliceModelπ X y = snd K Δ[1] ≫ yonedaEquiv.symm e.edge) :
    Nonempty (Homotopy (b ≫ precomp y e) a) := by
  have h₀ : ι₀ ≫ H.h = a ≫ toSliceModel x' y := H.h₀
  have h₁ : ι₁ ≫ H.h = b ≫ toSliceModel x y := H.h₁
  obtain ⟨T⟩ := RightFibration.homotopy_transport (sliceModelπ X y)
    (e := e) (a := a ≫ (sliceModelFiberIso x' y).inv) (b := b ≫ (sliceModelFiberIso x y).inv)
    (fiber.hasLiftOver_iff.2
      ⟨Homotopy.mk' H.h (by rw [h₀, toSliceModel_eq]) (by rw [h₁, toSliceModel_eq]), hH⟩)
  have t₀ : ι₀ ≫ T.h = (b ≫ (sliceModelFiberIso x y).inv) ≫
      RightFibration.transport (sliceModelπ X y) e := T.h₀
  have t₁ : ι₁ ≫ T.h = a ≫ (sliceModelFiberIso x' y).inv := T.h₁
  refine ⟨Homotopy.mk' (T.h ≫ (sliceModelFiberIso x' y).hom) ?_ ?_⟩
  · rw [reassoc_of% t₀]
    simp only [precomp]
  · rw [reassoc_of% t₁, Iso.inv_hom_id, Category.comp_id]

/-- Precomposition only depends, up to homotopy, on the class of the edge in the homotopy
category. -/
lemma homotopy_precomp_of_homMk_eq {e e' : Edge x' x}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    Nonempty (Homotopy (precomp y e) (precomp y e')) := by
  obtain ⟨T⟩ := RightFibration.homotopy_transport_of_homMk_eq (sliceModelπ X y) h
  exact ⟨(T.precomp _).postcomp _⟩

variable (y) in
/-- Precomposition with an identity edge is homotopic to the identity. -/
lemma homotopy_precomp_id (x : X _⦋0⦌) : Nonempty (Homotopy (precomp y (Edge.id x)) (𝟙 _)) := by
  obtain ⟨T⟩ := RightFibration.homotopy_transport_id (sliceModelπ X y) x
  refine ⟨Homotopy.mk' ((T.precomp _).postcomp (sliceModelFiberIso x y).hom).h
    ((T.precomp _).postcomp _).h₀ ?_⟩
  exact ((T.precomp _).postcomp _).h₁.trans (by simp)

variable (y) in
/-- Precomposition is compatible with composition up to homotopy: for a `2`-simplex exhibiting
`g` as a composite of `e` and `f`, precomposing with `f` and then with `e` is homotopic to
precomposing with `g`. -/
lemma homotopy_precomp_comp {x'' : X _⦋0⦌} {e : Edge x'' x'} {f : Edge x' x} {g : Edge x'' x}
    (t : Edge.CompStruct e f g) :
    Nonempty (Homotopy (precomp y f ≫ precomp y e) (precomp y g)) := by
  obtain ⟨T⟩ := RightFibration.homotopy_transport_comp (sliceModelπ X y) t
  refine ⟨Homotopy.mk' ((T.precomp _).postcomp (sliceModelFiberIso x'' y).hom).h ?_
    ((T.precomp _).postcomp _).h₁⟩
  exact ((T.precomp _).postcomp _).h₀.trans (by simp [precomp])

/-- **Precomposition commutes with maps of slice models.** For a map `k : X_{/y} ⟶ X'_{/y'}` of
slice models over a map `l : X ⟶ X'` of quasicategories, precomposing with `e` and then applying
`k` is homotopic to applying `k` and then precomposing with the image of `e`. -/
lemma homotopy_precomp_fiberMap {X' : SSet.{u}} [X'.Quasicategory] {y' : X' _⦋0⦌}
    (k : (sliceModel X y : SSet.{u}) ⟶ sliceModel X' y') (l : X ⟶ X')
    (hk : k ≫ sliceModelπ X' y' = sliceModelπ X y ≫ l) (e : Edge x' x) :
    Nonempty (Homotopy (fiberMap x k l hk ≫ precomp y' (e.map l))
      (precomp y e ≫ fiberMap x' k l hk)) := by
  obtain ⟨H, hH⟩ := exists_homotopy_precomp_toSliceModel y e
  have h₀ : ι₀ ≫ H.h = precomp y e ≫ toSliceModel x' y := H.h₀
  have h₁ : ι₁ ≫ H.h = toSliceModel x y := H.h₁
  refine homotopy_precomp (Homotopy.mk' (H.h ≫ k) ?_ ?_) ?_
  · rw [reassoc_of% h₀, Category.assoc, fiberMap_toSliceModel]
  · rw [reassoc_of% h₁, fiberMap_toSliceModel]
  · rw [Homotopy.mk'_h, Category.assoc, hk, reassoc_of% hH, Edge.map_edge,
      ← yonedaEquiv_symm_comp]

end precomp

/-! ### Edges of slice models -/

section edge

/-- **Edges of `X_{/y}` are triangles.** An edge of `X_{/y}` from the image of a morphism
`s₀ : x₀ ⟶ y` to the image of a morphism `s₁ : x₁ ⟶ y`, lying over `e : x₀ ⟶ x₁`, is a
`2`-simplex exhibiting `s₀` as the composite of `e` and `s₁`. -/
noncomputable def compStructOfEdge {x₀ x₁ : X _⦋0⦌}
    {s₀ : (X.rightMappingSpace x₀ y : SSet.{u}) _⦋0⦌}
    {s₁ : (X.rightMappingSpace x₁ y : SSet.{u}) _⦋0⦌}
    (E : Edge ((toSliceModel x₀ y).app _ s₀) ((toSliceModel x₁ y).app _ s₁)) (e : Edge x₀ x₁)
    (he : (sliceModelπ X y).app _ E.edge = e.edge) :
    Edge.CompStruct e (obj₀Equiv s₁) (obj₀Equiv s₀) :=
  Edge.CompStruct.mk (E.edge.val : X _⦋2⦌)
    (by rw [← he, sliceModelπ_app y E.edge, SimplexCategory.joinVertexInl_mk]; rfl)
    (by
      have h := congrArg Subtype.val E.tgt_eq
      rw [toSliceModel_app_val] at h
      rw [obj₀Equiv_apply_edge, ← h]
      exact (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ (0 : Fin 2)) E.edge.val :).symm)
    (by
      have h := congrArg Subtype.val E.src_eq
      rw [toSliceModel_app_val] at h
      rw [obj₀Equiv_apply_edge, ← h]
      exact (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ (1 : Fin 2)) E.edge.val :).symm)

/-- An edge of `X_{/y}` from the image of `s₀ : x₀ ⟶ y` to the image of
`s₁ : x₁ ⟶ y` lying over `e` exhibits the class of `s₀` as the class of `e` followed by the class
of `s₁`. -/
lemma homMk_eq_homMk_comp_homMk {x₀ x₁ : X _⦋0⦌}
    {s₀ : (X.rightMappingSpace x₀ y : SSet.{u}) _⦋0⦌}
    {s₁ : (X.rightMappingSpace x₁ y : SSet.{u}) _⦋0⦌}
    (E : Edge ((toSliceModel x₀ y).app _ s₀) ((toSliceModel x₁ y).app _ s₁)) (e : Edge x₀ x₁)
    (he : (sliceModelπ X y).app _ E.edge = e.edge) :
    HomotopyCategory.homMk (obj₀Equiv s₀) =
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk (obj₀Equiv s₁) :=
  (HomotopyCategory.homMk_comp_homMk (compStructOfEdge E e he)).symm

/-- Every vertex of `X_{/y}` over `x` is the image of a vertex of `Hom^R_X(x, y)`. -/
lemma exists_toSliceModel_app_eq (w : (sliceModel X y : SSet.{u}) _⦋0⦌)
    (hw : (sliceModelπ X y).app _ w = x) :
    ∃ s : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌, (toSliceModel x y).app _ s = w :=
  ⟨(sliceModelFiberIso x y).hom.app _ (fiber.basePoint _ hw), by
    rw [← NatTrans.comp_app_apply, sliceModelFiberIso_hom_toSliceModel, fiber.ι_app_basePoint]⟩

/-- In a quasicategory, two vertices of `Hom^R_X(x, y)` with the same class in the homotopy
category are joined by an edge of `X_{/y}` lying over the degenerate edge at `x`. -/
lemma exists_edge_toSliceModel_of_homMk_eq [X.Quasicategory]
    {s₀ s₁ : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌}
    (h : HomotopyCategory.homMk (obj₀Equiv s₀) = HomotopyCategory.homMk (obj₀Equiv s₁)) :
    ∃ E : Edge ((toSliceModel x y).app _ s₀) ((toSliceModel x y).app _ s₁),
      (sliceModelπ X y).app _ E.edge = X.σ 0 x := by
  obtain ⟨t⟩ := (HomotopyCategory.homMk_eq_homMk_iff _ _).1 h.symm
  refine ⟨((edgeEquiv s₀ s₁).symm t).map (toSliceModel x y), ?_⟩
  rw [Edge.map_edge, ← NatTrans.comp_app_apply, toSliceModel_sliceModelπ, const_app,
    SimplicialObject.σ, SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]
  rfl

end edge

end rightMappingSpace

end SSet
