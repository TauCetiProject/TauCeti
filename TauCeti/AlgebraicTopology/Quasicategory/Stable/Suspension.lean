/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Fiber

/-!
# Suspension and loops on the homotopy category of a stable quasicategory

Let `C` be a stable quasicategory with zero vertex `o`. The suspension of a vertex `x` is the
vertex `(1, 1)` of a pushout square
```
x -----> o
|        |
v        v
o -----> Σ x
```
that is, the cofibre of an edge `x ⟶ o`, and dually the loop object of `z` is the fibre of an
edge `o ⟶ z`. We define
both as functors on the homotopy category of `C`, and they are inverse equivalences
(`SSet.HomotopyCategory.suspensionEquivalence`).

## Main definitions

* `SSet.HomotopyCategory.suspension ho`, `SSet.HomotopyCategory.loop ho`: the suspension and the
  loop functor on `C.HomotopyCategory`, formed with the zero vertex `o`.
* `SSet.HomotopyCategory.suspensionIsoOfIsCofiberSquare`,
  `SSet.HomotopyCategory.loopIsoOfIsFiberSquare`: the values of these functors on objects are
  given by any cofibre square of an edge `x ⟶ o` and any fibre square of an edge `o ⟶ z`.
* `SSet.HomotopyCategory.nonempty_suspension_iso`, `SSet.HomotopyCategory.nonempty_loop_iso`: the
  same for a colimit cocone under a span `o ⟵ x ⟶ o` and a limit cone over a cospan `o ⟶ z ⟵ o`,
  written as maps out of joins.
* `SSet.HomotopyCategory.suspension_map_comp_suspensionObjIso_hom`,
  `SSet.HomotopyCategory.loop_map_comp_loopObjIso_hom`: the functors on compatible morphisms.

## Implementation notes

A choice of a pushout square for each object does not determine the suspension of a homotopy class
of edges, so the functor is not defined by such a choice. Instead, since `o` is terminal, the
homotopy category of the cones `o ⟵ x ⟶ o` is equivalent to that of `C`, and since `o` is initial,
so is that of the cocones `o ⟶ z ⟵ o` (`SSet.slice.rlp_monomorphisms_π_of_forall_isTerminalVertex`,
`SSet.coslice.rlp_monomorphisms_π_of_forall_isInitialVertex`).
The suspension functor is the composite of these equivalences with
`SSet.IsStable.sliceCosliceEquivalence`, which completes a cone to a pushout square.

## References

* J. Lurie, *Higher Algebra*, §1.1.2.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace SSet

namespace HomotopyCategory

open slice IsStable

variable {C : SSet.{u}} [Quasicategory C]

variable [IsStable C] {o : C _⦋0⦌} (ho : C.IsZeroVertex o)

/-- The **suspension equivalence** of the homotopy category of a stable quasicategory, formed with
the zero vertex `o`. -/
noncomputable def suspensionEquivalence : C.HomotopyCategory ≌ C.HomotopyCategory :=
  have := isEquivalence_mapHomotopyCategory_slice_π ho.isTerminalVertex ho.isTerminalVertex
  have := isEquivalence_mapHomotopyCategory_coslice_π ho.isInitialVertex ho.isInitialVertex
  (mapHomotopyCategory (slice.π (boundary.descOne o o))).asEquivalence.symm.trans
    ((sliceCosliceEquivalence _).trans
      (mapHomotopyCategory (coslice.π (boundary.descOne o o))).asEquivalence)

/-- The **suspension functor** on the homotopy category of a stable quasicategory. -/
noncomputable def suspension : C.HomotopyCategory ⥤ C.HomotopyCategory :=
  (suspensionEquivalence ho).functor

/-- The **loop functor** on the homotopy category of a stable quasicategory. -/
noncomputable def loop : C.HomotopyCategory ⥤ C.HomotopyCategory :=
  (suspensionEquivalence ho).inverse

/-- The functor of the suspension equivalence is the suspension functor. -/
@[simp]
lemma suspensionEquivalence_functor : (suspensionEquivalence ho).functor = suspension ho :=
  (rfl)

/-- The inverse of the suspension equivalence is the loop functor. -/
@[simp]
lemma suspensionEquivalence_inverse : (suspensionEquivalence ho).inverse = loop ho :=
  (rfl)

instance : (suspension ho).IsEquivalence :=
  (suspensionEquivalence ho).isEquivalence_functor

instance : (loop ho).IsEquivalence :=
  (suspensionEquivalence ho).isEquivalence_inverse

/-! ### Suspensions and loop objects from squares -/

/-- On the homotopy category of cones over the pair `o`, `o`, the suspension functor sends a cone
to the cone point of its colimit cocone. -/
private noncomputable def sliceCompSuspensionIso :
    mapHomotopyCategory (slice.π (boundary.descOne o o)) ⋙ suspension ho ≅
      under.colimitFunctor (colimitCocone _) (isInitialVertex_colimitCocone _) ⋙
        mapHomotopyCategory (coslice.π (boundary.descOne o o)) :=
  have := isEquivalence_mapHomotopyCategory_slice_π ho.isTerminalVertex ho.isTerminalVertex
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (mapHomotopyCategory (slice.π (boundary.descOne o o))).asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _ ≪≫
        Functor.isoWhiskerRight (eqToIso (sliceCosliceEquivalence_functor _)) _

/-- The suspension of the cone point of a cone `x` over the pair `o`, `o` is the cone point of any
colimit cocone under `x`. -/
noncomputable def suspensionObjIso {x : (slice (boundary.descOne o o)) _⦋0⦌}
    {e : (under (yonedaEquiv.symm x)) _⦋0⦌} (he : IsInitialVertex e) :
    (suspension ho).obj (mk ((slice.π _).app _ x)) ≅
      mk ((coslice.π _).app _ ((under.π _).app _ e)) :=
  (sliceCompSuspensionIso ho).app (mk x) ≪≫
    (mapHomotopyCategory (coslice.π (boundary.descOne o o))).mapIso
      (under.isoOfIsInitialVertex (Iso.refl _) (isInitialVertex_colimitCocone _ x) he)

/-- The suspension functor on morphisms: if a morphism `φ` of cones over the pair `o`, `o` is
compatible with a morphism `ψ` of their colimit cocones, then the suspension of the underlying
morphism of `φ` is the underlying morphism of `ψ`. -/
lemma suspension_map_comp_suspensionObjIso_hom {x x' : (slice (boundary.descOne o o)) _⦋0⦌}
    {e : (under (yonedaEquiv.symm x)) _⦋0⦌} {e' : (under (yonedaEquiv.symm x')) _⦋0⦌}
    (he : IsInitialVertex e) (he' : IsInitialVertex e') {φ : mk x ⟶ mk x'}
    {ψ : mk ((under.π _).app _ e) ⟶ mk ((under.π _).app _ e')} (h : under.Compatible e e' φ ψ) :
    (suspension ho).map ((mapHomotopyCategory (slice.π _)).map φ) ≫ (suspensionObjIso ho he').hom =
      (suspensionObjIso ho he).hom ≫ (mapHomotopyCategory (coslice.π _)).map ψ := by
  have h₁ := (sliceCompSuspensionIso ho).hom.naturality φ
  have h₂ := congrArg (mapHomotopyCategory (coslice.π (boundary.descOne o o))).map
    (under.colimitFunctor_map_comp_isoOfIsInitialVertex_hom _ (isInitialVertex_colimitCocone _)
      he he' h)
  have h₃ := (Functor.map_comp _ _ _).symm.trans (h₂.trans (Functor.map_comp _ _ _))
  exact ((reassoc_of% h₁) _).trans ((congrArg _ h₃).trans (Category.assoc _ _ _).symm)

private noncomputable def cosliceCompLoopIso :
    mapHomotopyCategory (coslice.π (boundary.descOne o o)) ⋙ loop ho ≅
      (sliceCosliceEquivalence (boundary.descOne o o)).inverse ⋙
        mapHomotopyCategory (slice.π (boundary.descOne o o)) :=
  have := isEquivalence_mapHomotopyCategory_coslice_π ho.isInitialVertex ho.isInitialVertex
  Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    (mapHomotopyCategory (coslice.π (boundary.descOne o o))).asEquivalence.funInvIdAssoc
      ((sliceCosliceEquivalence (boundary.descOne o o)).inverse ⋙
        mapHomotopyCategory (slice.π (boundary.descOne o o)))

section

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C}

-- The counit identifies the chosen colimit cocone over the inverse image of z with z.
private noncomputable def inverseCoconeIso (z : (coslice p) _⦋0⦌) :
    mk ((under.π _).app _ (colimitCocone p
      (objEquiv ((sliceCosliceEquivalence p).inverse.obj (mk z))))) ≅ mk z :=
  (Functor.isoWhiskerLeft (sliceCosliceEquivalence p).inverse
    (eqToIso (sliceCosliceEquivalence_functor p).symm) ≪≫
      (sliceCosliceEquivalence p).counitIso).app (mk z)

private lemma inverseCoconeIso_naturality {z z' : (coslice p) _⦋0⦌} (ψ : mk z ⟶ mk z') :
    (under.colimitFunctor (colimitCocone p) (isInitialVertex_colimitCocone p)).map
        ((sliceCosliceEquivalence p).inverse.map ψ) ≫ (inverseCoconeIso z').hom =
      (inverseCoconeIso z).hom ≫ ψ := by
  exact (Functor.isoWhiskerLeft (sliceCosliceEquivalence p).inverse
    (eqToIso (sliceCosliceEquivalence_functor p).symm) ≪≫
      (sliceCosliceEquivalence p).counitIso).hom.naturality ψ

-- Compare an arbitrary limit cone with the chosen bicartesian cone over the inverse image.
private noncomputable def inverseConeIso {z : (coslice p) _⦋0⦌}
    {e : (coslice.over (yonedaEquiv.symm z)) _⦋0⦌} (he : IsTerminalVertex e) :
    (sliceCosliceEquivalence p).inverse.obj (mk z) ≅ mk ((coslice.over.π _).app _ e) :=
  (coslice.over.exists_iso_compatible (isTerminalVertex_toOver_colimitCocone p _)
    he (under.π_app_toOver _) rfl (inverseCoconeIso z)).choose

private lemma compatible_inverseConeIso {z : (coslice p) _⦋0⦌}
    {e : (coslice.over (yonedaEquiv.symm z)) _⦋0⦌} (he : IsTerminalVertex e) :
    coslice.over.Compatible
      (under.toOver (colimitCocone p
        (objEquiv ((sliceCosliceEquivalence p).inverse.obj (mk z))))) e
      (under.π_app_toOver _) rfl (inverseConeIso he).hom (inverseCoconeIso z).hom :=
  (coslice.over.exists_iso_compatible (isTerminalVertex_toOver_colimitCocone p _)
    he (under.π_app_toOver _) rfl (inverseCoconeIso z)).choose_spec

private lemma inverseConeIso_naturality {z z' : (coslice p) _⦋0⦌}
    {e : (coslice.over (yonedaEquiv.symm z)) _⦋0⦌}
    {e' : (coslice.over (yonedaEquiv.symm z')) _⦋0⦌}
    (he : IsTerminalVertex e) (he' : IsTerminalVertex e')
    {φ : mk ((coslice.over.π _).app _ e) ⟶ mk ((coslice.over.π _).app _ e')}
    {ψ : mk z ⟶ mk z'} (h : coslice.over.Compatible e e' rfl rfl φ ψ) :
    (sliceCosliceEquivalence p).inverse.map ψ ≫ (inverseConeIso he').hom =
      (inverseConeIso he).hom ≫ φ := by
  -- Both composites are compatible with the counit followed by ψ; uniqueness of limits applies.
  have hF := (under.compatible_toOver_iff).2
    ((under.colimitFunctor_map_eq_iff (colimitCocone p) (isInitialVertex_colimitCocone p)
      ((sliceCosliceEquivalence p).inverse.map ψ) _).1 rfl)
  have hL := hF.comp (compatible_inverseConeIso he')
  exact hL.unique_left he' ((inverseCoconeIso_naturality (p := p) ψ).symm ▸
    (compatible_inverseConeIso he).comp h)

end

/-- The loop object of the cocone point of `z` under the pair `o`, `o` is the cone point of any
limit cone over `z`. -/
noncomputable def loopObjIso {z : (coslice (boundary.descOne o o)) _⦋0⦌}
    {e : (coslice.over (yonedaEquiv.symm z)) _⦋0⦌} (he : IsTerminalVertex e) :
    (loop ho).obj (mk ((coslice.π _).app _ z)) ≅
      mk ((slice.π _).app _ ((coslice.over.π _).app _ e)) :=
  (cosliceCompLoopIso ho).app (mk z) ≪≫
    (mapHomotopyCategory (slice.π (boundary.descOne o o))).mapIso (inverseConeIso he)

/-- The cone point of a limit cone over a cospan `o ⟶ z ⟵ o`, written as a map
`∂Δ[1] ⋆ Δ[0] ⟶ C`, is the loop object of `z`. -/
lemma nonempty_loop_iso {r : join (∂Δ[1] : SSet.{u}) Δ[0] ⟶ C}
    (hr : join.inl _ _ ≫ r = boundary.descOne o o) {c : (slice r) _⦋0⦌} (hc : slice.IsLimit r c) :
    Nonempty ((loop ho).obj (mk (yonedaEquiv (join.inr _ _ ≫ r))) ≅
      mk ((slice.π r).app _ c)) := by
  let z : (coslice (boundary.descOne o o)) _⦋0⦌ := coslice.objEquiv.symm ⟨r, hr⟩
  have hz : (coslice.homEquiv (yonedaEquiv.symm z)).val = r := by
    rw [← coslice.objEquiv_apply, Equiv.apply_symm_apply]
  have hz' : yonedaEquiv (join.inr _ _ ≫ r) = (coslice.π _).app _ z := by
    rw [coslice.π_app, Equiv.apply_symm_apply]
  let m : slice r ⟶ coslice.over (yonedaEquiv.symm z) := slice.map (𝟙 _) (𝟙 C)
    (by rw [Category.comp_id, Category.id_comp, hz])
  have he : IsTerminalVertex (m.app _ c) :=
    (isTerminalVertex_iff_of_iso (asIso m) c).2 ((slice.isLimit_iff c).1 hc)
  have hm : m ≫ coslice.over.π _ ≫ slice.π _ = slice.π r := by
    rw [← Category.assoc, slice.comp_π, coslice.over.homEquiv_comp_π_coe,
      join.inl_map_assoc, Category.id_comp, ← slice.comp_π, slice.map_π, Category.comp_id]
  rw [hz']
  refine ⟨loopObjIso ho he ≪≫ eqToIso (congrArg mk ?_)⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hm _) c

/-- The cone point of a colimit cocone under a span `o ⟵ x ⟶ o`, written as a map
`Δ[0] ⋆ ∂Δ[1] ⟶ C`, is the suspension of `x`. -/
lemma nonempty_suspension_iso {r : join Δ[0] (∂Δ[1] : SSet.{u}) ⟶ C}
    (hr : join.inr _ _ ≫ r = boundary.descOne o o) {c : (coslice r) _⦋0⦌}
    (hc : coslice.IsColimit r c) :
    Nonempty ((suspension ho).obj (mk (yonedaEquiv (join.inl _ _ ≫ r))) ≅
      mk ((coslice.π r).app _ c)) := by
  let x : (slice (boundary.descOne o o)) _⦋0⦌ := slice.objEquiv.symm ⟨r, hr⟩
  have hx : (slice.homEquiv (yonedaEquiv.symm x)).val = r := by
    rw [← slice.objEquiv_apply, Equiv.apply_symm_apply]
  have hx' : yonedaEquiv (join.inl _ _ ≫ r) = (slice.π _).app _ x := by
    rw [slice.π_app, Equiv.apply_symm_apply]
  let m : coslice r ⟶ slice.under (yonedaEquiv.symm x) := coslice.map (𝟙 _) (𝟙 C)
    (by rw [Category.comp_id, Category.id_comp, hx])
  have he : IsInitialVertex (m.app _ c) :=
    (isInitialVertex_iff_of_iso (asIso m) c).2 ((coslice.isColimit_iff c).1 hc)
  have hm : m ≫ slice.under.π _ ≫ coslice.π _ = coslice.π r := by
    rw [← Category.assoc, coslice.comp_π, slice.under.homEquiv_comp_π_coe,
      join.inr_map_assoc, Category.id_comp, ← coslice.comp_π, coslice.map_π, Category.comp_id]
  rw [hx']
  refine ⟨suspensionObjIso ho he ≪≫ eqToIso (congrArg mk ?_)⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hm _) c

/-- The loop functor on morphisms: compatible morphisms `φ` of limit cones and `ψ` of their
underlying cocones induce the corresponding morphisms between loop objects. -/
lemma loop_map_comp_loopObjIso_hom {z z' : (coslice (boundary.descOne o o)) _⦋0⦌}
    {e : (coslice.over (yonedaEquiv.symm z)) _⦋0⦌}
    {e' : (coslice.over (yonedaEquiv.symm z')) _⦋0⦌}
    (he : IsTerminalVertex e) (he' : IsTerminalVertex e')
    {φ : mk ((coslice.over.π _).app _ e) ⟶ mk ((coslice.over.π _).app _ e')}
    {ψ : mk z ⟶ mk z'} (h : coslice.over.Compatible e e' rfl rfl φ ψ) :
    (loop ho).map ((mapHomotopyCategory (coslice.π _)).map ψ) ≫ (loopObjIso ho he').hom =
      (loopObjIso ho he).hom ≫ (mapHomotopyCategory (slice.π _)).map φ := by
  have h₁ := (cosliceCompLoopIso ho).hom.naturality ψ
  have h₂ := congrArg (mapHomotopyCategory (slice.π (boundary.descOne o o))).map
    (inverseConeIso_naturality he he' h)
  have h₃ := (Functor.map_comp _ _ _).symm.trans (h₂.trans (Functor.map_comp _ _ _))
  exact ((reassoc_of% h₁) _).trans ((congrArg _ h₃).trans (Category.assoc _ _ _).symm)

/-- A pushout square with both corners `o` exhibits its vertex `(1, 1)` as the suspension of its
vertex `(0, 0)`. -/
noncomputable def suspensionIsoOfIsPushoutSquare {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : square.corners τ = boundary.descOne o o) (hτ : IsPushoutSquare τ) :
    (suspension ho).obj (mk (square.vertex τ 0 0)) ≅ mk (square.vertex τ 1 1) :=
  eqToIso (by rw [square.π_toSlice h]) ≪≫
    suspensionObjIso ho ((square.isInitialVertex_toUnder_iff h).2 hτ) ≪≫
      eqToIso (by rw [square.π_toUnder h])

/-- A pullback square with both corners `o` exhibits its vertex `(0, 0)` as the loop object of its
vertex `(1, 1)`. -/
noncomputable def loopIsoOfIsPullbackSquare {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : square.corners τ = boundary.descOne o o) (hτ : IsPullbackSquare τ) :
    (loop ho).obj (mk (square.vertex τ 1 1)) ≅ mk (square.vertex τ 0 0) :=
  (loop ho).mapIso (suspensionIsoOfIsPushoutSquare ho h
    ((isPullbackSquare_iff_isPushoutSquare τ).1 hτ)).symm ≪≫
      ((suspensionEquivalence ho).unitIso.app _).symm

/-- The suspension of `x` is the cofibre of any edge `x ⟶ o`, read off from any cofibre square. -/
noncomputable def suspensionIsoOfIsCofiberSquare {x : C _⦋0⦌} {f : C.Edge x o}
    {τ : Δ[1] ⊗ Δ[1] ⟶ C} (h : IsCofiberSquare f τ) (h₀ : square.vertex τ 0 1 = o) :
    (suspension ho).obj (mk x) ≅ mk (square.vertex τ 1 1) :=
  eqToIso (by rw [h.vertex_zero_zero]) ≪≫ suspensionIsoOfIsPushoutSquare ho
    (by rw [square.corners_def, h.vertex_one_zero, h₀]) h.isPushoutSquare

/-- The loop object of `z` is the fibre of any edge `o ⟶ z`, read off from any fibre square. -/
noncomputable def loopIsoOfIsFiberSquare {z : C _⦋0⦌} {g : C.Edge o z}
    {τ : Δ[1] ⊗ Δ[1] ⟶ C} (h : IsFiberSquare g τ) (h₀ : square.vertex τ 0 1 = o) :
    (loop ho).obj (mk z) ≅ mk (square.vertex τ 0 0) :=
  eqToIso (by rw [h.vertex_one_one]) ≪≫ loopIsoOfIsPullbackSquare ho
    (by rw [square.corners_def, h.vertex_one_zero, h₀]) h.isPullbackSquare

/-- The suspension of `x` is the chosen cofibre of any edge `x ⟶ o`. -/
noncomputable def suspensionIsoCofiber {x : C _⦋0⦌} (f : C.Edge x o) :
    (suspension ho).obj (mk x) ≅ mk (f.cofiber ho) :=
  suspensionIsoOfIsCofiberSquare ho (f.isCofiberSquare_cofiberSquare ho)
    (f.vertex_cofiberSquare_zero_one ho) ≪≫ eqToIso (by rw [Edge.cofiber_def])

/-- The loop object of `z` is the chosen fibre of any edge `o ⟶ z`. -/
noncomputable def loopIsoFiber {z : C _⦋0⦌} (g : C.Edge o z) :
    (loop ho).obj (mk z) ≅ mk (g.fiber ho) :=
  loopIsoOfIsFiberSquare ho (g.isFiberSquare_fiberSquare ho)
    (g.vertex_fiberSquare_zero_one ho) ≪≫ eqToIso (by rw [Edge.fiber_def])

end HomotopyCategory

end SSet
