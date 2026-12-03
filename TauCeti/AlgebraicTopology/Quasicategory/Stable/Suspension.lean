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

## Implementation notes

A choice of a pushout square for each object does not determine the suspension of a homotopy class
of edges, so the functor is not defined by such a choice. Instead, since `o` is terminal, the
homotopy category of the cones `o ⟵ x ⟶ o` is equivalent to that of `C`, and since `o` is initial,
so is that of the cocones `o ⟶ z ⟵ o` (`SSet.slice.rlp_π_descOne`, `SSet.coslice.rlp_π_descOne`).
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

/-- The homotopy category of cones over two terminal vertices of a quasicategory is equivalent to
the homotopy category of the quasicategory. -/
lemma isEquivalence_mapHomotopyCategory_slice_π {x y : C _⦋0⦌} (hx : C.IsTerminalVertex x)
    (hy : C.IsTerminalVertex y) :
    (mapHomotopyCategory (slice.π (boundary.descOne x y))).IsEquivalence :=
  (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨slice (boundary.descOne x y), slice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (slice.π _))
    (slice.rlp_π_descOne hx hy)).isEquivalence_mapHomotopyCategory

/-- The homotopy category of cocones under two initial vertices of a quasicategory is equivalent
to the homotopy category of the quasicategory. -/
lemma isEquivalence_mapHomotopyCategory_coslice_π {x y : C _⦋0⦌} (hx : C.IsInitialVertex x)
    (hy : C.IsInitialVertex y) :
    (mapHomotopyCategory (coslice.π (boundary.descOne x y))).IsEquivalence :=
  (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨coslice (boundary.descOne x y), coslice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (coslice.π _))
    (coslice.rlp_π_descOne hx hy)).isEquivalence_mapHomotopyCategory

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
noncomputable def sliceCompSuspensionIso :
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
    (suspension ho).obj (mk x) ≅ mk (cofiber f ho) :=
  suspensionIsoOfIsCofiberSquare ho (isCofiberSquare_cofiberSquare f ho)
    (vertex_cofiberSquare_zero_one f ho) ≪≫ eqToIso (by rw [cofiber_def])

/-- The loop object of `z` is the chosen fibre of any edge `o ⟶ z`. -/
noncomputable def loopIsoFiber {z : C _⦋0⦌} (g : C.Edge o z) :
    (loop ho).obj (mk z) ≅ mk (IsStable.fiber g ho) :=
  loopIsoOfIsFiberSquare ho (isFiberSquare_fiberSquare g ho)
    (vertex_fiberSquare_zero_one g ho) ≪≫ eqToIso (by rw [fiber_def])

end HomotopyCategory

end SSet
