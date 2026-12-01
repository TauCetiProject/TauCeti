/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Prism
import TauCeti.CategoryTheory.Category.ULift

/-!
# Homotopies of classifying spaces induced by natural transformations

A natural transformation `η : F ⟶ G` between functors `F G : C ⥤ D` induces a homotopy
`η.classifyingSpaceHomotopy` from `BF` to `BG` (when `C` and `D` live in the same universes):
the realization of the simplicial homotopy of nerves `CategoryTheory.NatTrans.nerveHomotopy`. Its
track at the vertex `[c]` of an object `c` is the edge path of `η.app c`
(`CategoryTheory.NatTrans.classifyingSpaceHomotopy_apply_vertex`). Across arbitrary universes, `η`
induces the homotopy `CategoryTheory.NatTrans.mapOfFunctorHomotopy` between
`classifyingSpace.mapOfFunctor F` and `classifyingSpace.mapOfFunctor G`.

Natural transformations need not have invertible components, and homotopy is symmetric, so
functors joined by a zigzag of natural transformations across arbitrary universes, in either
direction, have homotopic classifying-space maps
(`CategoryTheory.Functor.classifyingSpaceMap_homotopic_of_zigzag`). Hence:

* an adjunction `L ⊣ R` across arbitrary universes makes `mapOfFunctor L` and `mapOfFunctor R`
  mutually inverse homotopy equivalences, through its unit and counit
  (`CategoryTheory.Adjunction.classifyingSpaceHomotopyEquiv`), and so does an equivalence of
  categories (`CategoryTheory.Equivalence.classifyingSpaceHomotopyEquiv`);
* a category in which the identity functor is joined by a zigzag to a constant functor has a
  contractible classifying space
  (`TauCeti.CategoryTheory.contractibleSpace_classifyingSpace_of_zigzag`), as the classifying space
  of a constant functor is constant (`CategoryTheory.Functor.classifyingSpaceMap_const`,
  `TauCeti.CategoryTheory.classifyingSpace.mapOfFunctor_const`). In particular this holds for a
  category with a terminal or an initial object
  (`CategoryTheory.Limits.IsTerminal.contractibleSpace_classifyingSpace`,
  `CategoryTheory.Limits.IsInitial.contractibleSpace_classifyingSpace`). The empty category has
  neither, and its classifying space is empty.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, Prop. 2 and
  its Corollaries 1 and 2.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, 3.2, Example 3.2.1 and
  Example 3.2.2.
-/

public section

open CategoryTheory Simplicial unitInterval TauCeti.CategoryTheory classifyingSpace

universe v₁ u₁ v₂ u₂ v u

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] {F G : C ⥤ D}

/-- The homotopy from `BF` to `BG` induced by a natural transformation `η : F ⟶ G`: the
realization of the simplicial homotopy of nerves given by `η`. -/
noncomputable def classifyingSpaceHomotopy (η : F ⟶ G) :
    TopCat.Homotopy F.classifyingSpaceMap G.classifyingSpaceMap :=
  η.nerveHomotopy.toTop

/-- The homotopy induced by `η` is the realization of the simplicial homotopy of nerves
`η.nerveHomotopy`. -/
theorem classifyingSpaceHomotopy_def (η : F ⟶ G) :
    η.classifyingSpaceHomotopy = η.nerveHomotopy.toTop :=
  (rfl)

/-- The homotopy induced by `η` moves the vertex `[c]` along the edge path of `η.app c`. -/
@[simp]
theorem classifyingSpaceHomotopy_apply_vertex (η : F ⟶ G) (t : I) (c : C) :
    η.classifyingSpaceHomotopy (t, vertex c) = edge (η.app c) t := by
  -- Over the vertex `[c]` the triangulated cylinder traces the vertical edge `{c} × Δ[1]`, which
  -- the simplicial homotopy sends to the edge `η.app c`, whose path is `edge (η.app c)`.
  rw [classifyingSpaceHomotopy_def, SSet.Homotopy.toTop_apply, vertex,
    SSet.toTopPoint_eq_toTopObjMk (X := nerve C) (nerveEquiv.symm c) default,
    SSet.toTopCylinder_toTopObjMk_verticalEdge (X := nerve C) (nerveEquiv.symm c) default t,
    SSet.toTop_map_toTopObjMk, nerveHomotopy_h_app_verticalEdge, edge_eq_toTopPath]
  exact (SSet.Edge.toTopPath_apply _ t).symm

/-- A natural transformation `η : F₀ ⟶ F₁` across arbitrary universes induces a homotopy from
`classifyingSpace.mapOfFunctor F₀` to `classifyingSpace.mapOfFunctor F₁`. -/
noncomputable def mapOfFunctorHomotopy {C₁ : Type u₁} [Category.{v₁} C₁]
    {D₁ : Type u₂} [Category.{v₂} D₁] {F₀ F₁ : C₁ ⥤ D₁} (η : F₀ ⟶ F₁) :
    ContinuousMap.Homotopy (classifyingSpace.mapOfFunctor F₀) (classifyingSpace.mapOfFunctor F₁) :=
  ((ContinuousMap.Homotopy.refl ((classifyingSpace.asSmallHomeomorph.{max u₁ v₁} D₁).symm :
      C(classifyingSpace (AsSmall.{max u₁ v₁} D₁), classifyingSpace D₁))).comp
    ((Functor.whiskerLeft (AsSmall.down : AsSmall.{max u₂ v₂} C₁ ⥤ C₁)
      (Functor.whiskerRight η
        (AsSmall.up : D₁ ⥤ AsSmall.{max u₁ v₁} D₁))).classifyingSpaceHomotopy.compContinuousMap
      (classifyingSpace.asSmallHomeomorph.{max u₂ v₂} C₁ :
        C(classifyingSpace C₁, classifyingSpace (AsSmall.{max u₂ v₂} C₁))))).cast
    (by
      ext p; obtain ⟨n, s, w, rfl⟩ := SSet.exists_toTopObjMk p
      simp [← Functor.comp_mapComposableArrows_obj, AsSmall.up_comp_down_comp_up_comp_down])
    (by
      ext p; obtain ⟨n, s, w, rfl⟩ := SSet.exists_toTopObjMk p
      simp [← Functor.comp_mapComposableArrows_obj, AsSmall.up_comp_down_comp_up_comp_down])

/-- Unfolding formula for `NatTrans.mapOfFunctorHomotopy`. -/
lemma mapOfFunctorHomotopy_apply {C₁ : Type u₁} [Category.{v₁} C₁]
    {D₁ : Type u₂} [Category.{v₂} D₁] {F₀ F₁ : C₁ ⥤ D₁} (η : F₀ ⟶ F₁) (t : I)
    (z : classifyingSpace C₁) :
    η.mapOfFunctorHomotopy (t, z) = (classifyingSpace.asSmallHomeomorph.{max u₁ v₁} D₁).symm
      ((Functor.whiskerLeft (AsSmall.down : AsSmall.{max u₂ v₂} C₁ ⥤ C₁)
        (Functor.whiskerRight η
          (AsSmall.up : D₁ ⥤ AsSmall.{max u₁ v₁} D₁))).classifyingSpaceHomotopy
        (t, classifyingSpace.asSmallHomeomorph.{max u₂ v₂} C₁ z)) := (rfl)

/-- At a vertex `classifyingSpace.vertex c`, `NatTrans.mapOfFunctorHomotopy` traces the edge path
of `η.app c`. -/
@[simp] lemma mapOfFunctorHomotopy_vertex {C₁ : Type u₁} [Category.{v₁} C₁]
    {D₁ : Type u₂} [Category.{v₂} D₁] {F₀ F₁ : C₁ ⥤ D₁} (η : F₀ ⟶ F₁) (t : I) (c : C₁) :
    η.mapOfFunctorHomotopy (t, classifyingSpace.vertex c) =
      classifyingSpace.edge (η.app c) t := by
  simp only [mapOfFunctorHomotopy_apply, classifyingSpace.asSmallHomeomorph_vertex,
    classifyingSpaceHomotopy_apply_vertex, classifyingSpace.edge_apply,
    classifyingSpace.asSmallHomeomorph_symm_toTopObjMk, Equiv.apply_symm_apply,
    Functor.mapComposableArrows_obj_mk₁, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj]
  refine congrArg (SSet.toTopObjMk (X := nerve D₁) · _) (congrArg nerve.objEquiv.symm ?_)
  exact congrArg (fun x ↦ ComposableArrows.mk₁ (η.app x))
    ((AsSmall.down_obj _).trans (AsSmall.up_obj_down.{v₁, u₁, max u₂ v₂} c))

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- Functors joined by a zigzag of natural transformations across arbitrary universes induce
homotopic maps on classifying spaces. -/
theorem classifyingSpaceMap_homotopic_of_zigzag {C₁ : Type u₁} [Category.{v₁} C₁]
    {D₁ : Type u₂} [Category.{v₂} D₁] {F G : C₁ ⥤ D₁} (h : Zigzag F G) :
    (classifyingSpace.mapOfFunctor F).Homotopic (classifyingSpace.mapOfFunctor G) := by
  induction h with
  | refl => exact .refl _
  | tail _ hzag ih =>
    obtain ⟨⟨η⟩⟩ | ⟨⟨η⟩⟩ := hzag
    exacts [ih.trans ⟨η.mapOfFunctorHomotopy⟩, ih.trans ⟨η.mapOfFunctorHomotopy.symm⟩]

/-- The classifying space of the constant functor at `d` is the constant map at the vertex
`[d]`. -/
@[simp]
theorem classifyingSpaceMap_const (d : D) :
    ((Functor.const C).obj d).classifyingSpaceMap.hom = ContinuousMap.const _ (vertex d) := by
  rw [← classifyingSpace.mapOfFunctor_eq_classifyingSpaceMap, classifyingSpace.mapOfFunctor_const]

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C}

/-- An adjunction `L ⊣ R` across arbitrary universes makes the classifying spaces
`classifyingSpace.mapOfFunctor L` and `classifyingSpace.mapOfFunctor R` mutually inverse homotopy
equivalences, through the homotopies induced by its unit and counit. -/
noncomputable def classifyingSpaceHomotopyEquiv (adj : L ⊣ R) :
    ContinuousMap.HomotopyEquiv (classifyingSpace C) (classifyingSpace D) where
  toFun := classifyingSpace.mapOfFunctor L
  invFun := classifyingSpace.mapOfFunctor R
  left_inv := by
    rw [← classifyingSpace.mapOfFunctor_comp, ← classifyingSpace.mapOfFunctor_id]
    exact ⟨adj.unit.mapOfFunctorHomotopy.symm⟩
  right_inv := by
    rw [← classifyingSpace.mapOfFunctor_comp, ← classifyingSpace.mapOfFunctor_id]
    exact ⟨adj.counit.mapOfFunctorHomotopy⟩

/-- The forward continuous map of `Adjunction.classifyingSpaceHomotopyEquiv` is
`classifyingSpace.mapOfFunctor L`. -/
@[simp]
lemma classifyingSpaceHomotopyEquiv_toFun (adj : L ⊣ R) :
    adj.classifyingSpaceHomotopyEquiv.toFun = classifyingSpace.mapOfFunctor L :=
  (rfl)

/-- The inverse continuous map of `Adjunction.classifyingSpaceHomotopyEquiv` is
`classifyingSpace.mapOfFunctor R`. -/
@[simp]
lemma classifyingSpaceHomotopyEquiv_invFun (adj : L ⊣ R) :
    adj.classifyingSpaceHomotopyEquiv.invFun = classifyingSpace.mapOfFunctor R :=
  (rfl)

/-- The homotopy equivalence of an adjunction `L ⊣ R` is `classifyingSpace.mapOfFunctor L`. -/
lemma classifyingSpaceHomotopyEquiv_apply (adj : L ⊣ R) (x : classifyingSpace C) :
    adj.classifyingSpaceHomotopyEquiv x = classifyingSpace.mapOfFunctor L x :=
  (rfl)

/-- The homotopy inverse of the homotopy equivalence of an adjunction `L ⊣ R` is
`classifyingSpace.mapOfFunctor R`. -/
lemma classifyingSpaceHomotopyEquiv_symm_apply (adj : L ⊣ R) (y : classifyingSpace D) :
    adj.classifyingSpaceHomotopyEquiv.symm y = classifyingSpace.mapOfFunctor R y :=
  (rfl)

end CategoryTheory.Adjunction

namespace CategoryTheory.Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- An equivalence of categories `e : C ≌ D` across arbitrary universes induces a homotopy
equivalence of classifying spaces with underlying map `classifyingSpace.mapOfFunctor e.functor`
and homotopy inverse `classifyingSpace.mapOfFunctor e.inverse`. -/
noncomputable def classifyingSpaceHomotopyEquiv (e : C ≌ D) :
    ContinuousMap.HomotopyEquiv (classifyingSpace C) (classifyingSpace D) :=
  e.toAdjunction.classifyingSpaceHomotopyEquiv

/-- The forward continuous map of `Equivalence.classifyingSpaceHomotopyEquiv` is
`classifyingSpace.mapOfFunctor e.functor`. -/
@[simp]
lemma classifyingSpaceHomotopyEquiv_toFun (e : C ≌ D) :
    e.classifyingSpaceHomotopyEquiv.toFun = classifyingSpace.mapOfFunctor e.functor :=
  (rfl)

/-- The inverse continuous map of `Equivalence.classifyingSpaceHomotopyEquiv` is
`classifyingSpace.mapOfFunctor e.inverse`. -/
@[simp]
lemma classifyingSpaceHomotopyEquiv_invFun (e : C ≌ D) :
    e.classifyingSpaceHomotopyEquiv.invFun = classifyingSpace.mapOfFunctor e.inverse :=
  (rfl)

/-- The homotopy equivalence of an equivalence of categories `e` is
`classifyingSpace.mapOfFunctor e.functor`. -/
lemma classifyingSpaceHomotopyEquiv_apply (e : C ≌ D) (x : classifyingSpace C) :
    e.classifyingSpaceHomotopyEquiv x = classifyingSpace.mapOfFunctor e.functor x :=
  (rfl)

/-- The homotopy inverse of the homotopy equivalence of an equivalence of categories `e` is
`classifyingSpace.mapOfFunctor e.inverse`. -/
lemma classifyingSpaceHomotopyEquiv_symm_apply (e : C ≌ D) (y : classifyingSpace D) :
    e.classifyingSpaceHomotopyEquiv.symm y = classifyingSpace.mapOfFunctor e.inverse y :=
  (rfl)

end CategoryTheory.Equivalence

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A category whose identity functor is joined by a zigzag of natural transformations to the
constant functor at some object has a contractible classifying space. -/
theorem contractibleSpace_classifyingSpace_of_zigzag {c : C}
    (h : Zigzag (𝟭 C) ((Functor.const C).obj c)) : ContractibleSpace (classifyingSpace C) := by
  have hc := Functor.classifyingSpaceMap_homotopic_of_zigzag h
  rw [classifyingSpace.mapOfFunctor_id, classifyingSpace.mapOfFunctor_const] at hc
  have : Nonempty C := ⟨c⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨vertex c, hc⟩

end TauCeti.CategoryTheory

namespace CategoryTheory.Limits

open TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A category with a terminal object has a contractible classifying space: the arrows to the
terminal object form a natural transformation from the identity functor to a constant functor. -/
theorem IsTerminal.contractibleSpace_classifyingSpace {t : C} (ht : IsTerminal t) :
    ContractibleSpace (classifyingSpace C) :=
  contractibleSpace_classifyingSpace_of_zigzag (c := t)
    (Zigzag.of_hom ((Functor.isTerminalConst C ht).from (𝟭 C)))

/-- A category with an initial object has a contractible classifying space: the arrows from the
initial object form a natural transformation from a constant functor to the identity functor. -/
theorem IsInitial.contractibleSpace_classifyingSpace {i : C} (hi : IsInitial i) :
    ContractibleSpace (classifyingSpace C) :=
  contractibleSpace_classifyingSpace_of_zigzag (c := i)
    (Zigzag.of_inv ((Functor.isInitialConst C hi).to (𝟭 C)))

/-- A category with a terminal object has a contractible classifying space. -/
instance [HasTerminal C] : ContractibleSpace (classifyingSpace C) :=
  terminalIsTerminal.contractibleSpace_classifyingSpace

/-- A category with an initial object has a contractible classifying space. -/
instance [HasInitial C] : ContractibleSpace (classifyingSpace C) :=
  initialIsInitial.contractibleSpace_classifyingSpace

end CategoryTheory.Limits
