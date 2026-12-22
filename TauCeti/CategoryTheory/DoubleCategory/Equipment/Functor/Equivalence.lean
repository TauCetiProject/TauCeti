/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic
import Mathlib.CategoryTheory.CodiscreteCategory
import TauCeti.CategoryTheory.DoubleCategory.Examples.NonEquipment
import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Terminal
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Instances

/-!
# Equivalences of equipments via tight and hom-category equivalences

For a prelax double functor `F : PrelaxDoubleFunctor D E`, the induced functor
`Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)` on fibers of the source–target
projection identifies strictly with the globular hom-category functor `F.mapHomFunctor a b`
under `LooseArrow.fiberEquivLooseHom`. This identification yields three results from Shulman's
theory of framed bicategories:

1. **Local detection on loose arrows** (Shulman [Sh, Proposition 7.5]): when `srcTgt D` is
   prefibered and `F.mapLooseArrow` preserves cartesian morphisms, faithfulness and fullness of
   `F.mapLooseArrow` follow from those of `F.toFunctor` and of every `F.mapHomFunctor a b`;
   when `srcTgt E` is an isofibration, essential surjectivity follows likewise, so `F.mapLooseArrow`
   is an equivalence whenever `F.toFunctor` and all `F.mapHomFunctor a b` are equivalences.
2. **Bridge with fibered compatible equivalences** (Shulman [Sh, Proposition 7.7]):
   `DblCat.CompatibleEquivalences F` corresponds to a `Functor.CompatibleEquivalence` between
   `srcTgt D` and `srcTgt E` over `e₀.prod e₀`, allowing equivalences to be constructed from
   cartesian functors that are equivalences on tight categories and on all globular hom-categories.
3. **Characterization of equivalences of equipments** (Shulman [Sh, Corollary 7.9]): a pseudo
   double functor `F : D ⟶ E` between equipments is the forward part of an equivalence in `DblCat`
   (equivalently, in `EquipCat`) if and only if `F.toFunctor` is an equivalence of categories and
   every `F.mapHomFunctor a b` is an equivalence of categories.

Two sharpness examples show that neither implication holds for arbitrary pseudo double categories:
`NonEquipment.terminalEquivalence` is an equivalence from a non-equipment to the terminal equipment
whose hom-category functor between its two distinct objects is not an equivalence, and a functor
from the terminal equipment into a codiscrete-tight double category with an extra non-unit loose
arrow at one object is an equivalence on tight categories and on all hom-categories yet fails to
be an equivalence in `DblCat`.

## Main declarations

* `TauCeti.PrelaxDoubleFunctor.looseHomToFiber_comp_mapSquare`: strict intertwining between
  `F.mapHomFunctor a b` and `Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)`.
* `TauCeti.PrelaxDoubleFunctor.faithful_mapLooseArrow_of_isCartesian`,
  `TauCeti.PrelaxDoubleFunctor.full_mapLooseArrow_of_isCartesian`,
  `TauCeti.PrelaxDoubleFunctor.essSurj_mapLooseArrow`,
  `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapLooseArrow_of_isCartesian`, and their
  specializations to `LaxDoubleFunctor` and `PseudoDoubleFunctor` between equipments.
* `TauCeti.DblCat.CompatibleEquivalences.toFiberedCompatibleEquivalence` and
  `TauCeti.DblCat.CompatibleEquivalences.ofFiberedCompatibleEquivalence`: bridge between
  `DblCat.CompatibleEquivalences` and `Functor.CompatibleEquivalence`.
* `TauCeti.DblCat.CompatibleEquivalences.ofFullyFaithfulMapLooseArrow`,
  `TauCeti.DblCat.CompatibleEquivalences.ofIsCartesian`, and
  `TauCeti.DblCat.CompatibleEquivalences.ofEquipments`: lifting constructors for double
  equivalences.
* `CategoryTheory.Bicategory.Equivalence.faithful_mapHomFunctor`,
  `CategoryTheory.Bicategory.Equivalence.full_mapHomFunctor`, and
  `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_isCartesian`,
  `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isEquipment`,
  `TauCeti.EquipCat.equivalenceEquivDblCat`, and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff`.
* `TauCeti.DblCat.exists_equivalence_not_forall_isEquivalence_mapHomFunctor` and
  `TauCeti.DblCat.exists_isEquivalence_tight_mapHomFunctor_not_equivalence`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Propositions 7.5, 7.7, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti.PrelaxDoubleFunctor

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-! ### Identification of fiber functors with `mapHomFunctor` -/

/-- Under `LooseArrow.looseHomToFiber`, the induced fiber functor on `srcTgt` agrees strictly
with `F.mapHomFunctor a b`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.hext (fun _ => Subtype.ext rfl) fun _ _ α => ?_
  refine LooseArrow.fiber_hom_hext (Subtype.ext rfl) (Subtype.ext rfl)
    (heq_of_eq (F.map_id a)) (heq_of_eq (F.map_id b)) ?_
  exact (Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm.trans
    (heq_of_eq (F.mapGlobular_def α).symm)

/-- `F.mapHomFunctor a b` is strictly the conjugate of `Functor.Fiber.mapSquare` by
`LooseArrow.looseHomToFiber` and `LooseArrow.fiberToLooseHom`. -/
theorem mapHomFunctor_eq_fiber_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    F.mapHomFunctor a b =
      LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := by
  rw [← Functor.assoc, F.looseHomToFiber_comp_mapSquare a b, Functor.assoc,
    LooseArrow.looseHomToFiber_comp_fiberToLooseHom, Functor.comp_id]

/-- `Functor.Fiber.mapSquare` is strictly the conjugate of `F.mapHomFunctor a b` by
`LooseArrow.fiberToLooseHom` and `LooseArrow.looseHomToFiber`. -/
theorem fiber_mapSquare_eq_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      LooseArrow.fiberToLooseHom a b ⋙
        F.mapHomFunctor a b ⋙
        LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  rw [← F.looseHomToFiber_comp_mapSquare a b, ← Functor.assoc,
    LooseArrow.fiberToLooseHom_comp_looseHomToFiber, Functor.id_comp]

private theorem isEquivalence_fiberToLooseHom {C : Type u₁} [Category.{v₁} C]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} C] (a b : C) :
    (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
  rw [← LooseArrow.fiberEquivLooseHom_functor]
  exact (LooseArrow.fiberEquivLooseHom a b).isEquivalence_functor

private theorem isEquivalence_looseHomToFiber {C : Type u₁} [Category.{v₁} C]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} C] (a b : C) :
    (LooseArrow.looseHomToFiber a b).IsEquivalence := by
  rw [← LooseArrow.fiberEquivLooseHom_inverse]
  exact (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse

/-- The induced fiber functor on `srcTgt` over `(a, b)` is faithful iff `F.mapHomFunctor a b`
is faithful. -/
theorem faithful_mapSquare_iff_faithful_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Faithful ↔
      (F.mapHomFunctor a b).Faithful := by
  have := isEquivalence_fiberToLooseHom a b
  have := isEquivalence_looseHomToFiber a b
  have := isEquivalence_fiberToLooseHom (F.obj a) (F.obj b)
  have := isEquivalence_looseHomToFiber (F.obj a) (F.obj b)
  constructor
  · intro _
    rw [F.mapHomFunctor_eq_fiber_mapSquare a b]
    infer_instance
  · intro _
    rw [F.fiber_mapSquare_eq_mapHomFunctor a b]
    infer_instance

/-- The induced fiber functor on `srcTgt` over `(a, b)` is full iff `F.mapHomFunctor a b` is
full. -/
theorem full_mapSquare_iff_full_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Full ↔
      (F.mapHomFunctor a b).Full := by
  have := isEquivalence_fiberToLooseHom a b
  have := isEquivalence_looseHomToFiber a b
  have := isEquivalence_fiberToLooseHom (F.obj a) (F.obj b)
  have := isEquivalence_looseHomToFiber (F.obj a) (F.obj b)
  constructor
  · intro _
    rw [F.mapHomFunctor_eq_fiber_mapSquare a b]
    infer_instance
  · intro _
    rw [F.fiber_mapSquare_eq_mapHomFunctor a b]
    infer_instance

/-- The induced fiber functor on `srcTgt` over `(a, b)` is essentially surjective iff
`F.mapHomFunctor a b` is essentially surjective. -/
theorem essSurj_mapSquare_iff_essSurj_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).EssSurj ↔
      (F.mapHomFunctor a b).EssSurj := by
  have := isEquivalence_fiberToLooseHom a b
  have := isEquivalence_looseHomToFiber a b
  have := isEquivalence_fiberToLooseHom (F.obj a) (F.obj b)
  have := isEquivalence_looseHomToFiber (F.obj a) (F.obj b)
  constructor
  · intro _
    rw [F.mapHomFunctor_eq_fiber_mapSquare a b]
    let M := Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)
    exact ⟨fun z =>
      let y := (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).objPreimage z
      let x := M.objPreimage y
      let w := (LooseArrow.looseHomToFiber a b).objPreimage x
      ⟨w, ⟨(LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).mapIso
          (M.mapIso ((LooseArrow.looseHomToFiber a b).objObjPreimageIso x) ≪≫
            M.objObjPreimageIso y) ≪≫
        (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).objObjPreimageIso z⟩⟩⟩
  · intro _
    rw [F.fiber_mapSquare_eq_mapHomFunctor a b]
    let M := F.mapHomFunctor a b
    exact ⟨fun z =>
      let y := (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).objPreimage z
      let x := M.objPreimage y
      let w := (LooseArrow.fiberToLooseHom a b).objPreimage x
      ⟨w, ⟨(LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).mapIso
          (M.mapIso ((LooseArrow.fiberToLooseHom a b).objObjPreimageIso x) ≪≫
            M.objObjPreimageIso y) ≪≫
        (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).objObjPreimageIso z⟩⟩⟩

/-- The induced fiber functor on `srcTgt` over `(a, b)` is an equivalence iff
`F.mapHomFunctor a b` is an equivalence. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have := isEquivalence_fiberToLooseHom a b
  have := isEquivalence_looseHomToFiber a b
  have := isEquivalence_fiberToLooseHom (F.obj a) (F.obj b)
  have := isEquivalence_looseHomToFiber (F.obj a) (F.obj b)
  constructor
  · intro _
    rw [F.mapHomFunctor_eq_fiber_mapSquare a b]
    infer_instance
  · intro _
    rw [F.fiber_mapSquare_eq_mapHomFunctor a b]
    infer_instance

/-! ### Local detection on `mapLooseArrow` (Shulman, Proposition 7.5) -/

/-- A cartesian prelax double functor out of a prefibered source–target projection that is
faithful on tight arrows and on every globular hom-category is faithful on loose arrows. -/
theorem faithful_mapLooseArrow_of_isCartesian (F : PrelaxDoubleFunctor D E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered] [F.toFunctor.Faithful]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u) (F.mapLooseArrow.map φ))
    (h : ∀ a b : D, (F.mapHomFunctor a b).Faithful) : F.mapLooseArrow.Faithful := by
  have : (F.toFunctor.prod F.toFunctor).Faithful :=
    ⟨fun {X Y f g} hfg => Prod.ext
      (F.toFunctor.map_injective (congrArg Prod.fst hfg))
      (F.toFunctor.map_injective (congrArg Prod.snd hfg))⟩
  exact Functor.faithful_of_mapSquare F.mapLooseArrow_comp_srcTgt hcart fun S =>
    (F.faithful_mapSquare_iff_faithful_mapHomFunctor S.1 S.2).mpr (h S.1 S.2)

/-- A cartesian prelax double functor out of a prefibered source–target projection that is full
on tight arrows and on every globular hom-category is full on loose arrows. -/
theorem full_mapLooseArrow_of_isCartesian (F : PrelaxDoubleFunctor D E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered] [F.toFunctor.Full]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u) (F.mapLooseArrow.map φ))
    (h : ∀ a b : D, (F.mapHomFunctor a b).Full) : F.mapLooseArrow.Full := by
  have : (F.toFunctor.prod F.toFunctor).Full :=
    ⟨fun {X Y} φ => ⟨(F.toFunctor.preimage φ.1, F.toFunctor.preimage φ.2),
      Prod.ext (F.toFunctor.map_preimage φ.1) (F.toFunctor.map_preimage φ.2)⟩⟩
  exact Functor.full_of_mapSquare F.mapLooseArrow_comp_srcTgt hcart fun S =>
    (F.full_mapSquare_iff_full_mapHomFunctor S.1 S.2).mpr (h S.1 S.2)

/-- A prelax double functor into an isofibered source–target projection that is essentially
surjective on tight objects and on every globular hom-category is essentially surjective on loose
arrows. -/
theorem essSurj_mapLooseArrow (F : PrelaxDoubleFunctor D E)
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] [F.toFunctor.EssSurj]
    (h : ∀ a b : D, (F.mapHomFunctor a b).EssSurj) : F.mapLooseArrow.EssSurj := by
  have : (F.toFunctor.prod F.toFunctor).EssSurj :=
    ⟨fun Y => ⟨(F.toFunctor.objPreimage Y.1, F.toFunctor.objPreimage Y.2),
      ⟨(F.toFunctor.objObjPreimageIso Y.1).prod (F.toFunctor.objObjPreimageIso Y.2)⟩⟩⟩
  exact Functor.essSurj_of_mapSquare F.mapLooseArrow_comp_srcTgt fun S =>
    (F.essSurj_mapSquare_iff_essSurj_mapHomFunctor S.1 S.2).mpr (h S.1 S.2)

/-- A cartesian prelax double functor from a prefibered source–target projection to an isofibered
one that is an equivalence on tight categories and on every globular hom-category is an equivalence
on categories of loose arrows. -/
theorem isEquivalence_mapLooseArrow_of_isCartesian (F : PrelaxDoubleFunctor D E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u) (F.mapLooseArrow.map φ))
    (h : ∀ a b : D, (F.mapHomFunctor a b).IsEquivalence) : F.mapLooseArrow.IsEquivalence := by
  have : (F.toFunctor.prod F.toFunctor).IsEquivalence :=
    (F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_mapSquare F.mapLooseArrow_comp_srcTgt hcart fun S =>
    (F.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor S.1 S.2).mpr (h S.1 S.2)

end TauCeti.PrelaxDoubleFunctor

namespace TauCeti.LaxDoubleFunctor

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  [IsEquipment D] [IsEquipment E]

/-- A lax double functor between equipments sends `srcTgt D`-cartesian morphisms to
`srcTgt E`-cartesian morphisms. -/
theorem isCartesian_mapLooseArrow_map (F : LaxDoubleFunctor D E)
    {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D} (u : R ⟶ S) (φ : X ⟶ Y)
    [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsCartesian
      ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian (PseudoDoubleCategory.srcTgt D) u φ
  have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
    F.isStronglyCartesian_mapLooseArrow_map u φ
  exact Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
    (PseudoDoubleCategory.srcTgt E) _ _

/-- A lax double functor between equipments that is faithful on tight arrows and on every globular
hom-category is faithful on loose arrows. -/
theorem faithful_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.Faithful]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful :=
  F.toPrelaxDoubleFunctor.faithful_mapLooseArrow_of_isCartesian
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ) h

/-- A lax double functor between equipments that is full on tight arrows and on every globular
hom-category is full on loose arrows. -/
theorem full_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.Full]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full :=
  F.toPrelaxDoubleFunctor.full_mapLooseArrow_of_isCartesian
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ) h

/-- A lax double functor between equipments that is an equivalence on tight categories and on every
globular hom-category is an equivalence on categories of loose arrows. -/
theorem isEquivalence_mapLooseArrow (F : LaxDoubleFunctor D E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence :=
  F.toPrelaxDoubleFunctor.isEquivalence_mapLooseArrow_of_isCartesian
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ) h

end TauCeti.LaxDoubleFunctor

namespace TauCeti.PseudoDoubleFunctor

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  [IsEquipment D] [IsEquipment E]

/-- A pseudo double functor between equipments sends `srcTgt D`-cartesian morphisms to
`srcTgt E`-cartesian morphisms. -/
theorem isCartesian_mapLooseArrow_map (F : PseudoDoubleFunctor D E)
    {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D} (u : R ⟶ S) (φ : X ⟶ Y)
    [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsCartesian
      ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
  F.toLax.isCartesian_mapLooseArrow_map u φ

/-- A pseudo double functor between equipments that is faithful on tight arrows and on every
globular hom-category is faithful on loose arrows. -/
theorem faithful_mapLooseArrow (F : PseudoDoubleFunctor D E) [hF : F.toFunctor.Faithful]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := by
  have : F.toLax.toFunctor.Faithful := hF
  exact F.toLax.faithful_mapLooseArrow h

/-- A pseudo double functor between equipments that is full on tight arrows and on every globular
hom-category is full on loose arrows. -/
theorem full_mapLooseArrow (F : PseudoDoubleFunctor D E) [hF : F.toFunctor.Full]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full := by
  have : F.toLax.toFunctor.Full := hF
  exact F.toLax.full_mapLooseArrow h

/-- A pseudo double functor between equipments that is an equivalence on tight categories and on
every globular hom-category is an equivalence on categories of loose arrows. -/
theorem isEquivalence_mapLooseArrow (F : PseudoDoubleFunctor D E) [hF : F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
  have : F.toLax.toFunctor.IsEquivalence := hF
  exact F.toLax.isEquivalence_mapLooseArrow h

end TauCeti.PseudoDoubleFunctor

/-! ### Bridge with `Functor.CompatibleEquivalence` (Shulman, Proposition 7.7) -/

namespace TauCeti.DblCat.CompatibleEquivalences

open CategoryTheory

variable {D E : DblCat.{u, v, w, x}}

private theorem toFiberedCompatibleEquivalence_inverse_comp {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse := by
  refine CategoryTheory.Functor.hext
    (fun Y => Prod.ext (Functor.congr_obj C.inverse_src Y) (Functor.congr_obj C.inverse_tgt Y))
    fun {Y₁ Y₂} φ => ?_
  have h₁ : (C.looseArrow.inverse.map φ).left ≍ C.tight.inverse.map φ.left :=
    (conj_eqToHom_iff_heq' _ _ _ _).mp (Functor.congr_hom C.inverse_src φ)
  have h₂ : (C.looseArrow.inverse.map φ).right ≍ C.tight.inverse.map φ.right :=
    (conj_eqToHom_iff_heq' _ _ _ _).mp (Functor.congr_hom C.inverse_tgt φ)
  have hpair : ∀ {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : D},
      a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ →
      ∀ (f : (a₁, b₁) ⟶ (c₁, d₁)) (g : (a₂, b₂) ⟶ (c₂, d₂)),
      f.1 ≍ g.1 → f.2 ≍ g.2 → f ≍ g := by
    intro a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ ha hb hc hd f g hf hg
    subst ha hb hc hd
    exact heq_of_eq (Prod.ext (eq_of_heq hf) (eq_of_heq hg))
  exact hpair
    (Functor.congr_obj C.inverse_src Y₁) (Functor.congr_obj C.inverse_tgt Y₁)
    (Functor.congr_obj C.inverse_src Y₂) (Functor.congr_obj C.inverse_tgt Y₂) _ _ h₁ h₂

private theorem toFiberedCompatibleEquivalence_unit_isHomLift {F : D ⟶ E}
    (C : CompatibleEquivalences F) (X : LooseArrow D) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) := by
  have hsrc : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
      PseudoDoubleCategory.src D ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src
  have htgt : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
      PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt
  have hcod₁ : (C.looseArrow.inverse.obj (C.looseArrow.functor.obj X)).src =
      C.tight.inverse.obj (C.tight.functor.obj X.src) :=
    (Functor.congr_obj C.inverse_src _).trans
      (congrArg C.tight.inverse.obj (Functor.congr_obj hsrc X))
  have hcod₂ : (C.looseArrow.inverse.obj (C.looseArrow.functor.obj X)).tgt =
      C.tight.inverse.obj (C.tight.functor.obj X.tgt) :=
    (Functor.congr_obj C.inverse_tgt _).trans
      (congrArg C.tight.inverse.obj (Functor.congr_obj htgt X))
  refine IsHomLift.of_fac' (PseudoDoubleCategory.srcTgt D)
    ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
    (C.looseArrow.unit.app X) rfl (Prod.ext hcod₁ hcod₂) ?_
  refine Prod.ext ?_ ?_
  · have hl := (conj_eqToHom_iff_heq' _ _ rfl hcod₁.symm).mpr (C.unitIso_hom_left X)
    simp only [prod_comp, CategoryTheory.eqToHom_fst, eqToHom_refl, Category.id_comp]
    simpa [CategoryTheory.Equivalence.prod, CategoryTheory.Equivalence.unit,
      PseudoDoubleCategory.srcTgt] using hl
  · have hr := (conj_eqToHom_iff_heq' _ _ rfl hcod₂.symm).mpr (C.unitIso_hom_right X)
    simp only [prod_comp, CategoryTheory.eqToHom_snd, eqToHom_refl, Category.id_comp]
    simpa [CategoryTheory.Equivalence.prod, CategoryTheory.Equivalence.unit,
      PseudoDoubleCategory.srcTgt] using hr

private theorem toFiberedCompatibleEquivalence_counit_isHomLift {F : D ⟶ E}
    (C : CompatibleEquivalences F) (Y : LooseArrow E) :
    (PseudoDoubleCategory.srcTgt E).IsHomLift
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) := by
  have hsrc : C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
      PseudoDoubleCategory.src D ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src
  have htgt : C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
      PseudoDoubleCategory.tgt D ⋙ C.tight.functor := by
    rw [C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt
  have hdom₁ : (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)).src =
      C.tight.functor.obj (C.tight.inverse.obj Y.src) :=
    (Functor.congr_obj hsrc _).trans
      (congrArg C.tight.functor.obj (Functor.congr_obj C.inverse_src Y))
  have hdom₂ : (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)).tgt =
      C.tight.functor.obj (C.tight.inverse.obj Y.tgt) :=
    (Functor.congr_obj htgt _).trans
      (congrArg C.tight.functor.obj (Functor.congr_obj C.inverse_tgt Y))
  refine IsHomLift.of_fac' (PseudoDoubleCategory.srcTgt E)
    ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
    (C.looseArrow.counit.app Y) (Prod.ext hdom₁ hdom₂) rfl ?_
  refine Prod.ext ?_ ?_
  · have hl := (conj_eqToHom_iff_heq' _ _ hdom₁ rfl).mpr (C.counitIso_hom_left Y)
    simp only [prod_comp, CategoryTheory.eqToHom_fst, eqToHom_refl, Category.comp_id]
    simpa [CategoryTheory.Equivalence.prod, CategoryTheory.Equivalence.counit,
      PseudoDoubleCategory.srcTgt] using hl
  · have hr := (conj_eqToHom_iff_heq' _ _ hdom₂ rfl).mpr (C.counitIso_hom_right Y)
    simp only [prod_comp, CategoryTheory.eqToHom_snd, eqToHom_refl, Category.comp_id]
    simpa [CategoryTheory.Equivalence.prod, CategoryTheory.Equivalence.counit,
      PseudoDoubleCategory.srcTgt] using hr

/-- View compatible double-category equivalences as a fibered compatible equivalence between
`srcTgt D` and `srcTgt E` over `C.tight.prod C.tight`. -/
def toFiberedCompatibleEquivalence {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    have ht : (C.tight.prod C.tight).functor = F.toFunctor.prod F.toFunctor := by
      dsimp only [CategoryTheory.Equivalence.prod]
      rw [C.tight_functor]
    rw [C.looseArrow_functor, ht]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := toFiberedCompatibleEquivalence_inverse_comp C
  unit_isHomLift := toFiberedCompatibleEquivalence_unit_isHomLift C
  counit_isHomLift := toFiberedCompatibleEquivalence_counit_isHomLift C

@[simp]
theorem toFiberedCompatibleEquivalence_equiv {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toFiberedCompatibleEquivalence.equiv = C.looseArrow :=
  (rfl)

private theorem ofFiberedCompatibleEquivalence_inverse_src (e₀ : CategoryTheory.Equivalence D E)
    (e₁ : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀)) :
    e₁.equiv.inverse ⋙ PseudoDoubleCategory.src D =
      PseudoDoubleCategory.src E ⋙ e₀.inverse := by
  have h := congrArg (fun G : LooseArrow E ⥤ D × D => G ⋙ CategoryTheory.Prod.fst D D)
    e₁.inverse_comp
  exact CategoryTheory.Functor.ext
    (fun Y => Functor.congr_obj h Y)
    (fun _ _ φ => by
      have hφ := Functor.congr_hom h φ
      dsimp only [Functor.comp_map, PseudoDoubleCategory.src, PseudoDoubleCategory.srcTgt,
        CategoryTheory.Equivalence.prod, Functor.prod_map] at hφ ⊢
      simpa [Category.assoc, CategoryTheory.eqToHom_fst] using hφ)

private theorem ofFiberedCompatibleEquivalence_inverse_tgt (e₀ : CategoryTheory.Equivalence D E)
    (e₁ : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀)) :
    e₁.equiv.inverse ⋙ PseudoDoubleCategory.tgt D =
      PseudoDoubleCategory.tgt E ⋙ e₀.inverse := by
  have h := congrArg (fun G : LooseArrow E ⥤ D × D => G ⋙ CategoryTheory.Prod.snd D D)
    e₁.inverse_comp
  exact CategoryTheory.Functor.ext
    (fun Y => Functor.congr_obj h Y)
    (fun _ _ φ => by
      have hφ := Functor.congr_hom h φ
      dsimp only [Functor.comp_map, PseudoDoubleCategory.tgt, PseudoDoubleCategory.srcTgt,
        CategoryTheory.Equivalence.prod, Functor.prod_map] at hφ ⊢
      simpa [Category.assoc, CategoryTheory.eqToHom_snd] using hφ)

private theorem ofFiberedCompatibleEquivalence_unitIso_hom_left
    (e₀ : CategoryTheory.Equivalence D E)
    (e₁ : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (X : LooseArrow D) :
    (e₁.equiv.unitIso.hom.app X).left ≍ e₀.unitIso.hom.app X.src := by
  have := e₁.unit_isHomLift X
  have hfac := IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
    ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
    (e₁.equiv.unit.app X)
  have hcod := IsHomLift.codomain_eq (PseudoDoubleCategory.srcTgt D)
    ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
    (e₁.equiv.unit.app X)
  have hl := congrArg Prod.fst hfac
  have hl' : (e₁.equiv.unitIso.hom.app X).left =
      e₀.unitIso.hom.app X.src ≫ eqToHom (congrArg Prod.fst hcod).symm := by
    simp only [prod_comp, CategoryTheory.eqToHom_fst, eqToHom_refl, Category.id_comp] at hl
    exact hl
  exact (conj_eqToHom_iff_heq' _ _ rfl (congrArg Prod.fst hcod).symm).mp
    (by simpa [eqToHom_refl, Category.id_comp, PseudoDoubleCategory.srcTgt] using hl')

private theorem ofFiberedCompatibleEquivalence_unitIso_hom_right
    (e₀ : CategoryTheory.Equivalence D E)
    (e₁ : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (X : LooseArrow D) :
    (e₁.equiv.unitIso.hom.app X).right ≍ e₀.unitIso.hom.app X.tgt := by
  have := e₁.unit_isHomLift X
  have hfac := IsHomLift.fac' (PseudoDoubleCategory.srcTgt D)
    ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
    (e₁.equiv.unit.app X)
  have hcod := IsHomLift.codomain_eq (PseudoDoubleCategory.srcTgt D)
    ((e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
    (e₁.equiv.unit.app X)
  have hr := congrArg Prod.snd hfac
  have hr' : (e₁.equiv.unitIso.hom.app X).right =
      e₀.unitIso.hom.app X.tgt ≫ eqToHom (congrArg Prod.snd hcod).symm := by
    simp only [prod_comp, CategoryTheory.eqToHom_snd, eqToHom_refl, Category.id_comp] at hr
    exact hr
  exact (conj_eqToHom_iff_heq' _ _ rfl (congrArg Prod.snd hcod).symm).mp
    (by simpa [eqToHom_refl, Category.id_comp, PseudoDoubleCategory.srcTgt] using hr')

/-- Recover `DblCat.CompatibleEquivalences F` from a fibered compatible equivalence over a
square base equivalence `e₀.prod e₀`. -/
def ofFiberedCompatibleEquivalence {F : D ⟶ E} (e₀ : CategoryTheory.Equivalence D E)
    (h₀ : e₀.functor = F.toFunctor)
    (e₁ : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (h₁ : e₁.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := e₀
  looseArrow := e₁.equiv
  tight_functor := h₀
  looseArrow_functor := h₁
  inverse_src := ofFiberedCompatibleEquivalence_inverse_src e₀ e₁
  inverse_tgt := ofFiberedCompatibleEquivalence_inverse_tgt e₀ e₁
  unitIso_hom_left := ofFiberedCompatibleEquivalence_unitIso_hom_left e₀ e₁
  unitIso_hom_right := ofFiberedCompatibleEquivalence_unitIso_hom_right e₀ e₁

@[simp]
theorem ofFiberedCompatibleEquivalence_tight {F : D ⟶ E} (e₀ : CategoryTheory.Equivalence D E)
    (h₀ : e₀.functor = F.toFunctor)
    (e₁ : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (h₁ : e₁.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberedCompatibleEquivalence e₀ h₀ e₁ h₁).tight = e₀ :=
  (rfl)

@[simp]
theorem ofFiberedCompatibleEquivalence_looseArrow {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E)
    (h₀ : e₀.functor = F.toFunctor)
    (e₁ : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (h₁ : e₁.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberedCompatibleEquivalence e₀ h₀ e₁ h₁).looseArrow = e₁.equiv :=
  (rfl)

/-- Lift a pseudo double functor `F : D ⟶ E` that is an equivalence on tight categories, full and
faithful on loose arrows, and essentially surjective on every globular hom-category into
`CompatibleEquivalences F`, assuming `srcTgt E` is an isofibration
(Shulman [Sh, Proposition 7.7]). -/
noncomputable def ofFullyFaithfulMapLooseArrow (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    [F.toPrelaxDoubleFunctor.mapLooseArrow.Full]
    [F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).EssSurj) :
    CompatibleEquivalences F :=
  let e₀ : CategoryTheory.Equivalence D E := F.toFunctor.asEquivalence
  let e₁ := Functor.CompatibleEquivalence.ofFullyFaithfulOfFiberwiseEssSurj
    (e₀ := e₀.prod e₀) F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    fun S => (F.toPrelaxDoubleFunctor.essSurj_mapSquare_iff_essSurj_mapHomFunctor S.1 S.2).mpr
      (h S.1 S.2)
  ofFiberedCompatibleEquivalence e₀ rfl e₁
    (Functor.CompatibleEquivalence.ofFullyFaithfulOfFiberwiseEssSurj_equiv_functor _ _)

/-- Lift a cartesian pseudo double functor `F : D ⟶ E` from a prefibered source–target projection
to an isofibered one that is an equivalence on tight categories and on every globular hom-category
into `CompatibleEquivalences F`. -/
noncomputable def ofIsCartesian (F : D ⟶ E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  let e₀ : CategoryTheory.Equivalence D E := F.toFunctor.asEquivalence
  let e₁ := Functor.CompatibleEquivalence.ofMapSquare
    (e₀ := e₀.prod e₀) F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    hcart
    fun S => (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
      S.1 S.2).mpr (h S.1 S.2)
  ofFiberedCompatibleEquivalence e₀ rfl e₁
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)

/-- Lift a pseudo double functor `F : D ⟶ E` between equipments that is an equivalence on tight
categories and on every globular hom-category into `CompatibleEquivalences F`. -/
noncomputable def ofEquipments [IsEquipment D] [IsEquipment E] (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  ofIsCartesian F (fun u φ => F.isCartesian_mapLooseArrow_map u φ) h

end TauCeti.DblCat.CompatibleEquivalences

/-! ### Characterization of equivalences of equipments (Shulman, Corollary 7.9) -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

variable {D E : DblCat.{u, v, w, x}}

/-- The forward functor of an equivalence in `DblCat` is faithful on every globular hom-category. -/
theorem faithful_mapHomFunctor (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful := by
  have : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.Faithful :=
    e.toLooseArrow.isEquivalence_functor.faithful
  have : (Functor.Fiber.mapSquare e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
      (a, b)).Faithful :=
    Functor.Fiber.faithful_mapSquare e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt (a, b)
  exact (e.hom.toPrelaxDoubleFunctor.faithful_mapSquare_iff_faithful_mapHomFunctor a b).mp
    inferInstance

/-- The forward functor of an equivalence in `DblCat` is full on every globular hom-category. -/
theorem full_mapHomFunctor (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).Full := by
  have : e.hom.toPrelaxDoubleFunctor.mapLooseArrow.Full :=
    e.toLooseArrow.isEquivalence_functor.full
  have : (e.hom.toFunctor.prod e.hom.toFunctor).Faithful :=
    (e.toTight.prod e.toTight).isEquivalence_functor.faithful
  have : (Functor.Fiber.mapSquare e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
      (a, b)).Full :=
    Functor.Fiber.full_mapSquare e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt (a, b)
  exact (e.hom.toPrelaxDoubleFunctor.full_mapSquare_iff_full_mapHomFunctor a b).mp inferInstance

/-- If `srcTgt D` is an isofibration (in particular, if `D` is an equipment), the forward functor
of an equivalence in `DblCat` is an equivalence on every globular hom-category. -/
theorem isEquivalence_mapHomFunctor (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have hfib := e.toCompatibleEquivalences.toFiberedCompatibleEquivalence.isEquivalence_mapSquare
    (a, b)
  have key : ∀ {F₁ F₂ : LooseArrow.{u, v, w, x} D ⥤ LooseArrow.{u, v, w, x} E}
      {f₁ f₂ : D × D ⥤ E × E} (w₁ : F₁ ⋙ PseudoDoubleCategory.srcTgt E =
        PseudoDoubleCategory.srcTgt D ⋙ f₁)
      (w₂ : F₂ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₂),
      F₁ = F₂ → f₁ = f₂ → (Functor.Fiber.mapSquare w₁ (a, b)).IsEquivalence →
      (Functor.Fiber.mapSquare w₂ (a, b)).IsEquivalence := by
    intro F₁ F₂ f₁ f₂ w₁ w₂ hF hf h
    subst hF hf
    exact h
  have hl : e.toCompatibleEquivalences.toFiberedCompatibleEquivalence.equiv.functor =
      e.hom.toPrelaxDoubleFunctor.mapLooseArrow := by
    rw [e.toCompatibleEquivalences.toFiberedCompatibleEquivalence_equiv,
      e.toCompatibleEquivalences_looseArrow]
    rfl
  have ht : (e.toCompatibleEquivalences.tight.prod e.toCompatibleEquivalences.tight).functor =
      e.hom.toFunctor.prod e.hom.toFunctor := by
    dsimp only [CategoryTheory.Equivalence.prod]
    rw [e.toCompatibleEquivalences_tight]
    rfl
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    a b).mp (key _ _ hl ht hfib)

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti.DblCat

open CategoryTheory

variable {D E : DblCat.{u, v, w, x}}

/-- Between pseudo double categories whose source–target projections are isofibrations with
`srcTgt D` prefibered, a pseudo double functor `F : D ⟶ E` is part of an equivalence in `DblCat`
iff it is an equivalence on tight categories, preserves cartesian morphisms for `srcTgt`, and is an
equivalence on every globular hom-category. -/
theorem exists_equivalence_hom_eq_iff_isCartesian
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) :
    (∃ e : CategoryTheory.Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        (∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
          [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
          (PseudoDoubleCategory.srcTgt E).IsCartesian
            ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ)) ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.toTight.isEquivalence_functor, ?_, fun a b => e.isEquivalence_mapHomFunctor a b⟩
    intro R S X Y u φ hφ
    have h := e.toCompatibleEquivalences.toFiberedCompatibleEquivalence.isCartesian_map u φ
    rw [e.toCompatibleEquivalences.toFiberedCompatibleEquivalence_equiv,
      e.toCompatibleEquivalences_tight, e.toCompatibleEquivalences_looseArrow] at h
    exact h
  · rintro ⟨hF, hcart, hhom⟩
    exact ⟨(CompatibleEquivalences.ofIsCartesian F hcart hhom).toEquivalence,
      (CompatibleEquivalences.ofIsCartesian F hcart hhom).toEquivalence_hom⟩

/-- A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat`
iff `F.toFunctor` is an equivalence of categories and `F.mapHomFunctor a b` is an equivalence for
all `a b : D` (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_of_isEquipment [IsEquipment D] [IsEquipment E]
    (F : D ⟶ E) :
    (∃ e : CategoryTheory.Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor, fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨hF, hhom⟩
    let C := CompatibleEquivalences.ofEquipments F hhom
    exact ⟨C.toEquivalence, C.toEquivalence_hom⟩

end TauCeti.DblCat

namespace TauCeti.EquipCat

open CategoryTheory

/-- Equivalences in `EquipCat` are the same as equivalences between the underlying objects in
`DblCat`. -/
def equivalenceEquivDblCat (D E : EquipCat.{u, v, w, x}) :
    CategoryTheory.Bicategory.Equivalence D E ≃
      CategoryTheory.Bicategory.Equivalence D.toDblCat E.toDblCat where
  toFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := e.left_triangle }
  invFun e :=
    { hom := e.hom
      inv := e.inv
      unit := e.unit
      counit := e.counit
      left_triangle := e.left_triangle }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivalenceEquivDblCat_hom {D E : EquipCat.{u, v, w, x}}
    (e : CategoryTheory.Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv {D E : EquipCat.{u, v, w, x}}
    (e : CategoryTheory.Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom {D E : EquipCat.{u, v, w, x}}
    (e : CategoryTheory.Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv {D E : EquipCat.{u, v, w, x}}
    (e : CategoryTheory.Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv := (rfl)

/-- A pseudo double functor `F : D ⟶ E` in `EquipCat` is part of an equivalence in `EquipCat` iff
`F.toFunctor` is an equivalence of categories and `F.mapHomFunctor a b` is an equivalence for all
`a b : D` (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : CategoryTheory.Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h : (∃ e : CategoryTheory.Bicategory.Equivalence D E, e.hom = F) ↔
      (∃ e : CategoryTheory.Bicategory.Equivalence D.toDblCat E.toDblCat, e.hom = F) :=
    ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
      fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩
  exact h.trans (DblCat.exists_equivalence_hom_eq_iff_of_isEquipment (D := D.toDblCat)
    (E := E.toDblCat) F)

end TauCeti.EquipCat

/-! ### Sharpness counterexamples -/

namespace TauCeti.DblCat

open CategoryTheory PseudoDoubleCategoryStruct

/-- Forward direction of Corollary 7.9 fails without `IsEquipment D`:
`NonEquipment.terminalEquivalence` is an equivalence in `DblCat` into the terminal equipment, yet
its hom-category functor between the two distinct objects `NonEquipment.left` and
`NonEquipment.right` is not an equivalence. -/
theorem exists_equivalence_not_forall_isEquivalence_mapHomFunctor :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (e : CategoryTheory.Bicategory.Equivalence D E),
      IsEquipment E ∧ ¬ IsEquipment D ∧
        ∃ a b : D, ¬ (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  refine ⟨DblCat.of NonEquipment.TwoObjects, DblCat.terminal, NonEquipment.terminalEquivalence,
    isEquipment_discretePUnit, NonEquipment.not_isEquipment,
    NonEquipment.left, NonEquipment.right, ?_⟩
  intro h
  have : (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
      NonEquipment.left NonEquipment.right).EssSurj := h.essSurj
  let u : LooseHom (Discrete.mk.{0} PUnit.unit.{1}) (Discrete.mk.{0} PUnit.unit.{1}) :=
    looseId.{0, 0, 0, 0} (Discrete.mk.{0} PUnit.unit.{1})
  let m : Loose.{0, 0, 0, 0} NonEquipment.left NonEquipment.right :=
    (NonEquipment.terminalEquivalence.hom.toPrelaxDoubleFunctor.mapHomFunctor
      NonEquipment.left NonEquipment.right).objPreimage u
  exact NonEquipment.left_ne_right
    ((NonEquipment.nonempty_loose_iff.{0} NonEquipment.left NonEquipment.right).mp ⟨m⟩)

private abbrev ExtraLoose := Codiscrete Bool

private def extraLooseType : Bool → Bool → Type
  | false, false => PUnit
  | true, true => Bool
  | _, _ => PEmpty

private def extraLooseIsUnit : ∀ {a b : Bool}, extraLooseType a b → Bool
  | false, false, _ => true
  | true, true, b => !b
  | false, true, x => x.elim
  | true, false, x => x.elim

private def extraLooseId : ∀ a : Bool, extraLooseType a a
  | false => PUnit.unit
  | true => false

private def extraLooseComp : ∀ {a b c : Bool},
    extraLooseType a b → extraLooseType b c → extraLooseType a c
  | false, false, false, _, _ => PUnit.unit
  | true, true, true, x, y => x || y
  | false, false, true, _, y => y.elim
  | false, true, _, x, _ => x.elim
  | true, false, _, x, _ => x.elim
  | true, true, false, _, y => y.elim

private theorem extraLooseIsUnit_id (a : Bool) : extraLooseIsUnit (extraLooseId a) = true := by
  cases a <;> rfl

private theorem extraLooseIsUnit_comp {a b c : Bool}
    (m : extraLooseType a b) (n : extraLooseType b c) :
    extraLooseIsUnit (extraLooseComp m n) = (extraLooseIsUnit m && extraLooseIsUnit n) := by
  cases a <;> cases b <;> cases c <;>
    first | exact m.elim | exact n.elim | (cases m <;> cases n <;> rfl)

private instance : PseudoDoubleCategoryStruct.{0, 0, 0, 0} ExtraLoose where
  Loose a b := extraLooseType a.as b.as
  Cell m n _ _ := PLift (extraLooseIsUnit m = extraLooseIsUnit n)
  looseId a := extraLooseId a.as
  looseComp m n := extraLooseComp m n
  cellId _ := ⟨rfl⟩
  vcomp α β _ _ := ⟨α.down.trans β.down⟩
  unitCell {a c} _ := ⟨(extraLooseIsUnit_id a.as).trans (extraLooseIsUnit_id c.as).symm⟩
  hcomp α β := ⟨by rw [extraLooseIsUnit_comp, extraLooseIsUnit_comp, α.down, β.down]⟩
  leftUnitor m := ⟨by rw [extraLooseIsUnit_comp, extraLooseIsUnit_id, Bool.true_and]⟩
  leftUnitorInv m := ⟨by rw [extraLooseIsUnit_comp, extraLooseIsUnit_id, Bool.true_and]⟩
  rightUnitor m := ⟨by rw [extraLooseIsUnit_comp, extraLooseIsUnit_id, Bool.and_true]⟩
  rightUnitorInv m := ⟨by rw [extraLooseIsUnit_comp, extraLooseIsUnit_id, Bool.and_true]⟩
  associator m n p := ⟨by simp only [extraLooseIsUnit_comp, Bool.and_assoc]⟩
  associatorInv m n p := ⟨by simp only [extraLooseIsUnit_comp, Bool.and_assoc]⟩

private instance extraLooseCellSubsingleton {a b c d : ExtraLoose}
    (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (extraLooseIsUnit m = extraLooseIsUnit n)))

private instance : PseudoDoubleCategory.{0, 0, 0, 0} ExtraLoose where
  id_vcomp _ := Subsingleton.elim _ _
  vcomp_id _ := Subsingleton.elim _ _
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  unitCell_id _ := Subsingleton.elim _ _
  unitCell_comp _ _ _ := Subsingleton.elim _ _
  hcomp_cellId _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ _ _ _ := Subsingleton.elim _ _
  leftUnitor_vcomp_inv _ := Subsingleton.elim _ _
  leftUnitorInv_vcomp _ := Subsingleton.elim _ _
  rightUnitor_vcomp_inv _ := Subsingleton.elim _ _
  rightUnitorInv_vcomp _ := Subsingleton.elim _ _
  associator_vcomp_inv _ _ _ := Subsingleton.elim _ _
  associatorInv_vcomp _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

private theorem not_isEquipment_extraLoose : ¬ IsEquipment ExtraLoose := by
  intro h
  obtain ⟨F⟩ := HasCompanions.nonempty_companion
    (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)).hom
  exact F.loose.elim

private noncomputable def fromTerminalExtraLoose :
    PseudoDoubleFunctor.{0, 0, 0, 0, 0, 0, 0, 0} (Discrete PUnit.{1}) ExtraLoose where
  toFunctor := Codiscrete.functor fun _ => false
  mapLoose _ := PUnit.unit
  mapCell _ := ⟨rfl⟩
  mapCell_id _ := @Subsingleton.elim (PLift _) _ _ _
  mapCell_vcomp _ _ _ _ := @Subsingleton.elim (PLift _) _ _ _
  mapUnit _ :=
    { hom := ⟨rfl⟩
      inv := ⟨rfl⟩
      hom_inv_id := @Subsingleton.elim (PLift _) _ _ _
      inv_hom_id := @Subsingleton.elim (PLift _) _ _ _ }
  mapComp _ _ :=
    { hom := ⟨rfl⟩
      inv := ⟨rfl⟩
      hom_inv_id := @Subsingleton.elim (PLift _) _ _ _
      inv_hom_id := @Subsingleton.elim (PLift _) _ _ _ }
  mapUnit_naturality _ := @Subsingleton.elim (PLift _) _ _ _
  mapComp_naturality _ _ := @Subsingleton.elim (PLift _) _ _ _
  mapComp_assoc _ _ _ := @Subsingleton.elim (PLift _) _ _ _
  mapUnit_left _ := @Subsingleton.elim (PLift _) _ _ _
  mapUnit_right _ := @Subsingleton.elim (PLift _) _ _ _

/-- Backward direction of Corollary 7.9 fails without `IsEquipment E`: there is a pseudo double
functor from the terminal equipment into a non-equipment that is an equivalence on tight categories
and on every globular hom-category, yet is not part of an equivalence in `DblCat`. -/
theorem exists_isEquivalence_tight_mapHomFunctor_not_equivalence :
    ∃ (D E : DblCat.{0, 0, 0, 0}) (F : D ⟶ E),
      IsEquipment D ∧ ¬ IsEquipment E ∧
        F.toFunctor.IsEquivalence ∧
        (∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) ∧
        ¬ ∃ e : CategoryTheory.Bicategory.Equivalence D E, e.hom = F := by
  refine ⟨DblCat.terminal, DblCat.of ExtraLoose, fromTerminalExtraLoose,
    isEquipment_discretePUnit, not_isEquipment_extraLoose, ?_, ?_, ?_⟩
  · exact
      ({ functor := fromTerminalExtraLoose.toFunctor
         inverse := { obj := fun _ => ⟨()⟩, map := fun _ => 𝟙 _ }
         unitIso := NatIso.ofComponents fun _ => Discrete.eqToIso rfl
         counitIso := Codiscrete.natIso } :
        Discrete PUnit.{1} ≌ ExtraLoose).isEquivalence_functor
  · intro a b
    have hsub₁ : Subsingleton (LooseHom a b) :=
      inferInstanceAs (Subsingleton PUnit.{1})
    have hsub₂ : Subsingleton (LooseHom (fromTerminalExtraLoose.obj a)
        (fromTerminalExtraLoose.obj b)) :=
      inferInstanceAs (Subsingleton PUnit.{1})
    exact
      ({ functor := fromTerminalExtraLoose.toPrelaxDoubleFunctor.mapHomFunctor a b
         inverse := { obj := fun _ => (PUnit.unit : LooseHom a b), map := fun _ => PUnit.unit }
         unitIso := NatIso.ofComponents fun _ => eqToIso (hsub₁.elim _ _)
         counitIso := NatIso.ofComponents fun _ => eqToIso (hsub₂.elim _ _) } :
        LooseHom a b ≌
          LooseHom (fromTerminalExtraLoose.obj a)
            (fromTerminalExtraLoose.obj b)).isEquivalence_functor
  · rintro ⟨e, he⟩
    have hess : fromTerminalExtraLoose.toPrelaxDoubleFunctor.mapLooseArrow.EssSurj := by
      rw [← he]
      exact e.toLooseArrow.isEquivalence_functor.essSurj
    let Y : LooseArrow.{0, 0, 0, 0} ExtraLoose := ⟨Codiscrete.mk true, Codiscrete.mk true, true⟩
    let X : LooseArrow.{0, 0, 0, 0} (Discrete PUnit.{1}) :=
      fromTerminalExtraLoose.toPrelaxDoubleFunctor.mapLooseArrow.objPreimage Y
    let iso : fromTerminalExtraLoose.toPrelaxDoubleFunctor.mapLooseArrow.obj X ≅ Y :=
      fromTerminalExtraLoose.toPrelaxDoubleFunctor.mapLooseArrow.objObjPreimageIso Y
    have hunit : extraLooseIsUnit (a := false) (b := false) PUnit.unit =
        extraLooseIsUnit (a := true) (b := true) true :=
      iso.hom.cell.down
    simp only [extraLooseIsUnit] at hunit
    exact Bool.false_ne_true hunit.symm

end TauCeti.DblCat
