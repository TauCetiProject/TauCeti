/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.EquipCat
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Hom-category equivalence criterion for equipments

A prelax double functor `F : PrelaxDoubleFunctor D E` restricts to the fiber functors
`Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)`, which agree under the canonical
equivalences `LooseArrow.fiberEquivLooseHom` with the globular hom-category functors
`F.mapHomFunctor a b`. Thus faithfulness, fullness, essential surjectivity, and being an
equivalence can be transferred interchangeably between the two.

When `D` and `E` are equipments, their source–target functors are fibrations (hence isofibrations)
and lax double functors preserve cartesian morphisms. Combining the fiberwise equivalence
criterion for fibrations with the unpacked equivalence characterization in `DblCat` yields
Shulman's Corollary 7.9: a pseudo double functor `F : D ⟶ E` between equipments is part of an
equivalence (in `DblCat` or in `EquipCat`) if and only if its tight functor `F.toFunctor` is an
equivalence of categories and every hom-category functor `F.mapHomFunctor a b` is an equivalence.

## Main declarations

* `TauCeti.PrelaxDoubleFunctor.looseHomToFiber_comp_mapSquare`,
  `TauCeti.PrelaxDoubleFunctor.faithful_mapSquare_iff`,
  `TauCeti.PrelaxDoubleFunctor.full_mapSquare_iff`,
  `TauCeti.PrelaxDoubleFunctor.essSurj_mapSquare_iff`,
  `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff`: identification of fiber functors on
  `srcTgt` with hom-category functors `mapHomFunctor`.
* `TauCeti.PrelaxDoubleFunctor.faithful_mapHomFunctor`,
  `TauCeti.PrelaxDoubleFunctor.full_mapHomFunctor`,
  `TauCeti.PrelaxDoubleFunctor.essSurj_mapLooseArrow`: fiberwise properties of prelax double
  functors.
* `TauCeti.LaxDoubleFunctor.faithful_mapLooseArrow`,
  `TauCeti.LaxDoubleFunctor.full_mapLooseArrow`,
  `TauCeti.LaxDoubleFunctor.isEquivalence_mapLooseArrow`: fiberwise detection of faithfulness,
  fullness, and equivalences on `mapLooseArrow` for lax double functors between equipments.
* `TauCeti.DblCat.CompatibleEquivalences.toFiberCompatibleEquivalence` and
  `TauCeti.DblCat.CompatibleEquivalences.ofFiberCompatibleEquivalence`: bridge between
  `DblCat.CompatibleEquivalences` and `Functor.CompatibleEquivalence` on `srcTgt`.
* `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`: forward direction for any
  double equivalence out of a double category whose `srcTgt` is an isofibration.
* `TauCeti.DblCat.compatibleEquivalencesOfMapHomFunctor`,
  `TauCeti.DblCat.equivalenceOfMapHomFunctor`, and
  `TauCeti.DblCat.exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor`:
  hom-category equivalence criterion in `DblCat`.
* `TauCeti.EquipCat.equivalenceEquivDblCat` and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor`:
  the corresponding equivalence and criterion in `EquipCat`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Propositions 7.5 and 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

/-! ### Fiber squares and hom-category functors -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Under `LooseArrow.looseHomToFiber`, the fiber functor induced by `F.mapLooseArrow` over
`(a, b)` coincides strictly with `F.mapHomFunctor a b`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun {m n} α => heq_of_eq ?_
  apply Functor.Fiber.hom_ext
  simp only [CategoryTheory.Functor.comp_map, Functor.Fiber.fiberInclusion_map_mapSquare_map,
    LooseArrow.looseHomToFiber_map, mapLooseArrow_map, mapHomFunctor_map]
  exact LooseArrow.Hom.ext (F.map_id a) (F.map_id b) (mapGlobular_def F α).symm

private theorem mapHomFunctor_eq_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    F.mapHomFunctor a b =
      LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) := by
  rw [← CategoryTheory.Functor.assoc, F.looseHomToFiber_comp_mapSquare a b,
    CategoryTheory.Functor.assoc, LooseArrow.looseHomToFiber_comp_fiberToLooseHom,
    CategoryTheory.Functor.comp_id]

private theorem mapSquare_eq_comp_mapHomFunctor (F : PrelaxDoubleFunctor D E) (a b : D) :
    Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      LooseArrow.fiberToLooseHom a b ⋙
        F.mapHomFunctor a b ⋙
        LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  rw [← F.looseHomToFiber_comp_mapSquare a b, ← CategoryTheory.Functor.assoc,
    LooseArrow.fiberToLooseHom_comp_looseHomToFiber, CategoryTheory.Functor.id_comp]

private theorem isEquivalence_looseHomToFiber (X : Type u) [Category.{v} X]
    [PseudoDoubleCategory.{u, v, w, x} X] (a b : X) :
    (LooseArrow.looseHomToFiber a b).IsEquivalence := by
  rw [← LooseArrow.fiberEquivLooseHom_inverse a b]
  exact (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse

private theorem isEquivalence_fiberToLooseHom (X : Type u) [Category.{v} X]
    [PseudoDoubleCategory.{u, v, w, x} X] (a b : X) :
    (LooseArrow.fiberToLooseHom a b).IsEquivalence := by
  rw [← LooseArrow.fiberEquivLooseHom_functor a b]
  exact (LooseArrow.fiberEquivLooseHom a b).isEquivalence_functor

/-- Faithfulness of the fiber functor over `(a, b)` is equivalent to faithfulness of
`F.mapHomFunctor a b`. -/
theorem faithful_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Faithful ↔
      (F.mapHomFunctor a b).Faithful := by
  have := isEquivalence_looseHomToFiber D a b
  have := isEquivalence_fiberToLooseHom D a b
  have := isEquivalence_looseHomToFiber E (F.obj a) (F.obj b)
  have := isEquivalence_fiberToLooseHom E (F.obj a) (F.obj b)
  exact ⟨fun _ => by rw [F.mapHomFunctor_eq_comp_mapSquare a b]; infer_instance,
    fun _ => by rw [F.mapSquare_eq_comp_mapHomFunctor a b]; infer_instance⟩

/-- Fullness of the fiber functor over `(a, b)` is equivalent to fullness of
`F.mapHomFunctor a b`. -/
theorem full_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).Full ↔
      (F.mapHomFunctor a b).Full := by
  have := isEquivalence_looseHomToFiber D a b
  have := isEquivalence_fiberToLooseHom D a b
  have := isEquivalence_looseHomToFiber E (F.obj a) (F.obj b)
  have := isEquivalence_fiberToLooseHom E (F.obj a) (F.obj b)
  exact ⟨fun _ => by rw [F.mapHomFunctor_eq_comp_mapSquare a b]; infer_instance,
    fun _ => by rw [F.mapSquare_eq_comp_mapHomFunctor a b]; infer_instance⟩

/-- Essential surjectivity of the fiber functor over `(a, b)` is equivalent to essential
surjectivity of `F.mapHomFunctor a b`. -/
theorem essSurj_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).EssSurj ↔
      (F.mapHomFunctor a b).EssSurj := by
  have := isEquivalence_looseHomToFiber D a b
  have := isEquivalence_fiberToLooseHom D a b
  have := isEquivalence_looseHomToFiber E (F.obj a) (F.obj b)
  have := isEquivalence_fiberToLooseHom E (F.obj a) (F.obj b)
  exact ⟨fun _ => by rw [F.mapHomFunctor_eq_comp_mapSquare a b]; infer_instance,
    fun _ => by rw [F.mapSquare_eq_comp_mapHomFunctor a b]; infer_instance⟩

/-- The fiber functor over `(a, b)` is an equivalence iff `F.mapHomFunctor a b` is an
equivalence. -/
theorem isEquivalence_mapSquare_iff (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have := isEquivalence_looseHomToFiber D a b
  have := isEquivalence_fiberToLooseHom D a b
  have := isEquivalence_looseHomToFiber E (F.obj a) (F.obj b)
  have := isEquivalence_fiberToLooseHom E (F.obj a) (F.obj b)
  exact ⟨fun _ => by rw [F.mapHomFunctor_eq_comp_mapSquare a b]; infer_instance,
    fun _ => by rw [F.mapSquare_eq_comp_mapHomFunctor a b]; infer_instance⟩

/-- If `F.mapLooseArrow` is faithful, then every hom-category functor `F.mapHomFunctor a b` is
faithful. -/
theorem faithful_mapHomFunctor (F : PrelaxDoubleFunctor D E) [F.mapLooseArrow.Faithful]
    (a b : D) : (F.mapHomFunctor a b).Faithful :=
  (F.faithful_mapSquare_iff a b).mp
    (Functor.Fiber.faithful_mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

/-- If `F.mapLooseArrow` is full and `F.toFunctor` is faithful, then every hom-category functor
`F.mapHomFunctor a b` is full. -/
theorem full_mapHomFunctor (F : PrelaxDoubleFunctor D E) [F.mapLooseArrow.Full]
    [F.toFunctor.Faithful] (a b : D) : (F.mapHomFunctor a b).Full := by
  have : (F.toFunctor.prod F.toFunctor).Faithful :=
    { map_injective := fun h => Prod.hom_ext
        (F.toFunctor.map_injective (congrArg _root_.Prod.fst h))
        (F.toFunctor.map_injective (congrArg _root_.Prod.snd h)) }
  exact (F.full_mapSquare_iff a b).mp
    (Functor.Fiber.full_mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

/-- If `srcTgt E` is an isofibration, `F.toFunctor` is essentially surjective, and every
`F.mapHomFunctor a b` is essentially surjective, then `F.mapLooseArrow` is essentially
surjective (Shulman [Sh, Proposition 7.5]). -/
theorem essSurj_mapLooseArrow (F : PrelaxDoubleFunctor D E)
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] [F.toFunctor.EssSurj]
    (h : ∀ a b : D, (F.mapHomFunctor a b).EssSurj) : F.mapLooseArrow.EssSurj := by
  have : (F.toFunctor.prod F.toFunctor).EssSurj :=
    { mem_essImage := fun ⟨a, b⟩ =>
        ⟨(F.toFunctor.objPreimage a, F.toFunctor.objPreimage b),
          ⟨Iso.prod (F.toFunctor.objObjPreimageIso a) (F.toFunctor.objObjPreimageIso b)⟩⟩ }
  exact Functor.essSurj_of_mapSquare F.mapLooseArrow_comp_srcTgt
    fun ⟨a, b⟩ => (F.essSurj_mapSquare_iff a b).mpr (h a b)

end PrelaxDoubleFunctor

/-! ### Lax double functors between equipments -/

namespace LaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A lax double functor between equipments whose tight functor and hom-category functors are
faithful induces a faithful functor on loose arrows (Shulman [Sh, Proposition 7.7]). -/
theorem faithful_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.Faithful]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Faithful) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Faithful := by
  have : (F.toFunctor.prod F.toFunctor).Faithful :=
    { map_injective := fun heq => Prod.hom_ext
        (F.toFunctor.map_injective (congrArg _root_.Prod.fst heq))
        (F.toFunctor.map_injective (congrArg _root_.Prod.snd heq)) }
  exact Functor.faithful_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
    fun ⟨a, b⟩ => (F.toPrelaxDoubleFunctor.faithful_mapSquare_iff a b).mpr (h a b)

/-- A lax double functor between equipments whose tight functor and hom-category functors are
full induces a full functor on loose arrows (Shulman [Sh, Proposition 7.7]). -/
theorem full_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.Full]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).Full) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.Full := by
  have : (F.toFunctor.prod F.toFunctor).Full :=
    { map_surjective := fun ⟨f, g⟩ => by
        obtain ⟨f', hf'⟩ := F.toFunctor.map_surjective f
        obtain ⟨g', hg'⟩ := F.toFunctor.map_surjective g
        exact ⟨(f', g'), Prod.hom_ext hf' hg'⟩ }
  exact Functor.full_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
    fun ⟨a, b⟩ => (F.toPrelaxDoubleFunctor.full_mapSquare_iff a b).mpr (h a b)

/-- A lax double functor between equipments whose tight functor and hom-category functors are
equivalences induces an equivalence on categories of loose arrows
(Shulman [Sh, Propositions 7.5 and 7.7]). -/
theorem isEquivalence_mapLooseArrow [IsEquipment D] [IsEquipment E] (F : LaxDoubleFunctor D E)
    [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    F.toPrelaxDoubleFunctor.mapLooseArrow.IsEquivalence := by
  have : (F.toFunctor.prod F.toFunctor).IsEquivalence :=
    (F.toFunctor.asEquivalence.prod F.toFunctor.asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_mapSquare F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
    (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
    fun ⟨a, b⟩ => (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mpr (h a b)

end LaxDoubleFunctor

/-! ### Bridge between compatible equivalences -/

namespace DblCat.CompatibleEquivalences

private theorem isHomLift_srcTgt_of_heq {X : Type u} [Category.{v} X]
    [PseudoDoubleCategory.{u, v, w, x} X]
    {A B : LooseArrow.{u, v, w, x} X} {a₁ a₂ b₁ b₂ : X}
    (ha : (PseudoDoubleCategory.srcTgt X).obj A = (a₁, a₂))
    (hb : (PseudoDoubleCategory.srcTgt X).obj B = (b₁, b₂))
    (f : a₁ ⟶ b₁) (g : a₂ ⟶ b₂) (φ : A ⟶ B)
    (hl : φ.left ≍ f) (hr : φ.right ≍ g) :
    (PseudoDoubleCategory.srcTgt X).IsHomLift (CategoryTheory.Prod.mkHom f g) φ := by
  rcases A with ⟨sx, tx, mx⟩
  rcases B with ⟨sy, ty, my⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  exact LooseArrow.isHomLift_srcTgt_mk φ.left φ.right φ.cell

private theorem heq_of_isHomLift_srcTgt {X : Type u} [Category.{v} X]
    [PseudoDoubleCategory.{u, v, w, x} X]
    {A B : LooseArrow.{u, v, w, x} X} {R S : X × X} (u : R ⟶ S) (φ : A ⟶ B)
    [(PseudoDoubleCategory.srcTgt X).IsHomLift u φ] :
    φ.left ≍ u.1 ∧ φ.right ≍ u.2 := by
  subst_hom_lift (PseudoDoubleCategory.srcTgt X) u φ
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem prod_mk_heq {X : Type u} [Category.{v} X]
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : X}
    {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂} {f' : a₁' ⟶ b₁'} {g' : a₂' ⟶ b₂'}
    (ha₁ : a₁ = a₁') (ha₂ : a₂ = a₂') (hb₁ : b₁ = b₁') (hb₂ : b₂ = b₂')
    (hf : f ≍ f') (hg : g ≍ g') :
    ((f, g) : (a₁, a₂) ⟶ (b₁, b₂)) ≍ ((f', g') : (a₁', a₂') ⟶ (b₁', b₂')) := by
  subst ha₁ ha₂ hb₁ hb₂
  exact heq_of_eq (Prod.hom_ext (eq_of_heq hf) (eq_of_heq hg))

variable {D E : DblCat.{u, v, w, x}}

private theorem inverse_comp_srcTgt {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse := by
  refine CategoryTheory.Functor.hext
    (fun Y => Prod.ext (CategoryTheory.Functor.congr_obj C.inverse_src Y)
      (CategoryTheory.Functor.congr_obj C.inverse_tgt Y))
    fun {Y₁ Y₂} φ => ?_
  have hs : (C.looseArrow.inverse.map φ).left ≍ C.tight.inverse.map φ.left :=
    (conj_eqToHom_iff_heq'
      ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.src D).map φ)
      ((PseudoDoubleCategory.src E ⋙ C.tight.inverse).map φ)
      (CategoryTheory.Functor.congr_obj C.inverse_src Y₁)
      (CategoryTheory.Functor.congr_obj C.inverse_src Y₂).symm).mp
      (CategoryTheory.Functor.congr_hom C.inverse_src φ)
  have ht : (C.looseArrow.inverse.map φ).right ≍ C.tight.inverse.map φ.right :=
    (conj_eqToHom_iff_heq'
      ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.tgt D).map φ)
      ((PseudoDoubleCategory.tgt E ⋙ C.tight.inverse).map φ)
      (CategoryTheory.Functor.congr_obj C.inverse_tgt Y₁)
      (CategoryTheory.Functor.congr_obj C.inverse_tgt Y₂).symm).mp
      (CategoryTheory.Functor.congr_hom C.inverse_tgt φ)
  exact prod_mk_heq
    (CategoryTheory.Functor.congr_obj C.inverse_src Y₁)
    (CategoryTheory.Functor.congr_obj C.inverse_tgt Y₁)
    (CategoryTheory.Functor.congr_obj C.inverse_src Y₂)
    (CategoryTheory.Functor.congr_obj C.inverse_tgt Y₂) hs ht

private theorem unit_isHomLift_srcTgt {F : D ⟶ E} (C : CompatibleEquivalences F)
    (X : LooseArrow D) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) := by
  have hcod : (PseudoDoubleCategory.srcTgt D).obj
      ((C.looseArrow.functor ⋙ C.looseArrow.inverse).obj X) =
      ((C.tight.prod C.tight).functor ⋙ (C.tight.prod C.tight).inverse).obj
        ((PseudoDoubleCategory.srcTgt D).obj X) :=
    Prod.ext
      ((CategoryTheory.Functor.congr_obj C.inverse_src (C.looseArrow.functor.obj X)).trans
        (congrArg C.tight.inverse.obj (by
          have h1 := CategoryTheory.Functor.congr_obj C.looseArrow_functor X
          have h2 := CategoryTheory.Functor.congr_obj C.tight_functor X.src
          exact (congrArg LooseArrow.src h1).trans h2.symm)))
      ((CategoryTheory.Functor.congr_obj C.inverse_tgt (C.looseArrow.functor.obj X)).trans
        (congrArg C.tight.inverse.obj (by
          have h1 := CategoryTheory.Functor.congr_obj C.looseArrow_functor X
          have h2 := CategoryTheory.Functor.congr_obj C.tight_functor X.tgt
          exact (congrArg LooseArrow.tgt h1).trans h2.symm)))
  exact isHomLift_srcTgt_of_heq rfl hcod
    (C.tight.unitIso.hom.app X.src) (C.tight.unitIso.hom.app X.tgt)
    (C.looseArrow.unit.app X) (C.unitIso_hom_left X) (C.unitIso_hom_right X)

private theorem counit_isHomLift_srcTgt {F : D ⟶ E} (C : CompatibleEquivalences F)
    (Y : LooseArrow E) :
    (PseudoDoubleCategory.srcTgt E).IsHomLift
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) := by
  have hdom : (PseudoDoubleCategory.srcTgt E).obj
      ((C.looseArrow.inverse ⋙ C.looseArrow.functor).obj Y) =
      ((C.tight.prod C.tight).inverse ⋙ (C.tight.prod C.tight).functor).obj
        ((PseudoDoubleCategory.srcTgt E).obj Y) :=
    Prod.ext
      ((congrArg LooseArrow.src (CategoryTheory.Functor.congr_obj C.looseArrow_functor
          (C.looseArrow.inverse.obj Y))).trans
        ((congrArg F.obj (CategoryTheory.Functor.congr_obj C.inverse_src Y)).trans
          (CategoryTheory.Functor.congr_obj C.tight_functor (C.tight.inverse.obj Y.src)).symm))
      ((congrArg LooseArrow.tgt (CategoryTheory.Functor.congr_obj C.looseArrow_functor
          (C.looseArrow.inverse.obj Y))).trans
        ((congrArg F.obj (CategoryTheory.Functor.congr_obj C.inverse_tgt Y)).trans
          (CategoryTheory.Functor.congr_obj C.tight_functor (C.tight.inverse.obj Y.tgt)).symm))
  exact isHomLift_srcTgt_of_heq hdom rfl
    (C.tight.counitIso.hom.app Y.src) (C.tight.counitIso.hom.app Y.tgt)
    (C.looseArrow.counit.app Y) (C.counitIso_hom_left Y) (C.counitIso_hom_right Y)

/-- Package `DblCat.CompatibleEquivalences F` as a `Functor.CompatibleEquivalence` between the
source–target functors over `C.tight.prod C.tight`. -/
-- Exposed so the underlying equivalence and commutativity fields compute in round-trip laws.
@[expose]
def toFiberCompatibleEquivalence {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    rw [C.looseArrow_functor, Equivalence.prod_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := by exact inverse_comp_srcTgt C
  unit_isHomLift := by exact unit_isHomLift_srcTgt C
  counit_isHomLift := by exact counit_isHomLift_srcTgt C

@[simp]
theorem toFiberCompatibleEquivalence_equiv {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toFiberCompatibleEquivalence.equiv = C.looseArrow := (rfl)

/-- Unpack a `Functor.CompatibleEquivalence` between `srcTgt D` and `srcTgt E` over
`tight.prod tight` into `DblCat.CompatibleEquivalences F`. -/
-- Exposed so the unpacked tight and loose-arrow equivalences compute in round-trip laws.
@[expose]
def ofFiberCompatibleEquivalence {F : D ⟶ E} (tight : CategoryTheory.Equivalence D E)
    (htight : tight.functor = F.toFunctor)
    (eFib : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (tight.prod tight))
    (hloose : eFib.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := tight
  looseArrow := eFib.equiv
  tight_functor := htight
  looseArrow_functor := hloose
  inverse_src := by
    rw [← PseudoDoubleCategory.srcTgt_comp_fst D, ← CategoryTheory.Functor.assoc,
      eFib.inverse_comp, CategoryTheory.Functor.assoc]
    rfl
  inverse_tgt := by
    rw [← PseudoDoubleCategory.srcTgt_comp_snd D, ← CategoryTheory.Functor.assoc,
      eFib.inverse_comp, CategoryTheory.Functor.assoc]
    rfl
  unitIso_hom_left X := by
    have := eFib.unit_isHomLift X
    exact (heq_of_isHomLift_srcTgt
      ((tight.prod tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (eFib.equiv.unit.app X)).1
  unitIso_hom_right X := by
    have := eFib.unit_isHomLift X
    exact (heq_of_isHomLift_srcTgt
      ((tight.prod tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (eFib.equiv.unit.app X)).2

@[simp]
theorem ofFiberCompatibleEquivalence_tight {F : D ⟶ E} (tight : CategoryTheory.Equivalence D E)
    (htight : tight.functor = F.toFunctor)
    (eFib : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (tight.prod tight))
    (hloose : eFib.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence tight htight eFib hloose).tight = tight := (rfl)

@[simp]
theorem ofFiberCompatibleEquivalence_looseArrow {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E) (htight : tight.functor = F.toFunctor)
    (eFib : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (tight.prod tight))
    (hloose : eFib.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence tight htight eFib hloose).looseArrow = eFib.equiv := (rfl)

@[simp]
theorem ofFiberCompatibleEquivalence_toFiberCompatibleEquivalence {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    ofFiberCompatibleEquivalence C.tight C.tight_functor C.toFiberCompatibleEquivalence
      C.looseArrow_functor = C :=
  CompatibleEquivalences.ext rfl rfl

@[simp]
theorem toFiberCompatibleEquivalence_ofFiberCompatibleEquivalence {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E) (htight : tight.functor = F.toFunctor)
    (eFib : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E)
      (tight.prod tight))
    (hloose : eFib.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberCompatibleEquivalence tight htight eFib hloose).toFiberCompatibleEquivalence = eFib :=
  Functor.CompatibleEquivalence.ext rfl

end DblCat.CompatibleEquivalences

end TauCeti

/-! ### Hom-category equivalence criterion (Shulman Corollary 7.9) -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

/-- The forward pseudo double functor of an equivalence in `DblCat` out of a double category whose
source–target functor is an isofibration (in particular, an equipment) induces an equivalence on
every globular hom-category (Shulman [Sh, Corollary 7.9]). -/
theorem isEquivalence_mapHomFunctor {D E : DblCat.{u, v, w, x}} (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h := e.toCompatibleEquivalences.toFiberCompatibleEquivalence.isEquivalence_mapSquare (a, b)
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mp (by
    have hsq : ∀ {G₁ G₂ : LooseArrow D ⥤ LooseArrow E} {f₁ f₂ : D × D ⥤ E × E}
        (_ : G₁ = G₂) (_ : f₁ = f₂)
        (w₁ : G₁ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₁)
        (w₂ : G₂ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₂),
        (Functor.Fiber.mapSquare w₁ (a, b)).IsEquivalence →
          (Functor.Fiber.mapSquare w₂ (a, b)).IsEquivalence := by
      rintro G _ f _ rfl rfl w₁ _ h1
      exact h1
    exact hsq (by simp) (by simp) _ _ h)

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti

open CategoryTheory

namespace DblCat

/-- Build `DblCat.CompatibleEquivalences F` for a pseudo double functor between equipments from
equivalences on the tight category and on every globular hom-category. -/
noncomputable def compatibleEquivalencesOfMapHomFunctor {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  let e₀ : D ≌ E := F.toFunctor.asEquivalence
  let w : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ PseudoDoubleCategory.srcTgt E =
      PseudoDoubleCategory.srcTgt D ⋙ (e₀.prod e₀).functor :=
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  let eFib : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀) :=
    Functor.CompatibleEquivalence.ofMapSquare w
      (fun u φ => F.isCartesian_mapLooseArrow_map u φ)
      fun ⟨a, b⟩ => (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff a b).mpr (h a b)
  CompatibleEquivalences.ofFiberCompatibleEquivalence e₀ rfl eFib
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor w _ _)

@[simp]
theorem compatibleEquivalencesOfMapHomFunctor_tight {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (compatibleEquivalencesOfMapHomFunctor F h).tight = F.toFunctor.asEquivalence := by
  simp [compatibleEquivalencesOfMapHomFunctor]

/-- Promote a pseudo double functor between equipments that is an equivalence on the tight category
and on every globular hom-category to an equivalence in `DblCat` (Shulman [Sh, Corollary 7.9]). -/
noncomputable def equivalenceOfMapHomFunctor {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    Bicategory.Equivalence D E :=
  (compatibleEquivalencesOfMapHomFunctor F h).toEquivalence

@[simp]
theorem equivalenceOfMapHomFunctor_hom {D E : DblCat.{u, v, w, x}}
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) [F.toFunctor.IsEquivalence]
    (h : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctor F h).hom = F :=
  CompatibleEquivalences.toEquivalence_hom _

/-- A pseudo double functor `F : D ⟶ E` between equipments is the forward part of an equivalence
in `DblCat` iff its tight functor is an equivalence of categories and every hom-category functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor
    {D E : DblCat.{u, v, w, x}} [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor, fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨_, h⟩
    exact ⟨equivalenceOfMapHomFunctor F h, equivalenceOfMapHomFunctor_hom F h⟩

end DblCat

namespace EquipCat

/-- Equivalences in the full sub-2-category `EquipCat` correspond bijectively to equivalences in
`DblCat` between the underlying pseudo double categories. -/
-- Exposed so `hom` and `inv` of the transported equivalences reduce to the input fields.
@[expose]
def equivalenceEquivDblCat (D E : EquipCat.{u, v, w, x}) :
    Bicategory.Equivalence D E ≃ Bicategory.Equivalence D.toDblCat E.toDblCat where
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
theorem equivalenceEquivDblCat_hom {D E : EquipCat.{u, v, w, x}} (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_inv {D E : EquipCat.{u, v, w, x}} (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_hom {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_inv {D E : EquipCat.{u, v, w, x}}
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv := (rfl)

/-- A pseudo double functor `F : D ⟶ E` in `EquipCat` is the forward part of an equivalence in
`EquipCat` iff its tight functor is an equivalence of categories and every hom-category functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence (Shulman [Sh, Corollary 7.9]). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor
    {D E : EquipCat.{u, v, w, x}} (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (DblCat.exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor
      (D := D.toDblCat) (E := E.toDblCat) e.hom).mp
      ⟨equivalenceEquivDblCat D E e, rfl⟩
  · intro h
    obtain ⟨e, he⟩ :=
      (DblCat.exists_equivalence_hom_eq_iff_isEquivalence_toFunctor_and_mapHomFunctor
        (D := D.toDblCat) (E := E.toDblCat) F).mpr h
    exact ⟨(equivalenceEquivDblCat D E).symm e, he⟩

end EquipCat

end TauCeti
