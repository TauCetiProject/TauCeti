/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Equivalences between equipments via tight and hom-categories

For a prelax double functor `F : PrelaxDoubleFunctor D E`, the functor induced on the fibers of
the source–target projections agrees with `F.mapHomFunctor a b` under the identification
`LooseArrow.looseHomToFiber` between globular hom-categories and fibers. For pseudo double
categories, `DblCat.CompatibleEquivalences` corresponds to a strictly compatible equivalence
`CategoryTheory.Functor.CompatibleEquivalence` between `srcTgt D` and `srcTgt E` over the
product of the tight equivalence with itself.

Combining the unpacked characterization of equivalences in `DblCat` with the fiberwise equivalence
criterion for fibrations gives the general criterion for prefibered isofibrations: a pseudo
double functor `F : D ⟶ E` is part of an equivalence in `DblCat` iff its tight functor is an
equivalence, its loose-arrow functor preserves cartesian morphisms, and every hom-category functor
`F.toPrelaxDoubleFunctor.mapHomFunctor a b` is an equivalence. Since pseudo double functors
between equipments automatically preserve cartesian cells and equipments have fibered
source–target projections, a pseudo double functor between equipments is part of an equivalence
in `DblCat` iff it is an equivalence on tight categories and on every globular hom-category.

## Main declarations

* `TauCeti.PrelaxDoubleFunctor.looseHomToFiber_comp_mapSquare` and
  `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor`:
  identification of the fiber functors of `mapLooseArrow` with `mapHomFunctor`.
* `TauCeti.PseudoDoubleFunctor.isCartesian_mapLooseArrow_map`: a pseudo double functor between
  equipments preserves `srcTgt`-cartesian morphisms.
* `TauCeti.DblCat.CompatibleEquivalences.toFiberedCompatibleEquivalence`,
  `TauCeti.DblCat.CompatibleEquivalences.ofFiberedCompatibleEquivalence`, and
  `TauCeti.DblCat.CompatibleEquivalences.ofMapHomFunctor`: correspondence with fibered compatible
  equivalences and construction from tight, cartesian, and hom-category hypotheses.
* `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor_of_isIsofibration` and
  `CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`: equivalences induce
  equivalences on every globular hom-category.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isPreFibered`: characterization for
  prefibered isofibrations.
* `TauCeti.DblCat.exists_equivalence_hom_eq_iff_isEquivalence_mapHomFunctor`,
  `TauCeti.DblCat.equivalenceOfMapHomFunctor`: characterization and constructor for equipments.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9.
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory

/-! ### Fiber functors and globular hom-categories -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Under `LooseArrow.looseHomToFiber`, the fiber functor induced by `F.mapLooseArrow` over
`(a, b)` coincides strictly with `F.mapHomFunctor a b`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine Functor.hext (fun _ => Subtype.ext rfl) fun m n α => ?_
  refine LooseArrow.fiber_hom_hext (Subtype.ext rfl) (Subtype.ext rfl) ?_ ?_ ?_
  · exact heq_of_eq (F.map_id a)
  · exact heq_of_eq (F.map_id b)
  · dsimp only [Functor.comp_map, Functor.Fiber.mapSquare, LooseArrow.looseHomToFiber_map,
      PrelaxDoubleFunctor.mapLooseArrow_map, PrelaxDoubleFunctor.mapHomFunctor_map]
    exact (PseudoDoubleCategoryStruct.Cell.cast_eq_iff_heq (F.mapCell α) (F.mapGlobular α)
      (F.map_id a) (F.map_id b)).mp (F.mapGlobular_def α).symm

/-- The fiber functor induced by `F.mapLooseArrow` over `(a, b)` is an equivalence iff
`F.mapHomFunctor a b` is an equivalence. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse a b]
    exact (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b)]
    exact (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  constructor
  · intro _
    have : (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
      by rw [← F.looseHomToFiber_comp_mapSquare a b]; infer_instance
    exact Functor.isEquivalence_of_comp_right (F.mapHomFunctor a b)
      (LooseArrow.looseHomToFiber (F.obj a) (F.obj b))
  · intro _
    have : (LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence := by
      rw [F.looseHomToFiber_comp_mapSquare a b]; infer_instance
    exact Functor.isEquivalence_of_comp_left (LooseArrow.looseHomToFiber a b)
      (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

/-- Variant of `isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor` for an arbitrary
commuting square whose functors equal `F.mapLooseArrow` and `F.toFunctor.prod F.toFunctor`. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor_of_eq
    (F : PrelaxDoubleFunctor D E)
    {G : LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E}
    {f : D × D ⥤ E × E}
    (w : G ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f)
    (hG : G = F.mapLooseArrow) (hf : f = F.toFunctor.prod F.toFunctor) (a b : D) :
    (Functor.Fiber.mapSquare w (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  subst hG hf
  exact F.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor a b

end PrelaxDoubleFunctor

/-! ### Cartesian preservation for pseudo double functors between equipments -/

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A pseudo double functor between equipments sends `srcTgt`-cartesian morphisms to
`srcTgt`-cartesian morphisms. -/
instance isCartesian_mapLooseArrow_map [IsEquipment D] [IsEquipment E]
    (F : PseudoDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D}
    (u : R ⟶ S) (φ : X ⟶ Y) [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian (PseudoDoubleCategory.srcTgt D) u φ
  have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
    F.isStronglyCartesian_mapLooseArrow_map u φ
  exact Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
    (PseudoDoubleCategory.srcTgt E) _ _

end PseudoDoubleFunctor

/-! ### Bridge between double and fibered compatible equivalences -/

namespace DblCat.CompatibleEquivalences

variable {D E : DblCat.{u, v, w, x}}

private theorem toFibered_inverse_comp {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse := by
  refine Functor.hext (fun Y => Prod.ext (Functor.congr_obj C.inverse_src Y)
    (Functor.congr_obj C.inverse_tgt Y)) fun Y₁ Y₂ φ => ?_
  have h₁ := Functor.congr_hom C.inverse_src φ
  have h₂ := Functor.congr_hom C.inverse_tgt φ
  have ho₁ : ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D).obj Y₁) =
      ((PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse).obj Y₁) :=
    Prod.ext (Functor.congr_obj C.inverse_src Y₁) (Functor.congr_obj C.inverse_tgt Y₁)
  have ho₂ : ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D).obj Y₂) =
      ((PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse).obj Y₂) :=
    Prod.ext (Functor.congr_obj C.inverse_src Y₂) (Functor.congr_obj C.inverse_tgt Y₂)
  refine (conj_eqToHom_iff_heq'
    ((C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D).map φ)
    ((PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse).map φ)
    ho₁ ho₂.symm).mp ?_
  apply Prod.hom_ext
  · rw [prod_comp, prod_comp, eqToHom_fst, eqToHom_fst]
    exact h₁
  · rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]
    exact h₂

private theorem toFibered_src_tgt_obj {F : D ⟶ E} (C : CompatibleEquivalences F)
    (X : LooseArrow D) :
    (C.looseArrow.functor.obj X).src = C.tight.functor.obj X.src ∧
      (C.looseArrow.functor.obj X).tgt = C.tight.functor.obj X.tgt :=
  ⟨Functor.congr_obj
      (show C.looseArrow.functor ⋙ PseudoDoubleCategory.src E =
          PseudoDoubleCategory.src D ⋙ C.tight.functor by
        rw [C.looseArrow_functor, C.tight_functor]
        exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_src) X,
    Functor.congr_obj
      (show C.looseArrow.functor ⋙ PseudoDoubleCategory.tgt E =
          PseudoDoubleCategory.tgt D ⋙ C.tight.functor by
        rw [C.looseArrow_functor, C.tight_functor]
        exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_tgt) X⟩

private theorem toFibered_unit_isHomLift {F : D ⟶ E} (C : CompatibleEquivalences F)
    (X : LooseArrow D) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) := by
  obtain ⟨hsrcF, htgtF⟩ := toFibered_src_tgt_obj C X
  have hsrc : (C.looseArrow.inverse.obj (C.looseArrow.functor.obj X)).src =
      C.tight.inverse.obj (C.tight.functor.obj X.src) :=
    (Functor.congr_obj C.inverse_src (C.looseArrow.functor.obj X)).trans
      (congrArg C.tight.inverse.obj hsrcF)
  have htgt : (C.looseArrow.inverse.obj (C.looseArrow.functor.obj X)).tgt =
      C.tight.inverse.obj (C.tight.functor.obj X.tgt) :=
    (Functor.congr_obj C.inverse_tgt (C.looseArrow.functor.obj X)).trans
      (congrArg C.tight.inverse.obj htgtF)
  have heq : (PseudoDoubleCategory.srcTgt D).obj (C.looseArrow.inverse.obj
      (C.looseArrow.functor.obj X)) =
      (C.tight.prod C.tight).inverse.obj ((C.tight.prod C.tight).functor.obj
        ((PseudoDoubleCategory.srcTgt D).obj X)) := Prod.ext hsrc htgt
  refine IsHomLift.of_fac (PseudoDoubleCategory.srcTgt D) _ _ rfl heq ?_
  apply Prod.hom_ext
  · have hl : C.tight.unit.app X.src = (C.looseArrow.unit.app X).left ≫ eqToHom hsrc := by
      have h := (conj_eqToHom_iff_heq' (C.looseArrow.unitIso.hom.app X).left
        (C.tight.unitIso.hom.app X.src) rfl hsrc.symm).mpr (C.unitIso_hom_left X)
      simp only [eqToHom_refl, Category.id_comp] at h
      rw [h]
      simp
    rw [eqToHom_refl, Category.id_comp, prod_comp, eqToHom_fst]
    exact hl
  · have hr : C.tight.unit.app X.tgt = (C.looseArrow.unit.app X).right ≫ eqToHom htgt := by
      have h := (conj_eqToHom_iff_heq' (C.looseArrow.unitIso.hom.app X).right
        (C.tight.unitIso.hom.app X.tgt) rfl htgt.symm).mpr (C.unitIso_hom_right X)
      simp only [eqToHom_refl, Category.id_comp] at h
      rw [h]
      simp
    rw [eqToHom_refl, Category.id_comp, prod_comp, eqToHom_snd]
    exact hr

private theorem toFibered_counit_isHomLift {F : D ⟶ E} (C : CompatibleEquivalences F)
    (Y : LooseArrow E) :
    (PseudoDoubleCategory.srcTgt E).IsHomLift
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) := by
  obtain ⟨hsrcF, htgtF⟩ := toFibered_src_tgt_obj C (C.looseArrow.inverse.obj Y)
  have hsrc : (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)).src =
      C.tight.functor.obj (C.tight.inverse.obj Y.src) :=
    hsrcF.trans (congrArg C.tight.functor.obj (Functor.congr_obj C.inverse_src Y))
  have htgt : (C.looseArrow.functor.obj (C.looseArrow.inverse.obj Y)).tgt =
      C.tight.functor.obj (C.tight.inverse.obj Y.tgt) :=
    htgtF.trans (congrArg C.tight.functor.obj (Functor.congr_obj C.inverse_tgt Y))
  have heq : (PseudoDoubleCategory.srcTgt E).obj (C.looseArrow.functor.obj
      (C.looseArrow.inverse.obj Y)) =
      (C.tight.prod C.tight).functor.obj ((C.tight.prod C.tight).inverse.obj
        ((PseudoDoubleCategory.srcTgt E).obj Y)) := Prod.ext hsrc htgt
  refine IsHomLift.of_fac (PseudoDoubleCategory.srcTgt E) _ _ heq rfl ?_
  apply Prod.hom_ext
  · have hl : C.tight.counit.app Y.src = eqToHom hsrc.symm ≫ (C.looseArrow.counit.app Y).left := by
      have h := (conj_eqToHom_iff_heq' (C.looseArrow.counitIso.hom.app Y).left
        (C.tight.counitIso.hom.app Y.src) hsrc rfl).mpr (C.counitIso_hom_left Y)
      simp only [eqToHom_refl, Category.comp_id] at h
      rw [h]
      simp
    rw [eqToHom_refl, Category.comp_id, prod_comp, eqToHom_fst]
    exact hl
  · have hr : C.tight.counit.app Y.tgt = eqToHom htgt.symm ≫ (C.looseArrow.counit.app Y).right := by
      have h := (conj_eqToHom_iff_heq' (C.looseArrow.counitIso.hom.app Y).right
        (C.tight.counitIso.hom.app Y.tgt) htgt rfl).mpr (C.counitIso_hom_right Y)
      simp only [eqToHom_refl, Category.comp_id] at h
      rw [h]
      simp
    rw [eqToHom_refl, Category.comp_id, prod_comp, eqToHom_snd]
    exact hr

/-- View unpacked `DblCat.CompatibleEquivalences` for `F` as a fibered compatible equivalence
between `srcTgt D` and `srcTgt E` over `C.tight.prod C.tight`. -/
def toFiberedCompatibleEquivalence {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    rw [C.looseArrow_functor, Equivalence.prod_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := toFibered_inverse_comp C
  unit_isHomLift := toFibered_unit_isHomLift C
  counit_isHomLift := toFibered_counit_isHomLift C

@[simp]
theorem toFiberedCompatibleEquivalence_equiv {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toFiberedCompatibleEquivalence.equiv = C.looseArrow := (rfl)

/-- Reconstruct unpacked `DblCat.CompatibleEquivalences` for `F` from a tight equivalence and a
fibered compatible equivalence between `srcTgt D` and `srcTgt E` over `tight.prod tight`. -/
-- Exposed so the `tight` and `looseArrow` fields compute directly in the round-trip lemmas below.
@[expose]
def ofFiberedCompatibleEquivalence {F : D ⟶ E} (tight : CategoryTheory.Equivalence D E)
    (ht : tight.functor = F.toFunctor)
    (ce : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (tight.prod tight))
    (hf : ce.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := tight
  looseArrow := ce.equiv
  tight_functor := ht
  looseArrow_functor := hf
  inverse_src := congrArg (· ⋙ CategoryTheory.Prod.fst D D) ce.inverse_comp
  inverse_tgt := congrArg (· ⋙ CategoryTheory.Prod.snd D D) ce.inverse_comp
  unitIso_hom_left X := by
    have := ce.unit_isHomLift X
    have heq : (ce.equiv.inverse.obj (ce.equiv.functor.obj X)).src =
        tight.inverse.obj (tight.functor.obj X.src) :=
      congrArg Prod.fst (IsHomLift.codomain_eq (PseudoDoubleCategory.srcTgt D)
        ((tight.prod tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
        (ce.equiv.unit.app X))
    have hfac : tight.unit.app X.src = (ce.equiv.unit.app X).left ≫ eqToHom heq := by
      have h := congrArg Prod.fst (IsHomLift.fac (PseudoDoubleCategory.srcTgt D)
        ((tight.prod tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
        (ce.equiv.unit.app X))
      rw [eqToHom_refl, Category.id_comp, prod_comp, eqToHom_fst] at h
      exact h
    exact (conj_eqToHom_iff_heq' (ce.equiv.unit.app X).left (tight.unit.app X.src) rfl
      heq.symm).mp (by rw [hfac]; simp)
  unitIso_hom_right X := by
    have := ce.unit_isHomLift X
    have heq : (ce.equiv.inverse.obj (ce.equiv.functor.obj X)).tgt =
        tight.inverse.obj (tight.functor.obj X.tgt) :=
      congrArg Prod.snd (IsHomLift.codomain_eq (PseudoDoubleCategory.srcTgt D)
        ((tight.prod tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
        (ce.equiv.unit.app X))
    have hfac : tight.unit.app X.tgt = (ce.equiv.unit.app X).right ≫ eqToHom heq := by
      have h := congrArg Prod.snd (IsHomLift.fac (PseudoDoubleCategory.srcTgt D)
        ((tight.prod tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
        (ce.equiv.unit.app X))
      rw [eqToHom_refl, Category.id_comp, prod_comp, eqToHom_snd] at h
      exact h
    exact (conj_eqToHom_iff_heq' (ce.equiv.unit.app X).right (tight.unit.app X.tgt) rfl
      heq.symm).mp (by rw [hfac]; simp)

@[simp]
theorem ofFiberedCompatibleEquivalence_tight {F : D ⟶ E} (tight : CategoryTheory.Equivalence D E)
    (ht : tight.functor = F.toFunctor)
    (ce : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (tight.prod tight))
    (hf : ce.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberedCompatibleEquivalence tight ht ce hf).tight = tight := (rfl)

@[simp]
theorem ofFiberedCompatibleEquivalence_looseArrow {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E) (ht : tight.functor = F.toFunctor)
    (ce : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (tight.prod tight))
    (hf : ce.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberedCompatibleEquivalence tight ht ce hf).looseArrow = ce.equiv := (rfl)

@[simp]
theorem ofFiberedCompatibleEquivalence_toFiberedCompatibleEquivalence {F : D ⟶ E}
    (C : CompatibleEquivalences F) :
    ofFiberedCompatibleEquivalence C.tight C.tight_functor C.toFiberedCompatibleEquivalence
      (by rw [C.toFiberedCompatibleEquivalence_equiv, C.looseArrow_functor]) = C :=
  CompatibleEquivalences.ext rfl C.toFiberedCompatibleEquivalence_equiv

@[simp]
theorem toFiberedCompatibleEquivalence_ofFiberedCompatibleEquivalence {F : D ⟶ E}
    (tight : CategoryTheory.Equivalence D E) (ht : tight.functor = F.toFunctor)
    (ce : Functor.CompatibleEquivalence (PseudoDoubleCategory.srcTgt D)
      (PseudoDoubleCategory.srcTgt E) (tight.prod tight))
    (hf : ce.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberedCompatibleEquivalence tight ht ce hf).toFiberedCompatibleEquivalence = ce :=
  Functor.CompatibleEquivalence.ext rfl

/-- Construct `DblCat.CompatibleEquivalences` for `F` from a tight equivalence, cartesian
preservation, and equivalences on all globular hom-categories (when `srcTgt D` is prefibered and
`srcTgt E` is an isofibration). -/
noncomputable def ofMapHomFunctor {F : D ⟶ E}
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (tight : CategoryTheory.Equivalence D E) (ht : tight.functor = F.toFunctor)
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  let w : F.toPrelaxDoubleFunctor.mapLooseArrow ⋙ PseudoDoubleCategory.srcTgt E =
      PseudoDoubleCategory.srcTgt D ⋙ (tight.prod tight).functor := by
    rw [Equivalence.prod_functor, ht]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  have hcart' : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian ((tight.prod tight).functor.map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
    intro R S X Y u φ _
    rw [Equivalence.prod_functor, ht]
    exact hcart u φ
  have hfib' : ∀ S : D × D, (Functor.Fiber.mapSquare w S).IsEquivalence := fun ⟨a, b⟩ =>
    (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor_of_eq
      w rfl (by rw [Equivalence.prod_functor, ht]) a b).mpr (hfib a b)
  ofFiberedCompatibleEquivalence tight ht
    (Functor.CompatibleEquivalence.ofMapSquare w hcart' hfib')
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor w hcart' hfib')

@[simp]
theorem ofMapHomFunctor_tight {F : D ⟶ E}
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (tight : CategoryTheory.Equivalence D E) (ht : tight.functor = F.toFunctor)
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (ofMapHomFunctor tight ht hcart hfib).tight = tight := (rfl)

end DblCat.CompatibleEquivalences

end TauCeti

/-! ### Forward implication on double equivalences -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

variable {D E : DblCat.{u, v, w, x}}

/-- An equivalence in `DblCat` out of a pseudo double category whose source–target functor is an
isofibration induces an equivalence on every globular hom-category. -/
theorem isEquivalence_mapHomFunctor_of_isIsofibration
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  let C := e.toCompatibleEquivalences
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor_of_eq
    C.toFiberedCompatibleEquivalence.functor_comp
    (by rw [C.toFiberedCompatibleEquivalence_equiv, C.looseArrow_functor])
    (by rw [Equivalence.prod_functor, C.tight_functor]) a b).mp
    (C.toFiberedCompatibleEquivalence.isEquivalence_mapSquare (a, b))

/-- An equivalence in `DblCat` out of an equipment induces an equivalence on every globular
hom-category. -/
instance isEquivalence_mapHomFunctor [IsEquipment D]
    (e : Bicategory.Equivalence D E) (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence :=
  e.isEquivalence_mapHomFunctor_of_isIsofibration a b

end CategoryTheory.Bicategory.Equivalence

/-! ### Characterization of equivalences between equipments -/

namespace TauCeti.DblCat

open CategoryTheory

variable {D E : DblCat.{u, v, w, x}}

/-- Between pseudo double categories whose source–target functors are isofibrations with
prefibered domain, a pseudo double functor `F : D ⟶ E` is part of an equivalence in `DblCat` iff
its tight functor is an equivalence, its loose-arrow functor preserves cartesian morphisms, and
every induced functor on globular hom-categories is an equivalence. -/
theorem exists_equivalence_hom_eq_iff_of_isPreFibered
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        (∀ {R S : D × D} {X Y : LooseArrow.{u, v, w, x} D} (u : R ⟶ S) (φ : X ⟶ Y)
          [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
          (PseudoDoubleCategory.srcTgt E).IsCartesian
            ((F.toFunctor.prod F.toFunctor).map u)
            (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ)) ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.toTight.isEquivalence_functor, fun u φ _ => ?_,
      fun a b => e.isEquivalence_mapHomFunctor_of_isIsofibration a b⟩
    let C := e.toCompatibleEquivalences
    have h := C.toFiberedCompatibleEquivalence.isCartesian_map u φ
    have ht : (C.tight.prod C.tight).functor = e.hom.toFunctor.prod e.hom.toFunctor := by
      rw [Equivalence.prod_functor, C.tight_functor]
    have hfun : C.toFiberedCompatibleEquivalence.equiv.functor =
        e.hom.toPrelaxDoubleFunctor.mapLooseArrow := by
      rw [C.toFiberedCompatibleEquivalence_equiv, C.looseArrow_functor]
    rw [ht, hfun] at h
    exact h
  · rintro ⟨hF, hcart, hfib⟩
    let C := CompatibleEquivalences.ofMapHomFunctor F.toFunctor.asEquivalence rfl hcart hfib
    exact ⟨C.toEquivalence, C.toEquivalence_hom⟩

/-- A pseudo double functor `F : D ⟶ E` between equipments is part of an equivalence in `DblCat`
iff its tight functor is an equivalence of categories and every induced functor on globular
hom-categories is an equivalence (Shulman, Corollary 7.9). -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_mapHomFunctor
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  rw [exists_equivalence_hom_eq_iff_of_isPreFibered]
  exact ⟨fun ⟨hF, _, hfib⟩ => ⟨hF, hfib⟩, fun ⟨hF, hfib⟩ => ⟨hF, fun _ _ => inferInstance, hfib⟩⟩

/-- Construct an equivalence in `DblCat` between equipments from a pseudo double functor that is
an equivalence on tight categories and on every globular hom-category. -/
noncomputable def equivalenceOfMapHomFunctor [IsEquipment D] [IsEquipment E] (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    Bicategory.Equivalence D E :=
  (CompatibleEquivalences.ofMapHomFunctor F.toFunctor.asEquivalence rfl
    (fun _ _ => inferInstance) hfib).toEquivalence

@[simp]
theorem equivalenceOfMapHomFunctor_hom [IsEquipment D] [IsEquipment E] (F : D ⟶ E)
    [F.toFunctor.IsEquivalence]
    (hfib : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctor F hfib).hom = F :=
  CompatibleEquivalences.toEquivalence_hom _

end TauCeti.DblCat
