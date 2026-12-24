/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.CompatibleEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic

/-!
# Fibered equivalences and `DblCat` equivalences

This module bridges unpacked equivalences in the strict `2`-category `DblCat`
(`TauCeti.DblCat.CompatibleEquivalences`) and strictly compatible equivalences of functors
(`CategoryTheory.Functor.CompatibleEquivalence`) over the source–target projection
`PseudoDoubleCategory.srcTgt`.

## Main declarations

* `TauCeti.LooseArrow.isHomLift_srcTgt_iff_heq`: characterization of `IsHomLift` for
  `PseudoDoubleCategory.srcTgt` via endpoint equalities and heterogeneous equalities of the left
  and right tight frames.
* `TauCeti.PrelaxDoubleFunctor.looseHomToFiber_comp_mapSquare` and
  `TauCeti.PrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor`:
  identification of the fiber functor `Functor.Fiber.mapSquare` over `srcTgt` with
  `PrelaxDoubleFunctor.mapHomFunctor`.
* `TauCeti.DblCat.CompatibleEquivalences.toFiberedCompatibleEquivalence` and
  `TauCeti.DblCat.CompatibleEquivalences.ofFiberedCompatibleEquivalence`: conversion between
  `DblCat.CompatibleEquivalences` and `Functor.CompatibleEquivalence` over `e₀.prod e₀`.
* `CategoryTheory.Bicategory.Equivalence.toFiberedCompatibleEquivalence`,
  `CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_toFunctor`, and
  `CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_mapHomFunctor`: consequences of a
  double equivalence on tight and globular hom-categories.
* `TauCeti.DblCat.equivalenceOfMapHomFunctor` and
  `TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isPreFibered`: fiberwise equivalence criterion
  in `DblCat` when the domain source–target functor is prefibered and both source–target functors
  are isofibrations.

## References

* A. Grothendieck and M. Raynaud, *SGA 1* (Exposé VI).
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §7 (Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9).
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory Bicategory

namespace LooseArrow

/-- A morphism `φ : X ⟶ Y` in `LooseArrow D` lifts `u : R ⟶ S` along
`PseudoDoubleCategory.srcTgt D` iff the endpoints of `X` and `Y` match `R` and `S` and the left
and right tight frames of `φ` are heterogeneously equal to `u.1` and `u.2`. -/
theorem isHomLift_srcTgt_iff_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {X Y : LooseArrow.{u, v, w, x} D} {R S : D × D}
    (u : R ⟶ S) (φ : X ⟶ Y) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift u φ ↔
      X.src = R.1 ∧ X.tgt = R.2 ∧ Y.src = S.1 ∧ Y.tgt = S.2 ∧ φ.left ≍ u.1 ∧ φ.right ≍ u.2 := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩
  · rcases R with ⟨r₁, r₂⟩
    rcases S with ⟨s₁, s₂⟩
    rintro ⟨hr₁, hr₂, hs₁, hs₂, hl, hr⟩
    rcases X with ⟨xs, xt, xm⟩
    rcases Y with ⟨ys, yt, yn⟩
    dsimp only at hr₁ hr₂ hs₁ hs₂
    subst hr₁ hr₂ hs₁ hs₂
    exact (isHomLift_srcTgt_iff u.1 u.2 φ).mpr ⟨eq_of_heq hl, eq_of_heq hr⟩

end LooseArrow

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Under the inclusions `LooseArrow.looseHomToFiber`, the induced fiber functor
`Functor.Fiber.mapSquare` over `PseudoDoubleCategory.srcTgt` coincides strictly with
`F.mapHomFunctor`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙ Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine Functor.hext (fun _ => Subtype.ext rfl) fun {m n} α => ?_
  refine LooseArrow.fiber_hom_hext (Subtype.ext rfl) (Subtype.ext rfl)
    (heq_of_eq (F.map_id a)) (heq_of_eq (F.map_id b)) ?_
  have hL : ((Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).map
      ((LooseArrow.looseHomToFiber a b).map α)).val =
      (⟨F.map (𝟙 a), F.map (𝟙 b), F.mapCell α⟩ :
        (⟨F.obj a, F.obj b, F.mapLoose m⟩ : LooseArrow E) ⟶ ⟨F.obj a, F.obj b, F.mapLoose n⟩) :=
    (Functor.Fiber.fiberInclusion_map_mapSquare_map F.mapLooseArrow_comp_srcTgt (a, b)
      ((LooseArrow.looseHomToFiber a b).map α)).trans
      (by rw [LooseArrow.looseHomToFiber_map]; exact mapLooseArrow_map F _)
  have hR : ((F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).map α).val =
      (⟨𝟙 (F.obj a), 𝟙 (F.obj b), F.mapGlobular α⟩ :
        (⟨F.obj a, F.obj b, F.mapLoose m⟩ : LooseArrow E) ⟶ ⟨F.obj a, F.obj b, F.mapLoose n⟩) := by
    rw [Functor.comp_map, mapHomFunctor_map]
    exact congrArg Subtype.val (LooseArrow.looseHomToFiber_map (F.mapGlobular α))
  dsimp only [Functor.comp_map]
  refine (congr_arg_heq LooseArrow.Hom.cell hL).trans ?_
  refine HEq.trans ?_ (congr_arg_heq LooseArrow.Hom.cell hR).symm
  rw [mapGlobular_def]
  exact (PseudoDoubleCategoryStruct.Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm

/-- Conjugating `Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)` by the fiber
equivalences recovers `F.mapHomFunctor a b` strictly. -/
theorem looseHomToFiber_comp_mapSquare_comp_fiberToLooseHom (F : PrelaxDoubleFunctor D E)
    (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) ⋙
        LooseArrow.fiberToLooseHom (F.obj a) (F.obj b) =
      F.mapHomFunctor a b := by
  rw [← Functor.assoc, F.looseHomToFiber_comp_mapSquare a b, Functor.assoc,
    LooseArrow.looseHomToFiber_comp_fiberToLooseHom, Functor.comp_id]

/-- The induced fiber functor of `F.mapLooseArrow` over `(a, b)` is an equivalence iff
`F.mapHomFunctor a b` is an equivalence. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor (F : PrelaxDoubleFunctor D E)
    (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have : (LooseArrow.looseHomToFiber a b).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse a b ▸
      (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have : (LooseArrow.fiberToLooseHom (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_functor (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_functor
  have : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
    LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b) ▸
      (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  constructor
  · intro _
    rw [← F.looseHomToFiber_comp_mapSquare_comp_fiberToLooseHom a b]
    infer_instance
  · intro _
    have : (LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence := by
      rw [F.looseHomToFiber_comp_mapSquare a b]
      infer_instance
    exact Functor.isEquivalence_of_comp_left (LooseArrow.looseHomToFiber a b)
      (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

end PrelaxDoubleFunctor

namespace DblCat

variable {D E : DblCat.{u, v, w, x}}

namespace CompatibleEquivalences

private lemma inverse_comp_srcTgt {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse := by
  have hobj : ∀ Y : LooseArrow E,
      (C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D).obj Y =
        (PseudoDoubleCategory.srcTgt E ⋙ (C.tight.prod C.tight).inverse).obj Y :=
    fun Y => Prod.ext (Functor.congr_obj C.inverse_src Y) (Functor.congr_obj C.inverse_tgt Y)
  refine Functor.ext hobj fun {Y₁ Y₂} φ => ?_
  have hs := Functor.congr_hom C.inverse_src φ
  have ht := Functor.congr_hom C.inverse_tgt φ
  refine Prod.ext ?_ ?_
  · dsimp only [Functor.comp_map, Equivalence.prod_inverse, Functor.prod_map,
      PseudoDoubleCategory.srcTgt_map] at hs ⊢
    simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_fst]
    exact hs
  · dsimp only [Functor.comp_map, Equivalence.prod_inverse, Functor.prod_map,
      PseudoDoubleCategory.srcTgt_map] at ht ⊢
    simp only [CategoryTheory.prod_comp, CategoryTheory.eqToHom_snd]
    exact ht

private lemma unit_isHomLift_srcTgt {F : D ⟶ E} (C : CompatibleEquivalences F)
    (X : LooseArrow D) :
    (PseudoDoubleCategory.srcTgt D).IsHomLift
      ((C.tight.prod C.tight).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (C.looseArrow.unit.app X) :=
  (LooseArrow.isHomLift_srcTgt_iff_heq _ _).mpr
    ⟨rfl, rfl,
      (Functor.congr_obj C.inverse_src (C.looseArrow.functor.obj X)).trans
        (congrArg C.tight.inverse.obj <|
          (congrArg (fun Z : LooseArrow E => Z.src)
            (Functor.congr_obj C.looseArrow_functor X)).trans
            (congrArg (fun G : D ⥤ E => G.obj X.src) C.tight_functor.symm)),
      (Functor.congr_obj C.inverse_tgt (C.looseArrow.functor.obj X)).trans
        (congrArg C.tight.inverse.obj <|
          (congrArg (fun Z : LooseArrow E => Z.tgt)
            (Functor.congr_obj C.looseArrow_functor X)).trans
            (congrArg (fun G : D ⥤ E => G.obj X.tgt) C.tight_functor.symm)),
      C.unitIso_hom_left X, C.unitIso_hom_right X⟩

private lemma counit_isHomLift_srcTgt {F : D ⟶ E} (C : CompatibleEquivalences F)
    (Y : LooseArrow E) :
    (PseudoDoubleCategory.srcTgt E).IsHomLift
      ((C.tight.prod C.tight).counit.app ((PseudoDoubleCategory.srcTgt E).obj Y))
      (C.looseArrow.counit.app Y) :=
  (LooseArrow.isHomLift_srcTgt_iff_heq _ _).mpr
    ⟨(congrArg (fun Z : LooseArrow E => Z.src)
        (Functor.congr_obj C.looseArrow_functor (C.looseArrow.inverse.obj Y))).trans <|
        (congrArg (fun G : D ⥤ E => G.obj (C.looseArrow.inverse.obj Y).src)
          C.tight_functor.symm).trans
          (congrArg C.tight.functor.obj (Functor.congr_obj C.inverse_src Y)),
      (congrArg (fun Z : LooseArrow E => Z.tgt)
        (Functor.congr_obj C.looseArrow_functor (C.looseArrow.inverse.obj Y))).trans <|
        (congrArg (fun G : D ⥤ E => G.obj (C.looseArrow.inverse.obj Y).tgt)
          C.tight_functor.symm).trans
          (congrArg C.tight.functor.obj (Functor.congr_obj C.inverse_tgt Y)),
      rfl, rfl, C.counitIso_hom_left Y, C.counitIso_hom_right Y⟩

/-- Convert unpacked `DblCat` compatible equivalences into a `Functor.CompatibleEquivalence`
over the product tight equivalence `C.tight.prod C.tight`. -/
def toFiberedCompatibleEquivalence {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := by
    rw [Equivalence.prod_functor, C.looseArrow_functor, C.tight_functor]
    exact F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
  inverse_comp := C.inverse_comp_srcTgt
  unit_isHomLift := C.unit_isHomLift_srcTgt
  counit_isHomLift := C.counit_isHomLift_srcTgt

/-- The underlying loose-arrow equivalence of `C.toFiberedCompatibleEquivalence` is
`C.looseArrow`. -/
@[simp]
theorem toFiberedCompatibleEquivalence_equiv {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toFiberedCompatibleEquivalence.equiv = C.looseArrow := (rfl)

/-- Build `DblCat.CompatibleEquivalences` from a `Functor.CompatibleEquivalence` between
`PseudoDoubleCategory.srcTgt` projections over a product tight equivalence `e₀.prod e₀`. -/
def ofFiberedCompatibleEquivalence {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (he₀ : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (he : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := e₀
  looseArrow := e.equiv
  tight_functor := he₀
  looseArrow_functor := he
  inverse_src := congrArg (· ⋙ CategoryTheory.Prod.fst D D) e.inverse_comp
  inverse_tgt := congrArg (· ⋙ CategoryTheory.Prod.snd D D) e.inverse_comp
  unitIso_hom_left X :=
    ((LooseArrow.isHomLift_srcTgt_iff_heq _ _).mp (e.unit_isHomLift X)).2.2.2.2.1
  unitIso_hom_right X :=
    ((LooseArrow.isHomLift_srcTgt_iff_heq _ _).mp (e.unit_isHomLift X)).2.2.2.2.2

/-- The tight equivalence of `ofFiberedCompatibleEquivalence` is the supplied `e₀`. -/
@[simp]
theorem ofFiberedCompatibleEquivalence_tight {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (he₀ : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (he : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberedCompatibleEquivalence e₀ he₀ e he).tight = e₀ := (rfl)

/-- The loose-arrow equivalence of `ofFiberedCompatibleEquivalence` is `e.equiv`. -/
@[simp]
theorem ofFiberedCompatibleEquivalence_looseArrow {F : D ⟶ E}
    (e₀ : CategoryTheory.Equivalence D E) (he₀ : e₀.functor = F.toFunctor)
    (e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (he : e.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFiberedCompatibleEquivalence e₀ he₀ e he).looseArrow = e.equiv := (rfl)

end CompatibleEquivalences

end DblCat

end TauCeti

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

variable {D E : DblCat.{u, v, w, x}}

/-- View a double equivalence `e : Bicategory.Equivalence D E` as a
`Functor.CompatibleEquivalence` between the source–target projections over
`e.toTight.prod e.toTight`. -/
noncomputable def toFiberedCompatibleEquivalence (e : Bicategory.Equivalence D E) :
    Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e.toTight.prod e.toTight) :=
  e.toCompatibleEquivalences_tight ▸ e.toCompatibleEquivalences.toFiberedCompatibleEquivalence

/-- The underlying equivalence of `e.toFiberedCompatibleEquivalence` is `e.toLooseArrow`. -/
@[simp]
theorem toFiberedCompatibleEquivalence_equiv (e : Bicategory.Equivalence D E) :
    e.toFiberedCompatibleEquivalence.equiv = e.toLooseArrow := by
  have key : ∀ {t₁ t₂ : CategoryTheory.Equivalence D E} (ht : t₁ = t₂)
      (e₁ : Functor.CompatibleEquivalence
        (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (t₁.prod t₁)),
      (ht ▸ e₁ : Functor.CompatibleEquivalence
        (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (t₂.prod t₂)).equiv =
        e₁.equiv := by
    rintro _ _ rfl _
    rfl
  exact (key e.toCompatibleEquivalences_tight
    e.toCompatibleEquivalences.toFiberedCompatibleEquivalence).trans
    e.toCompatibleEquivalences_looseArrow

/-- The forward tight functor of an equivalence in `DblCat` is an equivalence of categories. -/
theorem isEquivalence_hom_toFunctor (e : Bicategory.Equivalence D E) :
    e.hom.toFunctor.IsEquivalence := by
  rw [← e.toTight_functor]
  exact e.toTight.isEquivalence_functor

/-- An equivalence in `DblCat` whose domain source–target functor is an isofibration induces an
equivalence on every globular hom-category. -/
theorem isEquivalence_hom_mapHomFunctor (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have hfib : (Functor.Fiber.mapSquare
      e.toFiberedCompatibleEquivalence.functor_comp (a, b)).IsEquivalence :=
    e.toFiberedCompatibleEquivalence.isEquivalence_mapSquare (a, b)
  refine (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    a b).mp ?_
  have heq : e.toFiberedCompatibleEquivalence.equiv.functor =
      e.hom.toPrelaxDoubleFunctor.mapLooseArrow := by
    rw [e.toFiberedCompatibleEquivalence_equiv, e.toLooseArrow_functor]
  have htight : (e.toTight.prod e.toTight).functor =
      e.hom.toFunctor.prod e.hom.toFunctor := by
    rw [Equivalence.prod_functor, e.toTight_functor]
  have key : ∀ {G₁ G₂ : LooseArrow D ⥤ LooseArrow E} {f₁ f₂ : D × D ⥤ E × E}
      (_ : G₁ = G₂) (_ : f₁ = f₂)
      (w₁ : G₁ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₁)
      (_ : G₂ ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f₂),
      (Functor.Fiber.mapSquare w₁ (a, b)).IsEquivalence →
      (Functor.Fiber.mapSquare ‹G₂ ⋙ _ = _› (a, b)).IsEquivalence := by
    rintro _ _ _ _ rfl rfl _ _ h
    exact h
  exact key heq htight e.toFiberedCompatibleEquivalence.functor_comp
    e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hfib

end CategoryTheory.Bicategory.Equivalence

namespace TauCeti.DblCat

open CategoryTheory Bicategory

variable {D E : DblCat.{u, v, w, x}}

/-- Construct an equivalence in `DblCat` from a pseudo double functor `F : D ⟶ E` whose tight
functor is an equivalence, whose loose-arrow functor preserves `srcTgt`-cartesian morphisms, and
which is an equivalence on every globular hom-category, assuming `srcTgt D` is prefibered and
`srcTgt E` is an isofibration. -/
noncomputable def equivalenceOfMapHomFunctor (F : D ⟶ E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hhom : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    Bicategory.Equivalence D E :=
  let e₀ : CategoryTheory.Equivalence D E := F.toFunctor.asEquivalence
  let e : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀) :=
    Functor.CompatibleEquivalence.ofMapSquare
      (e₀ := e₀.prod e₀)
      (w := F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt)
      hcart
      (fun ⟨a, b⟩ =>
        (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
          a b).mpr (hhom a b))
  (CompatibleEquivalences.ofFiberedCompatibleEquivalence e₀ rfl e
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)).toEquivalence

/-- The forward pseudo double functor of `equivalenceOfMapHomFunctor F hcart hhom` is `F`. -/
@[simp]
theorem equivalenceOfMapHomFunctor_hom (F : D ⟶ E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hhom : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (equivalenceOfMapHomFunctor F hcart hhom).hom = F :=
  CompatibleEquivalences.toEquivalence_hom _

/-- Between pseudo double categories whose source–target functors are isofibrations, with
`srcTgt D` prefibered, a pseudo double functor `F : D ⟶ E` extends to an equivalence in `DblCat`
iff its tight functor is an equivalence, `F.mapLooseArrow` preserves `srcTgt`-cartesian morphisms,
and every induced functor on globular hom-categories is an equivalence. -/
theorem exists_equivalence_hom_eq_iff_of_isPreFibered (F : D ⟶ E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration] :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        (∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
          [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
          (PseudoDoubleCategory.srcTgt E).IsCartesian
            ((F.toFunctor.prod F.toFunctor).map u) (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ)) ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.isEquivalence_hom_toFunctor, ?_, fun a b => e.isEquivalence_hom_mapHomFunctor a b⟩
    intro R S X Y u φ _
    have hc := e.toFiberedCompatibleEquivalence.isCartesian_map u φ
    rw [e.toFiberedCompatibleEquivalence_equiv, e.toLooseArrow_functor] at hc
    exact hc
  · rintro ⟨_, hcart, hhom⟩
    exact ⟨equivalenceOfMapHomFunctor F hcart hhom, equivalenceOfMapHomFunctor_hom F hcart hhom⟩

end TauCeti.DblCat
