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

A pseudo double functor `F : D ⟶ E` induces a strictly commuting square between the
source–target functors `srcTgt D` and `srcTgt E`, and the induced fiber functor over `(a, b)`
identifies with
`F.toPrelaxDoubleFunctor.mapHomFunctor a b : LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)`
under the canonical equivalence between fibers and globular hom-categories.

Combining this identification with the fiberwise equivalence theory of
`TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic` gives:

* The characterization of `srcTgt D` being an isofibration as the existence of restrictions along
  pairs of tight isomorphisms (`TauCeti.isIsofibration_srcTgt_iff_nonempty_restriction_iso`).
* A bijection between `DblCat.CompatibleEquivalences F` and `Functor.CompatibleEquivalence`
  between `srcTgt D` and `srcTgt E` over a doubled tight equivalence.
* The forward criterion: any equivalence `e : Bicategory.Equivalence D E` out of a pseudo double
  category whose `srcTgt D` is an isofibration induces equivalences on all globular hom-categories
  and preserves cartesian morphisms
  (`CategoryTheory.Bicategory.Equivalence.isEquivalence_mapHomFunctor`,
  `CategoryTheory.Bicategory.Equivalence.isCartesian_mapLooseArrow`).
* The full criterion for prefibered isofibrations
  (`TauCeti.DblCat.exists_equivalence_hom_eq_iff_of_isPreFibered`) and for equipments
  (`TauCeti.DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_mapHomFunctor` and
  `TauCeti.EquipCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_mapHomFunctor`): a pseudo
  double functor between equipments is the forward functor of an equivalence iff its tight functor
  and all its globular hom-category functors are equivalences.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Propositions 7.5 and 7.7 and Corollary 7.9.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct

/-! ### Fiber squares and globular hom-category functors -/

namespace PrelaxDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Under `LooseArrow.looseHomToFiber`, the fiber functor induced by the strictly commuting
source–target square of a prelax double functor `F` agrees strictly with `F.mapHomFunctor`. -/
theorem looseHomToFiber_comp_mapSquare (F : PrelaxDoubleFunctor D E) (a b : D) :
    LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b) =
      F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun {m n} α => ?_
  refine LooseArrow.fiber_hom_hext rfl rfl ?_ ?_ ?_
  · exact heq_of_eq (F.map_id a)
  · exact heq_of_eq (F.map_id b)
  · exact (Cell.cast_heq (F.mapCell α) (F.map_id a) (F.map_id b)).symm.trans
      (heq_of_eq (F.mapGlobular_def α).symm)

/-- The induced fiber functor over `(a, b)` is an equivalence iff `F.mapHomFunctor a b` is an
equivalence. -/
theorem isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    (F : PrelaxDoubleFunctor D E) (a b : D) :
    (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence ↔
      (F.mapHomFunctor a b).IsEquivalence := by
  have hL : (LooseArrow.looseHomToFiber a b).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse a b]
    exact (LooseArrow.fiberEquivLooseHom a b).isEquivalence_inverse
  have hR : (LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence := by
    rw [← LooseArrow.fiberEquivLooseHom_inverse (F.obj a) (F.obj b)]
    exact (LooseArrow.fiberEquivLooseHom (F.obj a) (F.obj b)).isEquivalence_inverse
  have hsq := F.looseHomToFiber_comp_mapSquare a b
  constructor
  · intro _
    have : (F.mapHomFunctor a b ⋙ LooseArrow.looseHomToFiber (F.obj a) (F.obj b)).IsEquivalence :=
      hsq ▸ inferInstance
    exact Functor.isEquivalence_of_comp_right
      (F.mapHomFunctor a b) (LooseArrow.looseHomToFiber (F.obj a) (F.obj b))
  · intro _
    have : (LooseArrow.looseHomToFiber a b ⋙
        Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b)).IsEquivalence :=
      hsq.symm ▸ inferInstance
    exact Functor.isEquivalence_of_comp_left
      (LooseArrow.looseHomToFiber a b)
      (Functor.Fiber.mapSquare F.mapLooseArrow_comp_srcTgt (a, b))

end PrelaxDoubleFunctor

/-! ### Isofibrations and restrictions along tight isomorphisms -/

/-- The source–target functor `srcTgt D` is an isofibration iff every loose arrow admits a
restriction along every pair of tight isomorphisms. -/
theorem isIsofibration_srcTgt_iff_nonempty_restriction_iso
    (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] :
    (PseudoDoubleCategory.srcTgt.{u, v, w, x} D).IsIsofibration ↔
      ∀ {a b c d : D} (e₁ : a ≅ c) (e₂ : b ≅ d) (n : Loose c d),
        Nonempty (Restriction e₁.hom n e₂.hom) := by
  rw [Functor.IsIsofibration.iff_exists_isStronglyCartesian_iso]
  constructor
  · intro h a b c d e₁ e₂ n
    obtain ⟨Y, φ, hφ⟩ := h (⟨c, d, n⟩ : LooseArrow D) (a, b) (e₁.prod e₂)
    have : (PseudoDoubleCategory.srcTgt D).IsHomLift (e₁.prod e₂).hom φ := hφ.toIsHomLift
    have hdom := IsHomLift.domain_eq (PseudoDoubleCategory.srcTgt D) (e₁.prod e₂).hom φ
    rcases Y with ⟨a', b', m⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdom
    have hstrong : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian
        (CategoryTheory.Prod.mkHom e₁.hom e₂.hom) φ := hφ
    have hφ_eq : (⟨e₁.hom, e₂.hom, LooseArrow.cellOfIsHomLift (f := e₁.hom) (g := e₂.hom) φ⟩ :
        (⟨a', b', m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) = φ := by
      have hsub := (LooseArrow.homLiftEquivCell e₁.hom e₂.hom).symm_apply_apply
        ⟨φ, hstrong.toIsHomLift⟩
      rw [LooseArrow.homLiftEquivCell_apply, LooseArrow.homLiftEquivCell_symm_apply] at hsub
      exact congrArg Subtype.val hsub
    have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian
        (CategoryTheory.Prod.mkHom e₁.hom e₂.hom)
        (⟨e₁.hom, e₂.hom, LooseArrow.cellOfIsHomLift (f := e₁.hom) (g := e₂.hom) φ⟩ :
          (⟨a', b', m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) := by
      rw [hφ_eq]
      exact hstrong
    have hα : IsCartesianCell (LooseArrow.cellOfIsHomLift (f := e₁.hom) (g := e₂.hom) φ) :=
      IsCartesianCell.of_isStronglyCartesian _
    exact (nonempty_restriction_iff_exists_isCartesianCell e₁.hom n e₂.hom).mpr
      ⟨m, LooseArrow.cellOfIsHomLift φ, hα⟩
  · intro h X R e
    rcases X with ⟨c, d, n⟩
    rcases R with ⟨a, b⟩
    let e₁ : a ≅ c := (CategoryTheory.Prod.fst D D).mapIso e
    let e₂ : b ≅ d := (CategoryTheory.Prod.snd D D).mapIso e
    obtain ⟨res⟩ := h e₁ e₂ n
    refine ⟨⟨a, b, res.loose⟩, ⟨e₁.hom, e₂.hom, res.cell⟩, ?_⟩
    exact IsCartesianCell.isStronglyCartesian res.cell

/-! ### Bridge between double and fibered compatible equivalences -/

namespace DblCat.CompatibleEquivalences

variable {D E : DblCat.{u, v, w, x}}

private theorem inv_comp_srcTgt {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.looseArrow.inverse ⋙ PseudoDoubleCategory.srcTgt D =
      PseudoDoubleCategory.srcTgt E ⋙ C.tight.inverse.prod C.tight.inverse := by
  refine CategoryTheory.Functor.ext (fun Y => ?_) (fun {Y₁ Y₂} φ => ?_)
  · exact Prod.ext (Functor.congr_obj C.inverse_src Y) (Functor.congr_obj C.inverse_tgt Y)
  · apply CategoryTheory.Prod.hom_ext
    · have h1 := Functor.congr_hom C.inverse_src φ
      dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
        PseudoDoubleCategory.srcTgt_obj, PseudoDoubleCategory.srcTgt_map,
        CategoryTheory.Functor.prod_obj, CategoryTheory.Functor.prod_map] at h1 ⊢
      rw [CategoryTheory.prod_comp, CategoryTheory.prod_comp,
        CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_fst]
      exact h1
    · have h2 := Functor.congr_hom C.inverse_tgt φ
      dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
        PseudoDoubleCategory.srcTgt_obj, PseudoDoubleCategory.srcTgt_map,
        CategoryTheory.Functor.prod_obj, CategoryTheory.Functor.prod_map] at h2 ⊢
      rw [CategoryTheory.prod_comp, CategoryTheory.prod_comp,
        CategoryTheory.eqToHom_snd, CategoryTheory.eqToHom_snd]
      exact h2

private theorem isHomLift_prod_of_heq {p : LooseArrow D ⥤ D × D}
    {X Y : LooseArrow D} {a b : D} {c d : D}
    (hX : p.obj X = (a, b)) (hY : p.obj Y = (c, d))
    (f : a ⟶ c) (g : b ⟶ d) (φ : X ⟶ Y)
    (hf : (p.map φ).1 ≍ f) (hg : (p.map φ).2 ≍ g) :
    p.IsHomLift (CategoryTheory.Prod.mkHom f g) φ := by
  refine IsHomLift.of_commsq p (CategoryTheory.Prod.mkHom f g) φ hX hY ?_
  apply CategoryTheory.Prod.hom_ext
  · have h1 := (conj_eqToHom_iff_heq' (p.map φ).1 f
      (congrArg Prod.fst hX) (congrArg Prod.fst hY).symm).mpr hf
    rw [CategoryTheory.prod_comp, CategoryTheory.prod_comp,
      CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_fst]
    simp [h1]
  · have h2 := (conj_eqToHom_iff_heq' (p.map φ).2 g
      (congrArg Prod.snd hX) (congrArg Prod.snd hY).symm).mpr hg
    rw [CategoryTheory.prod_comp, CategoryTheory.prod_comp,
      CategoryTheory.eqToHom_snd, CategoryTheory.eqToHom_snd]
    simp [h2]

private theorem functor_comp_srcTgt {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.looseArrow.functor ⋙ PseudoDoubleCategory.srcTgt E =
      PseudoDoubleCategory.srcTgt D ⋙ C.tight.functor.prod C.tight.functor := by
  rw [C.looseArrow_functor, C.tight_functor,
    F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt]

/-- View `DblCat.CompatibleEquivalences F` as a `Functor.CompatibleEquivalence` between the
source–target functors over the doubled tight equivalence `C.tight.prod C.tight`. -/
def toFibered {F : D ⟶ E} (C : CompatibleEquivalences F) :
    Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (C.tight.prod C.tight) where
  equiv := C.looseArrow
  functor_comp := C.functor_comp_srcTgt
  inverse_comp := C.inv_comp_srcTgt
  unit_isHomLift X :=
    isHomLift_prod_of_heq (p := PseudoDoubleCategory.srcTgt D) rfl
      ((Functor.congr_obj C.inv_comp_srcTgt (C.looseArrow.functor.obj X)).trans
        (congrArg (C.tight.inverse.prod C.tight.inverse).obj
          (Functor.congr_obj C.functor_comp_srcTgt X)))
      (C.tight.unit.app X.src) (C.tight.unit.app X.tgt) (C.looseArrow.unit.app X)
      (C.unitIso_hom_left X) (C.unitIso_hom_right X)
  counit_isHomLift Y :=
    isHomLift_prod_of_heq (p := PseudoDoubleCategory.srcTgt E)
      ((Functor.congr_obj C.functor_comp_srcTgt (C.looseArrow.inverse.obj Y)).trans
        (congrArg (C.tight.functor.prod C.tight.functor).obj
          (Functor.congr_obj C.inv_comp_srcTgt Y)))
      rfl
      (C.tight.counit.app Y.src) (C.tight.counit.app Y.tgt) (C.looseArrow.counit.app Y)
      (C.counitIso_hom_left Y) (C.counitIso_hom_right Y)

@[simp]
theorem toFibered_equiv {F : D ⟶ E} (C : CompatibleEquivalences F) :
    C.toFibered.equiv = C.looseArrow := (rfl)

private theorem heq_of_isHomLift_prod {p : LooseArrow D ⥤ D × D}
    {X Y : LooseArrow D} {f : D × D} {g : D × D}
    {u : f ⟶ g} {φ : X ⟶ Y} [h : p.IsHomLift u φ] :
    (p.map φ).1 ≍ u.1 ∧ (p.map φ).2 ≍ u.2 := by
  have hd := IsHomLift.domain_eq p u φ
  have hc := IsHomLift.codomain_eq p u φ
  have hfac := IsHomLift.fac' p u φ
  constructor
  · exact (conj_eqToHom_iff_heq' (p.map φ).1 u.1
      (congrArg Prod.fst hd) (congrArg Prod.fst hc).symm).mp
      (by simpa [CategoryTheory.eqToHom_fst] using congrArg Prod.fst hfac)
  · exact (conj_eqToHom_iff_heq' (p.map φ).2 u.2
      (congrArg Prod.snd hd) (congrArg Prod.snd hc).symm).mp
      (by simpa [CategoryTheory.eqToHom_snd] using congrArg Prod.snd hfac)

/-- Reconstruct `DblCat.CompatibleEquivalences F` from a `Functor.CompatibleEquivalence` between
the source–target functors over a doubled tight equivalence `e₀.prod e₀`. -/
def ofFibered {F : D ⟶ E} {e₀ : D ≌ E} (he₀ : e₀.functor = F.toFunctor)
    (c : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hc : c.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    CompatibleEquivalences F where
  tight := e₀
  looseArrow := c.equiv
  tight_functor := he₀
  looseArrow_functor := hc
  inverse_src := by
    have h := congrArg (· ⋙ CategoryTheory.Prod.fst D D) c.inverse_comp
    exact h
  inverse_tgt := by
    have h := congrArg (· ⋙ CategoryTheory.Prod.snd D D) c.inverse_comp
    exact h
  unitIso_hom_left X := by
    have := c.unit_isHomLift X
    exact (heq_of_isHomLift_prod (p := PseudoDoubleCategory.srcTgt D)
      (u := (e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (φ := c.equiv.unit.app X)).1
  unitIso_hom_right X := by
    have := c.unit_isHomLift X
    exact (heq_of_isHomLift_prod (p := PseudoDoubleCategory.srcTgt D)
      (u := (e₀.prod e₀).unit.app ((PseudoDoubleCategory.srcTgt D).obj X))
      (φ := c.equiv.unit.app X)).2

@[simp]
theorem ofFibered_tight {F : D ⟶ E} {e₀ : D ≌ E} (he₀ : e₀.functor = F.toFunctor)
    (c : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hc : c.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFibered he₀ c hc).tight = e₀ := (rfl)

@[simp]
theorem ofFibered_looseArrow {F : D ⟶ E} {e₀ : D ≌ E} (he₀ : e₀.functor = F.toFunctor)
    (c : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hc : c.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFibered he₀ c hc).looseArrow = c.equiv := (rfl)

@[simp]
theorem ofFibered_toFibered {F : D ⟶ E} (C : CompatibleEquivalences F) :
    ofFibered C.tight_functor C.toFibered (by rw [C.toFibered_equiv, C.looseArrow_functor]) = C :=
  CompatibleEquivalences.ext (ofFibered_tight _ _ _)
    ((ofFibered_looseArrow _ _ _).trans C.toFibered_equiv)

theorem toFibered_ofFibered_heq {F : D ⟶ E} {e₀ : D ≌ E} (he₀ : e₀.functor = F.toFunctor)
    (c : Functor.CompatibleEquivalence
      (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₀.prod e₀))
    (hc : c.equiv.functor = F.toPrelaxDoubleFunctor.mapLooseArrow) :
    (ofFibered he₀ c hc).toFibered ≍ c := by
  have ht : (ofFibered he₀ c hc).tight = e₀ := ofFibered_tight he₀ c hc
  have heq : ∀ {e₁ e₂ : D ≌ E}, e₁ = e₂ →
      ∀ (c₁ : Functor.CompatibleEquivalence
        (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₁.prod e₁))
      (c₂ : Functor.CompatibleEquivalence
        (PseudoDoubleCategory.srcTgt D) (PseudoDoubleCategory.srcTgt E) (e₂.prod e₂)),
      c₁.equiv = c₂.equiv → c₁ ≍ c₂ := by
    intro e₁ e₂ rfl c₁ c₂ he
    exact heq_of_eq (Functor.CompatibleEquivalence.ext he)
  exact heq ht _ _ ((toFibered_equiv _).trans (ofFibered_looseArrow he₀ c hc))

end DblCat.CompatibleEquivalences

end TauCeti

/-! ### Forward equivalence criterion (Shulman, Propositions 7.5 and 7.7) -/

namespace CategoryTheory.Bicategory.Equivalence

open TauCeti

variable {D E : DblCat.{u, v, w, x}}

/-- An equivalence of pseudo double categories out of one whose source–target functor is an
isofibration induces an equivalence on every globular hom-category. -/
theorem isEquivalence_mapHomFunctor (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration] (a b : D) :
    (e.hom.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h := e.toCompatibleEquivalences.toFibered.isEquivalence_mapSquare (a, b)
  have hsq : ∀ {G : LooseArrow D ⥤ LooseArrow E} {f : D ⥤ E},
      G = e.hom.toPrelaxDoubleFunctor.mapLooseArrow → f = e.hom.toFunctor →
      ∀ (w : G ⋙ PseudoDoubleCategory.srcTgt E = PseudoDoubleCategory.srcTgt D ⋙ f.prod f),
      (Functor.Fiber.mapSquare w (a, b)).IsEquivalence →
      (Functor.Fiber.mapSquare e.hom.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt
        (a, b)).IsEquivalence := by
    rintro _ _ rfl rfl w hw
    exact hw
  exact (e.hom.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
    a b).mp (hsq (by rw [DblCat.CompatibleEquivalences.toFibered_equiv,
        e.toCompatibleEquivalences.looseArrow_functor])
      e.toCompatibleEquivalences.tight_functor _ h)

/-- An equivalence of pseudo double categories out of one whose source–target functor is an
isofibration preserves cartesian morphisms for the source–target functors. -/
theorem isCartesian_mapLooseArrow (e : Bicategory.Equivalence D E)
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
    [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsCartesian
      ((e.hom.toFunctor.prod e.hom.toFunctor).map u)
      (e.hom.toPrelaxDoubleFunctor.mapLooseArrow.map φ) := by
  have h := e.toCompatibleEquivalences.toFibered.isCartesian_map u φ
  rw [DblCat.CompatibleEquivalences.toFibered_equiv,
    Bicategory.Equivalence.toCompatibleEquivalences_tight,
    Bicategory.Equivalence.toCompatibleEquivalences_looseArrow] at h
  exact h

end CategoryTheory.Bicategory.Equivalence

/-! ### Hom-category equivalence criteria for `DblCat` and `EquipCat` -/

namespace TauCeti.DblCat

open CategoryTheory

variable {D E : DblCat.{u, v, w, x}}

/-- Construct `CompatibleEquivalences F` from a tight equivalence, preservation of cartesian
morphisms for `srcTgt`, and equivalences on all globular hom-categories, assuming `srcTgt D` is
prefibered and `srcTgt E` is an isofibration. -/
noncomputable def CompatibleEquivalences.ofHomEquivalences (F : D ⟶ E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hhom : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    CompatibleEquivalences F :=
  let e₀ : D ≌ E := F.toFunctor.asEquivalence
  CompatibleEquivalences.ofFibered (e₀ := e₀) rfl
    (Functor.CompatibleEquivalence.ofMapSquare (e₀ := e₀.prod e₀)
      F.toPrelaxDoubleFunctor.mapLooseArrow_comp_srcTgt hcart
      (fun ⟨a, b⟩ =>
        (F.toPrelaxDoubleFunctor.isEquivalence_mapSquare_iff_isEquivalence_mapHomFunctor
          a b).mpr (hhom a b)))
    (Functor.CompatibleEquivalence.ofMapSquare_equiv_functor _ _ _)

@[simp]
theorem CompatibleEquivalences.ofHomEquivalences_tight (F : D ⟶ E)
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    [F.toFunctor.IsEquivalence]
    (hcart : ∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
      [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
      (PseudoDoubleCategory.srcTgt E).IsCartesian
        ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ))
    (hhom : ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence) :
    (CompatibleEquivalences.ofHomEquivalences F hcart hhom).tight = F.toFunctor.asEquivalence := by
  dsimp only [CompatibleEquivalences.ofHomEquivalences]
  exact CompatibleEquivalences.ofFibered_tight _ _ _

/-- Between pseudo double categories whose source–target functors are isofibrations with
prefibered domain, a pseudo double functor `F : D ⟶ E` is part of an equivalence in `DblCat` iff
its tight functor is an equivalence, it preserves cartesian morphisms for `srcTgt`, and each
induced functor on globular hom-categories is an equivalence. -/
theorem exists_equivalence_hom_eq_iff_of_isPreFibered
    [(PseudoDoubleCategory.srcTgt D).IsPreFibered]
    [(PseudoDoubleCategory.srcTgt D).IsIsofibration]
    [(PseudoDoubleCategory.srcTgt E).IsIsofibration]
    (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        (∀ {R S : D × D} {X Y : LooseArrow D} (u : R ⟶ S) (φ : X ⟶ Y)
          [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ],
          (PseudoDoubleCategory.srcTgt E).IsCartesian
            ((F.toFunctor.prod F.toFunctor).map u)
            (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ)) ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toTight.isEquivalence_functor,
      fun u φ => e.isCartesian_mapLooseArrow u φ,
      fun a b => e.isEquivalence_mapHomFunctor a b⟩
  · rintro ⟨ht, hcart, hhom⟩
    exact (exists_equivalence_hom_eq_iff_nonempty_compatibleEquivalences F).mpr
      ⟨CompatibleEquivalences.ofHomEquivalences F hcart hhom⟩

/-- Shulman's Corollary 7.9 for `DblCat`: a pseudo double functor `F : D ⟶ E` between equipments
is the forward functor of an equivalence in `DblCat` iff its tight functor is an equivalence of
categories and each induced functor `LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` is an
equivalence of categories. -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_mapHomFunctor
    [IsEquipment D] [IsEquipment E] (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  rw [exists_equivalence_hom_eq_iff_of_isPreFibered F]
  constructor
  · rintro ⟨ht, _, hhom⟩
    exact ⟨ht, hhom⟩
  · rintro ⟨ht, hhom⟩
    refine ⟨ht, ?_, hhom⟩
    intro R S X Y u φ _
    have : (PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ :=
      Functor.IsFibered.isStronglyCartesian_of_isCartesian _ u φ
    have : (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
        ((F.toFunctor.prod F.toFunctor).map u)
        (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
      F.isStronglyCartesian_mapLooseArrow_map u φ
    exact Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _

end TauCeti.DblCat

namespace TauCeti.EquipCat

open CategoryTheory

variable {D E : EquipCat.{u, v, w, x}}

/-- Equivalences in `EquipCat` correspond identically to equivalences between the underlying
objects of `DblCat`. -/
-- Exposed so the `unit` and `counit` simp lemmas typecheck over the mapped `hom` and `inv`.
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
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

@[simp]
theorem equivalenceEquivDblCat_apply_hom (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_inv (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_unit (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).unit = e.unit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_apply_counit (e : Bicategory.Equivalence D E) :
    (equivalenceEquivDblCat D E e).counit = e.counit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_hom
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).hom = e.hom := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_inv
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).inv = e.inv := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_unit
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).unit = e.unit := (rfl)

@[simp]
theorem equivalenceEquivDblCat_symm_apply_counit
    (e : Bicategory.Equivalence D.toDblCat E.toDblCat) :
    ((equivalenceEquivDblCat D E).symm e).counit = e.counit := (rfl)

/-- Shulman's Corollary 7.9 for `EquipCat`: a pseudo double functor `F : D ⟶ E` between
equipments is the forward functor of an equivalence in `EquipCat` iff its tight functor is an
equivalence and each induced functor `LooseHom a b ⥤ LooseHom (F.obj a) (F.obj b)` is an
equivalence. -/
theorem exists_equivalence_hom_eq_iff_isEquivalence_tight_and_mapHomFunctor (F : D ⟶ E) :
    (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      F.toFunctor.IsEquivalence ∧
        ∀ a b : D, (F.toPrelaxDoubleFunctor.mapHomFunctor a b).IsEquivalence := by
  have h : (∃ e : Bicategory.Equivalence D E, e.hom = F) ↔
      ∃ e : Bicategory.Equivalence D.toDblCat E.toDblCat, e.hom = F :=
    ⟨fun ⟨e, he⟩ => ⟨equivalenceEquivDblCat D E e, he⟩,
      fun ⟨e, he⟩ => ⟨(equivalenceEquivDblCat D E).symm e, he⟩⟩
  rw [h]
  exact DblCat.exists_equivalence_hom_eq_iff_isEquivalence_tight_and_mapHomFunctor F

end TauCeti.EquipCat
