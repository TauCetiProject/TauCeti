/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration

/-!
# Retracts of functors

A functor `f` is a retract of a functor `g` if it is a retract of `g` in the arrow category of
`Cat`; all squares commute strictly. If `g` is faithful, full, essentially surjective, an
equivalence or an isofibration, then so is `f`.
-/

public section

universe v u

namespace CategoryTheory.RetractArrow

variable {A B X Y : Cat.{v, u}} {f : A ⟶ B} {g : X ⟶ Y}

/-- A retract of a faithful functor is faithful. -/
theorem faithful_toFunctor (h : RetractArrow f g) [g.toFunctor.Faithful] :
    f.toFunctor.Faithful := by
  let _ : (𝟙 A : A ⟶ A).toFunctor.Faithful := by
    rw [Cat.Hom.id_toFunctor]
    infer_instance
  have hiL : h.i.left.toFunctor.Faithful :=
    Functor.Faithful.of_comp_eq (congrArg Cat.Hom.toFunctor h.retract_left)
  let _ : (h.i.left ≫ g).toFunctor.Faithful := by
    rw [Cat.Hom.comp_toFunctor]
    infer_instance
  exact Functor.Faithful.of_comp_eq (congrArg Cat.Hom.toFunctor h.i_w).symm

/-- A retract of an essentially surjective functor is essentially surjective. -/
theorem essSurj_toFunctor (h : RetractArrow f g) [g.toFunctor.EssSurj] : f.toFunctor.EssSurj := by
  have hrw := congrArg Cat.Hom.toFunctor h.r.w
  have hrr := congrArg Cat.Hom.toFunctor h.retract_right
  exact
    { mem_essImage := fun b ↦ by
        obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage g.toFunctor (h.i.right.toFunctor.obj b)
        refine ⟨h.r.left.toFunctor.obj x, ⟨?_⟩⟩
        exact eqToIso (Functor.congr_obj hrw x) ≪≫ h.r.right.toFunctor.mapIso e ≪≫
          eqToIso (Functor.congr_obj hrr b) }

/-- A lift of the image of `k` through `g` gives a lift of `k` through the retract `f` of `g`. -/
private theorem isHomLift_map_left (h : RetractArrow f g) {R S : B} (k : R ⟶ S) {x z : X}
    (φ : x ⟶ z) [g.toFunctor.IsHomLift (h.i.right.toFunctor.map k) φ] :
    f.toFunctor.IsHomLift k (h.r.left.toFunctor.map φ) := by
  have hφ := IsHomLift.map_of_comp_eq (q := f.toFunctor) (p := g.toFunctor)
    (F := h.r.left.toFunctor) (f := h.r.right.toFunctor) (congrArg Cat.Hom.toFunctor h.r.w)
    (h.i.right.toFunctor.map k) φ
  have hr : h.i.right.toFunctor ⋙ h.r.right.toFunctor = 𝟭 B := by
    rw [← Cat.Hom.comp_toFunctor, h.retract_right, Cat.Hom.id_toFunctor]
  have hk := congrArg (fun G : B ⥤ B ↦ G.mapArrow.obj (Arrow.mk k)) hr
  simp only [Functor.mapArrow_obj, Arrow.mk_hom, Functor.comp_map, Functor.id_map] at hk
  rw [Functor.isHomLift_iff_arrow_mk_eq] at hφ ⊢
  exact hφ.trans hk

/-- A retract of a full functor is full. -/
theorem full_toFunctor (h : RetractArrow f g) [g.toFunctor.Full] : f.toFunctor.Full where
  map_surjective {a a'} k := by
    have hi := Functor.congr_obj (congrArg Cat.Hom.toFunctor h.i_w)
    have hr := Functor.congr_obj (congrArg Cat.Hom.toFunctor h.retract_left)
    obtain ⟨φ, hφ⟩ := g.toFunctor.map_surjective
      (eqToHom (hi a) ≫ h.i.right.toFunctor.map k ≫ eqToHom (hi a').symm)
    have : g.toFunctor.IsHomLift (h.i.right.toFunctor.map k) φ :=
      IsHomLift.of_fac' _ _ _ (hi a) (hi a') hφ
    have := h.isHomLift_map_left k φ
    exact ⟨eqToHom (hr a).symm ≫ h.r.left.toFunctor.map φ ≫ eqToHom (hr a'),
      Functor.isHomLift_iff_map_eq.mp inferInstance⟩

/-- A retract of an isofibration is an isofibration. -/
theorem isIsofibration_toFunctor (h : RetractArrow f g) [g.toFunctor.IsIsofibration] :
    f.toFunctor.IsIsofibration := by
  apply Functor.IsIsofibration.of_exists_iso_lift_dom
  intro a S e
  obtain ⟨x, ψ, hψ⟩ := Functor.IsIsofibration.exists_iso_lift_dom g.toFunctor
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor h.i_w) a) (h.i.right.toFunctor.mapIso e)
  rw [Functor.mapIso_hom] at hψ
  have := h.isHomLift_map_left e.hom ψ.hom
  have ha := Functor.congr_obj (congrArg Cat.Hom.toFunctor h.retract_left) a
  refine ⟨_, eqToIso ha.symm ≪≫ h.r.left.toFunctor.mapIso ψ, ?_⟩
  rw [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  infer_instance

/-- A retract of an equivalence of categories is an equivalence of categories. -/
theorem isEquivalence_toFunctor (h : RetractArrow f g) [g.toFunctor.IsEquivalence] :
    f.toFunctor.IsEquivalence where
  faithful := h.faithful_toFunctor
  full := h.full_toFunctor
  essSurj := h.essSurj_toFunctor

end CategoryTheory.RetractArrow
