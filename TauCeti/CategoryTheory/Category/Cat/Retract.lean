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
  have hiw := congrArg Cat.Hom.toFunctor h.i_w
  let _ : (𝟙 A : A ⟶ A).toFunctor.Faithful := by
    rw [Cat.Hom.id_toFunctor]
    infer_instance
  have hiL : h.i.left.toFunctor.Faithful :=
    Functor.Faithful.of_comp_eq (congrArg Cat.Hom.toFunctor h.retract_left)
  exact
    { map_injective := by
        intro a a' u v huv
        apply hiL.map_injective
        apply g.toFunctor.map_injective
        apply eq_of_heq
        exact (Functor.hcongr_hom hiw u).trans
          ((heq_of_eq (congrArg h.i.right.toFunctor.map huv)).trans
            (Functor.hcongr_hom hiw v).symm) }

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

/-- A retract of a full functor is full. -/
theorem full_toFunctor (h : RetractArrow f g) [g.toFunctor.Full] : f.toFunctor.Full := by
  have hiw := congrArg Cat.Hom.toFunctor h.i_w
  have hrw := congrArg Cat.Hom.toFunctor h.r.w
  have hrl := congrArg Cat.Hom.toFunctor h.retract_left
  have hrr := congrArg Cat.Hom.toFunctor h.retract_right
  let _ : (𝟙 B : B ⟶ B).toFunctor.Faithful := by
    rw [Cat.Hom.id_toFunctor]
    infer_instance
  have hiR : h.i.right.toFunctor.Faithful :=
    Functor.Faithful.of_comp_eq (congrArg Cat.Hom.toFunctor h.retract_right)
  exact
    { map_surjective := by
        intro a a' k
        let hcomm (a : A) := Functor.congr_obj hiw a
        let kX : g.toFunctor.obj (h.i.left.toFunctor.obj a) ⟶
            g.toFunctor.obj (h.i.left.toFunctor.obj a') :=
          eqToHom (hcomm a) ≫ h.i.right.toFunctor.map k ≫ eqToHom (hcomm a').symm
        let x : h.i.left.toFunctor.obj a ⟶ h.i.left.toFunctor.obj a' :=
          g.toFunctor.preimage kX
        let u : a ⟶ a' :=
          eqToHom (Functor.congr_obj hrl a).symm ≫ h.r.left.toFunctor.map x ≫
            eqToHom (Functor.congr_obj hrl a')
        refine ⟨u, ?_⟩
        apply hiR.map_injective
        have hx := Functor.congr_hom hrw x
        have hk := Functor.congr_hom hrr k
        simp only [Cat.Hom.comp_map] at hx hk
        -- Match the arrow constructor to its underlying morphism.
        change f.toFunctor.map (h.r.left.toFunctor.map x) =
          eqToHom _ ≫ h.r.right.toFunctor.map (g.toFunctor.map x) ≫ eqToHom _ at hx
        dsimp only [u]
        simp only [Functor.map_comp]
        rw [hx]
        dsimp only [x]
        rw [g.toFunctor.map_preimage]
        dsimp only [kX]
        simp only [Functor.map_comp]
        rw [hk]
        simp [eqToHom_map] }

/-- A retract of an isofibration is an isofibration. -/
theorem isIsofibration_toFunctor (h : RetractArrow f g) [g.toFunctor.IsIsofibration] :
    f.toFunctor.IsIsofibration := by
  have hiw := congrArg Cat.Hom.toFunctor h.i_w
  have hrw := congrArg Cat.Hom.toFunctor h.r.w
  have hrl := congrArg Cat.Hom.toFunctor h.retract_left
  have hrr := congrArg Cat.Hom.toFunctor h.retract_right
  apply Functor.IsIsofibration.of_exists_iso_lift_dom
  intro a S e
  let eY : g.toFunctor.obj (h.i.left.toFunctor.obj a) ≅ h.i.right.toFunctor.obj S :=
    eqToIso (Functor.congr_obj hiw a) ≪≫ h.i.right.toFunctor.mapIso e
  obtain ⟨x, ψ, hψ⟩ := Functor.IsIsofibration.exists_iso_lift_dom g.toFunctor rfl eY
  let _ : g.toFunctor.IsHomLift eY.hom ψ.hom := hψ
  have hb : f.toFunctor.obj (h.r.left.toFunctor.obj x) = S := by
    calc
      _ = h.r.right.toFunctor.obj (g.toFunctor.obj x) := Functor.congr_obj hrw x
      _ = h.r.right.toFunctor.obj (h.i.right.toFunctor.obj S) :=
        congrArg h.r.right.toFunctor.obj (IsHomLift.codomain_eq g.toFunctor eY.hom ψ.hom)
      _ = S := Functor.congr_obj hrr S
  subst S
  let φ : a ≅ h.r.left.toFunctor.obj x :=
    eqToIso (Functor.congr_obj hrl a).symm ≪≫ h.r.left.toFunctor.mapIso ψ
  refine ⟨h.r.left.toFunctor.obj x, φ, Functor.isHomLift_iff_map_eq.mpr ?_⟩
  have hx := Functor.congr_hom hrw ψ.hom
  have he := Functor.congr_hom hrr e.hom
  simp only [Cat.Hom.comp_map] at hx he
  -- Match the arrow constructors to their underlying morphisms.
  change f.toFunctor.map (h.r.left.toFunctor.map ψ.hom) =
    eqToHom _ ≫ h.r.right.toFunctor.map (g.toFunctor.map ψ.hom) ≫ eqToHom _ at hx
  dsimp only [φ]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp]
  rw [hx]
  rw [IsHomLift.fac' g.toFunctor eY.hom ψ.hom]
  dsimp only [eY]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp]
  rw [he]
  simp [eqToHom_map]

/-- A retract of an equivalence of categories is an equivalence of categories. -/
theorem isEquivalence_toFunctor (h : RetractArrow f g) [g.toFunctor.IsEquivalence] :
    f.toFunctor.IsEquivalence where
  faithful := h.faithful_toFunctor
  full := h.full_toFunctor
  essSurj := h.essSurj_toFunctor

end CategoryTheory.RetractArrow
