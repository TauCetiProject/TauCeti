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

/-- The morphism transported through a retract. -/
private noncomputable def retractLift (h : RetractArrow f g) {a a' : A} {z : X}
    (x : h.i.left.toFunctor.obj a ⟶ z) (e : h.r.left.toFunctor.obj z = a') : a ⟶ a' :=
  eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor h.retract_left) a).symm ≫
    h.r.left.toFunctor.map x ≫ eqToHom e

/-- Transport a lift through a retract: a lift of `h.i.right.toFunctor.map k` through `g`
gives a lift of `k` through `f`. -/
private theorem map_lift_of_retract (h : RetractArrow f g) {a a' : A} {z : X}
    (k : f.toFunctor.obj a ⟶ f.toFunctor.obj a')
    (x : h.i.left.toFunctor.obj a ⟶ z)
    (d : g.toFunctor.obj (h.i.left.toFunctor.obj a) =
      h.i.right.toFunctor.obj (f.toFunctor.obj a))
    (hz : g.toFunctor.obj z = h.i.right.toFunctor.obj (f.toFunctor.obj a'))
    (hx : g.toFunctor.map x = eqToHom d ≫ h.i.right.toFunctor.map k ≫ eqToHom hz.symm)
    (e : h.r.left.toFunctor.obj z = a') :
    f.toFunctor.map (retractLift h x e) = k := by
  have hrw := congrArg Cat.Hom.toFunctor h.r.w
  have hrr := congrArg Cat.Hom.toFunctor h.retract_right
  let _ : (𝟙 B : B ⟶ B).toFunctor.Faithful := by
    rw [Cat.Hom.id_toFunctor]
    infer_instance
  have hiR : h.i.right.toFunctor.Faithful :=
    Functor.Faithful.of_comp_eq (congrArg Cat.Hom.toFunctor h.retract_right)
  apply hiR.map_injective
  have hx' := Functor.congr_hom hrw x
  have hk := Functor.congr_hom hrr k
  simp only [Cat.Hom.comp_map] at hx' hk
  -- Match the arrow constructor to its underlying morphism.
  change f.toFunctor.map (h.r.left.toFunctor.map x) =
    eqToHom _ ≫ h.r.right.toFunctor.map (g.toFunctor.map x) ≫ eqToHom _ at hx'
  dsimp only [retractLift]
  simp only [Functor.map_comp]
  rw [hx']
  rw [hx]
  simp only [Functor.map_comp]
  rw [hk]
  simp [eqToHom_map]

/-- A retract of a full functor is full. -/
theorem full_toFunctor (h : RetractArrow f g) [g.toFunctor.Full] : f.toFunctor.Full := by
  have hiw := congrArg Cat.Hom.toFunctor h.i_w
  exact
    { map_surjective := by
        intro a a' k
        let hcomm (a : A) : g.toFunctor.obj (h.i.left.toFunctor.obj a) =
            h.i.right.toFunctor.obj (f.toFunctor.obj a) := by
          simpa only [Cat.Hom.comp_obj] using Functor.congr_obj hiw a
        let kX : g.toFunctor.obj (h.i.left.toFunctor.obj a) ⟶
            g.toFunctor.obj (h.i.left.toFunctor.obj a') :=
          eqToHom (hcomm a) ≫ h.i.right.toFunctor.map k ≫ eqToHom (hcomm a').symm
        exact ⟨retractLift h (g.toFunctor.preimage kX)
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor h.retract_left) a'),
          map_lift_of_retract h k (g.toFunctor.preimage kX) (hcomm a)
            (hcomm a') (g.toFunctor.map_preimage kX)
            (Functor.congr_obj (congrArg Cat.Hom.toFunctor h.retract_left) a')⟩ }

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
  have hx : g.toFunctor.map ψ.hom = eqToHom (Functor.congr_obj hiw a) ≫
      h.i.right.toFunctor.map e.hom ≫
      eqToHom (IsHomLift.codomain_eq g.toFunctor eY.hom ψ.hom).symm := by
    rw [IsHomLift.fac' g.toFunctor eY.hom ψ.hom]
    dsimp only [eY]
    simp
  simpa only [φ, retractLift, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    eqToHom_refl, Category.comp_id] using
    map_lift_of_retract h e.hom ψ.hom (Functor.congr_obj hiw a)
      (IsHomLift.codomain_eq g.toFunctor eY.hom ψ.hom) hx rfl

/-- A retract of an equivalence of categories is an equivalence of categories. -/
theorem isEquivalence_toFunctor (h : RetractArrow f g) [g.toFunctor.IsEquivalence] :
    f.toFunctor.IsEquivalence where
  faithful := h.faithful_toFunctor
  full := h.full_toFunctor
  essSurj := h.essSurj_toFunctor

end CategoryTheory.RetractArrow
