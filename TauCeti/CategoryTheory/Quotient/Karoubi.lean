/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Quotient
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension

/-!
# Targets of full functors as idempotent completions of quotients

Let `F : C ⥤ D` be a full functor such that every object of `D` is a retract of an object `F.obj X`,
and let `r` be a relation on the morphisms of `C` with `r f g` exactly when `F.map f = F.map g`. The
functor `Quotient.lift r F H : Quotient r ⥤ D` is fully faithful. It is an equivalence if
`Quotient r` is idempotent complete. If instead `D` is idempotent complete, its extension
`Karoubi (Quotient r) ⥤ D` is an equivalence.

If `F` is essentially surjective and `r` is `F.homRel`, Mathlib has the instance that
`Quotient.lift r F H` is an equivalence. Here `F` only reaches the objects of `D` up to retracts.
For example, the tensor powers of the permutation representation of a symmetric group in
characteristic zero reach a representation only as a summand of a finite sum of them. The relation
`r` is arbitrary, so that the results apply to the congruence modulo an ideal of morphisms.

If `C` and `D` are monoidal categories, `r` is a monoidal relation and `F` is strong monoidal, these
functors are strong monoidal by the instances of
`TauCeti.CategoryTheory.Quotient.Monoidal` and
`TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor`.

## Main declarations

* `CategoryTheory.Quotient.full_lift`, `CategoryTheory.Quotient.faithful_lift` and
  `CategoryTheory.Quotient.faithful_lift_iff`: when the functor on the quotient is full, and when it
  is faithful.
* `CategoryTheory.Quotient.isEquivalence_lift_of_retractClosure_eq_top`: the equivalence
  `Quotient r ⥤ D`.
* `CategoryTheory.Quotient.isEquivalence_functorExtension_lift_of_retractClosure_eq_top`: the
  equivalence `Karoubi (Quotient r) ⥤ D`.
-/

public section

open CategoryTheory.Functor CategoryTheory.Idempotents

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- A fully faithful functor from an idempotent complete category is an equivalence if every object
of the target is a retract of an object of the essential image. -/
theorem Functor.FullyFaithful.isEquivalence_of_retractClosure_eq_top [IsIdempotentComplete C]
    {F : C ⥤ D} (hF : F.FullyFaithful) (h : F.essImage.retractClosure = ⊤) :
    F.IsEquivalence where
  faithful := hF.faithful
  full := hF.full
  essSurj := by
    have := hF.isEquivalence_functorExtension₂ h
    let G := (Idempotents.functorExtension₂ C D).obj F
    have : (toKaroubi C ⋙ G).EssSurj := inferInstance
    have : (F ⋙ toKaroubi D).EssSurj := essSurj_of_iso (F := toKaroubi C ⋙ G)
      ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F)
    exact essSurj_of_comp_fully_faithful F (toKaroubi D)

namespace Quotient

variable (r : HomRel C) (F : C ⥤ D)
  (H : ∀ (X Y : C) (f g : X ⟶ Y), r f g → F.map f = F.map g)

/-- The functor on a quotient category that a full functor induces is full. -/
instance full_lift [F.Full] : (lift r F H).Full :=
  full_of_comp_essSurj _ (functor r) fun _ _ φ ↦ by
    obtain ⟨f, hf⟩ := F.map_surjective φ
    exact ⟨(functor r).map f, (lift_map_functor_map r F H f).trans hf⟩

/-- The functor that `F` induces on the quotient by `r` is faithful if `r` relates all morphisms
that `F` identifies. -/
theorem faithful_lift (hr : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g → r f g) :
    (lift r F H).Faithful :=
  faithful_of_comp_essSurj _ (functor r) fun X Y f g hfg ↦ by
    obtain ⟨f, rfl⟩ := (functor r).map_surjective f
    obtain ⟨g, rfl⟩ := (functor r).map_surjective g
    exact Quotient.sound r (hr f g (by simpa only [lift_map_functor_map] using hfg))

/-- The functor that `F` induces on the quotient by a congruence `r` is faithful exactly when `r`
relates all morphisms that `F` identifies. -/
theorem faithful_lift_iff [Congruence r] :
    (lift r F H).Faithful ↔ ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g → r f g := by
  refine ⟨fun _ X Y f g h ↦ ?_, faithful_lift r F H⟩
  rw [← functor_map_eq_iff r]
  apply (lift r F H).map_injective
  simpa only [lift_map_functor_map] using h

variable {r F}

/-- If every object of `D` is a retract of an object `F.obj X`, it is a retract of an object in the
image of the functor that `F` induces on a quotient of `C`. -/
theorem retractClosure_essImage_lift_eq_top (hF : F.essImage.retractClosure = ⊤) :
    (lift r F H).essImage.retractClosure = ⊤ :=
  top_le_iff.1 <| hF.ge.trans <| ObjectProperty.monotone_retractClosure fun _ ⟨X, i⟩ ↦
    ⟨(functor r).obj X, i⟩

/-- **The target of a full functor as a quotient.** Let `F : C ⥤ D` be a full functor such that
every object of `D` is a retract of an object `F.obj X`. If the relation `r` relates exactly the
morphisms that `F` identifies and `Quotient r` is idempotent complete, `F` induces an equivalence
from `Quotient r` to `D`. -/
theorem isEquivalence_lift_of_retractClosure_eq_top [F.Full]
    [IsIdempotentComplete (Quotient r)] (hF : F.essImage.retractClosure = ⊤)
    (hr : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g → r f g) : (lift r F H).IsEquivalence :=
  have := faithful_lift r F H hr
  (FullyFaithful.ofFullyFaithful (lift r F H)).isEquivalence_of_retractClosure_eq_top
    (retractClosure_essImage_lift_eq_top H hF)

/-- **The target of a full functor as the idempotent completion of a quotient.** Let `F : C ⥤ D` be
a full functor to an idempotent complete category such that every object of `D` is a retract of an
object `F.obj X`. If the relation `r` relates exactly the morphisms that `F` identifies, the
extension to `Karoubi (Quotient r)` of the functor that `F` induces is an equivalence. -/
theorem isEquivalence_functorExtension_lift_of_retractClosure_eq_top [F.Full]
    [IsIdempotentComplete D] (hF : F.essImage.retractClosure = ⊤)
    (hr : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g → r f g) :
    ((functorExtension (Quotient r) D).obj (lift r F H)).IsEquivalence :=
  have := faithful_lift r F H hr
  have hL := FullyFaithful.ofFullyFaithful (lift r F H)
  { faithful := hL.functorExtension.faithful
    full := hL.functorExtension.full
    essSurj := by
      rw [essSurj_iff_essImage_eq_top, hL.essImage_functorExtension]
      exact retractClosure_essImage_lift_eq_top H hF }

end Quotient

end CategoryTheory
