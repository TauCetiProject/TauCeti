/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski
import TauCeti.RingTheory.Localization.Away.Gluing

/-!
# The algebraic Zariski topology is subcanonical

Let `A` be a commutative `R`-algebra and `(fᵢ)` a finite family generating the unit ideal of `A`.
Algebra maps `B ⟶ A[1/fᵢ]` that agree on the overlaps `A[1/(fᵢ fⱼ)]` glue to a unique algebra map
`B ⟶ A`. This is the gluing of elements of localizations
(`IsLocalization.Away.existsUnique_algebraMap_eq_of_span_eq_top`), applied pointwise. In terms of
the affine site `(CommAlgCat R)ᵒᵖ`, it says that every representable presheaf is a Zariski sheaf.

## Main declarations

* `CommAlgCat.existsUnique_comp_principalLocalizationMap_eq`: compatible algebra maps into the
  localizations `A[1/fᵢ]` glue to a unique algebra map into `A`.
* `TauCeti.CommAlgCat.zariskiTopology_subcanonical`: the algebraic Zariski topology is
  subcanonical.
* `TauCeti.CommAlgCat.isSheaf_yoneda_obj_zariskiTopology`: the functor of points `h_B` of an
  `R`-algebra `B` is a Zariski sheaf.
-/

public section

open CategoryTheory Opposite

universe u

namespace CommAlgCat

variable {R : Type u} [CommRing R]

/-- **Gluing of algebra maps.** If `(fᵢ)` generates the unit ideal of `A`, algebra maps
`gᵢ : B ⟶ A[1/fᵢ]` that agree in every `A[1/(fᵢ fⱼ)]` factor through a unique algebra map
`B ⟶ A`. -/
theorem existsUnique_comp_principalLocalizationMap_eq {A B : CommAlgCat.{u} R} {ι : Type*}
    {f : ι → A} (hf : Ideal.span (Set.range f) = ⊤) (g : ∀ i, B ⟶ of R (Localization.Away (f i)))
    (hg : ∀ i j, g i ≫ awayToAwayRight (f i) (f j) = g j ≫ awayToAwayLeft (f j) (f i)) :
    ∃! t : B ⟶ A, ∀ i, t ≫ principalLocalizationMap A (f i) = g i := by
  -- Elements of `A` glue uniquely from compatible elements of the `A[1/fᵢ]`.
  have glue (x : ∀ i, Localization.Away (f i))
      (hx : ∀ i j, awayToAwayRight (f i) (f j) (x i) = awayToAwayLeft (f j) (f i) (x j)) :
      ∃! a : A, ∀ i, algebraMap A (Localization.Away (f i)) a = x i :=
    IsLocalization.Away.existsUnique_algebraMap_eq_of_span_eq_top
      (Bi := fun i ↦ Localization.Away (f i)) (Bij := fun i j ↦ Localization.Away (f i * f j))
      (ρl := fun i j ↦ (awayToAwayRight (f i) (f j)).hom.toRingHom)
      (ρr := fun i j ↦ (awayToAwayLeft (f j) (f i)).hom.toRingHom)
      (fun _ _ _ ↦ awayToAwayRight_algebraMap _ _ _)
      (fun _ _ _ ↦ awayToAwayLeft_algebraMap _ _ _) hf x hx
  have hinj (a a' : A) (h : ∀ i, algebraMap A (Localization.Away (f i)) a =
      algebraMap A (Localization.Away (f i)) a') : a = a' :=
    (glue _ fun i j ↦ (awayToAwayRight_algebraMap _ _ a).trans
      (awayToAwayLeft_algebraMap _ _ a).symm).unique (fun _ ↦ rfl) fun i ↦ (h i).symm
  choose t ht using fun b ↦ (glue (fun i ↦ g i b) fun i j ↦ congr($(hg i j) b)).exists
  -- The glued map is an algebra map, since its images in every `A[1/fᵢ]` are.
  let T : B →ₐ[R] A :=
    { toFun := t
      map_one' := hinj _ _ fun i ↦ by simp [ht]
      map_mul' x y := hinj _ _ fun i ↦ by simp [ht]
      map_zero' := hinj _ _ fun i ↦ by simp [ht]
      map_add' x y := hinj _ _ fun i ↦ by simp [ht]
      commutes' r := hinj _ _ fun i ↦ by simp [ht, ← IsScalarTower.algebraMap_apply] }
  refine ⟨ofHom T, fun i ↦ ?_, fun t' ht' ↦ ?_⟩
  · ext b
    rw [CommAlgCat.comp_apply, principalLocalizationMap_apply]
    exact ht b i
  · ext b
    refine hinj _ _ fun i ↦ ?_
    rw [← principalLocalizationMap_apply, ← CommAlgCat.comp_apply, ht' i]
    exact (ht b i).symm

end CommAlgCat

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R]

variable (R) in
/-- The functor of points `h_B` of an `R`-algebra `B` is a sheaf for the algebraic Zariski
topology. -/
theorem isSheaf_yoneda_obj_zariskiTopology (B : (CommAlgCat.{u} R)ᵒᵖ) :
    Presieve.IsSheaf (zariskiTopology R) (yoneda.obj B) := by
  rw [isSheaf_zariskiTopology_iff]
  intro A n f hf x hx
  obtain ⟨t, ht, hu⟩ := existsUnique_comp_principalLocalizationMap_eq hf (fun i ↦ (x i).unop)
    (fun i j ↦ congr($(hx i j).unop))
  refine ⟨t.op, fun i ↦ Quiver.Hom.unop_inj (ht i), fun t' ht' ↦ ?_⟩
  exact Quiver.Hom.unop_inj (hu t'.unop fun i ↦ congr($(ht' i).unop))

variable (R) in
/-- The algebraic Zariski topology on `(CommAlgCat R)ᵒᵖ` is subcanonical: every representable
presheaf is a Zariski sheaf. -/
instance zariskiTopology_subcanonical : (zariskiTopology R).Subcanonical :=
  .of_isSheaf_yoneda_obj _ (isSheaf_yoneda_obj_zariskiTopology R)

end TauCeti.CommAlgCat
