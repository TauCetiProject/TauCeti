/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Ideal
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Dual

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Generator.Abelian
import TauCeti.CategoryTheory.Preadditive.ModCat.Baer.Basic

/-!
# Lambek's criterion for modules over preadditive categories

A flat module has an injective pointwise dual with respect to an injective cogenerator.
Baer's criterion reduces the extension property of this dual to the ideal test. Injectivity
of the dual then implies that tensoring with the original module preserves all monomorphisms.

This is the tensor–dual argument of Lambek, *A module is flat if and only if its character
module is injective*, pp. 239–241, for modules over preadditive categories. The functor-category
version is in Stenström, *Purity in functor categories*, Theorem 3(d).
-/

public section

universe u v

open CategoryTheory Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
variable {F : ModCat.{v} C}

/-- The pointwise dual of a flat module with injective scalar coefficients is injective. -/
theorem Flat.injective_dual [F.Flat] (R : Type*) [CommRing R] [Linear R C]
    (E : ModuleCat.{v} R) [Injective E] : Injective ((dual R E).obj (op F)) := by
  apply (baer_iff_injective _).mp
  apply (baer_iff_forall_subobject _).mpr
  intro X I k
  have := Flat.mono_tensor_map_of_yoneda (F := F) (X := X.unop) I.arrow
  exact surjective_comp_dual_of_mono R E I.arrow k

/-- Over a linear category, flatness is equivalent to injectivity of the pointwise dual
with respect to any injective cogenerator of scalar modules. -/
theorem flat_iff_injective_dual (R : Type*) [CommRing R] [Linear R C]
    (E : ModuleCat.{v} R) [Injective E] (hE : IsCoseparator E) :
    F.Flat ↔ Injective ((dual R E).obj (op F)) := by
  refine ⟨fun _ ↦ Flat.injective_dual R E, fun h ↦ ?_⟩
  apply flat_of_mono_tensor_map_coyonedaSpan
  intro X n Y β
  exact (mono_tensor_map_iff_surjective_comp_dual R E hE _).mpr fun k ↦
    Injective.factors k (coyonedaSpan β).arrow

/-- Flatness is equivalent to preservation of monomorphisms by tensoring with the module. -/
theorem flat_iff_tensor_preservesMonomorphisms :
    F.Flat ↔ (tensor.flip.obj F).PreservesMonomorphisms := by
  constructor
  · intro hF
    obtain ⟨E, hInj, hE⟩ := Abelian.has_injective_coseparator _ (ModuleCat.isSeparator.{0, v} ℤ)
    have := Flat.injective_dual (F := F) ℤ E
    exact ⟨fun i _ ↦ (mono_tensor_map_iff_surjective_comp_dual ℤ E hE i).mpr
      fun k ↦ Injective.factors k i⟩
  · intro h
    exact flat_of_mono_tensor_map_coyonedaSpan (fun X n Y β ↦
      (tensor.flip.obj F).map_mono (coyonedaSpan β).arrow)

/-- Tensoring with a flat left module preserves monomorphisms of right modules. -/
instance preservesMonomorphisms_tensor_flip_obj_of_flat [F.Flat] :
    (tensor.flip.obj F).PreservesMonomorphisms :=
  flat_iff_tensor_preservesMonomorphisms.mp inferInstance

end TauCeti.ModCat
