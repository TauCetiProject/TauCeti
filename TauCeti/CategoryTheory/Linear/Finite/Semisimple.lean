/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Linear.Finite.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Projective.Basic

/-!
# Intrinsic finiteness of a finite semisimple linear category

Finite-dimensional Hom spaces and finitely many simple classes make a finite semisimple
linear abelian category finite in the intrinsic sense. The sum of the simple representatives
is a projective separator. Projectivity follows because additive functors preserve split
short exact sequences, and separation follows from simple-source morphism extensionality.

This supplies the finite-category hypothesis needed to represent the canonical Deligne
module action and construct its internal endomorphism algebra.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definitions 1.5.1 and 1.8.6, Definition 7.9.12.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

/-- A finite semisimple category with finite Hom spaces and finitely many simple classes
is finite linear in the intrinsic sense. -/
theorem isFiniteLinear_of_finiteSemisimple (k : Type*) [Field k] [Linear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Finite (TauCeti.SimpleClasses C)] :
    TauCeti.IsFiniteLinear k C := by
  classical
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let _ := Fintype.ofFinite (TauCeti.SimpleClasses C)
  let S := fun i : TauCeti.SimpleClasses C ↦ i.repr
  let G := ⨁ S
  have hP : Projective G := by
    let F := preadditiveCoyonedaObj G
    let _ : PreservesFiniteColimits F := by
      apply (F.preservesFiniteColimits_iff_forall_exact_map_and_epi).mpr
      intro A hA
      have h := (hA.splittingOfInjective.map F).shortExact
      exact ⟨h.exact, h.epi_g⟩
    exact projective_of_preservesFiniteColimits_preadditiveCoyonedaObj G
  refine TauCeti.isFiniteLinear_iff_exists_projective_separator.mpr
    ⟨G, hP, ?_, fun X ↦ inferInstance⟩
  apply (Preadditive.isSeparator_iff G).mpr
  intro X Y f hf
  apply (𝟭 C).hom_ext_of_simple
  intro T _ t
  let i := TauCeti.SimpleClasses.classOf T
  let e := TauCeti.SimpleClasses.classOfReprIso T
  have h := hf (biproduct.π S i ≫ e.hom ≫ t)
  have h' := congrArg (fun a ↦ (e.inv ≫ biproduct.ι S i) ≫ a) h
  simpa only [Category.assoc, biproduct.ι_π_self_assoc, Iso.inv_hom_id_assoc,
    comp_zero, Functor.id_map] using h'


end TauCeti
