/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Generator.Linear
public import TauCeti.CategoryTheory.Generator.Noetherian
public import TauCeti.CategoryTheory.Generator.Simple
import TauCeti.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Subobject.Equivalence

/-!
# Projective generators of finite linear categories

A linear abelian category is finite precisely when it has a projective generator with
finite-dimensional endomorphism algebra, where generation means that every object
is a quotient of a finite sum of copies of the generator.

To construct the generator, sum projectives mapping onto representatives of the simple
classes. Conversely, projectivity makes the spaces of maps from the generator finite
dimensional by lifting to finite sums. These spaces detect both chain conditions and
bound the dimensions of all morphism spaces. The generator itself is therefore Artinian
and has only finitely many simple quotients up to isomorphism.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §1.8, and Douglas,
Schommer-Pries and Snyder, *The balanced tensor product of module categories*, Prop. 1.4.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti

/-- Finiteness of a linear abelian category. The two chain conditions express finite
length. Essential smallness follows from finite presentations. -/
structure IsFiniteLinear (k : Type*) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] : Prop where
  /-- All morphism spaces have finite dimension. -/
  finite_hom : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)
  /-- Subobjects satisfy the descending chain condition. -/
  isArtinianObject : ∀ X : C, IsArtinianObject X
  /-- Subobjects satisfy the ascending chain condition. -/
  isNoetherianObject : ∀ X : C, IsNoetherianObject X
  /-- Every object is a quotient of a projective object. -/
  enoughProjectives : EnoughProjectives C
  /-- Only finitely many isomorphism classes of simple objects occur. -/
  finite_simpleClasses : Finite (SimpleClasses C)

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- Finiteness transfers along a linear equivalence. -/
theorem IsFiniteLinear.of_equivalence {D : Type*} [Category* D] [Abelian D] [Linear k D]
    (h : IsFiniteLinear k D) (e : C ≌ D) [e.functor.Linear k] : IsFiniteLinear k C where
  finite_hom X Y := by
    have := h.finite_hom (e.functor.obj X) (e.functor.obj Y)
    exact Module.Finite.equiv (e.functor.homLinearEquiv k X Y).symm
  isArtinianObject X := by
    have := h.isArtinianObject (e.functor.obj X)
    exact (CategoryTheory.isArtinianObject.is_iff X).2
      (e.subobjectOrderIso X).toOrderEmbedding.wellFoundedLT
  isNoetherianObject X := (e.isNoetherianObject_functor_obj_iff X).1 (h.isNoetherianObject _)
  enoughProjectives := e.enoughProjectives_iff.mpr h.enoughProjectives
  finite_simpleClasses := by
    have := h.finite_simpleClasses
    exact Finite.of_equiv _ (SimpleClasses.equiv e).symm

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite category can be recognized by testing the Hom spaces out of just one
projective separator. -/
theorem isFiniteLinear_iff_exists_projective_separator :
    IsFiniteLinear k C ↔ ∃ G : C, Projective G ∧ IsSeparator G ∧
      ∀ X : C, FiniteDimensional k (G ⟶ X) := by
  constructor
  · intro h
    have := h.isNoetherianObject
    have := h.enoughProjectives
    have := h.finite_simpleClasses
    obtain ⟨G, hP, hG⟩ := exists_projective_separator_of_finite_simpleClasses (C := C)
    exact ⟨G, hP, hG, h.finite_hom G⟩
  · rintro ⟨G, hP, hG, hfin⟩
    have hArt (X : C) := hG.isDetector.isArtinianObject k X
    have hNoeth (X : C) := hG.isDetector.isNoetherianObject k X
    refine ⟨fun X Y ↦ hG.finite_hom k X Y, hArt, hNoeth, ⟨fun X ↦ ?_⟩, hG.finite_simpleClasses⟩
    obtain ⟨n, p, hp⟩ := hG.exists_epi_biproduct X
    exact ⟨{ p := _, f := p, projective := Projective.of_isColimit_cofan (biproduct.isColimit _) }⟩

/-- The finite-dimensional endomorphism algebra criterion. The finite sums in this
statement supply the epimorphisms needed to present objects over the generator. -/
theorem isFiniteLinear_iff_exists_projective_generator :
    IsFiniteLinear k C ↔ ∃ G : C, Projective G ∧ FiniteDimensional k (End G) ∧
      ∀ X : C, ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p := by
  constructor
  · intro h
    obtain ⟨G, hP, hG, hfin⟩ := isFiniteLinear_iff_exists_projective_separator.mp h
    have := h.isNoetherianObject
    exact ⟨G, hP, Module.Finite.equiv End.linearEquiv.symm, fun X ↦ hG.exists_epi_biproduct X⟩
  · rintro ⟨G, hP, hEnd, hgen⟩
    refine isFiniteLinear_iff_exists_projective_separator.mpr ⟨G, hP, ?_, ?_⟩
    · apply ObjectProperty.IsSeparating.mk_of_exists_epi.{0}
      intro X
      obtain ⟨n, p, hp⟩ := hgen X
      exact ⟨Fin n, fun _ ↦ G, fun _ ↦ ⟨⟨⟩⟩, _, biproduct.isColimit _, p, hp⟩
    · intro X
      obtain ⟨n, p, hp⟩ := hgen X
      have : Module.Finite k (G ⟶ G) := Module.Finite.equiv End.linearEquiv
      exact Module.Finite.of_surjective (Linear.rightComp k G p)
        fun f ↦ ⟨Projective.factorThru f p, Projective.factorThru_comp f p⟩

/-- A finite linear category is essentially small in its morphism universe. -/
theorem IsFiniteLinear.essentiallySmall (h : IsFiniteLinear k C) : EssentiallySmall.{v} C := by
  obtain ⟨G, _, hG, _⟩ := isFiniteLinear_iff_exists_projective_separator.mp h
  have := h.isNoetherianObject
  exact hG.essentiallySmall

end TauCeti
