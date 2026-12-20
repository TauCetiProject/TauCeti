/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Abelian.FiniteGeneratorModules
public import TauCeti.CategoryTheory.Linear.Finite.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Finite
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Linear.Yoneda

/-!
# Finite linear categories and modules over finite-dimensional algebras

The intrinsic finite linear category conditions give a projective finite generator.
Its opposite endomorphism algebra is finite-dimensional, and the Hom comparison is
an equivalence with finitely generated modules over that algebra.

References: EGNO, Definitions 1.8.5–1.8.6 and their equivalence argument in §1.8.
-/

public section

open CategoryTheory Limits
open scoped ModuleCat.Algebra

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

section Linear

variable {k : Type*} [CommSemiring k] [Linear k C]

variable (G : C) [Projective G]
  (hgen : ∀ X : C, ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ G) ⟶ X), Epi p)

/-- The finite-generator Hom functor respects the base field action. -/
instance instLinearFiniteGeneratorModuleFunctor :
    (finiteGeneratorModuleFunctor G hgen).Linear k where
  map_smul f r := by
    let ι := (ModuleCat.isFG (End G)ᵐᵒᵖ).ι
    have : (finiteGeneratorModuleFunctor G hgen ⋙ ι).Linear k :=
      Functor.linear_of_iso k (finiteGeneratorModuleFunctorCompιIso G hgen).symm
    apply ι.map_injective
    simpa only [Functor.comp_map, ι.map_smul] using
      (finiteGeneratorModuleFunctor G hgen ⋙ ι).map_smul r f

/-- The forward module equivalence is linear over the base field. -/
instance instLinearFiniteGeneratorModuleEquivalenceFunctor [IsNoetherianRing (End G)ᵐᵒᵖ] :
    (finiteGeneratorModuleEquivalence G hgen).functor.Linear k := by
  rw [finiteGeneratorModuleEquivalence_functor]
  infer_instance

/-- The inverse module equivalence is linear by full faithfulness of its forward functor. -/
instance instLinearFiniteGeneratorModuleEquivalenceInverse [IsNoetherianRing (End G)ᵐᵒᵖ] :
    (finiteGeneratorModuleEquivalence G hgen).inverse.Linear k := inferInstance

end Linear

section Finite

variable {k : Type*} [Field k] [Linear k C]

/-- An intrinsically finite category has a finite-dimensional algebra and a linear equivalence. -/
theorem IsFiniteLinear.exists_linear_module_equivalence (hC : IsFiniteLinear k C) :
    ∃ (G : C) (_ : Projective G) (_ : FiniteDimensional k (End G)ᵐᵒᵖ)
      (e : C ≌ FGModuleCat.{v} (End G)ᵐᵒᵖ), e.functor.Linear k ∧ e.inverse.Linear k := by
  obtain ⟨G, hG, hfin, hgen⟩ := isFiniteLinear_iff_exists_projective_generator.mp hC
  let _ := hG
  let _ := hfin
  let _ : FiniteDimensional k (End G)ᵐᵒᵖ := inferInstance
  let _ : IsNoetherianRing (End G)ᵐᵒᵖ := IsNoetherianRing.of_finite k (End G)ᵐᵒᵖ
  exact ⟨G, hG, inferInstance, finiteGeneratorModuleEquivalence G hgen,
    inferInstance, inferInstance⟩

/-- A linear equivalence with finite modules over a finite-dimensional algebra implies
finiteness. -/
theorem IsFiniteLinear.of_module_equivalence {A : Type v} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (e : C ≌ FGModuleCat.{v} A) [e.functor.Linear k] :
    IsFiniteLinear k C := by
  let _ : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  exact IsFiniteLinear.of_equivalence (isFiniteLinear_fgModuleCat k A) e

/-- Intrinsic finiteness is equivalent to a linear equivalence over a finite-dimensional algebra. -/
theorem isFiniteLinear_iff_exists_linear_module_equivalence :
    IsFiniteLinear k C ↔ ∃ (G : C) (_ : FiniteDimensional k (End G)ᵐᵒᵖ)
      (e : C ≌ FGModuleCat.{v} (End G)ᵐᵒᵖ), e.functor.Linear k := by
  constructor
  · intro hC
    obtain ⟨G, _, hfin, e, hlin, _⟩ := hC.exists_linear_module_equivalence
    exact ⟨G, hfin, e, hlin⟩
  · rintro ⟨G, hfin, e, hlin⟩
    let _ := hfin
    let _ := hlin
    exact IsFiniteLinear.of_module_equivalence e

end Finite

end TauCeti
