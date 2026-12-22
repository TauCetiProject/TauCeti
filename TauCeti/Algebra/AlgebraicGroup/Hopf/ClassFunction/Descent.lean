/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.BaseChange
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Descent of finite maps of conjugacy quotients

The flat base-change isomorphism for regular class functions is natural in the coordinate
Hopf algebra. Consequently, finiteness of the map between conjugacy quotients can be tested
after a faithfully flat scalar extension, in particular after passage to a splitting field.
-/

public section

open TensorProduct

namespace BialgHom

open TauCeti.HopfAlgebra

variable {R S H L : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing H] [_root_.HopfAlgebra R H] [CommRing L] [_root_.HopfAlgebra R L]

/-- Flat base change preserves finite maps of conjugacy quotients. -/
theorem finite_classFunctionsMap_baseChange [Module.Flat R S] (φ : H →ₐc[R] L)
    (hφ : (classFunctionsMap φ).Finite) :
    (classFunctionsMap (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) φ)).Finite := by
  apply AlgHom.Finite.of_comp_finite (f := (classFunctionsBaseChangeEquiv R S H).toAlgHom)
  rw [classFunctionsMap_comp_classFunctionsBaseChangeEquiv]
  apply AlgHom.Finite.comp (g := (classFunctionsBaseChangeEquiv R S L).toAlgHom)
    (classFunctionsBaseChangeEquiv R S L).toRingEquiv.finite
  let f := classFunctionsMap φ
  have hmap : (Algebra.TensorProduct.lTensor (S := S) S f).restrictScalars R =
      Algebra.TensorProduct.map (AlgHom.id R S) f := by ext <;> simp
  rw [AlgHom.Finite, AlgHom.toRingHom_eq_coe, ← AlgHom.coe_restrictScalars R, hmap]
  exact RingHom.Finite.tensorProductMap (AlgHom.Finite.id R S) hφ

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- A map of conjugacy quotients is finite exactly when its faithfully flat base change is
finite. In particular, finiteness can be tested over an algebraic closure of the base field. -/
@[simp]
theorem finite_classFunctionsMap_baseChange_iff [Module.FaithfullyFlat R S] (φ : H →ₐc[R] L) :
    (classFunctionsMap (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) φ)).Finite ↔
      (classFunctionsMap φ).Finite := by
  refine ⟨fun h ↦ ?_, finite_classFunctionsMap_baseChange φ⟩
  let A := ↥(classFunctions R H)
  let B := ↥(classFunctions R L)
  let f := classFunctionsMap φ
  let e := classFunctionsBaseChangeEquiv R S L
  have hcomp := AlgHom.Finite.comp (f := (classFunctionsBaseChangeEquiv R S H).toAlgHom) h
    (classFunctionsBaseChangeEquiv R S H).toRingEquiv.finite
  rw [classFunctionsMap_comp_classFunctionsBaseChangeEquiv] at hcomp
  have ht : (Algebra.TensorProduct.lTensor (S := S) S f).Finite := by
    have := AlgHom.Finite.comp (g := e.symm.toAlgHom) e.symm.toRingEquiv.finite hcomp
    simpa [e, ← AlgHom.comp_assoc] using this
  algebraize [f.toRingHom]
  -- In the pushout square, the scalar extension of f identifies with the left inclusion.
  let cancel := (Algebra.IsPushout.cancelBaseChangeAlg R S A (S ⊗[R] A) B).symm
  have hleft := AlgHom.Finite.comp (g := cancel.toAlgHom) cancel.toRingEquiv.finite ht
  have heq : cancel.toAlgHom.comp (Algebra.TensorProduct.lTensor S f) =
      Algebra.TensorProduct.includeLeft :=
    Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor R A B S
  rw [heq] at hleft
  have : Module.Finite (S ⊗[R] A) ((S ⊗[R] A) ⊗[A] B) := RingHom.finite_algebraMap.mp hleft
  have : Module.FaithfullyFlat A (S ⊗[R] A) := Module.FaithfullyFlat.of_linearEquiv A _
    (Algebra.TensorProduct.commRight R A S).symm.toLinearEquiv
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (S ⊗[R] A)

end BialgHom
