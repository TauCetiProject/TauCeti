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
import Mathlib.RingTheory.RingHom.Finite
import TauCeti.RingTheory.TensorProduct.Descent

/-!
# Descent of finite maps of conjugacy quotients

The flat base-change isomorphism for regular class functions is natural in the coordinate
Hopf algebra. Consequently, finiteness of the map between conjugacy quotients can be tested
after a faithfully flat scalar extension, in particular after passage to a splitting field.
-/

public section

open TensorProduct CategoryTheory

namespace BialgHom

open TauCeti.HopfAlgebra

universe u

section Naturality

variable {R S H L : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing H] [_root_.HopfAlgebra R H] [CommRing L] [_root_.HopfAlgebra R L]

/-- Pullback of class functions commutes with the flat base-change isomorphisms. -/
theorem classFunctionsMap_comp_classFunctionsBaseChangeEquiv [Module.Flat R S]
    (φ : H →ₐc[R] L) :
    (classFunctionsMap (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) φ)).comp
        (classFunctionsBaseChangeEquiv R S H).toAlgHom =
      (classFunctionsBaseChangeEquiv R S L).toAlgHom.comp
        (Algebra.TensorProduct.lTensor S (classFunctionsMap φ)) := by
  apply Algebra.TensorProduct.ext'
  intro s f
  apply Subtype.ext
  simp [Algebra.TensorProduct.lTensor]

end Naturality

/-- A map of conjugacy quotients is finite exactly when its faithfully flat base change is
finite. In particular, finiteness can be tested over an algebraic closure of the base field. -/
@[simp]
theorem finite_classFunctionsMap_baseChange_iff {R : Type*} {S H L : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [CommRing H] [_root_.HopfAlgebra R H] [CommRing L] [_root_.HopfAlgebra R L]
    (φ : H →ₐc[R] L) :
    (classFunctionsMap (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) φ)).Finite ↔
      (classFunctionsMap φ).Finite := by
  let f := classFunctionsMap φ
  let g := classFunctionsMap (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) φ)
  have h : (Algebra.TensorProduct.map (AlgHom.id S S) f).Finite ↔ g.Finite := by
    apply RingHom.finite_respectsIso.arrow_mk_iso_iff
      (f := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S) f).toRingHom)
      (g := CommRingCat.ofHom g.toRingHom)
    refine Arrow.isoMk (classFunctionsBaseChangeEquiv R S H).toRingEquiv.toCommRingCatIso
      (classFunctionsBaseChangeEquiv R S L).toRingEquiv.toCommRingCatIso ?_
    exact CommRingCat.hom_ext <| congrArg AlgHom.toRingHom
      (classFunctionsMap_comp_classFunctionsBaseChangeEquiv (S := S) φ)
  exact h.symm.trans
    ⟨RingHom.Finite.codescendsAlong_faithfullyFlat.of_tensorProduct_map (S := S) f,
      RingHom.finite_isStableUnderBaseChange.tensorProduct_map (S := S) f⟩

end BialgHom
