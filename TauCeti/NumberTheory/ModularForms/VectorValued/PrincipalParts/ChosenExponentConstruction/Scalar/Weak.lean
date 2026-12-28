/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Basic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Scalar weak forms on the actual native carrier

A native scalar level-one weak form has the same covariance law and exponential bounds as the
one-dimensional trivial-representation carrier. This bridge uses the existing scalar weak-form
predicate and the shared half-strip bound; it defines no additional carrier.
-/

noncomputable section
public section

open Function UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups

namespace TauCeti.ModularForm.VectorValued

/-- A native scalar level-one weak form belongs to the actual one-dimensional vector carrier. -/
theorem isVectorWeakForm_of_scalar_weak {k : ℤ} {f : ℍ → ℂ}
    (hf : TauCeti.IsWeakForm ⊤ k f) :
    IsVectorWeakForm k (1 : Representation 1) (fun τ _ ↦ f τ) where
  mdifferentiable _ := hf.mdifferentiable
  slash_eq γ j := by
    simpa using hf.slash_eq γ (Subgroup.mem_top _)
  exists_bound _ a b C hC := by
    obtain ⟨D, hD⟩ := hf.exists_isBigO_exp 1
    have hD' : f =O[atImInfty] fun τ ↦ Real.exp (D * τ.im) := by simpa using hD
    exact exists_strip_exp_bound_of_continuous_isBigO hf.mdifferentiable.continuous
      ⟨D, hD'⟩ a b C hC

/-- A level-one modular form as an element of the same actual weak-form space. It takes the
modular form as its explicit argument, so it lives in Mathlib's root `ModularForm` namespace. -/
def _root_.ModularForm.toScalarWeakSpace {k : ℤ} (f : _root_.ModularForm 𝒮ℒ k) :
    (actualPrincipalFamily k (1 : Representation 1)).weakSpace :=
  ⟨fun τ _ ↦ f τ, ((actualPrincipalFamily k (1 : Representation 1)).exact_weakSpace _).mpr
    (isVectorWeakForm_of_scalar_weak f.isWeakForm_top)⟩

@[simp] theorem _root_.ModularForm.toScalarWeakSpace_val {k : ℤ} (f : _root_.ModularForm 𝒮ℒ k) :
    f.toScalarWeakSpace.val = fun τ _ ↦ f τ := by
  simp only [ModularForm.toScalarWeakSpace]

end TauCeti.ModularForm.VectorValued
