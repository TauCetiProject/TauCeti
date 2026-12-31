/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Reduction
import TauCeti.RingTheory.GradedAlgebra.PositivePart

/-!
# Graded scalar extension and reduction modulo the positive part

If a graded algebra map kills the positive pieces, extension of scalars sends any morphism
that vanishes modulo the positive part to zero.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory

universe v uk uA uB

namespace TauCeti.GradedModuleCat

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- Scalar extension along a graded map killing all positive pieces sends a morphism with
zero positive reduction to zero. -/
theorem extendScalars_map_eq_zero_of_positiveReduction_eq_zero
    (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
    (hpos : ∀ i > 0, ∀ a ∈ 𝒜 i, algebraMap A B a = 0)
    {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) (h : positiveReduction f = 0) :
    (extendScalars hf).map f = 0 := by
  have hker : positivePart 𝒜 ≤ LinearMap.ker (IsScalarTower.toAlgHom k A B).toLinearMap := by
    rw [positivePart_le_iff]
    intro i hi a ha
    simpa only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply] using
      hpos i hi a ha
  refine extendScalars_hom_ext hf _ fun x ↦ ?_
  rw [extendScalars_map_tmul, hom_zero, LinearMap.zero_apply]
  have hx := (positiveReduction_eq_zero_iff f).mp h x
  rw [← positivePart_eq_iSup] at hx
  have hle : positivePart 𝒜 • (⊤ : Submodule k N) ≤
      LinearMap.ker ((TensorProduct.mk A B N 1).restrictScalars k) := by
    refine Submodule.smul_le.mpr fun a ha y _ ↦ ?_
    have ha' : algebraMap A B a = 0 := by
      simpa only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply] using
        hker ha
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, TensorProduct.mk_apply]
    rw [← TensorProduct.smul_tmul, Algebra.smul_def]
    rw [ha', zero_mul, TensorProduct.zero_tmul]
  simpa only [LinearMap.restrictScalars_apply, TensorProduct.mk_apply] using
    LinearMap.mem_ker.mp (hle hx)

end TauCeti.GradedModuleCat
