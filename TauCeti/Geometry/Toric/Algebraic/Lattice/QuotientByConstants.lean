/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.LinearAlgebra.Quotient.Pi.Constants
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The lattice of functions modulo constants

Coordinatewise integer casting descends to an integral lattice in the real vector space of
functions modulo constants on a finite set. This is the ambient lattice for the fans of
Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, §2.
-/

public section

open Set Submodule LinearMap

namespace TauCeti.Toric

/-- Coordinatewise integer casting modulo constant functions. -/
def quotientByConstantsIntCast (ι : Type*) :
    QuotientByConstants ℤ ι →+ QuotientByConstants ℝ ι :=
  ((Submodule.Quotient.restrictScalarsEquiv ℤ (ℝ ∙ (1 : ι → ℝ))).toLinearMap.comp
    ((ℤ ∙ (1 : ι → ℤ)).mapQ ((ℝ ∙ (1 : ι → ℝ)).restrictScalars ℤ)
      ((Algebra.linearMap ℤ ℝ).compLeft ι) (by
        rw [span_singleton_le_iff_mem]
        exact mem_span_singleton.mpr ⟨1, by ext i; simp⟩))).toAddMonoidHom

@[simp] theorem quotientByConstantsIntCast_mk (ι : Type*) (v : ι → ℤ) :
    quotientByConstantsIntCast ι (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (fun i ↦ (v i : ℝ)) := by
  simp only [quotientByConstantsIntCast, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap, Submodule.Quotient.restrictScalarsEquiv_mk]
  exact congrArg (fun w : ι → ℝ ↦ (Submodule.Quotient.mk w : QuotientByConstants ℝ ι))
    (funext fun i ↦ by simp [LinearMap.compLeft_apply])

/-- The induced casting map is injective, including for an empty coordinate set. -/
theorem quotientByConstantsIntCast_injective (ι : Type*) :
    Function.Injective (quotientByConstantsIntCast ι) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [quotientByConstantsIntCast_mk, Submodule.Quotient.mk_eq_zero, mem_span_singleton] at hx
  rw [Submodule.Quotient.mk_eq_zero, mem_span_singleton]
  obtain ⟨a, ha⟩ := hx
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨j⟩ := h
    refine ⟨v j, funext fun i ↦ ?_⟩
    have hi := congrFun ha i
    have hj := congrFun ha j
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi hj ⊢
    exact_mod_cast hj.symm.trans hi

/-- Casting modulo constants exhibits the real quotient as scalar extension of the integer
quotient when the coordinate set is finite. -/
theorem isIntegralLattice_quotientByConstantsIntCast (ι : Type*) [Finite ι] :
    IsIntegralLattice (quotientByConstantsIntCast ι) := by
  let : Module.IsTorsionFree ℤ (QuotientByConstants ℝ ι) :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ ℝ (QuotientByConstants ℝ ι)
  have hfree : Module.IsTorsionFree ℤ (QuotientByConstants ℤ ι) :=
    (quotientByConstantsIntCast_injective ι).moduleIsTorsionFree _ (by simp)
  refine ⟨inferInstance, inferInstance, ?_⟩
  refine IsBaseChange.of_right_exact ℝ (Algebra.linearMap ℤ ℝ)
    ((Algebra.linearMap ℤ ℝ).compLeft ι) (quotientByConstantsIntCast ι).toIntLinearMap
    (f := toSpanSingleton ℤ _ 1) (f' := toSpanSingleton ℝ _ 1)
    (g := (ℤ ∙ (1 : ι → ℤ)).mkQ) (g' := (ℝ ∙ (1 : ι → ℝ)).mkQ)
    ?_ ?_ (IsBaseChange.linearMap ℤ ℝ) (isIntegralLattice_intCast_compLeft ι).isBaseChange
    ?_ (mkQ_surjective _) ?_ (mkQ_surjective _)
  · apply LinearMap.ext
    intro a
    funext i
    simp [LinearMap.compLeft_apply]
  · ext v
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, mkQ_apply,
      quotientByConstantsIntCast_mk]
    exact congrArg (fun w : ι → ℝ ↦ (Submodule.Quotient.mk w : QuotientByConstants ℝ ι))
      (funext fun j ↦ by simp [LinearMap.compLeft_apply])
  · rw [LinearMap.exact_iff, ker_mkQ, range_toSpanSingleton]
  · rw [LinearMap.exact_iff, ker_mkQ, range_toSpanSingleton]

end TauCeti.Toric
