/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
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

/-- The module of functions on `ι` modulo the constant functions. -/
abbrev QuotientByConstants (R ι : Type*) [CommRing R] :=
  (ι → R) ⧸ R ∙ (1 : ι → R)

/-- Two representatives of the same class modulo constants have the same coordinate
differences. -/
theorem sub_eq_sub_of_quotientByConstants_mk_eq {R ι : Type*} [CommRing R] {v w : ι → R}
    (h : (Submodule.Quotient.mk v : QuotientByConstants R ι) = Submodule.Quotient.mk w)
    (i j : ι) : v i - v j = w i - w j := by
  obtain ⟨a, ha⟩ := mem_span_singleton.mp ((Submodule.Quotient.eq _).mp h)
  have hi := congrFun ha i
  have hj := congrFun ha j
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply] at hi hj
  exact sub_eq_sub_iff_sub_eq_sub.mp (hi.symm.trans hj)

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
    Submodule.mapQ_apply]
  rfl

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
    Module.IsTorsionFree.comap (Int.castRingHom ℝ)
      (fun r hr ↦ isRegular_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (isRegular_iff_ne_zero.mp hr)))
      (fun r v ↦ by simp [Int.cast_smul_eq_zsmul])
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
    simp
    rfl
  · rw [LinearMap.exact_iff, ker_mkQ, range_toSpanSingleton]
  · rw [LinearMap.exact_iff, ker_mkQ, range_toSpanSingleton]

end TauCeti.Toric
