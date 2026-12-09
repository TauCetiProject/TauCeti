/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Moment representation on finite-dimensional function spaces

A linear functional on a finite-dimensional space of square-integrable real functions
is representable by integration against a function in that space precisely when it
vanishes on functions that are zero almost everywhere. This permits working with
actual functions rather than equivalence classes, including spaces whose restrictions
to the support of the measure have smaller dimension.
-/

public section

namespace Submodule

open MeasureTheory Module

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- On a finite-dimensional space of square-integrable real functions, a linear functional
is represented by a moment against a member of the space if and only if it vanishes on
all members that are zero almost everywhere. -/
theorem exists_integral_mul_eq_iff (S : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ S]
    (hS : ∀ f : S, MemLp (f : X → ℝ) 2 μ) (L : Dual ℝ S) :
    (∃ g : S, ∀ f : S, (∫ x, (g : X → ℝ) x * (f : X → ℝ) x ∂μ) = L f) ↔
      ∀ f : S, (f : X → ℝ) =ᵐ[μ] 0 → L f = 0 := by
  let B : S →ₗ[ℝ] Dual ℝ S := LinearMap.mk₂ ℝ (fun g f ↦ ∫ x, (g : X → ℝ) x * (f : X → ℝ) x ∂μ)
    (fun g g' f ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add ((hS g).integrable_mul (hS f)) ((hS g').integrable_mul (hS f)))
    (fun c g f ↦ by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun g f f' ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add ((hS g).integrable_mul (hS f)) ((hS g).integrable_mul (hS f')))
    (fun c g f ↦ by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      exact integral_const_mul _ _)
  have hB (g f : S) : B g f = ∫ x, (g : X → ℝ) x * (f : X → ℝ) x ∂μ := by
    simp only [B, LinearMap.mk₂_apply]
  constructor
  · rintro ⟨g, hg⟩ f hf
    rw [← hg f]
    calc _ = ∫ _x, (0 : ℝ) ∂μ := integral_congr_ae (hf.mono fun x hx ↦ by simp [hx])
         _ = 0 := integral_zero X ℝ
  · intro hL
    have hmem : L ∈ (LinearMap.range B).dualCoannihilator.dualAnnihilator := by
      rw [mem_dualAnnihilator]
      intro f hf
      rw [LinearMap.dualCoannihilator_range_eq_ker_flip, LinearMap.mem_ker] at hf
      have hff := LinearMap.congr_fun hf f
      simp only [LinearMap.flip_apply, LinearMap.zero_apply, hB] at hff
      apply hL
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun x ↦ mul_self_nonneg ((f : X → ℝ) x)) ((hS f).integrable_mul (hS f))).mp hff
      exact hae.mono fun x hx ↦ mul_self_eq_zero.mp hx
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem
    obtain ⟨g, hg⟩ := LinearMap.mem_range.mp hmem
    exact ⟨g, fun f ↦ by rw [← hB, hg]⟩

end Submodule
