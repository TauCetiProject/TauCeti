/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.MeasureTheory.Function.L2Space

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
  let T : S →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun f := (hS f).toLp f
      map_add' f g := MemLp.toLp_add (hS f) (hS g)
      map_smul' c f := MemLp.toLp_const_smul c (hS f) }
  let B : S →ₗ[ℝ] Dual ℝ S := (innerₗ (Lp ℝ 2 μ)).compl₁₂ T T
  have hB (g f : S) : B g f = ∫ x, (g : X → ℝ) x * (f : X → ℝ) x ∂μ := by
    simp only [B, LinearMap.compl₁₂_apply, innerₗ_apply_apply, T, LinearMap.coe_mk,
      AddHom.coe_mk, L2.toLp_inner_of_ae_eq (hS g) (hS f).coeFn_toLp, RCLike.inner_apply,
      conj_trivial, mul_comm]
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
      simp only [LinearMap.flip_apply, LinearMap.zero_apply, B, LinearMap.compl₁₂_apply,
        innerₗ_apply_apply, inner_self_eq_zero] at hff
      apply hL
      exact (MemLp.toLp_eq_toLp_iff (hS f) MemLp.zero).mp (by simpa [T] using hff)
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem
    obtain ⟨g, hg⟩ := LinearMap.mem_range.mp hmem
    exact ⟨g, fun f ↦ by rw [← hB, hg]⟩

end Submodule
