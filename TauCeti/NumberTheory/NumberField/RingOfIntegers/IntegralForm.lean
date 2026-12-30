/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.House
import TauCeti.LinearAlgebra.Matrix.Basis.Coord

/-!
# Integral forms vanishing on algebraic integers with small conjugates

Let `V` be a complex subspace of `ℂ^I` and `f : I → ℤ` a form that agrees with a complex form `g`
on the integer points of `V` and is divisible by `N` there. If every conjugate `σ ∘ x` of a vector
`x` of algebraic integers of a number field `F` lies in `V`, the coordinate vectors of `x` in an
integral basis are integer points of `V`, since they lie in the span of the conjugates
(`Matrix.span_row_map_algHom_eq_span_row_map_basisCoord`). So `f ⬝ x` lies in `N 𝓞 F`, and its
conjugates are the values `g ⬝ σ (x)`. If these all have absolute value less than `|N|`, then
`f ⬝ x = 0`, since a nonzero algebraic integer has a conjugate of absolute value at least `1`
(`NumberField.exists_conjugate_one_le_norm`).

## Main results

* `NumberField.sum_smul_eq_zero_of_forall_dvd_of_forall_norm_lt`: an integral form that agrees
  with a complex form `g` on the integer points of `V` and is divisible by `N` there vanishes at
  every vector of algebraic integers whose conjugates lie in `V` and have `|g ⬝ σ (x)| < |N|`.
-/

public section

open Module
open scoped NumberField

namespace NumberField

variable {I : Type*} [Fintype I]

/-- **Algebraic points on which an integral form vanishes.** Let `V` be a complex subspace of
`ℂ^I`, and `f : I → ℤ` and `g : I → ℂ` forms with `f ⬝ c = g ⬝ c` and `N ∣ f ⬝ c` for every
integer point `c` of `V`. If `x` is a vector of algebraic integers of a number field `F` such that
every conjugate `σ ∘ x` lies in `V` and has `|g ⬝ σ (x)| < |N|`, then `f ⬝ x = 0`. -/
theorem sum_smul_eq_zero_of_forall_dvd_of_forall_norm_lt {F : Type*} [Field F] [NumberField F]
    {V : Submodule ℂ (I → ℂ)} {N : ℤ} {f : I → ℤ} {g : I → ℂ}
    (hfg : ∀ c : I → ℤ, (fun i ↦ (c i : ℂ)) ∈ V → ∑ i, (f i : ℂ) * c i = ∑ i, g i * c i)
    (hN : ∀ c : I → ℤ, (fun i ↦ (c i : ℂ)) ∈ V → N ∣ ∑ i, f i * c i)
    {x : I → 𝓞 F} (hxV : ∀ σ : F →+* ℂ, (fun i ↦ σ (x i)) ∈ V)
    (hxN : ∀ σ : F →+* ℂ, ‖∑ i, g i * σ (x i)‖ < |N|) :
    ∑ i, f i • x i = 0 := by
  set b := RingOfIntegers.basis F
  -- The coordinate vectors `c k` of `x` in the integral basis are integer points of `V`, as they
  -- lie in the span of the conjugates of `x`, the rows of the one-row matrix `A` under embeddings.
  set c : Free.ChooseBasisIndex ℤ (𝓞 F) → I → ℤ := fun k i ↦ b.repr (x i) k
  have hcV (k) : (fun i ↦ (c k i : ℂ)) ∈ V := by
    let A : Matrix Unit I F := .of fun _ i ↦ x i
    have hA : Submodule.span ℂ
        (Set.range fun p : Unit × (F →ₐ[ℚ] ℂ) ↦ (A.map p.2).row p.1) ≤ V := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun p ↦ ?_)
      have hrow : (A.map p.2).row p.1 = fun i ↦ p.2.toRingHom (x i) := by ext i; simp [A]
      simpa only [SetLike.mem_coe, hrow] using hxV p.2.toRingHom
    rw [A.span_row_map_algHom_eq_span_row_map_basisCoord (integralBasis F)
      fun _ ↦ IsAlgClosed.splits _] at hA
    convert hA (Submodule.subset_span (Set.mem_range_self ((), k))) using 1
    ext i
    simp [A, c, b, RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  choose m hm using fun k ↦ hN (c k) (hcV k)
  have hx (i : I) : x i = ∑ k, c k i • b k := (b.sum_repr (x i)).symm
  -- `f ⬝ x = ∑ k, (f ⬝ c k) ω_k = N β`.
  have hfx : ∑ i, f i • x i = ∑ k, (∑ i, f i * c k i) • b k := by
    simp_rw [hx, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  set β := ∑ k, m k • b k
  have hβ : ∑ i, f i • x i = N • β := by
    simp_rw [hfx, hm, β, Finset.smul_sum, smul_smul]
  -- Every conjugate of `f ⬝ x` is `g ⬝ σ (x)`, of absolute value less than `|N|`.
  have hσ (σ : F →+* ℂ) :
      σ.comp (algebraMap (𝓞 F) F) (∑ i, f i • x i) = ∑ i, g i * σ (x i) := by
    have hσx (i : I) : σ (x i) = ∑ k, (c k i : ℂ) * σ.comp (algebraMap (𝓞 F) F) (b k) := by
      rw [RingOfIntegers.coe_eq_algebraMap, ← RingHom.comp_apply, hx i]
      simp
    rw [hfx]
    simp_rw [hσx, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    push_cast
    rw [hfg (c k) (hcV k)]
  -- So every conjugate of `β` has absolute value less than `1`, and `β = 0`.
  rw [hβ]
  by_contra hne
  obtain ⟨σ, hσβ⟩ := exists_conjugate_one_le_norm (right_ne_zero_of_smul hne)
  have h := hxN σ
  rw [← hσ, hβ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, Int.cast_abs] at h
  have := mul_le_mul_of_nonneg_left hσβ (abs_nonneg (N : ℝ))
  rw [RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap] at h
  linarith

end NumberField
