/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The least common denominator of a rational form

Let `X` be an abelian group and `b : X × X → ℚ` a `ℤ`-bilinear form. The integers `n` for which
`n b` takes integer values form an ideal of `ℤ`. Its nonnegative generator is the least common
denominator of the values of `b`.

## Main definitions

* `LinearMap.ratFormDenominator b`: the least common denominator `L` of the values of `b`.

## Main results

* `LinearMap.ratFormDenominator_dvd_iff`: `L ∣ n` if and only if `n b` takes integer values.
* `LinearMap.ratFormDenominator_pos`: `L` is positive if `X` is finitely generated.
-/

public section

namespace LinearMap

variable {X : Type*} [AddCommGroup X] (b : X →ₗ[ℤ] X →ₗ[ℤ] ℚ)

/-- The least common denominator of the values of a rational form on `X`. It is `0` if the values
have no common denominator. -/
noncomputable def ratFormDenominator : ℕ :=
  (Submodule.IsPrincipal.generator
    ((1 : Submodule ℤ ℚ).colon (Set.range fun p : X × X => b p.1 p.2))).natAbs

/-- The common denominators of the values of `b` are the multiples of `ratFormDenominator b`. -/
theorem ratFormDenominator_dvd_iff {n : ℤ} :
    (ratFormDenominator b : ℤ) ∣ n ↔ ∀ x y, ∃ z : ℤ, (z : ℚ) = n * b x y := by
  simp only [ratFormDenominator, Int.natAbs_dvd, ← Submodule.IsPrincipal.mem_iff_generator_dvd,
    Submodule.mem_colon, Set.forall_mem_range, Prod.forall, Submodule.mem_one, zsmul_eq_mul,
    algebraMap_int_eq, eq_intCast]

/-- `L b` takes integer values. -/
theorem exists_int_eq_ratFormDenominator_mul (x y : X) :
    ∃ z : ℤ, (z : ℚ) = ratFormDenominator b * b x y := by
  simpa using (ratFormDenominator_dvd_iff b).1 dvd_rfl x y

/-- On a finitely generated lattice the values of a form have a common denominator. -/
theorem ratFormDenominator_pos [Module.Finite ℤ X] : 0 < ratFormDenominator b := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := X)
  let n : ℕ := ∏ p ∈ s ×ˢ s, (b p.1 p.2).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => (b p.1 p.2).den_ne_zero
  refine Nat.pos_of_ne_zero fun h0 => hn ?_
  suffices h : (ratFormDenominator b : ℤ) ∣ n by simpa [h0] using h
  rw [ratFormDenominator_dvd_iff]
  have hx (x : X) : x ∈ Submodule.span ℤ (s : Set X) := hs ▸ Submodule.mem_top
  intro x y
  induction hx x, hx y using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨c, hc⟩ : (b x y).den ∣ n :=
      Finset.dvd_prod_of_mem (fun p : X × X => (b p.1 p.2).den) (Finset.mk_mem_product hx hy)
    refine ⟨c * (b x y).num, ?_⟩
    have h := Rat.den_mul_eq_num (b x y)
    rw [hc]
    push_cast
    rw [← h]
    ring
  | zero_left y _ => exact ⟨0, by simp⟩
  | zero_right x _ => exact ⟨0, by simp⟩
  | add_left x y z _ _ _ h h' =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨w, hw⟩ := h'
    exact ⟨u + w, by rw [Int.cast_add, hu, hw, map_add, LinearMap.add_apply, mul_add]⟩
  | add_right x y z _ _ _ h h' =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨w, hw⟩ := h'
    exact ⟨u + w, by rw [Int.cast_add, hu, hw, map_add, mul_add]⟩
  | smul_left r x y _ _ h =>
    obtain ⟨u, hu⟩ := h
    exact ⟨r * u, by rw [Int.cast_mul, hu, map_smul, LinearMap.smul_apply, zsmul_eq_mul]; ring⟩
  | smul_right r x y _ _ h =>
    obtain ⟨u, hu⟩ := h
    exact ⟨r * u, by rw [Int.cast_mul, hu, map_smul, zsmul_eq_mul]; ring⟩

end LinearMap
