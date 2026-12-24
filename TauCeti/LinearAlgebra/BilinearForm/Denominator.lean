/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.RingTheory.FractionalIdeal.Operations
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
  -- The values of `b` generate a finitely generated submodule of `ℚ`, that is, a fractional ideal.
  obtain ⟨a, ha, h⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors ℤ)
    ((Module.Finite.fg_top (R := ℤ) (M := X)).map₂ b Module.Finite.fg_top)
  have hdvd : (ratFormDenominator b : ℤ) ∣ a := (ratFormDenominator_dvd_iff b).2 fun x y => by
    obtain ⟨z, hz⟩ := h _ (Submodule.apply_mem_map₂ b Submodule.mem_top Submodule.mem_top)
    exact ⟨z, by simpa using hz⟩
  refine Nat.pos_of_ne_zero fun h0 => nonZeroDivisors.ne_zero ha ?_
  simpa [h0] using hdvd

end LinearMap
