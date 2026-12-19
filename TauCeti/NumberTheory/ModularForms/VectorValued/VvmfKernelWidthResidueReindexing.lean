/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.FiniteOrder
public import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Reindexing fractional cusp coefficients at a supplied kernel width

The main constructions and results are:

* `kernelWidthSeries`, its coefficient formulas, lower bound, additivity and injectivity, over any
  commutative semiring of coefficients; and
* an integer shift obtained from an eigenvalue of an operator satisfying `M ^ t = 1`.

The analytic identity relating this reindexing to `laurentQExpansion` is
`TauCeti.UpperHalfPlane.laurentQExpansion_qParam_zpow_mul_pnat_mul`.
-/

open scoped LaurentSeries

namespace TauCeti.VvmfKernelWidthResidueReindexing

public section

variable {R : Type*} [CommSemiring R]

/-- The scalar Laurent series `X ^ z * a(X ^ t)` for an arbitrary integer `z`. In the intended
application, `z = t * r` is supplied by
`exists_integer_shift_of_hasEigenvalue_of_pow_eq_one`. -/
noncomputable def kernelWidthSeries (t : ℕ+) (z : ℤ) (a : LaurentSeries R) : LaurentSeries R :=
  HahnSeries.single z 1 * LaurentSeries.expand R t a

/-- Reindexing is additive. -/
theorem kernelWidthSeries_add (t : ℕ+) (z : ℤ) (a b : LaurentSeries R) :
    kernelWidthSeries t z (a + b) = kernelWidthSeries t z a + kernelWidthSeries t z b := by
  simp only [kernelWidthSeries, map_add, mul_add]

/-- Exact coefficient conversion.  Unsupported residue classes are zero, while supported
indices retain the coefficient at `(ell - z) / t`, including negative and zero indices. -/
theorem coeff_kernelWidthSeries (t : ℕ+) (z ell : ℤ) (a : LaurentSeries R) :
    (kernelWidthSeries t z a).coeff ell =
      if (t : ℤ) ∣ ell - z then a.coeff ((ell - z) / t) else 0 := by
  rw [kernelWidthSeries, HahnSeries.coeff_single_mul, one_mul]
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero),
      LaurentSeries.coeff_expand_mul]
  · exact LaurentSeries.coeff_expand_of_not_dvd t a h

/-- A supported scalar coefficient is exactly the original coefficient. -/
@[simp]
theorem coeff_kernelWidthSeries_mul_add (t : ℕ+) (z n : ℤ) (a : LaurentSeries R) :
    (kernelWidthSeries t z a).coeff ((t : ℤ) * n + z) = a.coeff n := by
  rw [kernelWidthSeries, HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul,
    LaurentSeries.coeff_expand_mul]

/-- Reindexing transports the Laurent lower bound from `a.order` to `t * a.order + z`. -/
theorem coeff_kernelWidthSeries_eq_zero_of_lt (t : ℕ+) (z ell : ℤ) (a : LaurentSeries R)
    (hell : ell < (t : ℤ) * a.order + z) :
    (kernelWidthSeries t z a).coeff ell = 0 := by
  rw [kernelWidthSeries, HahnSeries.coeff_single_mul, one_mul]
  exact LaurentSeries.coeff_expand_of_lt_mul_order t (by omega)

/-- An eigenvalue `exp (2 π i r)` of an operator satisfying `M ^ t = 1` has an integral shift
`t * r` after passage to the independently supplied width `t`. Semisimplicity is not needed. -/
theorem exists_integer_shift_of_hasEigenvalue_of_pow_eq_one {V : Type*} [AddCommGroup V]
    [Module ℂ V] (M : Module.End ℂ V) (t : ℕ+) (r : ℝ)
    (hμ : M.HasEigenvalue (Complex.exp (2 * Real.pi * Complex.I * r)))
    (hMt : M ^ (t : ℕ) = 1) :
    ∃ z : ℤ, (t : ℝ) * r = z :=
  Complex.exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one t r
    (Module.End.pow_eq_one_of_hasEigenvalue hMt hμ)

/-- The reindexing loses no coefficient information: coefficients in the supported residue class
recover every coefficient of the original Laurent series. -/
theorem kernelWidthSeries_injective (t : ℕ+) (z : ℤ) :
    Function.Injective (kernelWidthSeries (R := R) t z) := by
  intro a b hab
  ext n
  have h := congrArg (fun s : LaurentSeries R ↦ s.coeff ((t : ℤ) * n + z)) hab
  simpa only [coeff_kernelWidthSeries_mul_add] using h


end

end TauCeti.VvmfKernelWidthResidueReindexing
