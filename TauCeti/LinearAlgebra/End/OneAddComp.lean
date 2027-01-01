/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

/-!
# Polynomials in endomorphisms homotopic to the identity

Let `D : P →ₗ[R] Q` and `H : Q →ₗ[R] P` be linear maps. The endomorphisms `1 + H ∘ D` of `P` and
`1 + D ∘ H` of `Q` are the shape of a chain endomorphism homotopic to the identity, with `D` the
differential and `H` the homotopy. For a polynomial `f` with `f(1) = 0`, `f` is a multiple of
`X - 1`, so `f(1 + H ∘ D)` kills the kernel of `D` (`LinearMap.ker_le_ker_aeval_one_add_comp`) and
the image of `f(1 + D ∘ H)` lies in the image of `D` (`LinearMap.range_aeval_one_add_comp_le`).

The case of interest is a normalized operator `c • T` for a scalar `c` with `c - 1` nilpotent and
`f = (c X - 1)ᵐ`, where `(c - 1)ᵐ = 0`
(`LinearMap.ker_le_ker_smul_one_add_comp_sub_one_pow`,
`LinearMap.range_smul_one_add_comp_sub_one_pow_le`).
-/

public section

open Polynomial

namespace LinearMap

variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (D : P →ₗ[R] Q) (H : Q →ₗ[R] P)

/-- For a polynomial `f` vanishing at `1`, `f(1 + H ∘ D)` kills the kernel of `D`. -/
theorem ker_le_ker_aeval_one_add_comp {f : R[X]} (hf : f.eval 1 = 0) :
    ker D ≤ ker (aeval (1 + H ∘ₗ D) f) := by
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hf
  intro z hz
  rw [mem_ker] at hz ⊢
  rw [mul_comm, map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C, map_one,
    add_sub_cancel_left, comp_apply, hz, map_zero, map_zero]

/-- For a polynomial `f` vanishing at `1`, the image of `f(1 + D ∘ H)` lies in the image of `D`. -/
theorem range_aeval_one_add_comp_le {f : R[X]} (hf : f.eval 1 = 0) :
    range (aeval (1 + D ∘ₗ H) f) ≤ range D := by
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hf
  rintro _ ⟨z, rfl⟩
  rw [map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C, map_one, add_sub_cancel_left,
    comp_apply]
  exact mem_range_self _ _

/-- `(c • T - 1)ᵐ` is the polynomial `(c X - 1)ᵐ` evaluated at `T`. -/
private theorem smul_sub_one_pow_eq_aeval {M : Type*} [AddCommGroup M] [Module R M]
    (T : Module.End R M) (c : R) (m : ℕ) : (c • T - 1) ^ m = aeval T ((C c * X - 1) ^ m) := by
  simp [Algebra.smul_def]

/-- For a scalar `c` with `(c - 1)ᵐ = 0`, `(c • (1 + H ∘ D) - 1)ᵐ` kills the kernel of `D`. -/
theorem ker_le_ker_smul_one_add_comp_sub_one_pow {c : R} {m : ℕ} (hc : (c - 1) ^ m = 0) :
    ker D ≤ ker ((c • (1 + H ∘ₗ D) - 1) ^ m) := by
  rw [smul_sub_one_pow_eq_aeval]
  exact ker_le_ker_aeval_one_add_comp D H (by simpa using hc)

/-- For a scalar `c` with `(c - 1)ᵐ = 0`, the image of `(c • (1 + D ∘ H) - 1)ᵐ` lies in the image
of `D`. -/
theorem range_smul_one_add_comp_sub_one_pow_le {c : R} {m : ℕ} (hc : (c - 1) ^ m = 0) :
    range ((c • (1 + D ∘ₗ H) - 1) ^ m) ≤ range D := by
  rw [smul_sub_one_pow_eq_aeval]
  exact range_aeval_one_add_comp_le D H (by simpa using hc)

end LinearMap
