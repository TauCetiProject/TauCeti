/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic

/-!
# Polynomial modules: monomial coefficients and evaluation

For a commutative ring `R`, the polynomial module `PolynomialModule R R` is identified with the
polynomial ring `R[X]` by `PolynomialModule.equivPolynomial`. This file records that the
identification is compatible with evaluation at a point `t : R`
(`PolynomialModule.eval_equivPolynomial`), the `eval` form of Mathlib's
`PolynomialModule.aeval_equivPolynomial`. It also records that, for a family of submodules `P` of
an `R`-module `M`, every coefficient of a monomial `m tⁿ` with `m ∈ P n` lies in the corresponding
member of the family (`PolynomialModule.coeff_single_mem`).
-/

public section

namespace PolynomialModule

variable {R : Type*} [CommRing R]

/-- **Evaluation commutes with `equivPolynomial`.** Evaluating the polynomial named by an element
`q` of `PolynomialModule R R` at `t` is evaluating `q` itself at `t`. -/
@[simp]
theorem eval_equivPolynomial (q : PolynomialModule R R) (t : R) :
    (equivPolynomial q).eval t = eval t q := by
  rw [← Polynomial.coe_aeval_eq_eval, aeval_equivPolynomial, Algebra.linearMap_self,
    eval_map', LinearMap.id_apply]

/-- For a family of submodules `P`, every coefficient of the monomial `m tⁿ` with `m ∈ P n` lies in
the corresponding member of the family. -/
theorem coeff_single_mem {M : Type*} [AddCommGroup M] [Module R M] {P : ℕ → Submodule R M}
    {n : ℕ} {m : M} (hm : m ∈ P n) (i : ℕ) : (single R n m).coeff i ∈ P i := by
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hm
  · exact zero_mem _

end PolynomialModule
