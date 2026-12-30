/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.NumberTheory.Dioph.Coding

/-!
# Examples for effective polynomial coding

Concrete checks for `TauCeti.PolyCode`: signed coefficients are retained, free and witness
variables remain separate, an empty witness block evaluates the polynomial once rather than
returning `False`, and recursive normalization preserves evaluation.
-/

public section

open MvPolynomial

namespace TauCeti.Examples.Dioph

/-- The code for `x₀ - 2` evaluates to `-2` at `x₀ = 0`, retaining signed coefficients. -/
theorem evalNat_free_sub_two :
    (PolyCode.sub (.free 0) (.const 2)).evalNat [0] [] = -2 := by
  simp

/-- The code for `x₀ - y₀` distinguishes the free and witness variable blocks. -/
theorem evalNat_free_sub_witness :
    (PolyCode.sub (.free 0) (.witness 0)).evalNat [5] [2] = 3 := by
  simp

/-- With an empty witness block (`m = 0`), a coded equation is evaluated once on the unique empty
witness tuple rather than treated as an empty search space. -/
theorem exists_empty_witness_root :
    ∃ y : Fin 0 → ℕ,
      eval (Nat.cast ∘ Sum.elim ![2] y)
        ((PolyCode.sub (.free 0) (.const 2)).toMvPolynomial 1 0) = 0 := by
  refine ⟨Fin.elim0, ?_⟩
  rw [PolyCode.eval_toMvPolynomial_nat]
  simp

/-- Recursive normalization preserves evaluation of a factored product. -/
theorem evalInt_normalize_product (x y : List ℤ) :
    (PolyCode.mul (.add (.free 0) (.const 1)) (.add (.witness 0) (.const (-2)))).normalize.evalInt
        x y =
      (x.getD 0 0 + 1) * (y.getD 0 0 + -2) := by
  simp

end TauCeti.Examples.Dioph
