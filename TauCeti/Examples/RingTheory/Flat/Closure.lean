/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Balanced.UpperTriangular

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Projective.Rat
import TauCeti.RingTheory.Flat.NonZeroDivisors

/-!
# Flat and non-flat modules over `ℤ` and over upper triangular matrices

Examples of flat modules that are not projective and of modules that are not flat, over `ℤ` and over
the ring of upper triangular `2 × 2` matrices.

* **Abelian groups.** `ℚ` is flat over `ℤ`, being torsion-free over a Dedekind domain, but not
  projective, since every `ℤ`-linear map `ℚ → ℤ` vanishes (`TauCeti.not_projective_int_rat`). For
  `n ≥ 2`, `ℤ ⧸ n` is not flat, since flat modules over a domain are torsion-free
  (`TauCeti.not_flat_int_zmod`).
* **Upper triangular matrices.** Let `T` be the ring of upper triangular `2 × 2` matrices over a
  ring `A`, and `J = T E₀₁` the ideal of matrices supported at the entry `(0, 1)`, the Jacobson
  radical of `T₂(k)` for a field `A = k`. The left module `T ⧸ J` is the product of
  `T ⧸ T E₁₁` and `T ⧸ (T E₀₀ + T E₀₁)`
  (`TauCeti.UpperTriangularTwo.quotientSpanSingletonEquivProd`), which are simple when
  `A` is a division ring. The first is projective, since `E₁₁` is idempotent
  (`TauCeti.UpperTriangularTwo.projective_quotient_span_singleton_single_one_one`). The second is
  not flat when `A` is nontrivial
  (`TauCeti.UpperTriangularTwo.not_balancedFlat_quotient_span_pair`).

## References

* T. Y. Lam, *Lectures on modules and rings*, Grad. Texts in Math. 189, Springer, 1999:
  Proposition (4.18), p. 127, for flat modules being torsion-free, and Proposition (4.20), p. 127,
  for torsion-free abelian groups being flat.
-/

public section

noncomputable section

open Matrix TauCeti.Module

universe u

namespace TauCeti

/-! ### Abelian groups -/

/-- `ℚ` is flat over `ℤ`. -/
example : BalancedFlat ℤ ℚ := inferInstance

/-- `ℚ` is not projective over `ℤ`. -/
example : ¬ Module.Projective ℤ ℚ := not_projective_int_rat

/-- `ℤ ⧸ n` is not flat over `ℤ` for `n ≥ 2`. -/
example (n : ℕ) (hn : 2 ≤ n) : ¬ BalancedFlat ℤ (ZMod n) := by
  rw [balancedFlat_iff_flat]
  exact not_flat_int_zmod hn

/-! ### Upper triangular `2 × 2` matrices -/

/-- Over a field `k`, the quotient of `T₂(k)` by its radical `J = k E₀₁` is the product of a
projective simple module and a simple module which is not flat. -/
example (k : Type u) [Field k] :
    let T₂ := blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)
    let d : T₂ := ⟨single 0 0 1, blockTriangular_single le_rfl 1⟩
    let e : T₂ := ⟨single 0 1 1, blockTriangular_single (by decide) 1⟩
    let f : T₂ := ⟨single 1 1 1, blockTriangular_single le_rfl 1⟩
    Nonempty ((T₂ ⧸ Ideal.span {e}) ≃ₗ[T₂] (T₂ ⧸ Ideal.span {f}) × (T₂ ⧸ Ideal.span {d, e})) ∧
      IsSimpleModule T₂ (T₂ ⧸ Ideal.span {f}) ∧ Module.Projective T₂ (T₂ ⧸ Ideal.span {f}) ∧
      IsSimpleModule T₂ (T₂ ⧸ Ideal.span {d, e}) ∧ ¬ BalancedFlat T₂ (T₂ ⧸ Ideal.span {d, e}) :=
  ⟨⟨UpperTriangularTwo.quotientSpanSingletonEquivProd rfl rfl rfl⟩,
    UpperTriangularTwo.isSimpleModule_quotient_span_singleton_single_one_one rfl,
    UpperTriangularTwo.projective_quotient_span_singleton_single_one_one rfl,
    UpperTriangularTwo.isSimpleModule_quotient_span_pair rfl rfl,
    UpperTriangularTwo.not_balancedFlat_quotient_span_pair rfl rfl⟩

end TauCeti
