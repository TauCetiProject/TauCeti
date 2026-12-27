/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# Exchanging index pairs in a doubly contracted sum

For a symmetric matrix `g`, a four-index sum weighted by `g^μa g^νb` is unchanged when the index
pair `(μ, ν)` is exchanged with the pair `(a, b)`:

`∑_(μ,ν,a,b) g^μa g^νb Φ_ab^μν = ∑_(μ,ν,a,b) g^μa g^νb Φ_μν^ab`.

This is the step that makes the two factors of a metric contraction such as `F_μν F^μν`
contribute equally to its variation.

## Main results

* `Matrix.IsSymm.sum_sum_sum_sum_mul_smul_swap`: the exchange of the two index pairs.
* `Matrix.sum_sum_mul_smul_swap_of_skew`: applying the same matrix to both indices preserves
  skew symmetry, even if the matrix itself is not symmetric.
-/

public section

namespace Matrix

/-- For a symmetric matrix `g`, the index pairs `(μ, ν)` and `(a, b)` may be exchanged in a sum
weighted by `g^μa g^νb`. -/
theorem IsSymm.sum_sum_sum_sum_mul_smul_swap {ι R M : Type*} [Fintype ι] [Mul R]
    [AddCommMonoid M] [SMul R M] {g : Matrix ι ι R} (hg : g.IsSymm) (Φ : ι → ι → ι → ι → M) :
    ∑ μ, ∑ ν, ∑ a, ∑ b, (g μ a * g ν b) • Φ a b μ ν =
      ∑ μ, ∑ ν, ∑ a, ∑ b, (g μ a * g ν b) • Φ μ ν a b := by
  have h (f : ι → ι → ι → ι → M) :
      ∑ μ, ∑ ν, ∑ a, ∑ b, f μ ν a b = ∑ p : ι × ι, ∑ q : ι × ι, f p.1 p.2 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h, h, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun p ↦ Fintype.sum_congr _ _ fun q ↦ ?_
  rw [hg.apply p.1 q.1, hg.apply p.2 q.2]

/-- Acting by the same matrix on both slots of a skew family preserves skew symmetry.
The input and output indices may have different types. -/
theorem sum_sum_mul_smul_swap_of_skew {ι κ R M : Type*} [Fintype ι] [CommMagma R]
    [AddCommGroup M] [DistribSMul R M] (g : Matrix κ ι R) {F : ι → ι → M}
    (hF : ∀ a b, F b a = -F a b) (i j : κ) :
    ∑ a, ∑ b, (g j a * g i b) • F a b = -∑ a, ∑ b, (g i a * g j b) • F a b := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hF a b, smul_neg, mul_comm]

/-- Acting on both slots of an alternating family preserves its zero diagonal.
This avoids cancelling a factor of two in the coefficient group. -/
theorem sum_sum_mul_smul_self_eq_zero_of_skew {ι κ R M : Type*} [Fintype ι]
    [CommMagma R] [AddCommGroup M] [DistribSMul R M] (g : Matrix κ ι R) {F : ι → ι → M}
    (hF : ∀ a b, F b a = -F a b) (hd : ∀ a, F a a = 0) (i : κ) :
    ∑ a, ∑ b, (g i a * g i b) • F a b = 0 := by
  refine Finset.sum_sum_eq_zero_of_diag _ (fun a _ ↦ by rw [hd, smul_zero]) fun a _ b _ _ ↦ ?_
  rw [hF b a, smul_neg, mul_comm (g i b), neg_add_cancel]

end Matrix
