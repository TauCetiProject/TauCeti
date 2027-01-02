/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Vertex.Comparison.Locality

/-!
# Ordinary delta derivatives in exponent coordinates

The exponent formulas are adapted from `VOA/Maintained/Foundations/Foundations/Locality.lean`
in Lean_VOA revision `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
See Fedor Popov and Leonardo Rastelli, with Claude (Anthropic),
*Vertex Operator Algebras in Lean*, v1.1, Theorem 2.27 and Corollary 2.28.
We thank Fedor K. Popov and Leonardo Rastelli for their foundational work.
Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark and Codex.
-/

public section

namespace TauCeti.VertexCoefficientComparison

open FormalDistribution

variable {M : Type*}

/-- Convert a one-variable exponent family into its normalized mode family. -/
def reindexOne (a : ℤ → M) : ℤ → M := fun q => a (-q - 1)

/-- Evaluate the one-variable dictionary at a mode index. -/
@[simp]
theorem reindexOne_apply (a : ℤ → M) (q : ℤ) : reindexOne a q = a (-q - 1) := by rfl

/-- Applying the one-variable dictionary twice recovers every coefficient. -/
@[simp]
theorem reindexOne_reindexOne (a : ℤ → M) : reindexOne (reindexOne a) = a := by
  funext q
  simp only [reindexOne, neg_sub, sub_neg_eq_add, add_sub_cancel_left]

/-- Raw recovery by first-variable residue after multiplication by the variable difference. -/
def exponentDeltaResidue [Sub M] (j : ℕ) (f : FormalDistribution M) : ℤ → M :=
  fun n => (exponentMulSub^[j]) f (-1) n

/-- Evaluate the raw residue at a second-variable exponent. -/
theorem exponentDeltaResidue_apply [Sub M] (j : ℕ) (f : FormalDistribution M) (n : ℤ) :
    exponentDeltaResidue j f n = (exponentMulSub^[j]) f (-1) n := by rfl

section AddCommGroup

variable [AddCommGroup M]

/-- The ordinary delta derivative in exponent coordinates, multiplied by a second-variable
coefficient family. The falling factorial is integral. -/
def ordinaryDeltaTerm (j : ℕ) (a : ℤ → M) : FormalDistribution M :=
  fun m n => (∏ i ∈ Finset.range j, (-m - 1 - (i : ℤ))) • a (m + n + 1 + j)

/-- The coefficient of the ordinary delta term at a pair of exponents. -/
theorem ordinaryDeltaTerm_apply (j : ℕ) (a : ℤ → M) (m n : ℤ) :
    ordinaryDeltaTerm j a m n =
      (∏ i ∈ Finset.range j, (-m - 1 - (i : ℤ))) • a (m + n + 1 + j) := by rfl

/-- Ordinary derivatives in exponent coordinates are factorial multiples of the divided
derivatives in mode coordinates. -/
theorem reindex_ordinaryDeltaTerm (j : ℕ) (a : ℤ → M) :
    reindex (ordinaryDeltaTerm j a) = (j.factorial : ℤ) • deltaTerm j (reindexOne a) := by
  funext p q
  simp only [reindex_apply, ordinaryDeltaTerm_apply, Pi.smul_apply, deltaTerm_apply,
    reindexOne_apply]
  rw [show -(-p - 1) - 1 = p by omega,
    show (-p - 1) + (-q - 1) + 1 + (j : ℤ) = -(p + q - j) - 1 by omega,
    smul_smul, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    ← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range]

/-- Raw coefficient recovery agrees with the native difference-power residue. -/
theorem reindexOne_exponentDeltaResidue (j : ℕ) (f : FormalDistribution M) :
    reindexOne (exponentDeltaResidue j f) = residue ((mulSub ^ j) (reindex f)) := by
  rw [← reindex_exponentMulSub_iterate]
  funext q
  simp [reindex_apply, exponentDeltaResidue_apply]

private def reindexAddHom : FormalDistribution M →+ FormalDistribution M where
  toFun := reindex
  map_zero' := reindex_zero
  map_add' _ _ := by
    funext p q
    simp only [reindex_apply, Pi.add_apply]

private theorem reindex_sum_ordinaryDeltaTerm (N : ℕ) (a : ℕ → ℤ → M) :
    reindex (∑ j ∈ Finset.range N, ordinaryDeltaTerm j (a j)) =
      ∑ j ∈ Finset.range N, deltaTerm j (reindexOne ((j.factorial : ℤ) • a j)) := by
  change reindexAddHom (M := M) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change reindex (ordinaryDeltaTerm j (a j)) = _
  rw [reindex_ordinaryDeltaTerm, ← map_zsmul]
  congr 1

/-- The raw residue of a finite ordinary delta expansion recovers its factorial-weighted
coefficient. -/
theorem exponentDeltaResidue_sum_ordinaryDeltaTerm (N j : ℕ) (a : ℕ → ℤ → M) (hj : j < N) :
    exponentDeltaResidue j (∑ k ∈ Finset.range N, ordinaryDeltaTerm k (a k)) =
      (j.factorial : ℤ) • a j := by
  apply (Function.Involutive.injective reindexOne_reindexOne)
  rw [reindexOne_exponentDeltaResidue, reindex_sum_ordinaryDeltaTerm,
    residue_mulSub_pow_sum_deltaTerm N j _ hj]

/-- A finite ordinary delta expansion is killed by the difference power of the same order. -/
theorem exponentMulSub_iterate_sum_ordinaryDeltaTerm (N : ℕ) (a : ℕ → ℤ → M) :
    (exponentMulSub^[N]) (∑ j ∈ Finset.range N, ordinaryDeltaTerm j (a j)) = 0 := by
  rw [← reindex_eq_zero_iff, reindex_exponentMulSub_iterate, reindex_sum_ordinaryDeltaTerm]
  exact mulSub_pow_sum_deltaTerm_eq_zero N _

end AddCommGroup

section Complex

variable [AddCommGroup M] [Module ℂ M]

private theorem invFactorial_zsmul (j : ℕ) (a : ℤ → M) :
    (j.factorial : ℂ)⁻¹ • ((j.factorial : ℤ) • a) = a := by
  rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr j.factorial_ne_zero), one_smul]

private theorem zsmul_invFactorial (j : ℕ) (a : ℤ → M) :
    (j.factorial : ℤ) • ((j.factorial : ℂ)⁻¹ • a) = a := by
  rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr j.factorial_ne_zero), one_smul]

/-- A distribution killed by the Nth difference power is its finite ordinary delta expansion,
with the residue divided by the factorial at each order. -/
theorem eq_sum_ordinaryDeltaTerm {N : ℕ} {f : FormalDistribution M}
    (h : (exponentMulSub^[N]) f = 0) :
    f = ∑ j ∈ Finset.range N,
      ordinaryDeltaTerm j ((j.factorial : ℂ)⁻¹ • exponentDeltaResidue j f) := by
  apply reindex_injective
  rw [reindex_sum_ordinaryDeltaTerm]
  simp only [zsmul_invFactorial, reindexOne_exponentDeltaResidue]
  apply eq_sum_deltaTerm
  rw [← reindex_exponentMulSub_iterate, h, reindex_zero]

/-- The fixed-order structure theorem in exponent coordinates, including the empty expansion. -/
theorem exponentMulSub_iterate_eq_zero_iff (N : ℕ) (f : FormalDistribution M) :
    (exponentMulSub^[N]) f = 0 ↔
      ∃ a : ℕ → ℤ → M, f = ∑ j ∈ Finset.range N, ordinaryDeltaTerm j (a j) := by
  constructor
  · intro h
    exact ⟨_, eq_sum_ordinaryDeltaTerm h⟩
  · rintro ⟨a, rfl⟩
    exact exponentMulSub_iterate_sum_ordinaryDeltaTerm N a

/-- A coefficient in the expansion is the raw residue divided by its factorial. -/
theorem invFactorial_smul_exponentDeltaResidue_sum (N j : ℕ) (a : ℕ → ℤ → M) (hj : j < N) :
    (j.factorial : ℂ)⁻¹ •
        exponentDeltaResidue j (∑ k ∈ Finset.range N, ordinaryDeltaTerm k (a k)) = a j := by
  rw [exponentDeltaResidue_sum_ordinaryDeltaTerm N j a hj, invFactorial_zsmul]

/-- Equality of finite ordinary delta expansions is equivalent to equality of every
coefficient in the range. -/
theorem sum_ordinaryDeltaTerm_inj (N : ℕ) (a b : ℕ → ℤ → M) :
    (∑ j ∈ Finset.range N, ordinaryDeltaTerm j (a j)) =
      (∑ j ∈ Finset.range N, ordinaryDeltaTerm j (b j)) ↔ ∀ j < N, a j = b j := by
  constructor
  · intro h j hj
    rw [← invFactorial_smul_exponentDeltaResidue_sum N j a hj, h,
      invFactorial_smul_exponentDeltaResidue_sum N j b hj]
  · intro h
    exact Finset.sum_congr rfl fun j hj =>
      congrArg (ordinaryDeltaTerm j) (h j (Finset.mem_range.mp hj))

end Complex

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Exponent coefficients of the bracket with a fixed scalar multiplying the reversed product. -/
def exponentBracket (ε : ℂ) (a b : ℤ → Module.End ℂ V) :
    FormalDistribution (Module.End ℂ V) :=
  fun m n => a m * b n - ε • (b n * a m)

/-- Evaluate the scalar bracket at a pair of exponents. -/
theorem exponentBracket_apply (ε : ℂ) (a b : ℤ → Module.End ℂ V) (m n : ℤ) :
    exponentBracket ε a b m n = a m * b n - ε • (b n * a m) := by rfl

/-- For two fields, reindexing the exponent bracket gives the bracket of their native modes. -/
theorem reindex_exponentBracket_fields (ε : ℂ) (A B : VertexOperator ℂ V) :
    reindex (exponentBracket ε A.coeff B.coeff) =
      fun p q => A.ncoeff p * B.ncoeff q - ε • (B.ncoeff q * A.ncoeff p) := by
  funext p q
  have hp : -(-p - 1) - 1 = p := by omega
  have hq : -(-q - 1) - 1 = q := by omega
  simp only [reindex_apply, exponentBracket, VertexOperator.coeff_eq_ncoeff, hp, hq]

/-- A fixed scalar bracket has an ordinary delta expansion of order below N exactly when
its native bracket vanishes under the Nth difference power. -/
theorem exponentBracket_locality_iff (ε : ℂ) (a b : ℤ → Module.End ℂ V) (N : ℕ) :
    (FormalDistribution.mulSub ^ N) (reindex (exponentBracket ε a b)) = 0 ↔
      ∃ c : ℕ → ℤ → Module.End ℂ V,
        exponentBracket ε a b = ∑ j ∈ Finset.range N, ordinaryDeltaTerm j (c j) := by
  rw [← reindex_exponentMulSub_iterate, reindex_eq_zero_iff,
    exponentMulSub_iterate_eq_zero_iff]

/-- The fixed bracket with scalar one is the ordinary exponent commutator of two fields. -/
theorem exponentBracket_one_fields (A B : VertexOperator ℂ V) :
    exponentBracket 1 A.coeff B.coeff = A.exponentCommutator B := by
  funext m n
  simp [exponentBracket, VertexOperator.coeff_eq_ncoeff]

/-- The ordinary delta expansion of the actual field commutator detects native locality
at the same order. -/
theorem ordinaryDeltaExpansion_iff_isLocalOfOrder (A B : VertexOperator ℂ V) (N : ℕ) :
    A.IsLocalOfOrder B N ↔
      ∃ c : ℕ → ℤ → Module.End ℂ V,
        A.exponentCommutator B = ∑ j ∈ Finset.range N, ordinaryDeltaTerm j (c j) := by
  rw [← VertexOperator.exponent_locality_iff, exponentMulSub_iterate_eq_zero_iff]

end TauCeti.VertexCoefficientComparison
