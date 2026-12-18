/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Bracket
public import TauCeti.Algebra.Vertex.Truncation

/-!
# Nested finite sums from joint support

A joint cutoff on final state products suffices for the existing generator expansions.
The native truncation supplies an internal larger bound for the inner bracket.
-/

public section
noncomputable section

open scoped VertexOperator
namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {R V : Type*} [CommRing R] [BinomialRing R] [AddCommGroup V] [Module R V]

/-- The right-nested generator bracket from a joint cutoff on the final state products. -/
theorem bracket_generator_nested_eq_sum (A : FormalVertexAxioms R V)
    (a b c : V) (m k l : ℤ) {N : ℕ}
    (hN : ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c) = 0) :
    bracket A (generator A a m) (bracket A (generator A b k) (generator A c l)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Ring.choose (m : R) i * Ring.choose (k : R) j) •
          generator A (((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c))
            (m + k + l - i - j) := by
  classical
  obtain ⟨K, hK⟩ := A.exists_product_cutoff_finset_nat {(b, c)} Prod.fst Prod.snd
  let M := max N K
  have hNM : N ≤ M := le_max_left _ _
  rw [bracket_generator_eq_sum A b c k l (N := M)
    (fun j hj ↦ hK (b, c) (by simp) j (le_trans (le_max_right _ _) hj)), map_sum]
  conv_rhs => rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range N,
        (Ring.choose (m : R) i * Ring.choose (k : R) j) •
          generator A (((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c))
            (m + k + l - i - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, bracket_generator_eq_sum A a (((A.field b)[[(j : ℤ)]]) c)
        m (k + l - j) (fun i hi ↦ hN i j (Or.inl hi)), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        -- Align the two explicitly displayed loop-index expressions.
        rw [smul_smul, mul_comm, show m + (k + l - (j : ℤ)) - i =
          m + k + l - i - j by ring]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hNM)
      intro j _ hj
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [hN i j (Or.inr (Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))))]

/-- The iterated generator bracket from a joint cutoff on the final state products. -/
theorem bracket_generator_iterated_eq_sum (A : FormalVertexAxioms R V)
    (a b c : V) (m k l : ℤ) {N : ℕ}
    (hN : ∀ t p : ℕ, N ≤ t ∨ N ≤ p →
      ((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c = 0) :
    bracket A (bracket A (generator A a m) (generator A b k)) (generator A c l) =
      ∑ t ∈ Finset.range N, ∑ p ∈ Finset.range N,
        (Ring.choose (m : R) t * Ring.choose ((m + k - t : ℤ) : R) p) •
          generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c)
            (m + k + l - t - p) := by
  classical
  obtain ⟨K, hK⟩ := A.exists_product_cutoff_finset_nat {(a, b)} Prod.fst Prod.snd
  let M := max N K
  have hNM : N ≤ M := le_max_left _ _
  rw [bracket_generator_eq_sum A a b m k (N := M)
    (fun t ht ↦ hK (a, b) (by simp) t (le_trans (le_max_right _ _) ht)),
    map_sum, LinearMap.sum_apply]
  calc
    _ = ∑ t ∈ Finset.range M, ∑ p ∈ Finset.range N,
        (Ring.choose (m : R) t * Ring.choose ((m + k - t : ℤ) : R) p) •
          generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c)
            (m + k + l - t - p) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply,
        bracket_generator_eq_sum A (((A.field a)[[(t : ℤ)]]) b) c (m + k - t) l
          (fun p hp ↦ hN t p (Or.inr hp)), Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        -- Align the iterated loop-index expression with the stated total depth.
        rw [smul_smul, show m + k - (t : ℤ) + l - p = m + k + l - t - p by ring]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hNM)
      intro t _ ht
      exact Finset.sum_eq_zero fun p _ ↦ by
        simp [hN t p (Or.inl (Nat.le_of_not_gt (fun h ↦ ht (Finset.mem_range.mpr h))))]

end TauCeti.FormalVertexAxioms.ModeQuotient
