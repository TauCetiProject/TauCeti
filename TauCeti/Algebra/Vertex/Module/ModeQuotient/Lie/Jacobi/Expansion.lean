/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Bracket
public import TauCeti.Algebra.Vertex.Truncation
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Nested finite sums from weighted quotient support

A cutoff on weighted quotient-generator summands suffices for both finite expansions.
Field truncation supplies internal bounds for the intermediate expansions.
-/

public section
noncomputable section

open scoped VertexOperator
namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The right-nested bracket from a cutoff on the final weighted quotient generators. -/
theorem bracket_generator_nested_eq_sum (A : FormalVertexAxioms R V)
    (a b c : V) (m k l : ℤ) {N : ℕ}
    (hN : ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      (Ring.choose (R := ℤ) m i * Ring.choose (R := ℤ) k j) •
        generator A (((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c))
          (m + k + l - i - j) = 0) :
    bracket A (generator A a m) (bracket A (generator A b k) (generator A c l)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Ring.choose (R := ℤ) m i * Ring.choose (R := ℤ) k j) •
          generator A (((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c))
            (m + k + l - i - j) := by
  classical
  obtain ⟨K, hK⟩ := A.exists_product_cutoff_finset_nat {(b, c)} Prod.fst Prod.snd
  obtain ⟨L, hL⟩ := A.exists_nested_product_cutoff a b c
  let M := max N (max K L)
  have hNM : N ≤ M := le_max_left _ _
  have hKM : K ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hLM : L ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  let F (i j : ℕ) := (Ring.choose (R := ℤ) m i * Ring.choose (R := ℤ) k j) •
    generator A (((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c))
      (m + k + l - i - j)
  rw [bracket_generator_eq_sum A b c k l (N := M)
    (fun j hj ↦ hK (b, c) (by simp) j (le_trans hKM hj)), map_sum]
  conv_rhs => rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M, F i j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, bracket_generator_eq_sum A a (((A.field b)[[(j : ℤ)]]) c)
        m (k + l - j) (N := M) (fun i hi ↦ hL i j (Or.inl (le_trans hLM hi))),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [F]
        -- Normalize the nested loop index before it matches the displayed summand.
        rw [smul_smul, mul_comm, show m + (k + l - (j : ℤ)) - i =
          m + k + l - i - j by ring]
    _ = _ := TauCeti.sum_sum_range_eq_of_eq_zero hNM hNM (fun j i ↦ F i j)
      (fun j _ i _ hij ↦ hN i j hij.symm)

/-- The iterated bracket from a cutoff on the final weighted quotient generators. -/
theorem bracket_generator_iterated_eq_sum (A : FormalVertexAxioms R V)
    (a b c : V) (m k l : ℤ) {N : ℕ}
    (hN : ∀ t p : ℕ, N ≤ t ∨ N ≤ p →
      (Ring.choose (R := ℤ) m t * Ring.choose (R := ℤ) (m + k - t) p) •
        generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c)
          (m + k + l - t - p) = 0) :
    bracket A (bracket A (generator A a m) (generator A b k)) (generator A c l) =
      ∑ t ∈ Finset.range N, ∑ p ∈ Finset.range N,
        (Ring.choose (R := ℤ) m t * Ring.choose (R := ℤ) (m + k - t) p) •
          generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c)
            (m + k + l - t - p) := by
  classical
  obtain ⟨K, hK⟩ := A.exists_product_cutoff_finset_nat {(a, b)} Prod.fst Prod.snd
  obtain ⟨L, hL⟩ := A.exists_iterated_product_cutoff a b c
  let M := max N (max K L)
  have hNM : N ≤ M := le_max_left _ _
  have hKM : K ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hLM : L ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  let F (t p : ℕ) :=
    (Ring.choose (R := ℤ) m t * Ring.choose (R := ℤ) (m + k - t) p) •
      generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c)
        (m + k + l - t - p)
  rw [bracket_generator_eq_sum A a b m k (N := M)
    (fun t ht ↦ hK (a, b) (by simp) t (le_trans hKM ht)), map_sum, LinearMap.sum_apply]
  calc
    _ = ∑ t ∈ Finset.range M, ∑ p ∈ Finset.range M, F t p := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_zsmul, LinearMap.smul_apply,
        bracket_generator_eq_sum A (((A.field a)[[(t : ℤ)]]) b) c (m + k - t) l
          (N := M) (fun p hp ↦ hL t p (Or.inr (le_trans hLM hp))), Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        dsimp only [F]
        -- Normalize the iterated loop index before it matches the displayed summand.
        rw [smul_smul, show m + k - (t : ℤ) + l - p = m + k + l - t - p by ring]
    _ = _ := TauCeti.sum_sum_range_eq_of_eq_zero hNM hNM F fun t _ p _ htp ↦ hN t p htp

end TauCeti.FormalVertexAxioms.ModeQuotient
