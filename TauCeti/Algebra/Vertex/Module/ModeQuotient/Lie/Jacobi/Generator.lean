/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Jacobi.Expansion
import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Jacobi.Depth
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# The Leibniz identity on mode generators

The three nested OPE sums have a common finite rectangle. Grouping by total
depth and applying the antidiagonal identity proves the generator Leibniz law.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [BinomialRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

private def jacobiDefectPair (A : FormalVertexAxioms 𝕜 V) (a b c : V) (m k l : ℤ)
    (ij : ℕ × ℕ) : ModeQuotient A :=
  (Ring.choose (R := ℤ) m ij.1 * Ring.choose (R := ℤ) k ij.2) •
    generator A (((A.field a)[[(ij.1 : ℤ)]]) (((A.field b)[[(ij.2 : ℤ)]]) c))
      (m + k + l - ij.1 - ij.2) -
    ((Ring.choose (R := ℤ) m ij.1 * Ring.choose (R := ℤ) (m + k - ij.1) ij.2) •
      generator A (((A.field (((A.field a)[[(ij.1 : ℤ)]]) b))[[(ij.2 : ℤ)]]) c)
        (m + k + l - ij.1 - ij.2) +
      (Ring.choose (R := ℤ) m ij.1 * Ring.choose (R := ℤ) k ij.2) •
        generator A (((A.field b)[[(ij.2 : ℤ)]]) (((A.field a)[[(ij.1 : ℤ)]]) c))
          (m + k + l - ij.1 - ij.2))

private theorem jacobiDefectPair_depth (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m k l : ℤ) (s : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, jacobiDefectPair A a b c m k l ij) = 0 := by
  have hd (ij : ℕ × ℕ) (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal s) :
      m + k + l - (ij.1 : ℤ) - ij.2 = m + k + l - s := by
    have h : (ij.1 : ℤ) + ij.2 = s := by
      exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    omega
  have h := generator_leibniz_depth A a b c m k l s
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at h
  convert h using 1
  exact Finset.sum_congr rfl fun ij hij ↦ by
    simp only [jacobiDefectPair, ← Int.cast_smul_eq_zsmul 𝕜, Int.cast_mul,
      TauCeti.Ring.choose_intCast]
    rw [hd ij hij]

omit [BinomialRing 𝕜] [Algebra ℚ 𝕜] in
private theorem jacobiDefectPair_zero (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m k l : ℤ) {N : ℕ}
    (hL : ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c) = 0)
    (hM : ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field (((A.field a)[[(i : ℤ)]]) b))[[(j : ℤ)]]) c = 0)
    (hR : ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field b)[[(j : ℤ)]]) (((A.field a)[[(i : ℤ)]]) c) = 0)
    (ij : ℕ × ℕ) (hij : N ≤ ij.1 ∨ N ≤ ij.2) :
    jacobiDefectPair A a b c m k l ij = 0 := by
  simp only [jacobiDefectPair, hL _ _ hij, hM _ _ hij, hR _ _ hij,
    generator_zero, smul_zero, add_zero, sub_self]

private theorem jacobiDefectPair_rectangle (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m k l : ℤ) (N : ℕ)
    (hF : ∀ ij : ℕ × ℕ, N ≤ ij.1 ∨ N ≤ ij.2 →
      jacobiDefectPair A a b c m k l ij = 0) :
    (∑ ij ∈ Finset.range N ×ˢ Finset.range N, jacobiDefectPair A a b c m k l ij) = 0 := by
  classical
  rw [Finset.sum_product, ← TauCeti.sum_range_add_antidiagonal_of_support N N
    (jacobiDefectPair A a b c m k l) (fun i j hij ↦ hF (i, j) hij)]
  exact Finset.sum_eq_zero fun s _ ↦ jacobiDefectPair_depth A a b c m k l s

/-- The Leibniz form of the mode-bracket Jacobi identity on generators. -/
theorem bracket_generator_leibniz (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m k l : ℤ) :
    bracket A (generator A a m) (bracket A (generator A b k) (generator A c l)) =
      bracket A (bracket A (generator A a m) (generator A b k)) (generator A c l) +
        bracket A (generator A b k) (bracket A (generator A a m) (generator A c l)) := by
  classical
  obtain ⟨P, hP⟩ := A.exists_nested_product_cutoff a b c
  obtain ⟨Q, hQ⟩ := A.exists_iterated_product_cutoff a b c
  obtain ⟨S, hS⟩ := A.exists_nested_product_cutoff b a c
  let N := max (max P Q) S
  have hP' : P ≤ N := by dsimp [N]; omega
  have hQ' : Q ≤ N := by dsimp [N]; omega
  have hS' : S ≤ N := by dsimp [N]; omega
  have hL : ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c) = 0 :=
    fun i j hij ↦ hP i j (Or.imp (le_trans hP') (le_trans hP') hij)
  have hM : ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field (((A.field a)[[(i : ℤ)]]) b))[[(j : ℤ)]]) c = 0 :=
    fun i j hij ↦ hQ i j (Or.imp (le_trans hQ') (le_trans hQ') hij)
  have hR : ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field b)[[(j : ℤ)]]) (((A.field a)[[(i : ℤ)]]) c) = 0 :=
    fun i j hij ↦ hS j i (Or.imp (le_trans hS') (le_trans hS') hij.symm)
  rw [bracket_generator_nested_eq_sum A a b c m k l (N := N)
      (fun i j hij ↦ by simp only [hL i j hij, generator_zero, smul_zero]),
    bracket_generator_iterated_eq_sum A a b c m k l (N := N)
      (fun i j hij ↦ by simp only [hM i j hij, generator_zero, smul_zero]),
    bracket_generator_nested_eq_sum A b a c k m l (N := N)
      (fun j i hij ↦ by simp only [hR i j hij.symm, generator_zero, smul_zero])]
  have hr : (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
      (Ring.choose (R := ℤ) k j * Ring.choose (R := ℤ) m i) •
        generator A (((A.field b)[[(j : ℤ)]]) (((A.field a)[[(i : ℤ)]]) c))
          (k + m + l - j - i)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Ring.choose (R := ℤ) m i * Ring.choose (R := ℤ) k j) •
          generator A (((A.field b)[[(j : ℤ)]]) (((A.field a)[[(i : ℤ)]]) c))
            (m + k + l - i - j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      -- Align the swapped loop index after sum_comm and the scalar factors after mul_comm.
      -- The explicit arithmetic equality makes this term match jacobiDefectPair.
      rw [mul_comm, show k + m + l - (j : ℤ) - i = m + k + l - i - j by ring]
  rw [hr, ← sub_eq_zero, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  simpa only [jacobiDefectPair, Finset.sum_product] using
    jacobiDefectPair_rectangle A a b c m k l N
      (jacobiDefectPair_zero A a b c m k l hL hM hR)

end TauCeti.FormalVertexAxioms.ModeQuotient
