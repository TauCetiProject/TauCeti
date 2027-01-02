/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Bracket
public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Skew.Expansion
import TauCeti.RingTheory.Binomial.Convolution
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Vertex.Truncation

/-!
# Skew symmetry of the quotient bracket

State skew symmetry and translation collapse give skew symmetry of the
mode bracket. Finite sums permit the interchange of OPE indices.

The state-skew formula comes from Fedor K. Popov and Leonardo Rastelli,
*Vertex Operator Algebras in Lean*, v1.1, Theorem 4.33 and §12.7; see the maintained
`mode_skew_gbinom` at Lean_VOA revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
Popov supplied the formalization; Rastelli supplied the informal mathematics, with Claude.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

private def skewPair (A : FormalVertexAxioms 𝕜 V) (a b : V) (m k : ℤ)
    (ij : ℕ × ℕ) : ModeQuotient A :=
  (Ring.choose (R := ℤ) m ij.1 * (-(-1 : ℤ) ^ ij.1 *
    Ring.choose (R := ℤ) (m + k - ij.1) ij.2)) •
      generator A (((A.field b)[[((ij.1 + ij.2 : ℕ) : ℤ)]]) a)
        (m + k - ij.1 - ij.2)

omit [Algebra ℚ 𝕜] in
private theorem skewPair_depth (A : FormalVertexAxioms 𝕜 V) (a b : V) (m k : ℤ)
    (l : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal l,
      skewPair A a b m k ij) =
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal l, Ring.choose (R := ℤ) m ij.1 *
        (-(-1 : ℤ) ^ ij.1 * Ring.choose (R := ℤ) (m + k - ij.1) ij.2)) •
          generator A (((A.field b)[[(l : ℤ)]]) a) (m + k - l) := by
  classical
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  dsimp only [skewPair]
  -- Cast the antidiagonal sum to identify both loop indices with the same total depth.
  -- The explicit subtraction equality lets rw replace the index of the generator.
  rw [hij', (show m + k - (ij.1 : ℤ) - ij.2 = m + k - l by
    have h : (ij.1 : ℤ) + ij.2 = l := by exact_mod_cast hij'
    rw [sub_sub, h])]

omit [Algebra ℚ 𝕜] in
private theorem skewPair_regroup (A : FormalVertexAxioms 𝕜 V) (a b : V) (m k : ℤ)
    (N : ℕ) (hN : ∀ j : ℕ, N ≤ j → ((A.field b)[[(j : ℤ)]]) a = 0) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, skewPair A a b m k (i, j)) =
      ∑ l ∈ Finset.range (2 * N),
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal l, Ring.choose (R := ℤ) m ij.1 *
          (-(-1 : ℤ) ^ ij.1 * Ring.choose (R := ℤ) (m + k - ij.1) ij.2)) •
            generator A (((A.field b)[[(l : ℤ)]]) a) (m + k - l) := by
  classical
  rw [← TauCeti.sum_range_add_antidiagonal_of_support N N (skewPair A a b m k)
    (fun i j hij ↦ by
      simp only [skewPair, hN (i + j) (by omega), generator_zero, smul_zero])]
  simpa only [two_mul] using
    Finset.sum_congr rfl fun l _ ↦ skewPair_depth A a b m k l

/-- The Borcherds bracket on two mode generators is skew-symmetric. -/
private theorem bracket_generator_skew (A : FormalVertexAxioms 𝕜 V) (a b : V) (m k : ℤ) :
    bracket A (generator A a m) (generator A b k) =
      -bracket A (generator A b k) (generator A a m) := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ 𝕜)
  classical
  obtain ⟨N, hN⟩ := A.exists_product_cutoff_finset_nat {(a, b), (b, a)} Prod.fst Prod.snd
  have ha (i : ℕ) (hi : N ≤ i) : ((A.field a)[[(i : ℤ)]]) b = 0 :=
    hN (a, b) (by simp) i hi
  have hb (i : ℕ) (hi : N ≤ i) : ((A.field b)[[(i : ℤ)]]) a = 0 :=
    hN (b, a) (by simp) i hi
  rw [bracket_generator_eq_sum A a b m k ha]
  trans ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, skewPair A a b m k (i, j)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [generator_ncoeff_field_apply_eq_sum A a b i (m + k - i) (N := N)
      (fun j hj ↦ by simpa only [← Nat.cast_add] using hb (i + j) (by omega)), Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [skewPair, Nat.cast_add, smul_smul, Int.negOnePow_succ, Units.val_neg,
        Int.coe_negOnePow_natCast]
  rw [skewPair_regroup A a b m k N hb,
    bracket_generator_eq_sum A b a k m (N := 2 * N) (fun i hi ↦ hb i (by omega)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  -- The canonical integer convolution computes the scalar on each total depth.
  have hc : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal l,
      (-1 : ℤ) ^ ij.1 * Ring.choose (R := ℤ) m ij.1 *
        Ring.choose (R := ℤ) (m + k - ij.1) ij.2) = Ring.choose (R := ℤ) k l := by
    exact TauCeti.Ring.sum_antidiagonal_neg_one_pow_choose_mul_choose (R := ℤ) m k l
  -- Reorder the swapped bracket loop index to match the original generator exactly.
  -- Once the indices agree, the remaining comparison uses only the scalar convolution.
  rw [show k + m - (l : ℤ) = m + k - l by omega, ← neg_smul]
  congr 1
  rw [← hc, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ij _ ↦ by ring

/-- The quotient bracket is skew-symmetric on all classes. -/
theorem bracket_skew (A : FormalVertexAxioms 𝕜 V) (q r : ModeQuotient A) :
    bracket A q r = -bracket A r q := by
  have h : bracket A = -(bracket A).flip := by
    apply ext A
    intro a m
    apply ext A
    intro b k
    simpa only [LinearMap.neg_apply, LinearMap.flip_apply] using
      bracket_generator_skew A a b m k
  exact LinearMap.congr_fun₂ h q r

end TauCeti.FormalVertexAxioms.ModeQuotient
