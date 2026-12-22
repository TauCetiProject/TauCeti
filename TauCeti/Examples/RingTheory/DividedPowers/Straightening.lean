/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WordFiltration.Ordered
public import TauCeti.RingTheory.DividedPowers.Filtration

/-!
# Straightening a single divided-power coordinate

The integral span of words of bounded total exponent in one divided-power coordinate equals
the bounded span of its divided powers, in any associative rational algebra.
-/

public section

namespace TauCeti.Associative

/-- A single divided-power coordinate satisfies the bounded straightening criterion. -/
example {B : Type*} [Ring B] [Algebra ℚ B] (x : B) (d : ℕ) :
    weightedWordSpan ℤ (fun p : Fin 1 × ℕ => dividedPower p.2 x) Prod.snd d =
      Submodule.span ℤ {y | ∃ k ≤ d, dividedPower k x = y} := by
  have hsame (_ : Fin 1) (m n : ℕ) : dividedPower m x * dividedPower n x ∈
      Submodule.span ℤ {y | ∃ k ≤ m + n, dividedPower k x = y} := by
    have hle : dividedPowerFiltration x (m + n) ≤
        Submodule.span ℤ {y | ∃ k ≤ m + n, dividedPower k x = y} :=
      dividedPowerFiltration_le_iff.mpr fun k hk => Submodule.subset_span ⟨k, hk, rfl⟩
    exact hle (mul_mem_dividedPowerFiltration
      (dividedPower_mem_dividedPowerFiltration x (le_refl m))
      (dividedPower_mem_dividedPowerFiltration x (le_refl n)))
  have h := weightedWordSpan_eq_orderedFactorSpan ℤ (fun _ : Fin 1 => fun n => dividedPower n x)
    (by simp) (by intro i j hij; omega)
    hsame d
  rw [h, orderedFactorSpan_def]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a 0, ha, he⟩,
    fun ⟨k, hk, he⟩ => ⟨fun _ => k, hk, he⟩⟩

end TauCeti.Associative
