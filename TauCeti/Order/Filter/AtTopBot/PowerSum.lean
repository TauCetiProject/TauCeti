/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Basic.Real.Embedding
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Growth of power sums in ordered abelian groups

`Archimedean.exists_orderAddMonoidHom_real_injective` embeds the coefficient group in ℝ.
The resulting real polynomial has positive degree, so `Polynomial.abs_tendsto_atTop` applies.
-/

public section

namespace Filter

open Polynomial

variable {r : ℕ}

private theorem tendsto_abs_real_pow_sum (b : ℝ) (a : Fin r → ℝ) (ha : ∃ i, a i ≠ 0) :
    Tendsto (fun n : ℕ ↦ |b + ∑ i, ((n : ℝ) ^ (i.val + 1)) * a i|) atTop atTop := by
  let p := Polynomial.ofFn (r + 1) (Fin.cons b a)
  obtain ⟨i, hi⟩ := ha
  have hc : p.coeff (i.val + 1) ≠ 0 := by
    unfold p
    rw [ofFn_coeff_eq_val_of_lt _ (Nat.succ_lt_succ i.isLt)]
    change Fin.cons (α := fun _ : Fin (r + 1) ↦ ℝ) b a i.succ ≠ 0
    rwa [Fin.cons_succ]
  have hdeg : 0 < p.degree :=
    lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ i.val)) (le_degree_of_ne_zero hc)
  have he (n : ℕ) : p.eval (n : ℝ) = b + ∑ i, ((n : ℝ) ^ (i.val + 1)) * a i := by
    simp [p, ofFn_eq_sum_monomial, Fin.sum_univ_succ, eval_finsetSum, mul_comm]
  simpa only [Function.comp_def, he] using
    (Polynomial.abs_tendsto_atTop hdeg).comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- The absolute value of a finite power sum in an Archimedean linearly ordered abelian
group tends to infinity if at least one coefficient of positive degree is nonzero. -/
theorem tendsto_abs_add_sum_pow_zsmul_atTop {K : Type*} [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] [Archimedean K] (b : K) (a : Fin r → K) (ha : ∃ i, a i ≠ 0) :
    Tendsto (fun n : ℕ ↦ |b + ∑ i, ((n : ℤ) ^ (i.val + 1)) • a i|) atTop atTop := by
  obtain ⟨g, hg⟩ := Archimedean.exists_orderAddMonoidHom_real_injective K
  obtain ⟨i, hi⟩ := ha
  have hne : g (a i) ≠ 0 := by
    rw [← map_zero g]
    exact hg.ne hi
  have ht := tendsto_abs_real_pow_sum (g b) (fun j ↦ g (a j)) ⟨i, hne⟩
  refine tendsto_atTop.2 fun B ↦ ?_
  filter_upwards [ht.eventually_ge_atTop (g B)] with n hn
  apply ((OrderHomClass.mono g).strictMono_of_injective hg).le_iff_le.mp
  simpa [map_abs, map_sum, map_zsmul, zsmul_eq_mul] using hn

end Filter
