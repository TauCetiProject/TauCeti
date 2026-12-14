/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.LinearAlgebra.LinearMap.PowerTransfer

/-!
# Gauges after transferring a power of a Hecke operator

Suppose a Hecke operator on the source can be moved through each prefix of a chain of lifts
by changing the last lift of that prefix. One may then bound the chain on the image of the
operator to the power given by the chain length. Only the changed lifts need gauge bounds;
the Hecke operator itself need not preserve the source gauge. The ultrametric inequality
permits finite linear combinations with integral coefficients without a factor for the
number of terms.

This is the iteration step of `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow`
in [`ValuationAtNonSplitPrimes.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean
-/

public section

open Finset
open scoped NNReal

namespace TauCeti.ThetaLift

/-- A gauge bound for a finite combination of transferred chains. `C j x` is the prefix of
length `j` for datum `x`, and `B j x` is the last lift of the next prefix after transferring one
copy of the source operator `Y`. If the changed step increases the gauge by at most `p ^ (r j)`
on the preceding prefix image, the combination after `Y ^ n` has gauge at most
`p ^ (∑ j < n, r j)` times the input gauge. For a marked Hecke product the exponent `r j` is the sum
of its transfer cost and the local lift's loss. The coefficient hypothesis expresses contraction in
the target gauge; it holds for integral coefficients in a prime-adic gauge. -/
theorem gauge_sum_comp_pow_le {R X : Type*} [Semiring R] {V : ℕ → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)] {n : ℕ}
    (C : ∀ j, X → V 0 →ₗ[R] V j) (Y : Module.End R (V 0))
    (B : ∀ j, X → V j →ₗ[R] V (j + 1)) (s : Finset X) (a : X → R)
    (gauge : ∀ j, V j → ℝ≥0) (p : ℝ≥0) (r : ℕ → ℝ)
    (hzero : gauge n 0 = 0) (hna : IsNonarchimedean (gauge n))
    (hC : ∀ j < n, ∀ x ∈ s, (C (j + 1) x).comp Y = (B j x).comp (C j x))
    (hB : ∀ j < n, ∀ x ∈ s, ∀ w ∈ LinearMap.range (C j x),
      gauge (j + 1) (B j x w) ≤ p ^ (r j) * gauge j w)
    (ha : ∀ x ∈ s, ∀ w ∈ LinearMap.range (C n x), gauge n (a x • w) ≤ gauge n w)
    (v : V 0) (h₀ : ∀ x ∈ s, gauge 0 (C 0 x v) ≤ gauge 0 v) :
    gauge n (∑ x ∈ s, a x • C n x ((Y ^ n) v)) ≤
      p ^ (∑ j ∈ range n, r j) * gauge 0 v := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rw [sum_empty, hzero]
    exact zero_le
  obtain ⟨x, hx, hsum⟩ := hna.finset_image_add_of_nonempty
    (fun x ↦ a x • C n x ((Y ^ n) v)) hs
  refine hsum.trans ((ha x hx _ ⟨_, rfl⟩).trans ?_)
  -- Shift one power into each modified lift; the resulting prefixes are still in the
  -- image of the corresponding unmodified prefixes.
  let D : ∀ j, V 0 →ₗ[R] V j := Nat.rec (C 0 x) (fun j D ↦ (B j x).comp D)
  have hD (j : ℕ) : D (j + 1) = (B j x).comp (D j) := rfl
  have hCD (j : ℕ) (hj : j ≤ n) : (C j x).comp (Y ^ j) = D j :=
    LinearMap.comp_pow_eq_of_succ_comp_eq (fun j ↦ C j x) D Y (fun j ↦ B j x) rfl
      (fun i hi ↦ hC i (hi.trans_le hj) x hx) (fun i _ ↦ hD i)
  have hbound (j : ℕ) (hj : j ≤ n) :
      gauge j (D j v) ≤ p ^ (∑ i ∈ range j, r i) * gauge 0 v := by
    induction j with
    | zero => simpa [D] using h₀ x hx
    | succ j ih =>
      have hj' : j < n := Nat.lt_of_succ_le hj
      have hmem : D j v ∈ LinearMap.range (C j x) :=
        ⟨_, LinearMap.congr_fun (hCD j hj'.le) v⟩
      rw [hD, LinearMap.comp_apply, sum_range_succ]
      calc
        _ ≤ p ^ (r j) * gauge j (D j v) := hB j hj' x hx _ hmem
        _ ≤ p ^ (r j) * (p ^ (∑ i ∈ range j, r i) * gauge 0 v) := by
          gcongr
          exact ih hj'.le
        _ = (p ^ (∑ i ∈ range j, r i) * p ^ (r j)) * gauge 0 v := by ac_rfl
        _ ≤ _ := by
          gcongr
          exact_mod_cast Real.le_rpow_add p.coe_nonneg (∑ i ∈ range j, r i) (r j)
  have heval := LinearMap.congr_fun (hCD n le_rfl) v
  rw [LinearMap.comp_apply] at heval
  rw [heval]
  exact hbound n le_rfl

end TauCeti.ThetaLift
