/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.TVDScheme
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Discrete estimates for iterated conservative schemes

Bounds, uniform in the number `n` of time steps, for the iterates of a conservative update that is
monotone on the grid functions with values in `[m, M]` and whose flux is Lipschitz there: the
iterates keep their values in `[m, M]`, their grid variation is at most that of the initial data,
and one further step moves them in `ℓ¹` by at most a constant times that variation. All sums are
taken in `ℝ≥0∞`, and the initial data may have infinite variation.

## Main results

* `TauCeti.tsum_eNorm_numericalFlux_sub_le`: the sum of the flux differences across all cells is at
  most `K (p + q + 1)` times the grid variation, for a flux `K`-Lipschitz on the stencil values.
* `TauCeti.tsum_eNorm_conservativeUpdate_sub_self_le`: one step of the conservative update moves
  the data in `ℓ¹` by at most `‖μ‖ K (p + q + 1)` times their grid variation.
* `TauCeti.iterate_conservativeUpdate_bounds`: the three bounds for the iterates of a monotone
  scheme.
* `TauCeti.tsum_eNorm_iterate_conservativeUpdate_sub_le`: the `ℓ¹` distance of two time levels of
  a monotone scheme is at most `|μ| L (p + q + 1)` times the number of steps between them times
  the variation of the data.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem 3.8, p. 109.
-/

public section

open Set
open scoped ENNReal NNReal

namespace TauCeti

variable {p q : ℕ}

/-- If the flux `F` is `K`-Lipschitz, for the sup norm on the stencil, on the states in `s`, then
for grid functions `v` with values in `s` the flux differences across the cells have
`∑ⱼ ‖F_{j+1/2} - F_{j-1/2}‖ ≤ K (p + q + 1) ∑ⱼ ‖v (j + 1) - v j‖`. -/
theorem tsum_eNorm_numericalFlux_sub_le {E G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup G] {F : (Fin (p + q + 1) → E) → G} {s : Set E} {K : ℝ≥0}
    (hF : LipschitzOnWith K F (univ.pi fun _ ↦ s)) {v : ℤ → E} (hv : ∀ j, v j ∈ s) :
    ∑' j, ‖numericalFlux p q F v j - numericalFlux p q F v (j - 1)‖ₑ ≤
      K * (p + q + 1) * gridTV v := by
  -- Each flux difference is at most `K` times the sum of the `p + q + 1` jumps it involves.
  have hstep (j : ℤ) : ‖numericalFlux p q F v j - numericalFlux p q F v (j - 1)‖ₑ ≤
      K * ∑ i : Fin (p + q + 1), ‖v (j - 1 - p + i + 1) - v (j - 1 - p + i)‖ₑ := by
    rw [← eDist_eq_eNorm_sub, numericalFlux_def, numericalFlux_def]
    refine (hF (fun i _ ↦ hv _) fun i _ ↦ hv _).trans ?_
    gcongr
    refine edist_pi_le_iff.2 fun i ↦ ?_
    rw [eDist_eq_eNorm_sub, show j - p + (i : ℤ) = j - 1 - p + i + 1 by ring]
    exact Finset.single_le_sum_of_canonicallyOrdered
      (f := fun i : Fin (p + q + 1) ↦ ‖v (j - 1 - p + i + 1) - v (j - 1 - p + i)‖ₑ)
      (Finset.mem_univ i)
  -- Summed over the grid, each of the `p + q + 1` jumps contributes the whole variation.
  have hshift (i : Fin (p + q + 1)) :
      ∑' j : ℤ, ‖v (j - 1 - p + i + 1) - v (j - 1 - p + i)‖ₑ = gridTV v := by
    rw [gridTV_def, ← (Equiv.addRight (-1 - p + i : ℤ)).tsum_eq fun j ↦ ‖v (j + 1) - v j‖ₑ]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.coe_addRight]
    rw [show j + (-1 - p + i : ℤ) = j - 1 - p + i by ring]
  calc ∑' j, ‖numericalFlux p q F v j - numericalFlux p q F v (j - 1)‖ₑ
    _ ≤ ∑' j : ℤ, K * ∑ i : Fin (p + q + 1), ‖v (j - 1 - p + i + 1) - v (j - 1 - p + i)‖ₑ :=
      tsum_le_tsum hstep
    _ = K * (p + q + 1) * gridTV v := by
      rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
      simp [hshift, mul_assoc]

/-- One step of the conservative update with mesh ratio `μ` moves grid functions `v` with values
in `s` in `ℓ¹` by at most `‖μ‖ K (p + q + 1)` times their variation, if the flux is `K`-Lipschitz
on the states in `s` for the sup norm on the stencil. -/
theorem tsum_eNorm_conservativeUpdate_sub_self_le {R : Type*} [NonUnitalSeminormedRing R]
    {F : (Fin (p + q + 1) → R) → R} {s : Set R} {K : ℝ≥0}
    (hF : LipschitzOnWith K F (univ.pi fun _ ↦ s)) (μ : R) {v : ℤ → R} (hv : ∀ j, v j ∈ s) :
    ∑' j, ‖conservativeUpdate p q F μ v j - v j‖ₑ ≤ ‖μ‖ₑ * (K * (p + q + 1) * gridTV v) := by
  refine le_trans ?_ (mul_le_mul_right (tsum_eNorm_numericalFlux_sub_le hF hv) ‖μ‖ₑ)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  rw [conservativeUpdate_def, sub_sub_cancel_left, eNorm_neg]
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast nnNorm_mul_le _ _

/-- **Discrete estimates for monotone schemes.** Suppose that the conservative update is monotone
on the grid functions with values in `[m, M]`, and that its flux is `L`-Lipschitz on the stencil
values in `[m, M]` for the sup norm. Then every iterate of data `v` with values in `[m, M]` has
values in `[m, M]` and at most the variation of `v`, and one further step moves it in `ℓ¹` by at
most `|μ| L (p + q + 1)` times the variation of `v`. -/
theorem iterate_conservativeUpdate_bounds {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ m M : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (univ.pi fun _ ↦ Icc m M))
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) {v : ℤ → ℝ}
    (hv : ∀ j, v j ∈ Icc m M) (n : ℕ) :
    (∀ j, (conservativeUpdate p q F μ)^[n] v j ∈ Icc m M) ∧
      gridTV ((conservativeUpdate p q F μ)^[n] v) ≤ gridTV v ∧
      ∑' j, ‖(conservativeUpdate p q F μ)^[n + 1] v j - (conservativeUpdate p q F μ)^[n] v j‖ₑ ≤
        ENNReal.ofReal (|μ| * L * (p + q + 1)) * gridTV v := by
  have hmaps : MapsTo (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)
      (univ.pi fun _ ↦ Icc m M) := fun w hw j _ ↦
    conservativeUpdate_mem_Icc_of_monotoneOn hmono (fun i ↦ hw i (mem_univ i)) j
  have hmem (j : ℤ) : (conservativeUpdate p q F μ)^[n] v j ∈ Icc m M :=
    hmaps.iterate n (fun i _ ↦ hv i) j (mem_univ j)
  have hTVD : IsTVDOn (conservativeUpdate p q F μ) (Icc m M) :=
    isTVDOn_of_isL1ContractiveOn (conservativeUpdate_shift p q F μ)
      (isL1ContractiveOn_of_monotoneOn hF.locallyLipschitzOn hmono)
  have hTV := isTVDOn_iff.1 (hTVD.iterate hmaps n) v hv
  refine ⟨hmem, hTV, ?_⟩
  have hconst : ENNReal.ofReal (|μ| * L * (p + q + 1)) = ‖μ‖ₑ * (L * (p + q + 1)) := by
    rw [mul_assoc, ENNReal.ofReal_mul (abs_nonneg μ), ENNReal.ofReal_mul L.coe_nonneg,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_coe_nnreal]
    congr 2
    exact_mod_cast ENNReal.ofReal_natCast (p + q + 1)
  rw [Function.iterate_succ_apply', hconst, mul_assoc]
  refine (tsum_eNorm_conservativeUpdate_sub_self_le hF μ hmem).trans ?_
  gcongr

/-- **Time levels of a monotone scheme.** Suppose that the conservative update is monotone on the
grid functions with values in `[m, M]`, and that its flux is `L`-Lipschitz on the stencil values in
`[m, M]` for the sup norm. Then the time levels `n₁` and `n₂` of data `v` with values in `[m, M]`
differ in `ℓ¹` by at most `|n₁ - n₂| |μ| L (p + q + 1)` times the variation of `v`. -/
theorem tsum_eNorm_iterate_conservativeUpdate_sub_le
    {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ m M : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (univ.pi fun _ ↦ Icc m M))
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) {v : ℤ → ℝ}
    (hv : ∀ j, v j ∈ Icc m M) (n₁ n₂ : ℕ) :
    ∑' j, ‖(conservativeUpdate p q F μ)^[n₁] v j - (conservativeUpdate p q F μ)^[n₂] v j‖ₑ ≤
      ENNReal.ofReal (|(n₁ : ℝ) - n₂| * (|μ| * L * (p + q + 1))) * gridTV v := by
  wlog h : n₂ ≤ n₁ generalizing n₁ n₂
  · simpa only [abs_sub_comm, eNorm_sub_rev] using this n₂ n₁ (le_of_not_ge h)
  induction n₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : (0 : ℝ) ≤ n - n₂ := sub_nonneg.2 (Nat.cast_le.2 hn)
    have hC : 0 ≤ |μ| * L * (p + q + 1) := by positivity
    calc _ ≤ ∑' j, (‖(conservativeUpdate p q F μ)^[n + 1] v j -
              (conservativeUpdate p q F μ)^[n] v j‖ₑ +
            ‖(conservativeUpdate p q F μ)^[n] v j - (conservativeUpdate p q F μ)^[n₂] v j‖ₑ) :=
          tsum_le_tsum fun j ↦ eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
      _ ≤ ENNReal.ofReal (|μ| * L * (p + q + 1)) * gridTV v +
            ENNReal.ofReal (|(n : ℝ) - n₂| * (|μ| * L * (p + q + 1))) * gridTV v := by
          rw [tsum_add]
          exact add_le_add (iterate_conservativeUpdate_bounds hF hmono hv n).2.2 ih
      _ = _ := by
          have h1 : |((n + 1 : ℕ) : ℝ) - n₂| = n - n₂ + 1 := by
            rw [abs_of_nonneg (by push_cast; linarith)]
            push_cast
            ring
          rw [← add_mul, ← ENNReal.ofReal_add hC (by positivity), abs_of_nonneg hn', h1]
          congr 2
          ring

end TauCeti
