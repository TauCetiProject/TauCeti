/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Cut-offs of flat functions are small in `C^r`

Let `u` be a `C^{r+1}` function whose derivatives of order at most `r` vanish at a point `y`, and
let `χ` be a `C^r` function supported in the closed unit ball. The localizations
`z ↦ χ (ε⁻¹ • (z - y)) • u z` of `u` to the balls `closedBall y ε` are small in `C^r`: their
derivatives of order `i ≤ r` are bounded by `C * M * ε ^ (r + 1 - i)` for `0 < ε ≤ 1`, where `M`
bounds `D^{r+1} u` near `y` and `C` depends only on `χ` and `r`
(`TauCeti.exists_norm_iteratedFDeriv_smul_le_mul`). The rescaled cut-off is supported in
`closedBall y ε` (`TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall`) and each of its
derivatives of order `l` costs `ε⁻ˡ`, while on `closedBall y ε` the derivative of order `j ≤ r` of
`u` is `O(ε ^ (r + 1 - j))`; the Leibniz rule balances these.

This is the estimate behind Peetre's theorem on local operators: an operator that sees only the
`C^r` size of its input near a point cannot see a function that is flat to order `r` there.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, §19.
-/

public section

open Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TauCeti

/-- Each derivative of order `l ≤ r` of a rescaled compactly supported `C^r` function costs a factor
`ε⁻ˡ`, uniformly in the centre and the scale. -/
private theorem exists_norm_iteratedFDeriv_comp_inv_smul_sub_le {χ : E → ℝ} {r : ℕ}
    (hχ : ContDiff ℝ r χ) (hχc : HasCompactSupport χ) :
    ∃ c, 0 ≤ c ∧ ∀ (y : E) (ε : ℝ), 0 < ε → ∀ l ≤ r, ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ χ (ε⁻¹ • (z - y))) z‖ ≤ ε⁻¹ ^ l * c := by
  choose! c hc using fun l (hl : l ≤ r) ↦
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast hl)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv l)
  have hc0 : ∀ l ∈ Finset.range (r + 1), 0 ≤ c l := fun l hl ↦
    (norm_nonneg _).trans (hc l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) 0)
  refine ⟨∑ l ∈ Finset.range (r + 1), c l, Finset.sum_nonneg hc0, fun y ε hε l hl z ↦ ?_⟩
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos hε l)]
  exact (pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le χ hε le_rfl y (hc l hl) z).trans
    (Finset.single_le_sum hc0 (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))

/-- Cut-offs of a function that is flat to order `r` at `y` are small in `C^r`. Let `χ` be a `C^r`
function supported in the closed unit ball. There is a constant `C`, depending only on `χ` and `r`,
such that if the derivatives of the `C^{r+1}` function `u` of order at most `r` vanish at `y` and
`‖D^{r+1} u‖ ≤ M` on the closed ball of radius `1` about `y`, then the derivatives of order `i ≤ r`
of `z ↦ χ (ε⁻¹ • (z - y)) • u z` are bounded by `C * M * ε ^ (r + 1 - i)` for `0 < ε ≤ 1`. -/
theorem exists_norm_iteratedFDeriv_smul_le_mul [FiniteDimensional ℝ E] {χ : E → ℝ} {r : ℕ}
    (hχ : ContDiff ℝ r χ) (hχs : tsupport χ ⊆ closedBall 0 1) :
    ∃ C, 0 ≤ C ∧ ∀ {u : E → F} {y : E} {M : ℝ}, ContDiff ℝ (r + 1 : ℕ) u →
      (∀ i ≤ r, iteratedFDeriv ℝ i u y = 0) →
      (∀ z ∈ closedBall y 1, ‖iteratedFDeriv ℝ (r + 1) u z‖ ≤ M) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i ≤ r, ∀ z,
        ‖iteratedFDeriv ℝ i (fun z ↦ χ (ε⁻¹ • (z - y)) • u z) z‖ ≤ C * M * ε ^ (r + 1 - i) := by
  obtain ⟨c', hc'0, hc'⟩ := exists_norm_iteratedFDeriv_comp_inv_smul_sub_le hχ
    ((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport χ) hχs)
  refine ⟨2 ^ r * c', by positivity, fun {u y M} hu hflat hM ε hε hε1 i hi z ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_closedBall_self zero_le_one))
  -- The bound `M` for `D^{r+1} u` near `y` gives `‖D^j u z‖ ≤ M * ‖z - y‖ ^ (r + 1 - j)`.
  have htaylor : ∀ j ≤ r, ∀ z ∈ closedBall y 1,
      ‖iteratedFDeriv ℝ j u z‖ ≤ M * ‖z - y‖ ^ (r + 1 - j) := by
    intro j hj z hz
    have h := norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero (k := r)
      (fun w _ ↦ hu.contDiffAt) (convex_closedBall y 1) (mem_closedBall_self zero_le_one) hM
      (Nat.sub_le r j) (fun i _ hi ↦ hflat i hi) hz
    rwa [Nat.sub_sub_self hj, hflat j hj, sub_zero, show r - j + 1 = r + 1 - j by omega] at h
  by_cases hz : z ∈ closedBall y ε
  swap
  · -- Away from `closedBall y ε` the function vanishes identically near `z`.
    have hsupp : z ∉ tsupport fun z ↦ χ (ε⁻¹ • (z - y)) • u z := fun hz' ↦
      hz (mul_one ε ▸ tsupport_comp_inv_smul_sub_subset_closedBall hχs hε y
        (tsupport_smul_subset_left _ u hz'))
    rw [Function.notMem_support.mp fun h ↦ hsupp (support_iteratedFDeriv_subset i h), norm_zero]
    positivity
  have hzy : ‖z - y‖ ≤ ε := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hz1 : z ∈ closedBall y 1 := closedBall_subset_closedBall hε1 hz
  refine (norm_iteratedFDeriv_smul_le (hχ.comp (by fun_prop)) (hu.of_le (by norm_cast; omega)) z
    (by exact_mod_cast hi)).trans ?_
  -- Each Leibniz term is at most `(i choose l) * c' * M * ε ^ (r + 1 - i)`.
  have hterm : ∀ l ∈ Finset.range (i + 1),
      (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fun z ↦ χ (ε⁻¹ • (z - y))) z‖ *
        ‖iteratedFDeriv ℝ (i - l) u z‖ ≤ (i.choose l : ℝ) * (c' * M * ε ^ (r + 1 - i)) := by
    intro l hl
    have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖iteratedFDeriv ℝ l (fun z ↦ χ (ε⁻¹ • (z - y))) z‖ * ‖iteratedFDeriv ℝ (i - l) u z‖
        ≤ (ε⁻¹ ^ l * c') * (M * ε ^ (r + 1 - (i - l))) := by
          gcongr
          · exact hc' y ε hε l (hli.trans hi) z
          · exact (htaylor (i - l) ((Nat.sub_le i l).trans hi) z hz1).trans (by gcongr)
      _ = c' * M * ε ^ (r + 1 - i) := by
          rw [show r + 1 - (i - l) = (r + 1 - i) + l by omega, pow_add, inv_pow]
          field_simp
  calc ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) *
        ‖iteratedFDeriv ℝ l (fun z ↦ χ (ε⁻¹ • (z - y))) z‖ * ‖iteratedFDeriv ℝ (i - l) u z‖
      ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (c' * M * ε ^ (r + 1 - i)) :=
        Finset.sum_le_sum hterm
    _ = 2 ^ i * (c' * M * ε ^ (r + 1 - i)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ r * c' * M * ε ^ (r + 1 - i) := by
        rw [mul_assoc, mul_assoc, mul_assoc]
        gcongr; norm_num

end TauCeti
