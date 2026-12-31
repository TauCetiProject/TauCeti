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

Let `u` be a `C^{r+1}` function whose derivatives of order at most `r` vanish on a set `A`, and let
`ε > 0`. Let `χ` be a `C^r` function supported within distance `ε` of `A`, each of whose
derivatives of order `l ≤ r` is `O(ε⁻ˡ)`. Then `χ • u` is small in `C^r`: its derivatives of order
`i ≤ r` are `O(ε ^ (r + 1 - i))`
(`TauCeti.norm_iteratedFDeriv_smul_le_of_iteratedFDeriv_eq_zero`). Indeed the derivative of order
`j ≤ r` of `u` is `O(ε ^ (r + 1 - j))` on the support of `χ`, and the Leibniz rule balances the two
bounds.

When `A` is a point `y`, the cut-offs `z ↦ χ (ε⁻¹ • (z - y))` of one function `χ` supported in the
closed unit ball satisfy these hypotheses with a constant that depends only on `χ` and `r`
(`TauCeti.exists_norm_iteratedFDeriv_smul_le_mul`): the rescaled cut-off is supported in
`closedBall y ε` (`TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall`).

The estimate for a point is behind Peetre's theorem on local operators: an operator that sees only
the `C^r` size of its input near a point cannot see a function that is flat to order `r` there. The
estimate for a set shows in the same way that a distribution kills the test functions flat along its
support.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, §19.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 2.3.
-/

public section

open Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TauCeti

/-- **Cut-offs of a function that is flat to order `r` on a set are small in `C^r`.** Let `u` be a
`C^{r+1}` function whose derivatives of order at most `r` vanish on `A`, with `‖D^{r+1} u‖ ≤ M` on
the closed balls of radius `ε ≥ 0` about the points of `A`, and let `χ` be a `C^r` function
supported within distance `ε` of `A` whose derivatives of order `l ≤ r` are bounded by
`ε⁻¹ ^ l * c`. Then the derivatives of `χ • u` of order `i ≤ r` are bounded by
`2 ^ r * c * |M| * ε ^ (r + 1 - i)`. -/
theorem norm_iteratedFDeriv_smul_le_of_iteratedFDeriv_eq_zero {χ : E → ℝ} {u : E → F}
    {A : Set E} {r : ℕ} {ε c M : ℝ} (hε : 0 ≤ ε) (hχ : ContDiff ℝ r χ)
    (hχs : ∀ z ∈ tsupport χ, ∃ y ∈ A, dist z y ≤ ε)
    (hχc : ∀ l ≤ r, ∀ z, ‖iteratedFDeriv ℝ l χ z‖ ≤ ε⁻¹ ^ l * c)
    (hu : ContDiff ℝ (r + 1 : ℕ) u) (hflat : ∀ y ∈ A, ∀ i ≤ r, iteratedFDeriv ℝ i u y = 0)
    (hM : ∀ y ∈ A, ∀ z ∈ closedBall y ε, ‖iteratedFDeriv ℝ (r + 1) u z‖ ≤ M) {i : ℕ} (hi : i ≤ r)
    (z : E) :
    ‖iteratedFDeriv ℝ i (fun z ↦ χ z • u z) z‖ ≤ 2 ^ r * c * |M| * ε ^ (r + 1 - i) := by
  have hc0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (hχc 0 r.zero_le z)
  by_cases hz : z ∈ tsupport χ
  swap
  · -- Off the support of `χ` the product vanishes identically near `z`.
    have hsupp : z ∉ tsupport fun z ↦ χ z • u z := fun h ↦ hz (tsupport_smul_subset_left _ u h)
    rw [Function.notMem_support.mp fun h ↦ hsupp (support_iteratedFDeriv_subset i h), norm_zero]
    positivity
  obtain ⟨y, hyA, hzy⟩ := hχs z hz
  have hzB : z ∈ closedBall y ε := hzy
  rw [dist_eq_norm] at hzy
  -- The bound `M` for `D^{r+1} u` near `y` gives `‖D^j u z‖ ≤ M * ‖z - y‖ ^ (r + 1 - j)`.
  have htaylor : ∀ j ≤ r, ‖iteratedFDeriv ℝ j u z‖ ≤ M * ‖z - y‖ ^ (r + 1 - j) := by
    intro j hj
    have h := norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero (k := r)
      (fun w _ ↦ hu.contDiffAt) (convex_closedBall y ε) (mem_closedBall_self hε) (hM y hyA)
      (Nat.sub_le r j) (fun i _ hi ↦ hflat y hyA i hi) hzB
    rwa [Nat.sub_sub_self hj, hflat y hyA j hj, sub_zero, show r - j + 1 = r + 1 - j by omega] at h
  refine (norm_iteratedFDeriv_smul_le hχ (hu.of_le (by norm_cast; omega)) z
    (by exact_mod_cast hi)).trans ?_
  -- Each Leibniz term is at most `(i choose l) * c * M * ε ^ (r + 1 - i)`.
  have hterm : ∀ l ∈ Finset.range (i + 1),
      (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l χ z‖ * ‖iteratedFDeriv ℝ (i - l) u z‖ ≤
        (i.choose l : ℝ) * (c * |M| * ε ^ (r + 1 - i)) := by
    intro l hl
    have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖iteratedFDeriv ℝ l χ z‖ * ‖iteratedFDeriv ℝ (i - l) u z‖
        ≤ (ε⁻¹ ^ l * c) * (|M| * ε ^ (r + 1 - (i - l))) := by
          gcongr
          · exact hχc l (hli.trans hi) z
          · refine (htaylor (i - l) ((Nat.sub_le i l).trans hi)).trans ?_
            gcongr
            exact le_abs_self M
      _ ≤ c * |M| * ε ^ (r + 1 - i) := by
          rcases hε.eq_or_lt with rfl | hε
          · rw [zero_pow (show r + 1 - (i - l) ≠ 0 by omega), mul_zero, mul_zero]
            positivity
          · rw [show r + 1 - (i - l) = (r + 1 - i) + l by omega, pow_add, inv_pow]
            exact le_of_eq (by field_simp)
  calc _ ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (c * |M| * ε ^ (r + 1 - i)) :=
        Finset.sum_le_sum hterm
    _ = 2 ^ i * (c * |M| * ε ^ (r + 1 - i)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ r * c * |M| * ε ^ (r + 1 - i) := by
        rw [mul_assoc, mul_assoc, mul_assoc]
        gcongr; norm_num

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
  obtain ⟨c, hc0, hc⟩ := exists_norm_iteratedFDeriv_comp_inv_smul_sub_le hχ
    ((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport χ) hχs)
  refine ⟨2 ^ r * c, by positivity, fun {u y M} hu hflat hM ε hε hε1 i hi z ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_closedBall_self zero_le_one))
  have h := norm_iteratedFDeriv_smul_le_of_iteratedFDeriv_eq_zero (A := {y}) hε.le
    (hχ.comp (g := χ) (f := fun z ↦ ε⁻¹ • (z - y)) (by fun_prop))
    (fun w hw ↦ ⟨y, rfl, by
      simpa using tsupport_comp_inv_smul_sub_subset_closedBall hχs hε y hw⟩)
    (hc y ε hε) hu (by simpa using hflat)
    (by simpa using fun z hz ↦ hM z (closedBall_subset_closedBall hε1 hz)) hi z
  rwa [abs_of_nonneg hM0] at h

end TauCeti
