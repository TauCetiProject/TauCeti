/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Truncated Neumann series of a perturbed operator

Let `D` solve the linear fixed-point equation `D = B' + A' ∘ D`, so that formally
`D = (∑ i, A' ^ i) ∘ B'`. The truncated Neumann series `(∑_{i<n} A ^ i) ∘ B` of nearby
operators `A`, `B` approximates `D`, and
`ContinuousLinearMap.norm_geom_sum_comp_sub_le` bounds the error by
`q ^ n ‖D‖ + (‖B - B'‖ + ‖A - A'‖ ‖D‖) ∑_{i<n} q ^ i` whenever `‖A‖ ≤ q`.

The first term bounds the propagated initial error `‖A ^ n ∘ D‖` and decays geometrically when
`q < 1`; in the unperturbed case `A = A'`, `B = B'` it is a bound on the truncation error of
the series. The second is the accumulated effect of the perturbation, which stays bounded by
`(‖B - B'‖ + ‖A - A'‖ ‖D‖) / (1 - q)`. Neither completeness nor invertibility of `1 - A'` is
used: the equation for `D` replaces them.

The estimate is the operator form of the error analysis of the truncated Neumann
approximation of a hypergradient at an approximate fixed point, where `A'` and `B'` are the
partial derivatives of the fixed-point map at the exact solution and `A`, `B` those at an
approximate one: Grazzi, Franceschi, Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218),
Theorem 2.4 and Lemma A.1 (i).
-/

public section

open Finset

namespace ContinuousLinearMap

variable {𝕜 P X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup P] [NormedSpace 𝕜 P]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Truncated Neumann series of a perturbed operator.** If `D = B' + A' ∘ D` and `‖A‖ ≤ q`,
then the `n`-term Neumann approximation `(∑_{i<n} A ^ i) ∘ B` is within
`q ^ n ‖D‖ + (‖B - B'‖ + ‖A - A'‖ ‖D‖) ∑_{i<n} q ^ i` of `D`.
The first term bounds the propagated initial error `‖A ^ n ∘ D‖`. For `A = A'` and `B = B'`
only it remains, as a bound on the truncation error. -/
theorem norm_geom_sum_comp_sub_le (A : X →L[𝕜] X) {A' : X →L[𝕜] X} {B B' D : P →L[𝕜] X} {q : ℝ}
    (hA : ‖A‖ ≤ q) (hD : D = B' + A' ∘L D) (n : ℕ) :
    ‖(∑ i ∈ range n, A ^ i) ∘L B - D‖ ≤
      q ^ n * ‖D‖ + (‖B - B'‖ + ‖A - A'‖ * ‖D‖) * ∑ i ∈ range n, q ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    set c := ‖B - B'‖ + ‖A - A'‖ * ‖D‖
    have hq : 0 ≤ q := (norm_nonneg A).trans hA
    -- One more term is one more step `u ↦ A ∘ u + B`, which `D` solves up to the perturbation.
    have hstep : (∑ i ∈ range (n + 1), A ^ i) ∘L B - D =
        A ∘L ((∑ i ∈ range n, A ^ i) ∘L B - D) + ((A - A') ∘L D + (B - B')) := by
      conv_lhs => rw [geom_sum_succ, hD]
      simp only [add_comp, mul_def, comp_assoc, one_def, id_comp, comp_sub, sub_comp]
      abel
    have hpert : ‖(A - A') ∘L D + (B - B')‖ ≤ c :=
      (norm_add_le _ _).trans <| by
        grw [opNorm_comp_le]
        exact (add_comm _ _).le
    calc ‖(∑ i ∈ range (n + 1), A ^ i) ∘L B - D‖
        ≤ q * ‖(∑ i ∈ range n, A ^ i) ∘L B - D‖ + c := by
          rw [hstep]
          exact (norm_add_le _ _).trans <| add_le_add
            ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hpert
      _ ≤ q * (q ^ n * ‖D‖ + c * ∑ i ∈ range n, q ^ i) + c := by gcongr
      _ = q ^ (n + 1) * ‖D‖ + c * ∑ i ∈ range (n + 1), q ^ i := by
          rw [geom_sum_succ]
          ring

end ContinuousLinearMap
