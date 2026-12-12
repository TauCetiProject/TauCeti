/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Conditional
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Scalar martingale transforms

For scalar multipliers `v` and a process `f` indexed by `ℕ`, the scalar transform is
`scalarTransform v f n = v₀ f₀ + ∑_{j < n} v_{j+1} (f_{j+1} - f_j)`.
For predictable multipliers this is the martingale transform. The initial value is included.
The transform agrees almost everywhere with the transform reconstructed from any later
terminal value of a martingale. Fixed-horizon bounds pass to conditional-expectation
martingales, and the `Lᵖ` distance between transforms is bounded by the distances of their
initial terms and transformed increments.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer (2016), Section 3.6, pp. 256–259.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E 𝕜 : Type*}

section ScalarTransform

variable [AddCommGroup E] [SMul 𝕜 E]

/-- The scalar transform of a process `f` by multipliers `v` at time `n`:
`v₀ f₀ + ∑_{j < n} v_{j+1} (f_{j+1} - f_j)`. For a predictable `v` this is the martingale
transform of `f` by `v`. -/
def scalarTransform (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  v 0 ω • f 0 ω + ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω)

theorem scalarTransform_apply (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    scalarTransform v f n ω =
      v 0 ω • f 0 ω + ∑ j ∈ Finset.range n, v (j + 1) ω • (f (j + 1) ω - f j ω) :=
  (rfl)

@[simp]
theorem scalarTransform_zero (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (ω : Ω) :
    scalarTransform v f 0 ω = v 0 ω • f 0 ω := by
  simp [scalarTransform_apply]

theorem scalarTransform_succ (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    scalarTransform v f (n + 1) ω =
      scalarTransform v f n ω + v (n + 1) ω • (f (n + 1) ω - f n ω) := by
  simp only [scalarTransform_apply, Finset.sum_range_succ, add_assoc]

/-- The scalar transform is the weighted sum of the differences, including the initial value. -/
theorem scalarTransform_eq_sum_jumpDiff (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    scalarTransform v f n ω = ∑ j ∈ Finset.range (n + 1), v j ω • jumpDiff f j ω := by
  rw [Finset.sum_range_succ', scalarTransform_apply, add_comm]
  simp only [jumpDiff_zero, jumpDiff_succ]

/-- The scalar transform at a later time adds the transformed increments in between. -/
theorem scalarTransform_eq_add_sum_Ico (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) {a b : ℕ} (hab : a ≤ b)
    (ω : Ω) :
    scalarTransform v f b ω =
      scalarTransform v f a ω + ∑ j ∈ Finset.Ico a b, v (j + 1) ω • (f (j + 1) ω - f j ω) := by
  simp only [scalarTransform_apply, add_assoc, Finset.sum_range_add_sum_Ico _ hab]

/-- The scalar transform commutes with precomposition by a map `e`. -/
theorem scalarTransform_comp_apply {Ω' : Type*} (v : ℕ → Ω → 𝕜) (f : ℕ → Ω → E) (e : Ω' → Ω)
    (n : ℕ) (x : Ω') :
    scalarTransform (fun j ↦ v j ∘ e) (fun j ↦ f j ∘ e) n x = scalarTransform v f n (e x) := by
  simp only [scalarTransform_apply, Function.comp_apply]

end ScalarTransform

/-- The scalar transform vanishes at a point where every level of the process vanishes. -/
theorem scalarTransform_apply_eq_zero [AddCommGroup E] [SMulZeroClass 𝕜 E] (v : ℕ → Ω → 𝕜)
    {f : ℕ → Ω → E} {ω : Ω} (hf : ∀ k, f k ω = 0) (n : ℕ) : scalarTransform v f n ω = 0 := by
  simp [scalarTransform_apply, hf]

section Lp

open scoped ENNReal

variable [NormedAddCommGroup E] [SMul 𝕜 E] {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}

/-- For `1 ≤ p`, the `Lᵖ` distance between two scalar transforms at time `n` is at most the
distance between their initial terms plus the distances between their transformed increments up
to time `n`. -/
theorem eLpNorm_scalarTransform_sub_le (hp : 1 ≤ p) (v w : ℕ → Ω → 𝕜) (f g : ℕ → Ω → E) (n : ℕ) :
    eLpNorm (scalarTransform v f n - scalarTransform w g n) p μ ≤
      eLpNorm (v 0 • f 0 - w 0 • g 0) p μ + ∑ j ∈ Finset.range n,
        eLpNorm (v (j + 1) • (f (j + 1) - f j) - w (j + 1) • (g (j + 1) - g j)) p μ := by
  induction n with
  | zero =>
    have h : scalarTransform v f 0 - scalarTransform w g 0 = v 0 • f 0 - w 0 • g 0 := by
      funext ω
      simp
    simp [h]
  | succ n ih =>
    have h : scalarTransform v f (n + 1) - scalarTransform w g (n + 1) =
        (scalarTransform v f n - scalarTransform w g n) +
          (v (n + 1) • (f (n + 1) - f n) - w (n + 1) • (g (n + 1) - g n)) := by
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', scalarTransform_succ]
      abel
    rw [h, Finset.sum_range_succ, ← add_assoc]
    exact (eLpNorm_add_le hp).trans (add_le_add_left ih _)

end Lp

/-- A martingale's scalar transform agrees almost everywhere with the transform reconstructed
from a terminal value at any later time. Coefficients need not be predictable. -/
theorem _root_.MeasureTheory.Martingale.ae_scalarTransform_condExp_eq
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SMul 𝕜 E]
    {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
    {f : ℕ → Ω → E} (hf : Martingale f F μ) (v : ℕ → Ω → 𝕜) {n N : ℕ} (hn : n ≤ N) :
    scalarTransform v (fun j ↦ μ[f N | F j]) n =ᵐ[μ] scalarTransform v f n := by
  filter_upwards [hf.ae_condDiff_eq_jumpDiff (n := N)] with x hx
  simp only [scalarTransform_eq_sum_jumpDiff]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← condDiff_eq_jumpDiff, hx j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hn)]

/-- A fixed-horizon scalar transform bound for all martingales gives the same bound for
conditional-expectation martingales. Coefficients need not be predictable. -/
theorem _root_.MeasureTheory.Filtration.eLpNorm_scalarTransform_condExp_le
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SMul 𝕜 E]
    {m : MeasurableSpace Ω} (F : Filtration ℕ m) (μ : Measure Ω)
    [SigmaFiniteFiltration μ F] {p : ℝ≥0∞} (hp : 1 ≤ p) (v : ℕ → Ω → 𝕜) (n : ℕ) {C : ℝ≥0}
    (h : ∀ f : ℕ → Ω → E, Martingale f F μ →
      eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ)
    (g : Ω → E) :
    eLpNorm (scalarTransform v (fun j ↦ μ[g | F j]) n) p μ ≤ C * eLpNorm g p μ := by
  refine (h _ (martingale_condExp g F μ)).trans ?_
  gcongr
  exact eLpNorm_condExp_le_eLpNorm g hp

end TauCeti
