/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import TauCeti.Analysis.Fourier.Aliasing
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.Basic

/-!
# The periodic trapezoidal rule

The periodic trapezoidal rule with `N` nodes on `[0, 2π]` is `(2π / N) ∑_{j < N} f(2πj / N)`.
It samples a function on `ℝ` at the left endpoints of the `N` equal panels, so the values may
lie in any real vector space. For a real function with equal values at `0` and `2π` it is the
composite trapezoidal rule.

## Main results

* `TauCeti.periodicTrapezoid` is linear in the integrand and integrates constants exactly
  for `N ≥ 1`. It commutes with real-linear maps (`LinearMap.periodicTrapezoid_comp_comm`).
* `TauCeti.periodicTrapezoid_eq_trapezoidal_integral` identifies it with
  `trapezoidal_integral` when the two endpoint values agree.
* `TauCeti.periodicTrapezoid_eq_two_pi_mul_sampleDFT` identifies it, for complex values and
  `N ≥ 1`, with `2π` times the trapezoidal value of the zeroth Fourier coefficient.
* `TauCeti.periodicTrapezoid_cos_natCast_mul` gives `2π` for `cos (N x)` with `N ≥ 1` nodes,
  although the integral of `cos (N x)` over `[0, 2π]` is zero.
-/

public section

open Real

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The `N`-node periodic trapezoidal rule on `[0, 2π]`. It omits the right endpoint
and gives zero for `N = 0`. -/
noncomputable def periodicTrapezoid (f : ℝ → E) (N : ℕ) : E :=
  (2 * π / N : ℝ) • ∑ j ∈ Finset.range N, f (2 * π * j / N)

/-- The periodic trapezoidal rule as a sum over its nodes. -/
theorem periodicTrapezoid_def (f : ℝ → E) (N : ℕ) :
    periodicTrapezoid f N = (2 * π / N : ℝ) • ∑ j ∈ Finset.range N, f (2 * π * j / N) := (rfl)

/-- Integrands that agree at the `N` nodes give the same periodic trapezoidal rule. -/
theorem periodicTrapezoid_congr {f g : ℝ → E} {N : ℕ}
    (h : ∀ j < N, f (2 * π * j / N) = g (2 * π * j / N)) :
    periodicTrapezoid f N = periodicTrapezoid g N := by
  rw [periodicTrapezoid_def, periodicTrapezoid_def]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_range.mp hj))

/-- The rule with no nodes vanishes. -/
@[simp] theorem periodicTrapezoid_zero (f : ℝ → E) : periodicTrapezoid f 0 = 0 := by
  simp [periodicTrapezoid_def]

/-- For `N ≥ 1`, the periodic trapezoidal rule for a constant `c` equals `2π c`. -/
@[simp] theorem periodicTrapezoid_const (c : E) {N : ℕ} (hN : 0 < N) :
    periodicTrapezoid (fun _ ↦ c) N = (2 * π) • c := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [periodicTrapezoid_def, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, div_mul_cancel₀ _ hn]

/-- The one-node periodic trapezoidal rule equals `2π f(0)`. -/
@[simp] theorem periodicTrapezoid_one (f : ℝ → E) : periodicTrapezoid f 1 = (2 * π) • f 0 := by
  refine (periodicTrapezoid_congr (g := fun _ ↦ f 0) ?_).trans
    (periodicTrapezoid_const _ zero_lt_one)
  simp

/-- Real-linear maps commute with the rule. For the inclusion `ℝ → ℂ`, use
`Complex.ofRealCLM.toLinearMap.periodicTrapezoid_comp_comm g N`. -/
theorem _root_.LinearMap.periodicTrapezoid_comp_comm {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (f : ℝ → E) (N : ℕ) :
    periodicTrapezoid (fun x ↦ L (f x)) N = L (periodicTrapezoid f N) := by
  simp only [periodicTrapezoid_def, map_smul, map_sum]

/-- The periodic trapezoidal rule vanishes on the zero function for any node count. -/
@[simp] theorem periodicTrapezoid_fun_zero (N : ℕ) :
    periodicTrapezoid (fun _ ↦ (0 : E)) N = 0 := by
  simp [periodicTrapezoid_def]

/-- The periodic trapezoidal rule applied to the zero map is zero. -/
@[simp] theorem periodicTrapezoid_zero_fun (N : ℕ) : periodicTrapezoid (0 : ℝ → E) N = 0 := by
  rw [Pi.zero_def, periodicTrapezoid_fun_zero]

/-- The periodic trapezoidal rule is additive in the integrand. -/
theorem periodicTrapezoid_add (f g : ℝ → E) (N : ℕ) :
    periodicTrapezoid (fun x ↦ f x + g x) N = periodicTrapezoid f N + periodicTrapezoid g N := by
  simp only [periodicTrapezoid_def, Finset.sum_add_distrib, smul_add]

/-- The periodic trapezoidal rule of a difference is the difference of the rules. -/
theorem periodicTrapezoid_sub (f g : ℝ → E) (N : ℕ) :
    periodicTrapezoid (fun x ↦ f x - g x) N = periodicTrapezoid f N - periodicTrapezoid g N := by
  simp only [periodicTrapezoid_def, Finset.sum_sub_distrib, smul_sub]

/-- For a real function with equal endpoint values on `[0, 2π]`, the periodic rule equals
the composite trapezoidal rule with the same number of panels. -/
theorem periodicTrapezoid_eq_trapezoidal_integral {g : ℝ → ℝ} (hg : g 0 = g (2 * π)) (N : ℕ) :
    periodicTrapezoid g N = trapezoidal_integral g N 0 (2 * π) := by
  cases N with
  | zero => simp
  | succ n =>
    rw [periodicTrapezoid_def, Finset.sum_range_succ', trapezoidal_integral]
    simp [← hg, add_self_div_two, mul_comm (2 * π), add_comm]

/-- For `N ≥ 1`, the periodic trapezoidal rule is `2π` times the trapezoidal value
`sampleDFT N f 0` of the zeroth Fourier coefficient. -/
theorem periodicTrapezoid_eq_two_pi_mul_sampleDFT (f : ℝ → ℂ) (N : ℕ) [NeZero N] :
    periodicTrapezoid f N = 2 * π * sampleDFT N f 0 := by
  rw [periodicTrapezoid_def, sampleDFT_def, ZMod.dft_apply]
  simp only [Int.cast_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rw [ZMod.sum_val_eq_sum_range fun i ↦ f (2 * π * i / N), Complex.real_smul]
  push_cast
  ring

/-- For `N ≥ 1`, the `N`-node periodic trapezoidal rule for `cos (N x)` equals `2π`,
since every node is a maximum on the real axis. -/
theorem periodicTrapezoid_cos_natCast_mul {N : ℕ} (hN : 0 < N) :
    periodicTrapezoid (fun x : ℝ ↦ Complex.cos (N * x)) N = 2 * π := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine (periodicTrapezoid_congr (g := fun _ ↦ (1 : ℂ)) ?_).trans ?_
  · intro j _
    rw [show (N : ℂ) * ((2 * π * j / N : ℝ) : ℂ) = j * (2 * π) by push_cast; field_simp,
      Complex.cos_nat_mul_two_pi]
  · simp [periodicTrapezoid_const _ hN, Complex.real_smul]

end TauCeti
