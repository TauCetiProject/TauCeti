/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Bump functions centred at a geometric sequence

This file provides smooth bump functions `ψⱼ : ℝ → [0, 1]`, `j ∈ ℕ`, with `ψⱼ (4⁻ʲ) = 1` and
pairwise disjoint supports shrinking to `0` (`TauCeti.geometricBump`). They are rescalings
`ψⱼ(s) = χ(4ʲ s - 1)` of one bump function `χ`. So `ψⱼ` and all its derivatives vanish where
`1 / 2 ≤ |4ʲ s - 1|`, in particular at `0`, and the `i`-th derivative of `ψⱼ` is bounded by
`(4ʲ)ⁱ C`, where `C` does not depend on `j`.

A series `∑ⱼ ψⱼ(s) • zⱼ` with these coefficients has at most one nonzero term at every `s`, the one
with index `TauCeti.geometricBumpIndex s`. It passes through `zⱼ` at the time `4⁻ʲ` and through `0`
at the time `0`, and it is as smooth at `0` as the decay of `zⱼ` allows. This is the interpolation
used in the special curve lemma of Kriegl and Michor.

## Main definitions

* `TauCeti.geometricBump`: the bump functions `ψⱼ`.
* `TauCeti.geometricBumpIndex`: the index of the only bump function that can be nonzero at a point.

## Main results

* `TauCeti.iteratedDeriv_geometricBump_eq_zero`, `TauCeti.eq_of_abs_four_pow_mul_sub_one_lt`: the
  supports of the bump functions, and their disjointness.
* `TauCeti.exists_eventually_forall_iteratedDeriv_geometricBump_eq_zero`: the supports shrink to
  `0`.
* `TauCeti.exists_abs_iteratedDeriv_geometricBump_le`: the bounds for the derivatives.

## References

* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys
  and Monographs 53, AMS, 1997, §2.8 (the special curve lemma).
-/

public section

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace TauCeti

/-- A smooth function on the line, equal to `1` at `0`, supported in `[-3/8, 3/8]`. -/
private def unitBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩

/-- The `j`-th bump function `s ↦ χ (4ʲ s - 1)`, with values in `[0, 1]`. It is equal to `1` at its
centre `4⁻ʲ` and vanishes where `1 / 2 ≤ |4ʲ s - 1|`. -/
def geometricBump (j : ℕ) (s : ℝ) : ℝ := unitBump (4 ^ j * s - 1)

theorem contDiff_geometricBump (j : ℕ) {n : ℕ∞} : ContDiff ℝ n (geometricBump j) :=
  unitBump.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem geometricBump_nonneg (j : ℕ) (s : ℝ) : 0 ≤ geometricBump j s := unitBump.nonneg

theorem geometricBump_le_one (j : ℕ) (s : ℝ) : geometricBump j s ≤ 1 := unitBump.le_one

/-- The `j`-th bump function is `1` at its centre `4⁻ʲ`. -/
@[simp]
theorem geometricBump_inv_four_pow_self (j : ℕ) : geometricBump j (4 ^ j)⁻¹ = 1 := by
  rw [geometricBump, mul_inv_cancel₀ (by positivity), sub_self]
  exact unitBump.one_of_mem_closedBall (Metric.mem_closedBall_self unitBump.rIn_pos.le)

private theorem iteratedDeriv_geometricBump (i j : ℕ) (s : ℝ) :
    iteratedDeriv i (geometricBump j) s =
      (4 ^ j) ^ i * iteratedDeriv i unitBump (4 ^ j * s - 1) := by
  have h : ContDiff ℝ i fun s : ℝ ↦ unitBump (s - 1) :=
    unitBump.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [funext (geometricBump.eq_1 j), iteratedDeriv_comp_const_mul h ((4 : ℝ) ^ j),
    iteratedDeriv_comp_sub_const]

/-- The `j`-th bump function and its derivatives vanish where `1 / 2 ≤ |4ʲ s - 1|`. -/
theorem iteratedDeriv_geometricBump_eq_zero (i : ℕ) {j : ℕ} {s : ℝ} (h : 1 / 2 ≤ |4 ^ j * s - 1|) :
    iteratedDeriv i (geometricBump j) s = 0 := by
  have hz : (unitBump : ℝ → ℝ) =ᶠ[𝓝 (4 ^ j * s - 1)] fun _ ↦ 0 := by
    refine (isOpen_lt (continuous_const (y := (3 / 8 : ℝ))) continuous_abs).eventually_mem
      (lt_of_lt_of_le (by norm_num) h) |>.mono fun x hx ↦ unitBump.zero_of_le_dist ?_
    rw [Real.dist_0_eq_abs]
    exact le_of_lt hx
  rw [iteratedDeriv_geometricBump, hz.iteratedDeriv_eq, iteratedDeriv_const]
  simp

/-- The `j`-th bump function vanishes where `1 / 2 ≤ |4ʲ s - 1|`. -/
theorem geometricBump_eq_zero {j : ℕ} {s : ℝ} (h : 1 / 2 ≤ |4 ^ j * s - 1|) :
    geometricBump j s = 0 := by
  simpa using iteratedDeriv_geometricBump_eq_zero 0 h

@[simp]
theorem geometricBump_zero (j : ℕ) : geometricBump j 0 = 0 :=
  geometricBump_eq_zero (by norm_num)

/-- The supports of the bump functions shrink to `0`: near a point `t ≠ 0`, all but finitely many
of the bump functions vanish together with all their derivatives. -/
theorem exists_eventually_forall_iteratedDeriv_geometricBump_eq_zero {t : ℝ} (ht : t ≠ 0) :
    ∃ N : ℕ, ∀ᶠ s in 𝓝 t, ∀ j, N ≤ j → ∀ i, iteratedDeriv i (geometricBump j) s = 0 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (3 / |t|) (by norm_num : (1 : ℝ) < 4)
  have ht' : 0 < |t| := abs_pos.2 ht
  refine ⟨N, ((isOpen_lt continuous_const continuous_abs).eventually_mem
    (half_lt_self ht')).mono fun s hs j hj i ↦ iteratedDeriv_geometricBump_eq_zero i ?_⟩
  have h₁ : (3 : ℝ) < 4 ^ j * |t| := (div_lt_iff₀ ht').1 <|
    hN.trans_le (pow_le_pow_right₀ (by norm_num) hj)
  have h₂ : (4 : ℝ) ^ j * (|t| / 2) ≤ 4 ^ j * |s| := by gcongr; exact le_of_lt hs
  have h₃ := abs_sub_abs_le_abs_sub ((4 : ℝ) ^ j * s) 1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ j), abs_one] at h₃
  linarith

/-- The `i`-th derivative of the `j`-th bump function is bounded by `(4ʲ)ⁱ C`, where `C` does not
depend on `j`. -/
theorem exists_abs_iteratedDeriv_geometricBump_le (i : ℕ) :
    ∃ C, ∀ j s, |iteratedDeriv i (geometricBump j) s| ≤ (4 ^ j) ^ i * C := by
  obtain ⟨C, hC⟩ := ((unitBump.contDiff (n := ⊤)).continuous_iteratedFDeriv (m := i)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (unitBump.hasCompactSupport.iteratedFDeriv i)
  refine ⟨C, fun j s ↦ ?_⟩
  rw [iteratedDeriv_geometricBump, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC _

/-- The sets `|4ʲ s - 1| < 1 / 2`, which contain the supports of the bump functions, are pairwise
disjoint. -/
theorem eq_of_abs_four_pow_mul_sub_one_lt {j k : ℕ} {s : ℝ} (hj : |4 ^ j * s - 1| < 1 / 2)
    (hk : |4 ^ k * s - 1| < 1 / 2) : j = k := by
  wlog h : j < k generalizing j k
  · rcases not_lt.1 h |>.lt_or_eq with h' | h'
    · exact (this hk hj h').symm
    · exact h'.symm
  have hj := (abs_lt.1 hj).1
  have hk := (abs_lt.1 hk).2
  have hs : 0 < s := by
    by_contra! hs
    have : (4 : ℝ) ^ j * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
    linarith
  have : (4 : ℝ) ^ (j + 1) * s ≤ 4 ^ k * s := by gcongr <;> [norm_num; exact h]
  rw [pow_succ] at this
  linarith

/-- An index `j` with `|4ʲ s - 1| < 1 / 2`, if there is one, and `0` otherwise. No other bump
function than the one with this index can be nonzero at `s`. -/
def geometricBumpIndex (s : ℝ) : ℕ :=
  open scoped Classical in if h : ∃ j : ℕ, |4 ^ j * s - 1| < 1 / 2 then h.choose else 0

theorem geometricBumpIndex_eq {j : ℕ} {s : ℝ} (h : |4 ^ j * s - 1| < 1 / 2) :
    geometricBumpIndex s = j := by
  have h' : ∃ j : ℕ, |4 ^ j * s - 1| < 1 / 2 := ⟨j, h⟩
  rw [geometricBumpIndex, dite_eq_left h']
  exact eq_of_abs_four_pow_mul_sub_one_lt h'.choose_spec h

@[simp]
theorem geometricBumpIndex_inv_four_pow (j : ℕ) : geometricBumpIndex (4 ^ j)⁻¹ = j :=
  geometricBumpIndex_eq (by rw [mul_inv_cancel₀ (by positivity)]; norm_num)

/-- At every point `s`, only the bump function with index `geometricBumpIndex s` and its derivatives
can be nonzero. -/
theorem iteratedDeriv_geometricBump_eq_zero_of_ne (i : ℕ) {j : ℕ} {s : ℝ}
    (h : j ≠ geometricBumpIndex s) : iteratedDeriv i (geometricBump j) s = 0 :=
  iteratedDeriv_geometricBump_eq_zero i (not_lt.1 fun h' ↦ h (geometricBumpIndex_eq h').symm)

/-- At every point `s`, only the bump function with index `geometricBumpIndex s` can be nonzero. -/
theorem geometricBump_eq_zero_of_ne {j : ℕ} {s : ℝ} (h : j ≠ geometricBumpIndex s) :
    geometricBump j s = 0 := by
  simpa using iteratedDeriv_geometricBump_eq_zero_of_ne 0 h

end TauCeti
