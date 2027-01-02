/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.CycleGroup.CuspStabilizer

/-!
# Centres of half-turns in a cycle group

For a list `n` with all digits at least two, a half-turn lies in the cycle group `Γ(n)` if and
only if its centre is one of the cycle centres `N_k + j m` of the cycle group. The backward
implication is `TauCeti.ModularGroup.halfTurn_mem_cycleGroup_of_mem_cycleCenters`; this file
proves the forward implication.

The proof uses the reduced half-turn word of an element of `Γ(n)`. If `halfTurn c` is such a
word with a nonempty half-turn part, the ping-pong estimate
`normSq_sub_prod_halfTurn_smul_lt_one` places the image of `c + 2i` in the unit disc at the first
centre `a`, while the action of `halfTurn c` followed by a period translation places it at
`c - K + i/2`. Since `c - K - a` is an integer, it must vanish, so `c = a + K` lies in
`cycleCenters n`. If the half-turn part is empty, `halfTurn c` would be a translation, which is
impossible.

## Main results

* `TauCeti.ModularGroup.mem_cycleCenters_of_halfTurn_mem`: for digits at least two, every
  half-turn in `Γ(n)` has a centre in `cycleCenters n`.
* `TauCeti.ModularGroup.halfTurn_mem_cycleGroup_iff`: the centre of a half-turn lies in
  `cycleCenters n` iff the half-turn lies in `cycleGroup n`.
-/

public section

open scoped MatrixGroups
open _root_.ModularGroup UpperHalfPlane
open _root_.UpperHalfPlane (I)

namespace TauCeti.ModularGroup

/-- Two half-turns about the same integer centre have the same action at `c + 2i`, namely
`c + i/2`. -/
private theorem halfTurn_smul_add_two_I (c : ℤ) :
    ((halfTurn c • (⟨(c : ℂ) + 2 * Complex.I, by simp [Complex.add_im, Complex.mul_im]⟩ :
      ℍ) : ℍ) : ℂ) = (c : ℂ) + (1 / 2 : ℝ) * Complex.I := by
  rw [coe_halfTurn_smul]
  have hzC : ((⟨(c : ℂ) + 2 * Complex.I,
      by simp [Complex.add_im, Complex.mul_im]⟩ : ℍ) : ℂ) =
      (c : ℂ) + 2 * Complex.I := rfl
  rw [hzC]
  have hsub : (c : ℂ) + 2 * Complex.I - (c : ℂ) = 2 * Complex.I := by ring
  rw [hsub]
  have hinv : (1 : ℂ) / (2 * Complex.I) = -((1 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [hinv]
  push_cast
  ring

/-- A half-turn is never a translation. -/
private theorem halfTurn_ne_T_zpow (c K : ℤ) :
    halfTurn c ≠ (T : PSL(2, ℤ)) ^ K := by
  intro h
  have h' := congrArg (fun g : PSL(2, ℤ) ↦ g • ((c : ℝ) +ᵥ I)) h
  simp only [halfTurn_smul_vadd_I, coe_T_zpow_smul] at h'
  have hre := congrArg (fun z : ℍ ↦ z.re) h'
  simp only [vadd_re] at hre
  have hK_real : (K : ℝ) = 0 := by linarith
  have hK : K = 0 := by exact_mod_cast hK_real
  rw [hK, zpow_zero] at h
  exact halfTurn_ne_one c h

/-- If a half-turn equals a translation times a product of half-turns about the cycle centres
`a :: rest` with adjacent distinct entries, then its centre is `a + K`. -/
private theorem eq_add_of_halfTurn_eq_mul {n : List ℕ} (hdigits : ∀ d ∈ n, 2 ≤ d)
    {c a : ℤ} {rest : List ℤ} {K : ℤ}
    (hmem : ∀ x ∈ a :: rest, x ∈ cycleCenters n)
    (hl : (a :: rest).IsChain (· ≠ ·))
    (hg : halfTurn c = (T : PSL(2, ℤ)) ^ K * ((a :: rest).map halfTurn).prod) :
    c = a + K := by
  let z : ℍ := ⟨(c : ℂ) + 2 * Complex.I, by simp [Complex.add_im, Complex.mul_im]⟩
  have hz_im : z.im = 2 := by simp [z, Complex.add_im, Complex.mul_im]
  have hz_one : (1 : ℝ) < z.im := by norm_num [hz_im]
  let P : PSL(2, ℤ) := ((a :: rest).map halfTurn).prod
  have hPz_lt := normSq_sub_prod_halfTurn_smul_lt_one hdigits hz_one a rest hmem hl
  have hhalfC : ((halfTurn c • z : ℍ) : ℂ) = (c : ℂ) + (1 / 2 : ℝ) * Complex.I := by
    simpa only [z] using halfTurn_smul_add_two_I c
  have hact : ((K : ℝ) +ᵥ (P • z) : ℍ) = halfTurn c • z := by
    have h := congrArg (fun g : PSL(2, ℤ) ↦ g • z) hg
    simpa only [mul_smul, coe_T_zpow_smul] using h.symm
  have hPzC : ((P • z : ℍ) : ℂ) = ((c - K : ℤ) : ℂ) + (1 / 2 : ℝ) * Complex.I := by
    have h := congrArg (fun w : ℍ ↦ (w : ℂ)) hact
    simp only [coe_vadd, hhalfC] at h
    push_cast at h ⊢
    linear_combination h
  have hdist : Complex.normSq (((P • z : ℍ) : ℂ) - (a : ℂ)) < 1 := by
    simpa only [P] using hPz_lt
  have hdiff : ((P • z : ℍ) : ℂ) - (a : ℂ) =
      ((c - K - a : ℤ) : ℂ) + (1 / 2 : ℝ) * Complex.I := by
    rw [hPzC]
    push_cast
    ring
  rw [hdiff] at hdist
  have hsq : (((c - K - a : ℤ) : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2 < 1 := by
    have h := hdist
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im] at h
    norm_num at h ⊢
    nlinarith
  have hx_lt : (((c - K - a : ℤ) : ℝ)) ^ 2 < 1 := by nlinarith
  have hx_abs : |((c - K - a : ℤ) : ℝ)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    exact hx_lt
  have hx_abs_int : |c - K - a| < 1 := by exact_mod_cast hx_abs
  have hx0 : c - K - a = 0 := by
    have := abs_lt.mp hx_abs_int
    omega
  omega

/-- Adding an integer multiple of the digit sum to a cycle centre gives a cycle centre. -/
private theorem add_mul_sum_mem_cycleCenters {n : List ℕ} {m : ℤ} {a : ℤ}
    (ha : a ∈ cycleCenters n) : a + m * (n.sum : ℤ) ∈ cycleCenters n := by
  obtain ⟨k, hk, j, rfl⟩ := mem_cycleCenters_iff.mp ha
  refine mem_cycleCenters_iff.mpr ⟨k, hk, j + m, ?_⟩
  push_cast
  ring

/-- For a list with all digits at least two, every half-turn in `cycleGroup n` is centred at a
cycle centre `N_k + j m`. -/
theorem mem_cycleCenters_of_halfTurn_mem {n : List ℕ} (hdigits : ∀ a ∈ n, 2 ≤ a) {c : ℤ}
    (hc : halfTurn c ∈ cycleGroup n) : c ∈ cycleCenters n := by
  obtain ⟨m, l, hmem, hl, hg⟩ := exists_reduced_halfTurnWord hc
  let K : ℤ := m * (n.sum : ℤ)
  have hT : ((T : PSL(2, ℤ)) ^ n.sum) ^ m = (T : PSL(2, ℤ)) ^ K := by
    rw [← zpow_natCast (T : PSL(2, ℤ)) n.sum, ← zpow_mul]
    congr 1
    ring
  rw [hT] at hg
  cases l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at hg
    exact (halfTurn_ne_T_zpow c K hg).elim
  | cons a rest =>
    have hca : c = a + K :=
      eq_add_of_halfTurn_eq_mul hdigits hmem hl hg
    rw [hca]
    exact add_mul_sum_mem_cycleCenters (hmem a (List.mem_cons_self ..))

/-- For a list with all digits at least two, a half-turn lies in the cycle group exactly when its
centre is a cycle centre `N_k + j m`. -/
theorem halfTurn_mem_cycleGroup_iff {n : List ℕ} (hdigits : ∀ a ∈ n, 2 ≤ a) {c : ℤ} :
    halfTurn c ∈ cycleGroup n ↔ c ∈ cycleCenters n :=
  ⟨mem_cycleCenters_of_halfTurn_mem hdigits, halfTurn_mem_cycleGroup_of_mem_cycleCenters⟩

end TauCeti.ModularGroup

end
