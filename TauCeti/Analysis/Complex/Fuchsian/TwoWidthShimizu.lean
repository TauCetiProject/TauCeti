/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Shimizu

/-!
# Two-width Shimizu bound

Let `Γ ≤ PSL(2, ℝ)` be discrete and contain the translation `τ ↦ τ + w` with `1 ≤ |w|`.
For every lift `A ∈ SL(2, ℝ)` of an element of `Γ`, the entries `a = A 0 0`, `c = A 1 0` satisfy

`1 ≤ |w| (|a| + |c|)`.

The case `c ≠ 0` is Shimizu's lemma (`Subgroup.inv_le_abs_apply_one_zero_of_upperRightHom_mem`):
`|w| |c| ≥ 1`.  The case `c = 0` is the stabilizer of `∞` in a discrete group: a hyperbolic
element fixing `∞` cannot coexist with a translation.  Conjugating the translation by powers of
such an element produces translations by parameters tending to zero (the parameter is rescaled by
`(A 0 0)²`), contradicting discreteness.

In `Φ_N = ⟨r_N, t_N⟩` the primitive translation is
`h_N = 2 cot (π / (2N)) ≥ 1`, so the same bound gives `h_N (|a| + |c|) ≥ 1`.  The present file
proves the generic two-width bound and its `h_N` corollary; it does not construct `Φ_N` or prove
its discreteness (the power-map stabilizer group construction).
-/

public section

open Filter Matrix MulAction OnePoint UpperHalfPlane
open scoped MatrixGroups Topology

namespace Subgroup

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup TauCeti

/-- A translation sequence with parameters tending to zero contradicts discreteness. -/
private lemma false_of_translation_tendsto_one {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {w : ℝ} (hw0 : w ≠ 0) (hT : upperRightHom w ∈ Γ) {B : SL(2, ℝ)}
    (hBmem : (B : PSL(2, ℝ)) ∈ Γ) (hBc : B 1 0 = 0)
    (hB00_abs : |B 0 0| < 1) (hB00_ne : B 0 0 ≠ 0) : False := by
  let r : ℝ := (B 0 0) ^ 2
  have hrpos : 0 < r := sq_pos_of_ne_zero hB00_ne
  have hrlt : r < 1 := by
    have hsq : (|B 0 0|) ^ 2 < 1 := by nlinarith [abs_nonneg (B 0 0), hB00_abs]
    simpa [r, sq_abs] using hsq
  have hpow : ∀ n : ℕ, (B : PSL(2, ℝ)) ^ n * upperRightHom w *
      ((B : PSL(2, ℝ)) ^ n)⁻¹ = upperRightHom (r ^ n * w) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep : (B : PSL(2, ℝ)) ^ (n + 1) * upperRightHom w *
            ((B : PSL(2, ℝ)) ^ (n + 1))⁻¹ =
            (B : PSL(2, ℝ)) * ((B : PSL(2, ℝ)) ^ n * upperRightHom w *
              ((B : PSL(2, ℝ)) ^ n)⁻¹) * (B : PSL(2, ℝ))⁻¹ := by
          rw [pow_succ]
          group
        rw [hstep, ih, mk_mul_upperRightHom_mul_inv B hBc]
        congr 1
        rw [pow_succ]
        simp only [r]
        ring
  have hmem : ∀ n : ℕ, upperRightHom (r ^ n * w) ∈ Γ := by
    intro n
    rw [← hpow n]
    exact Γ.mul_mem (Γ.mul_mem (pow_mem hBmem n) hT) (Γ.inv_mem (pow_mem hBmem n))
  have hlim : Tendsto (fun n : ℕ => (⟨upperRightHom (r ^ n * w), hmem n⟩ : Γ)) atTop
      (𝓝 (⟨upperRightHom (0 : ℝ), by simp⟩ : Γ)) := by
    refine tendsto_subtype_rng.mpr ?_
    have hc0 : Tendsto (fun n : ℕ => r ^ n * w) atTop (𝓝 0) := by
      have hpowlim : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hrpos) hrlt
      simpa using hpowlim.mul_const w
    simpa [Function.comp_def] using
      (Matrix.ProjectiveSpecialLinearGroup.continuous_upperRightHom.tendsto 0).comp hc0
  rw [nhds_discrete, tendsto_pure] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlim
  have hEq : upperRightHom (r ^ N * w) = upperRightHom (0 : ℝ) :=
    congrArg Subtype.val (hN N le_rfl)
  have hzero : r ^ N * w = 0 := upperRightHom_injective hEq
  exact (mul_ne_zero (pow_ne_zero N (ne_of_gt hrpos)) hw0) hzero

/-- The case `A 1 0 = 0` with `|A 0 0| ≠ 1` contradicts discreteness: an upper-triangular
hyperbolic element can be conjugated to a dilation, and its powers conjugate the translation to
parameters tending to zero. -/
private lemma false_of_apply_one_zero_eq_zero_and_abs_ne_one {Γ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] {w : ℝ} (hw0 : w ≠ 0) (hT : upperRightHom w ∈ Γ) {A : SL(2, ℝ)}
    (hA : (A : PSL(2, ℝ)) ∈ Γ) (hc : A 1 0 = 0) (hne : |A 0 0| ≠ 1) : False := by
  have hA11 : A 0 0 * A 1 1 = 1 := by
    have hdet := A.fin_two_mul_sub_mul_eq_one
    simpa [hc] using hdet
  have ha0 : A 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hA11
    norm_num at hA11
  have hA11_eq : A 1 1 = (A 0 0)⁻¹ := by
    field_simp [ha0] at hA11 ⊢
    linarith
  let B : SL(2, ℝ) := if 1 < |A 0 0| then A⁻¹ else A
  have hBmem : (B : PSL(2, ℝ)) ∈ Γ := by
    by_cases hlt : 1 < |A 0 0|
    · simp only [B, hlt, ite_true]
      exact Γ.inv_mem hA
    · simp only [B, hlt, ite_false]
      exact hA
  have hBc : B 1 0 = 0 := by
    by_cases hlt : 1 < |A 0 0|
    · have hAinv : A⁻¹ 1 0 = 0 := by simp [hc]
      simp only [B, hlt, ite_true]
      exact hAinv
    · simp only [B, hlt, ite_false]
      exact hc
  have hB00 : B 0 0 = if 1 < |A 0 0| then A 1 1 else A 0 0 := by
    by_cases hlt : 1 < |A 0 0|
    · have hAinv : A⁻¹ 0 0 = A 1 1 := by simp
      simp only [B, hlt, ite_true]
      exact hAinv
    · simp only [B, hlt, ite_false]
  have hB00_abs : |B 0 0| < 1 := by
    rw [hB00]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le)]
      exact hlt
    · rw [ite_eq_left hgt, hA11_eq, abs_inv]
      exact inv_lt_one_of_one_lt₀ hgt
  have hB00_ne : B 0 0 ≠ 0 := by
    intro h0
    have hdet := B.fin_two_mul_sub_mul_eq_one
    rw [hBc, h0] at hdet
    norm_num at hdet
  exact false_of_translation_tendsto_one hw0 hT hBmem hBc hB00_abs hB00_ne

/-- **Shimizu's two-width bound.**  If a discrete subgroup `Γ ≤ PSL(2, ℝ)` contains the
translation by `w` with `1 ≤ |w|`, then every determinant-one lift `A` of an element of `Γ`
satisfies `1 ≤ |w| (|A 0 0| + |A 1 0|)`. -/
public theorem one_le_abs_mul_abs_add_abs_of_upperRightHom_mem
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {w : ℝ} (hw : 1 ≤ |w|)
    (hT : upperRightHom w ∈ Γ) {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ Γ) :
    1 ≤ |w| * (|A 0 0| + |A 1 0|) := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, abs_zero] at hw
    norm_num at hw
  by_cases hc : A 1 0 = 0
  · have hA0 : |A 0 0| = 1 := by
      by_contra hne
      exact false_of_apply_one_zero_eq_zero_and_abs_ne_one hw0 hT hA hc hne
    rw [hc, abs_zero, add_zero, hA0, mul_one]
    exact hw
  · have hsh := inv_le_abs_apply_one_zero_of_upperRightHom_mem (Γ := Γ) hw0 hT hA hc
    have hwabs : 0 < |w| := abs_pos.mpr hw0
    have hle : 1 ≤ |w| * |A 1 0| := by
      have := mul_le_mul_of_nonneg_left hsh (le_of_lt hwabs)
      rwa [mul_inv_cancel₀ hwabs.ne'] at this
    have hle2 : |w| * |A 1 0| ≤ |w| * (|A 0 0| + |A 1 0|) := by
      gcongr
      exact le_add_of_nonneg_left (abs_nonneg _)
    linarith

/-- The primitive translation parameter `h_N = 2 cot (π / (2N))` of `Φ_N` satisfies `h_N ≥ 1`
for `N ≥ 2`. -/
public theorem one_le_two_mul_cot_pi_div_two_mul {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ 2 * Real.cot (Real.pi / (2 * N)) := by
  set θ : ℝ := Real.pi / (2 * N) with hθ
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hθle : θ ≤ Real.pi / 4 := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [hθ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, hN2]
  have hsinpos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθpos (by nlinarith [Real.pi_pos, hθle])
  have hsinlecos : Real.sin θ ≤ Real.cos θ := by
    rw [← Real.sin_pi_div_two_sub θ]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · nlinarith [Real.pi_pos, hθle]
    · nlinarith [Real.pi_pos, hθpos]
    · linarith
  rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc, le_div_iff₀ hsinpos]
  linarith

/-- **Two-width Shimizu bound with the `Φ_N` translation parameter.**  If a discrete subgroup
`Γ ≤ PSL(2, ℝ)` contains the translation by `h_N = 2 cot (π / (2N))` (`N ≥ 2`), then every
determinant-one lift `A` of an element of `Γ` satisfies `1 ≤ h_N (|A 0 0| + |A 1 0|)`. -/
public theorem one_le_two_mul_cot_pi_div_two_mul_mul_abs_add_abs_of_upperRightHom_mem
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {N : ℕ} (hN : 2 ≤ N)
    (hT : upperRightHom (2 * Real.cot (Real.pi / (2 * N))) ∈ Γ)
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ Γ) :
    1 ≤ (2 * Real.cot (Real.pi / (2 * N))) * (|A 0 0| + |A 1 0|) := by
  have hh := one_le_two_mul_cot_pi_div_two_mul hN
  have hw : 1 ≤ |2 * Real.cot (Real.pi / (2 * N))| := by
    rw [abs_of_nonneg (by linarith)]
    exact hh
  have h := one_le_abs_mul_abs_add_abs_of_upperRightHom_mem hw hT hA
  simpa [abs_of_nonneg (by linarith : 0 ≤ 2 * Real.cot (Real.pi / (2 * N)))] using h

end Subgroup
