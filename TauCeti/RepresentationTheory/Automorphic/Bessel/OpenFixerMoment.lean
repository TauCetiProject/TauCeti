/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Second moments on open frame fixers

The main-term estimate controls the cut Bessel amplitudes, whereas the Poincaré
compression uses the full amplitudes. The diagonal link estimate, the mixed-link error,
and the error from cutting can be combined in a finite `ℓ²` sum without losing a constant
factor on the main term. The comparison `b ^ (11 * k * f) * I ≤ C` of the identity moment `I`
with the main moment `C` is supplied as a hypothesis; with `a ≤ f`, `1 ≤ b` and `0 ≤ I` it gives
`I ≤ C / b ^ (6 * k * a)`, the rescaled budget. In the application `a` counts the fixed places
of an open frame fixer among the `f` chosen places.

## Main results

* `TauCeti.Bessel.sum_norm_sq_le_of_sum_norm_sq_le_of_sum_norm_sq_sub_le`: a cut energy bound
  and a full-minus-cut energy bound give the bound for the full amplitudes.
* `TauCeti.Bessel.sum_norm_sq_le_of_sum_norm_sq_add_sum_offDiag_le`: the same, with each cut
  block a finite sum of link contributions, split into diagonal and `offDiag` terms by
  `TauCeti.norm_sum_sq_eq_sum_norm_sq_add_sum_offDiag`.

## References

* [ShortProof]: the budgets follow `New.Filling.sqrt_secondMoment_compl_besselS_le` and
  `New.Filling.secondMoment_fixer_isOpenElement_le` in
  `grh/src/New/Spanning/Unfolding/SquareExpansion.lean` and
  `grh/src/New/Spanning/Unfolding/MomentBounds.lean` of [lsernau/grh-lean][short-proof]
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* https://github.com/TauCetiProject/TauCeti/pull/50830 (sqrt-of-2): the statements and proofs
  are adapted from it.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Finset
open scoped InnerProductSpace

namespace TauCeti.Bessel

private theorem cutBudget_le_openFixerBudget {b I C : ℝ} {a f k : ℕ} (hb : 1 ≤ b)
    (ha : a ≤ f) (hI : 0 ≤ I) (h : b ^ (11 * k * f) * I ≤ C) :
    I ≤ C / b ^ (6 * k * a) := by
  have hexp : 6 * k * a ≤ 11 * k * f :=
    Nat.mul_le_mul (Nat.mul_le_mul_right k (by decide)) ha
  rw [le_div_iff₀ (by positivity)]
  calc
    I * b ^ (6 * k * a) ≤ I * b ^ (11 * k * f) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hexp) hI
    _ ≤ C := by simpa only [mul_comm] using h

/-- The two small energy errors each cost at most `1 / (2 * b ^ 4)` in relative norm.
The main term keeps its coefficient one in the resulting squared norm. -/
private theorem norm_sq_le_of_cut_amplitude {E : Type*} [SeminormedAddCommGroup E]
    (full cut : E) {b I T : ℝ} (hb : 2 ≤ b) (hI : I ≤ T)
    (hcut : ‖cut‖ ^ 2 ≤ (1 + 1 / b ^ 4) * T + I / b ^ 40)
    (herr : ‖full - cut‖ ^ 2 ≤ I / b ^ 40) :
    ‖full‖ ^ 2 ≤ (1 + 4 / b ^ 4) * T := by
  have hb₀ : 0 < b := by linarith
  have hT : 0 ≤ T := by
    have hi := (le_div_iff₀ (pow_pos hb₀ 40)).mp ((sq_nonneg _).trans herr)
    exact (by simpa only [zero_mul] using hi : 0 ≤ I).trans hI
  let t : ℝ := 1 / b ^ 4
  have ht : 0 ≤ t := div_nonneg zero_le_one (pow_nonneg hb₀.le _)
  have ht₁ : t ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  have he : I / b ^ 40 ≤ (t / 2) ^ 2 * T := by
    refine (div_le_div_of_nonneg_right hI (by positivity)).trans ?_
    have hb32 : 4 ≤ b ^ 32 :=
      (by norm_num : (4 : ℝ) ≤ 2 ^ 32).trans (pow_le_pow_left₀ (by norm_num) hb _)
    rw [show (t / 2) ^ 2 = 1 / (4 * b ^ 8) by dsimp [t]; ring, one_div, ← div_eq_inv_mul]
    apply div_le_div_of_nonneg_left hT (by positivity)
    calc 4 * b ^ 8 ≤ b ^ 32 * b ^ 8 := by gcongr
         _ = b ^ 40 := by rw [← pow_add]
  let M := Real.sqrt T
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = T := Real.sq_sqrt hT
  have hcut' : ‖cut‖ ≤ (1 + t / 2) * M := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hM)).mp
    refine hcut.trans ?_
    rw [mul_pow, hMsq]
    calc
      _ ≤ (1 + t) * T + (t / 2) ^ 2 * T := add_le_add_right he _
      _ = _ := by ring
  have herr' : ‖full - cut‖ ≤ t / 2 * M := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, hMsq]
    exact herr.trans he
  have hfull : ‖full‖ ≤ (1 + t) * M := calc
    _ ≤ ‖cut‖ + ‖full - cut‖ := by
      simpa only [add_sub_cancel] using norm_add_le cut (full - cut)
    _ ≤ _ := by linarith [add_le_add hcut' herr']
  refine (pow_le_pow_left₀ (norm_nonneg _) hfull 2).trans ?_
  rw [mul_pow, hMsq]
  have ht₂ : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have hcoef : (1 + t) ^ 2 ≤ 1 + 4 * t := by nlinarith
  calc
    _ ≤ (1 + 4 * t) * T := mul_le_mul_of_nonneg_right hcoef hT
    _ = _ := by dsimp [t]; ring

/-- A cut energy bound `∑ ‖cut i‖² ≤ ν² ((1 + 1 / b⁴) C / b ^ (6 k a) + I / b⁴⁰)` and a
full-minus-cut energy bound `∑ ‖full i - cut i‖² ≤ ν² I / b⁴⁰`, together with
`b ^ (11 k f) I ≤ C`, `a ≤ f` and `2 ≤ b`, give
`∑ ‖full i‖² ≤ ν² (1 + 4 / b⁴) C / b ^ (6 k a)`. In the application `a` counts the fixed
places of an open frame fixer, and the `I / b⁴⁰` term of the cut bound absorbs the mixed-link
error. -/
theorem sum_norm_sq_le_of_sum_norm_sq_le_of_sum_norm_sq_sub_le {ι E : Type*}
    [SeminormedAddCommGroup E]
    (s : Finset ι) (full cut : ι → E) {b I C ν : ℝ} {a f k : ℕ} (hb : 2 ≤ b) (ha : a ≤ f)
    (hidentity : b ^ (11 * k * f) * I ≤ C)
    (hcut : ∑ i ∈ s, ‖cut i‖ ^ 2 ≤
      ν ^ 2 * ((1 + 1 / b ^ 4) * (C / b ^ (6 * k * a)) + I / b ^ 40))
    (herr : ∑ i ∈ s, ‖full i - cut i‖ ^ 2 ≤ ν ^ 2 * (I / b ^ 40)) :
    ∑ i ∈ s, ‖full i‖ ^ 2 ≤ ν ^ 2 * ((1 + 4 / b ^ 4) * (C / b ^ (6 * k * a))) := by
  let F : PiLp 2 (fun _ : s ↦ E) := WithLp.toLp 2 fun i : s ↦ full i
  let A : PiLp 2 (fun _ : s ↦ E) := WithLp.toLp 2 fun i : s ↦ cut i
  simp only [← sum_attach s, ← univ_eq_attach] at hcut herr ⊢
  have hA : ‖A‖ ^ 2 ≤ ν ^ 2 * ((1 + 1 / b ^ 4) * (C / b ^ (6 * k * a)) + I / b ^ 40) := by
    simpa only [PiLp.norm_sq_eq_of_L2, A, PiLp.toLp_apply] using hcut
  have hFA : ‖F - A‖ ^ 2 ≤ ν ^ 2 * (I / b ^ 40) := by
    simpa only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, F, A, PiLp.toLp_apply] using herr
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : s ↦ E) F]
  let T := C / b ^ (6 * k * a)
  have hIT : ν ^ 2 * I ≤ ν ^ 2 * T := by
    by_cases hν : ν = 0
    · simp [hν]
    have hb₀ : 0 < b := by linarith
    have hdiv := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hFA) (sq_pos_of_ne_zero hν)
    have hI : 0 ≤ I := by rwa [le_div_iff₀ (pow_pos hb₀ _), zero_mul] at hdiv
    exact mul_le_mul_of_nonneg_left
      (cutBudget_le_openFixerBudget (by linarith) ha hI hidentity) (sq_nonneg ν)
  have hcut' : ‖A‖ ^ 2 ≤ (1 + 1 / b ^ 4) * (ν ^ 2 * T) + (ν ^ 2 * I) / b ^ 40 :=
    hA.trans_eq (by dsimp [T]; ring)
  have herr' : ‖F - A‖ ^ 2 ≤ (ν ^ 2 * I) / b ^ 40 := hFA.trans_eq (by ring)
  exact (norm_sq_le_of_cut_amplitude F A hb hIT hcut' herr').trans_eq (by dsimp [T]; ring)

/-- The full-amplitude bound of `sum_norm_sq_le_of_sum_norm_sq_le_of_sum_norm_sq_sub_le` when each
cut block is a finite sum of link contributions. The diagonal link energies spend
`(1 + 1 / b ^ 4)` times the rescaled main moment, and the sum of the mixed-link terms and the
full-minus-cut energy each spend at most `I / b ^ 40`. The factor `ν ^ 2` converts each budget
from normalized moments to squared norms of amplitude blocks. -/
theorem sum_norm_sq_le_of_sum_norm_sq_add_sum_offDiag_le {ι κ 𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (s : Finset ι) (links : ι → Finset κ)
    (full : ι → E) (cut : ι → κ → E) {b I C ν : ℝ} {a f k : ℕ} (hb : 2 ≤ b) (ha : a ≤ f)
    (hidentity : b ^ (11 * k * f) * I ≤ C)
    (hdiag : ∑ i ∈ s, ∑ j ∈ links i, ‖cut i j‖ ^ 2 ≤
      ν ^ 2 * ((1 + 1 / b ^ 4) * (C / b ^ (6 * k * a))))
    (hmixed : ∑ i ∈ s, ∑ p ∈ (links i).offDiag, RCLike.re ⟪cut i p.1, cut i p.2⟫_𝕜 ≤
      ν ^ 2 * (I / b ^ 40))
    (herr : ∑ i ∈ s, ‖full i - ∑ j ∈ links i, cut i j‖ ^ 2 ≤ ν ^ 2 * (I / b ^ 40)) :
    ∑ i ∈ s, ‖full i‖ ^ 2 ≤ ν ^ 2 * ((1 + 4 / b ^ 4) * (C / b ^ (6 * k * a))) := by
  refine sum_norm_sq_le_of_sum_norm_sq_le_of_sum_norm_sq_sub_le s full
    (fun i ↦ ∑ j ∈ links i, cut i j)
    hb ha hidentity ?_ herr
  simp only [norm_sum_sq_eq_sum_norm_sq_add_sum_offDiag (𝕜 := 𝕜), sum_add_distrib]
  rw [mul_add]
  exact add_le_add hdiag hmixed

end TauCeti.Bessel
