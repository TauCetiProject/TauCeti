/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Quadratic.WindowSelection
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.MaximalTwist

/-!
# From Jacobi cancellation and zero density to Legendre twist selection

A power lower bound on the number of available primes allows an absolute density estimate
for primitive Dirichlet characters to be used as a relative exceptional-set estimate. A
separate relative bound for the clipped sums comes from short-modulus Jacobi cancellation.
Combining them selects primes with simultaneous zero-free boxes and small Riesz remainders
on a power window, with a threshold uniform in the residue class and character family.

This is the selection argument of Levent Alpöge's
[formalization of Dirichlet GRH](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Filter Finset Real

namespace TauCeti

private theorem eventually_legendreTwist_window_scale {c : ℝ} (hc : 0 < c) (K δ U₀ : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {U F : ℝ}, exp (c * log Y ^ 2) ≤ U → 1 ≤ F →
      U₀ ≤ U ∧ 4 ≤ U ∧ (Y ^ K) ^ (1 / δ) ≤ √U ∧ (Y ^ K) ^ (1 / δ + 3) ≤ F * U := by
  have hlog := tendsto_log_atTop.eventually_ge_atTop
    (max 0 (max (2 * (K * (1 / δ))) (K * (1 / δ + 3))) / c)
  have hlarge := (tendsto_exp_atTop.comp (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    tendsto_log_atTop).const_mul_atTop hc)).eventually_ge_atTop (max U₀ 4)
  filter_upwards [hlog, hlarge, eventually_gt_atTop (0 : ℝ)] with Y hlog hlarge hY U F hU hF
  have hU₀ : 0 < U := (exp_pos _).trans_le hU
  have hlogU : c * log Y ^ 2 ≤ log U := by simpa only [log_exp] using log_le_log (exp_pos _) hU
  have hM := (div_le_iff₀' hc).mp hlog
  have hy₀ : 0 ≤ log Y := (div_nonneg (le_max_left _ _) hc.le).trans hlog
  have hsq (r : ℝ) (hr : r ≤ c * log Y) : r * log Y ≤ log U :=
    (mul_le_mul_of_nonneg_right hr hy₀).trans (by simpa only [pow_two, mul_assoc] using hlogU)
  have h₁ := hsq _ ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  have h₂ := hsq _ ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  refine ⟨(le_max_left _ _).trans (hlarge.trans hU), (le_max_right _ _).trans (hlarge.trans hU),
    ?_, ?_⟩
  · rw [← rpow_mul hY.le, sqrt_eq_rpow,
      ← log_le_log_iff (rpow_pos_of_pos hY _) (rpow_pos_of_pos hU₀ _), log_rpow hY, log_rpow hU₀]
    nlinarith only [h₁]
  · refine le_trans ?_ (le_mul_of_one_le_left hU₀.le hF)
    rw [← rpow_mul hY.le, rpow_le_iff_le_log hY hU₀]
    linarith only [h₂]

open scoped Classical in
/-- Suppose primitive characters with a zero in a box of width `δ` and height and conductor
bound `Q` number at most `C₀ * Q^d` for large `Q`. For a prime sample `P` in `(√U,U]`, take
`U^γ ≤ #P` with `3d/2 < γ`, and assume short-modulus Jacobi cancellation in `P` away from one
exception. If the primes lie in one odd class modulo a multiple of eight, then all but an
`η` fraction give good twists for every member of the family `Ξ`. The box has height `F * U`,
where `F` bounds the original conductors and is at most `√U`, and `U` is at least
`exp (c * log Y ^ 2)` for some fixed `c > 0`. At the cutoff
`N = ⌊(Y ^ K) ^ (1 / δ)⌋₊`, only the prime divisors of the modulus up to `N` enter the
small-prime count, and only Jacobi moduli up to `N²` enter the cancellation hypothesis.
The logarithmic derivative and Riesz bounds are uniform on the family, and the Riesz bound
holds throughout `[Y,Y^K]`. -/
theorem exists_eventually_legendreTwist_bounds_on_window_of_density_and_jacobi
    {δ ε a b c d γ K τ η C₀ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hwidth : δ ≤ 1 / 2)
    (hε : 0 < ε) (ha : a < 1 / 2) (hd : 0 ≤ d) (hdγ : 3 / 2 * d < γ) (hτ : 0 < τ)
    (hη : 0 < η) (hgap : 2 * b < 1 / 2 + τ) (R : ℕ)
    (hdensity : ∀ᶠ Q : ℝ in atTop,
      ((primitiveCharactersWithBoxZero Q (1 - δ) Q).ncard : ℝ) ≤ C₀ * Q ^ d) :
    ∃ C : ℝ, ∀ᶠ Y : ℝ in atTop,
      ∀ {P : Finset ℕ} {Ξ : Finset PrimitiveDirichletCharacter} {m r sStar : ℕ} {F U : ℝ},
        let N := ⌊(Y ^ K) ^ (1 / δ)⌋₊
        exp (c * log Y ^ 2) ≤ U → F ≤ √U → log (F * U) ≤ Y ^ b →
        8 ∣ m →
        (∀ p ∈ P, p.Prime ∧ √U < (p : ℝ) ∧ (p : ℝ) ≤ U ∧ p ≡ r [MOD m]) →
        U ^ γ ≤ (P.card : ℝ) → Ξ.card ≤ R → (∀ ξ ∈ Ξ, (ξ.level : ℝ) ≤ F) →
        (((Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∣ m)).card : ℝ) ≤ Y ^ a →
        (∀ s : ℕ, 1 < s → s ≤ N ^ 2 → Odd s → Squarefree s → s.Coprime m → s ≠ sStar →
          |∑ p ∈ P, (jacobiSym p s : ℝ)| ≤ Y ^ (-(K + 1)) * P.card) →
        P.Nonempty ∧ ∃ G ⊆ P, ((P \ G).card : ℝ) ≤ η * P.card ∧
          ∀ p ∈ G, ∃ hp : p.Prime, ∀ ξ ∈ Ξ,
            let χ := ξ.legendreTwist hp
            (∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ F * U → χ.character.LFunction s ≠ 0) ∧
            ‖logDeriv χ.character.LFunction 1‖ ≤ ((2 + ε) / δ) * log (log (F * U)) + C ∧
            ∀ y ∈ Set.Icc Y (Y ^ K), ‖χ.rieszRemainder y‖ ≤ y ^ (1 / 2 + τ) := by
  classical
  obtain ⟨C, hselect⟩ := exists_eventually_legendreTwist_bounds_on_window
    (K := K) hδ hwidth hε hgap
  obtain ⟨U₀, hbad⟩ := eventually_atTop.1
    (eventually_ncard_legendreTwistBadPrimes_le_mul hd hdγ (half_pos hη) hdensity)
  have hmax := eventually_card_exists_rpow_lt_norm_clippedSum_vonMangoldt_jacobiSym_le
    ha hτ (half_pos hη) (K / δ) R
  refine ⟨C, ?_⟩
  filter_upwards [hselect, eventually_legendreTwist_window_scale hc K δ U₀, hmax,
    eventually_gt_atTop (0 : ℝ)] with Y hselect hscale hmax hY
  intro P Ξ m r sStar F U N hU hFU hlog h8 hP hcard hΞ hlevels hshort horth
  have hne : P.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((rpow_pos_of_pos ((exp_pos _).trans_le hU) γ).trans_le hcard))
  obtain rfl | ⟨ξ, hξ⟩ := Ξ.eq_empty_or_nonempty
  · exact ⟨hne, P, Subset.rfl, by simp [mul_nonneg hη.le], fun p hp ↦
      ⟨(hP p hp).1, by simp⟩⟩
  have hF : 1 ≤ F := le_trans (by exact_mod_cast ξ.level.pos) (hlevels ξ hξ)
  obtain ⟨hU₀, hU₄, hcut, hheight⟩ := hscale hU hF
  have htwo : 2 ≤ √U := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hprime (p) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ F < (p : ℝ) ∧ (p : ℝ) ≤ U := by
    obtain ⟨hp, hlow, hhigh, _⟩ := hP p hp
    refine ⟨hp, ?_, hFU.trans_lt hlow, hhigh⟩
    rintro rfl
    exact (not_lt_of_ge htwo) (by simpa using hlow)
  have hr : Odd r := by
    obtain ⟨p, hp⟩ := hne
    have ho := (hprime p hp).1.odd_of_ne_two (hprime p hp).2.1
    have hm := (hP p hp).2.2.2.of_dvd ((by decide : 2 ∣ 8).trans h8)
    simp only [Nat.ModEq] at hm
    exact Nat.odd_iff.mpr (hm.symm.trans (Nat.odd_iff.mp ho))
  have hcount := hbad U hU₀ (↑Ξ) (↑P) F hF (by rwa [← sqrt_eq_rpow])
    (by simpa only [mem_coe] using hlevels)
    (fun p hp ↦ ⟨(hprime p hp).2.2.1.le, (hprime p hp).2.2.2⟩)
    (by simpa only [Set.ncard_coe_finset] using hcard)
  rw [Set.ncard_coe_finset] at hcount
  let coeff (ξ : PrimitiveDirichletCharacter) : ℕ → ℂ := fun n ↦ ξ.character n
  have hN : (N : ℝ) ≤ (Y ^ K) ^ (1 / δ) := Nat.floor_le (by positivity)
  have hclip := hmax h8 hr (hN.trans_eq (by rw [← rpow_mul hY.le]; congr 1; ring))
    (fun p hp ↦ ⟨(hP p hp).1, Nat.cast_lt.mp ((hN.trans hcut).trans_lt (hP p hp).2.1),
      (hP p hp).2.2.2⟩) hshort horth (Ξ.image coeff) ((card_image_le).trans hΞ)
    (by rintro κ hκ n _; obtain ⟨ξ, _, rfl⟩ := mem_image.mp hκ; exact ξ.character.norm_le_one _)
  simp only [exists_mem_image, coeff] at hclip
  refine ⟨hne, ?_⟩
  simpa only [add_halves] using hselect hprime hlevels hheight hlog hcount hclip

end TauCeti
