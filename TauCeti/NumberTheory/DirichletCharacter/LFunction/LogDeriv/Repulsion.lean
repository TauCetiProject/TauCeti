/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Divisor
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.Analysis.Complex.DominantPowerSum
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.RetainedZeros
import TauCeti.NumberTheory.MulChar.Real

/-!
# The power-sum step of Deuring–Heilbronn repulsion

The four-character positivity inequality and local Taylor estimates give a one-sided bound on
reciprocal power sums of zeros. At each centre, cancel a principal pole by removing one copy of
the exceptional zero, not all the copies. The dominant-power-sum inequality then bounds the
real part of any remaining zero in the right half of the critical strip.

The four Taylor expansions and the ensuing power-sum argument follow Levent Alpöge's
[formalization of the Riemann hypothesis for Dirichlet L-functions][alpoege]. See also Iwaniec
and Kowalski, *Analytic Number Theory*, Chapter 18, for the Deuring–Heilbronn phenomenon.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open Complex Metric MeromorphicOn
open scoped BigOperators

namespace DirichletCharacter

private noncomputable abbrev localDivisor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) :=
  divisor χ.entireLFunction (closedBall z 3)

private theorem pair_card_le {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N)
    (z : ℂ) (β : ℝ) {B : ℝ} (h₁ : ((∑ᶠ w, localDivisor χ z w : ℤ) : ℝ) ≤ B)
    (h₂ : ((∑ᶠ w, localDivisor (χ * ψ) z w : ℤ) : ℝ) ≤ B) :
    ((χ.retainedZeroMultiset ψ z β).card : ℝ) ≤ 2 * B := by
  have hcard : ((χ.retainedZeroMultiset ψ z β).card : ℝ) ≤
      ((∑ᶠ w, localDivisor χ z w : ℤ) : ℝ) + ((∑ᶠ w, localDivisor (χ * ψ) z w : ℤ) : ℝ) := by
    exact_mod_cast χ.card_retainedZeroMultiset_le ψ z β
  linarith

open Classical in
private theorem pair_taylor_bound {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N)
    (hψ : ψ ≠ 1) (hquad : ψ.IsQuadratic) {z : ℂ} (hz : 2 ≤ z.re) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (hzero : ψ.entireLFunction β = 0) (k : ℕ) {E : ℝ}
    (h : ∀ φ, φ = χ ∨ φ = χ * ψ →
      ‖φ.negLogDerivTaylorCoeff k z - (if φ = 1 then ((z - 1) ^ (k + 1))⁻¹ else 0) +
        ∑ᶠ w, (localDivisor φ z w : ℂ) / (z - w) ^ (k + 1)‖ ≤ E) :
    (((χ.retainedZeroMultiset ψ z β).map fun w ↦ (z - w)⁻¹ ^ (k + 1)).sum).re +
      (χ.negLogDerivTaylorCoeff k z + (χ * ψ).negLogDerivTaylorCoeff k z).re ≤
        2 * E + (k + 1 : ℕ) * (1 - β) + (2⁻¹ : ℝ) ^ (k + 1) := by
  have ha := (re_le_norm _).trans (h χ (Or.inl rfl))
  have hb := (re_le_norm _).trans (h (χ * ψ) (Or.inr rfl))
  have hc := (re_le_norm _).trans
    (χ.norm_ite_inv_pow_sub_finsum_add_sum_map_retainedZeroMultiset_le
      ψ hψ hquad hz hβ hzero (k + 1))
  simp only [add_re, sub_re] at ha hb hc ⊢
  linarith

open Classical in
/-- Deuring–Heilbronn repulsion from local divisor counts and Taylor estimates. Suppose the
radius-three discs centred at `2` for the characters `1` and `ψ`, and centred at `2 + i ρ.im`
for the characters `χ` and `χ ψ`, each contain at most `B` zeros, and that the local Taylor
errors of these four pairs are at most `B / 2^k`. Let `β ≥ 0` be a real zero of a nonprincipal
quadratic character `ψ`, and let `ρ` be a zero of `χ` with `1 / 2 ≤ Re ρ`. Then, with
`C = 2016 (8 B + 2)`, the zero `ρ` is repelled from the line `Re s = 1`:
`log (1 / (C (1 - β))) / C ≤ 1 - Re ρ`. When `χ = ψ`, the zero `ρ = β` may be tested only if it is
multiple. The local estimates refer to the entire functions with the principal pole removed. -/
theorem one_sub_re_ge_of_exceptional_zero_of_taylor_bounds {N : ℕ} [NeZero N]
    (χ ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (hquad : ψ.IsQuadratic)
    {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ : ψ.entireLFunction β = 0)
    {ρ : ℂ} (hρ₀ : 1 / 2 ≤ ρ.re) (hρ : χ.entireLFunction ρ = 0)
    (hmultiple : χ = ψ → ρ = (β : ℂ) → 1 < analyticOrderAt χ.entireLFunction ρ)
    (hcount : ∀ (φ : DirichletCharacter ℂ N) (z : ℂ),
      (z = 2 ∧ (φ = 1 ∨ φ = ψ)) ∨ (z = 2 + (ρ.im : ℂ) * I ∧ (φ = χ ∨ φ = χ * ψ)) →
      ((∑ᶠ w, divisor φ.entireLFunction (closedBall z 3) w : ℤ) : ℝ) ≤ B)
    (htaylor : ∀ (φ : DirichletCharacter ℂ N) (z : ℂ),
      (z = 2 ∧ (φ = 1 ∨ φ = ψ)) ∨ (z = 2 + (ρ.im : ℂ) * I ∧ (φ = χ ∨ φ = χ * ψ)) →
      ∀ k : ℕ, ‖φ.negLogDerivTaylorCoeff k z - (if φ = 1 then ((z - 1) ^ (k + 1))⁻¹ else 0) +
        ∑ᶠ w, (divisor φ.entireLFunction (closedBall z 3) w : ℂ) / (z - w) ^ (k + 1)‖ ≤
          B * (2⁻¹ : ℝ) ^ k) :
    let C := 2016 * (8 * B + 2)
    Real.log (1 / (C * (1 - β))) / C ≤ 1 - ρ.re := by
  have hβ₁ : β < 1 := lt_of_not_ge fun h ↦ ψ.entireLFunction_ne_zero_of_one_le_re
    (by simpa using h) hβ
  have hρ₁ : ρ.re < 1 := lt_of_not_ge fun h ↦ χ.entireLFunction_ne_zero_of_one_le_re h hρ
  let z : ℂ := 2 + (ρ.im : ℂ) * I
  have hz : z.re = 2 := by simp [z]
  let M₀ := (1 : DirichletCharacter ℂ N).retainedZeroMultiset ψ 2 β
  let M₁ := χ.retainedZeroMultiset ψ z β
  let M := M₀.map (fun w ↦ (2 - w)⁻¹) + M₁.map (fun w ↦ (z - w)⁻¹)
  have h₀ := pair_card_le 1 ψ 2 β (hcount 1 2 (.inl ⟨rfl, .inl rfl⟩))
    (by simpa only [one_mul] using hcount ψ 2 (.inl ⟨rfl, .inr rfl⟩))
  have h₁ := pair_card_le χ ψ z β (hcount χ z (.inr ⟨rfl, .inl rfl⟩))
    (hcount (χ * ψ) z (.inr ⟨rfl, .inr rfl⟩))
  have hcard : (M.card : ℝ) ≤ 8 * B + 2 := by
    simp only [M, Multiset.card_add, Multiset.card_map, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) M₀.card]
  refine Complex.log_one_div_div_le_of_re_sum_pow_le_of_le_half (x := 1 - ρ.re)
    (sub_nonneg.mpr hρ₁.le) (by linarith) hcard ?_ ?_
  · have hpos : 0 < analyticOrderNatAt χ.entireLFunction ρ := by
      rw [← Nat.cast_pos (α := ℕ∞), Nat.cast_analyticOrderNatAt
        (χ.analyticOrderAt_entireLFunction_ne_top ρ)]
      exact pos_iff_ne_zero.mpr ((χ.analyticAt_entireLFunction ρ).analyticOrderAt_ne_zero.mpr hρ)
    have hkeep : χ ≠ ψ ∨ ρ ≠ (β : ℂ) ∨ 1 < analyticOrderNatAt χ.entireLFunction ρ := by
      by_cases hχ : χ = ψ
      · by_cases he : ρ = (β : ℂ)
        · have hh := hmultiple hχ he
          rw [← Nat.cast_analyticOrderNatAt (χ.analyticOrderAt_entireLFunction_ne_top ρ)] at hh
          exact Or.inr (Or.inr (by exact_mod_cast hh))
        · exact Or.inr (Or.inl he)
      · exact Or.inl hχ
    have hm := χ.inv_two_sub_re_mem_map_retainedZeroMultiset ψ hβ (by linarith) hpos hkeep
    refine ⟨_, Multiset.mem_add.mpr (Or.inr hm), ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ (2 : ℝ) - ρ.re))]
    ring_nf
    exact le_rfl
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    have hp₀ := pair_taylor_bound 1 ψ hψ hquad (z := 2) (by simp) ⟨hβ₀, hβ₁.le⟩ hβ k fun φ hφ ↦
      htaylor φ 2 (.inl ⟨rfl, by simpa only [one_mul] using hφ⟩) k
    have hp₁ := pair_taylor_bound χ ψ hψ hquad hz.ge ⟨hβ₀, hβ₁.le⟩ hβ k fun φ hφ ↦
      htaylor φ z (.inr ⟨rfl, hφ⟩) k
    have hp := χ.re_add_negLogDerivTaylorCoeff_nonneg ψ
      (MulChar.isQuadratic_iff_forall_im_eq_zero.mp hquad) (s := z) (by rw [hz]; norm_num) k
    simp only [hz, ofReal_ofNat, add_re, one_mul] at hp hp₀ hp₁
    simp only [M, M₀, M₁, Multiset.map_add, Multiset.map_map, Multiset.sum_add, add_re,
      Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    norm_num [pow_succ] at hp₀ hp₁ ⊢
    linarith only [hp, hp₀, hp₁]

end DirichletCharacter
