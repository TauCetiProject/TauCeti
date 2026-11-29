/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Mellin
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Laplace
public import TauCeti.NumberTheory.LSeries.Quadratic.LegendreTwistSelection
import TauCeti.NumberTheory.DirichletCharacter.LFunction.FiniteFamily.CompensatedRiesz
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Poles

/-!
# One-sided zero exclusion for the signed prime remainder

After shifting the Laplace parameter by one, the signed Legendre-weighted remainder
has a transform expressible as a difference of ordinary Dirichlet Riesz transforms.
For zero exclusion we use the meromorphic normal form of the signed transform:
a one-sided upper bound and twist nonvanishing on the real segment give analyticity.
At a point where the twists do not vanish, analyticity rules out an untwisted zero.

The auxiliary prime is chosen at the height of the proposed zero. If the primes of a reduced
class whose Legendre twists have a zero in the box up to that height have a power-saving count,
then some odd prime of the class has zero-free twists there, and the fixed-prime step applies to
it (`LFunction_ne_zero_of_primeRemainder_le_of_density`).

This is `New.LFunction_ne_zero_of_primeRemainder_le` in
`grh/src/New/Reduction/Zeros/Criterion.lean` of [grh-lean](https://github.com/lsernau/grh-lean),
revision `72fead1`, with the prime chosen as in
`grh-compact/src/New/Endgame/OneSidedCriterion.lean`.
-/

public section

open ArithmeticFunction.vonMangoldt Asymptotics Complex DirichletCharacter Filter

namespace TauCeti.OneSidedBound

/-- Identify the mean of the Legendre-weighted remainder with the compensated mean of
individual Dirichlet Riesz expressions. -/
private theorem logDerivMean_eq_residueClassAux_add {d q : ℕ} [Fact d.Prime] [NeZero q]
    (hd : d ≠ 2) (hc : q.Coprime d) (w : ℂ) :
    logDerivMean d q w = LFunctionResidueClassAux (1 : ZMod q) w +
      (∑ ψ : DirichletCharacter ℂ q, logDeriv (ψ.legendreTwist d).LFunction w) /
        (q.totient : ℂ) - (q.totient : ℂ)⁻¹ := by
  classical
  let : NeZero (q * d) := ⟨Nat.mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero⟩
  simp only [logDerivMean_def, Finset.sum_sub_distrib, quadraticTwist_eq_legendreTwist,
    entireLFunction_of_ne_one (legendreTwist_ne_one _ d hd hc)]
  have hsum := Finset.sum_compl_add_sum ({1} : Finset (DirichletCharacter ℂ q))
    (fun ψ ↦ logDeriv ψ.entireLFunction w)
  rw [← hsum, Finset.sum_singleton, entireLFunction_one]
  have hterm (ψ : DirichletCharacter ℂ q) (hψ : ψ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q))) :
      logDeriv ψ.entireLFunction w = logDeriv ψ.LFunction w := by
    rw [entireLFunction_of_ne_one (by simpa using hψ)]
  rw [Finset.sum_congr rfl hterm]
  simp only [LFunctionResidueClassAux, ZMod.inv_one, MulChar.map_one, one_mul, logDeriv_apply]
  ring

/-- After shifting the Laplace parameter by one and multiplying by `φ(q)`, the signed
prime remainder has transform equal to the difference of the untwisted and twisted
Dirichlet Riesz expressions. -/
theorem hasLaplace_totient_mul_exp_mul_primeRemainder (d q : ℕ) [Fact d.Prime] [NeZero q]
    (hd : d ≠ 2) (hc : q.Coprime d) {s : ℂ} (hs : 1 < s.re) :
    HasLaplace (fun u : ℝ ↦ (((q.totient : ℝ) * Real.exp u *
      primeRemainder d q (Real.exp u) : ℝ) : ℂ)) s
      ((∑ ψ : DirichletCharacter ℂ q, rieszRemainderMellin ψ.LFunction s) -
        ∑ ψ : DirichletCharacter ℂ q, rieszRemainderMellin (ψ.legendreTwist d).LFunction s) := by
  classical
  let : NeZero (q * d) := ⟨Nat.mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero⟩
  have h := ((hasLaplace_primeRemainder hd hc hs).cexp_mul_smul (w := 1)).fun_const_smul
    (q.totient : ℂ)
  simp only [one_mul, ofReal_mul, ofReal_natCast, ofReal_exp, smul_eq_mul, mul_assoc] at h ⊢
  convert h using 1
  have hq : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have H := sum_sub_rieszRemainderMellin_eq_compensated_mean (fun ψ ↦ ψ.legendreTwist d)
    (fun ψ ↦ legendreTwist_ne_one ψ d hd hc) hs
  rw [mul_comm ((q.totient : ℂ)), ← div_eq_iff hq,
    logDerivMean_eq_residueClassAux_add hd hc, logDerivMean_eq_residueClassAux_add hd hc]
  simpa only [Finset.sum_sub_distrib] using H

/-- A one-sided bound for the signed remainder gives zero exclusion at `ρ`, provided the
Legendre twists by the chosen odd prime have no zero with `β < Re z < 1` and
`|Im z| ≤ |Im ρ|`. -/
theorem LFunction_ne_zero_of_primeRemainder_le {q d : ℕ} [NeZero q] [Fact d.Prime]
    (hd : d ≠ 2) (hc : q.Coprime d) (χ : DirichletCharacter ℂ q) {β : ℝ} {ρ : ℂ}
    (hβ : 0 ≤ β) (hρ : β < ρ.re) (hreg : ρ ≠ 1 ∨ χ ≠ 1)
    (hR : ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ y ^ (β - 1))
    (htwist : ∀ ψ : DirichletCharacter ℂ q, ∀ z : ℂ, β < z.re → z.re < 1 →
      |z.im| ≤ |ρ.im| → (ψ.legendreTwist d).LFunction z ≠ 0) : χ.LFunction ρ ≠ 0 := by
  let : NeZero (q * d) := ⟨Nat.mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero⟩
  have ha := (analyticAt_and_hasLaplace_primeRemainderTransform_of_eventually_le d q hd hc hβ
    (C := 1) (by simpa only [one_mul] using hR)
    (fun b hb ψ ↦ htwist ψ b (by simpa using hb.1) (by simpa using hb.2) (by simp)) hρ).1
  have htw (ψ : DirichletCharacter ℂ q) : (quadraticTwist d ψ).entireLFunction ρ ≠ 0 := by
    rcases lt_or_ge ρ.re 1 with h | h
    · rw [quadraticTwist_eq_legendreTwist, entireLFunction_legendreTwist _ d hd hc]
      exact htwist ψ ρ hρ h le_rfl
    · exact (quadraticTwist d ψ).entireLFunction_ne_zero_of_one_le_re h
  have h₀ : ρ ≠ 0 := ne_zero_of_re_pos (hβ.trans_lt hρ)
  have hE : χ.entireLFunction ρ ≠ 0 := fun hχ ↦
    ha.meromorphicOrderAt_nonneg.not_gt
      ((meromorphicOrderAt_primeRemainderTransform_neg_iff d q h₀ htw).mpr ⟨χ, hχ⟩)
  rcases eq_or_ne χ 1 with rfl | hχ
  · have hρ₁ := hreg.resolve_right (not_not.mpr rfl)
    rw [entireLFunction_one, LFunctionTrivChar₁_apply_of_ne_one q hρ₁] at hE
    exact right_ne_zero_of_mul hE
  · rwa [entireLFunction_of_ne_one hχ] at hE

/-- One-sided bounds for the signed remainders of all odd primes in a reduced class `a` give zero
exclusion at `ρ`, provided the primes of the class whose Legendre twists vanish in the box
`β ≤ Re s`, `|Im s| ≤ H` have a power-saving count for some height `H ≥ |Im ρ|`. The threshold
of each one-sided bound may depend on the prime. -/
theorem LFunction_ne_zero_of_primeRemainder_le_of_density {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (χ : DirichletCharacter ℂ q) {β H B : ℝ} {ρ : ℂ}
    (hβ : 0 ≤ β) (hρ : β < ρ.re) (hH : |ρ.im| ≤ H) (hreg : ρ ≠ 1 ∨ χ ≠ 1) (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a β H | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ B))
    (hR : ∀ (d : ℕ) [Fact d.Prime], (d : ZMod q) = a → d ≠ 2 →
      ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ y ^ (β - 1)) :
    χ.LFunction ρ ≠ 0 := by
  obtain ⟨d, hd₂, hd, hda, -, hfree⟩ :=
    exists_prime_entireLFunction_legendreTwist_ne_zero_of_density ha hB hcount 2
  let _ : Fact d.Prime := ⟨hd⟩
  replace hd₂ : d ≠ 2 := hd₂.ne'
  have hc : q.Coprime d := ((ZMod.isUnit_iff_coprime d q).mp (hda ▸ ha)).symm
  refine LFunction_ne_zero_of_primeRemainder_le hd₂ hc χ hβ hρ hreg (hR d hda hd₂)
    fun ψ z hz _ him ↦ ?_
  rw [← entireLFunction_legendreTwist ψ d hd₂ hc]
  exact hfree ψ z hz.le (him.trans hH)

end TauCeti.OneSidedBound
