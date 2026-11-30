/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Mellin
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Laplace
import TauCeti.NumberTheory.DirichletCharacter.LFunction.FiniteFamily.CompensatedRiesz
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Poles

/-!
# One-sided zero exclusion for the signed prime remainder

After shifting the Laplace parameter by one, the signed Legendre-weighted remainder
has a transform expressible as a difference of ordinary Dirichlet Riesz transforms.
For zero exclusion we use the meromorphic normal form of the signed transform:
a one-sided upper bound and twist nonvanishing on the real interval give analyticity.
At a point where the twists do not vanish, analyticity rules out an untwisted zero.
A zero-free box supplies both nonvanishing conditions.

The compensated mean and Laplace identification follow
`grh/src/New/Reduction/Zeros/PrimeError.lean`; the one-sided argument follows
`grh/src/New/Reduction/Zeros/Criterion.lean`, using Landau's theorem on Laplace transforms.
Both files are from [grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open Complex DirichletCharacter Filter Set

namespace TauCeti.OneSidedBound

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
  have hnonprincipal (ψ : DirichletCharacter ℂ q) : ψ.legendreTwist d ≠ 1 :=
    legendreTwist_ne_one ψ d hd hc
  have H := sum_sub_rieszRemainderMellin_eq_compensated_mean (fun ψ ↦ ψ.legendreTwist d)
    hnonprincipal hs
  rw [mul_comm ((q.totient : ℂ)), ← div_eq_iff hq,
    logDerivMean_eq_residueClassAux_add hnonprincipal s,
    logDerivMean_eq_residueClassAux_add hnonprincipal 1]
  simpa only [Finset.sum_sub_distrib] using H

/-- An eventual upper bound `R_q(y) ≤ C * y ^ (β - 1)` excludes a zero at `ρ` with
`0 ≤ β < Re ρ`, provided all the Legendre twists are nonzero on the real interval `(β, 1)`
and, if `Re ρ < 1`, at `ρ`. This excludes the case of a principal character at its pole. -/
theorem _root_.DirichletCharacter.LFunction_ne_zero_of_primeRemainder_le
    {q d : ℕ} [NeZero q] [Fact d.Prime]
    (χ : DirichletCharacter ℂ q) (hd : d ≠ 2) (hc : q.Coprime d) {β C : ℝ} {ρ : ℂ}
    (hβ : 0 ≤ β) (hρ : β < ρ.re) (hreg : ρ ≠ 1 ∨ χ ≠ 1)
    (hR : ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ C * y ^ (β - 1))
    (hreal : ∀ b ∈ Ioo β 1,
      ∀ ψ : DirichletCharacter ℂ q, (ψ.legendreTwist d).LFunction (b : ℂ) ≠ 0)
    (htwist : ρ.re < 1 → ∀ ψ : DirichletCharacter ℂ q, (ψ.legendreTwist d).LFunction ρ ≠ 0) :
    χ.LFunction ρ ≠ 0 := by
  let : NeZero (q * d) := ⟨Nat.mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero⟩
  have ha := (analyticAt_and_hasLaplace_primeRemainderTransform_of_eventually_le d q hd hc hβ hR
    hreal hρ).1
  have htw (ψ : DirichletCharacter ℂ q) : (quadraticTwist d ψ).entireLFunction ρ ≠ 0 := by
    rcases lt_or_ge ρ.re 1 with h | h
    · rw [quadraticTwist_eq_legendreTwist, entireLFunction_legendreTwist _ d hd hc]
      exact htwist h ψ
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

/-- An eventual upper bound `C * y ^ (β - 1)` for the signed remainder gives nonvanishing
at `ρ` with `0 ≤ β < Re ρ`, except at the principal pole, provided the Legendre twists by
the chosen odd prime have no zero with `β < Re z < 1` and `|Im z| ≤ |Im ρ|`. -/
theorem LFunction_ne_zero_of_primeRemainder_le {q d : ℕ} [NeZero q] [Fact d.Prime]
    (hd : d ≠ 2) (hc : q.Coprime d) (χ : DirichletCharacter ℂ q) {β C : ℝ} {ρ : ℂ}
    (hβ : 0 ≤ β) (hρ : β < ρ.re) (hreg : ρ ≠ 1 ∨ χ ≠ 1)
    (hR : ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ C * y ^ (β - 1))
    (htwist : ∀ ψ : DirichletCharacter ℂ q, ∀ z : ℂ, β < z.re → z.re < 1 →
      |z.im| ≤ |ρ.im| → (ψ.legendreTwist d).LFunction z ≠ 0) : χ.LFunction ρ ≠ 0 :=
  χ.LFunction_ne_zero_of_primeRemainder_le hd hc hβ hρ hreg hR
    (fun b hb ψ ↦ htwist ψ b (by simpa using hb.1) (by simpa using hb.2) (by simp))
    (fun hρ₁ ψ ↦ htwist ψ ρ hρ hρ₁ le_rfl)

end TauCeti.OneSidedBound
