/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Modulus.Refinement
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Dirichlet
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionalSplit
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.PairUniqueness

/-!
# The ordinary zero-free gap at a common modulus

In a prime progression explicit formula, a single simple real zero can contribute an exceptional
main term. The pair of character and zero must be chosen before the truncation height, and the
other zeros of every character at the modulus must satisfy the ordinary logarithmic gap. The
principal character is included: the classical zero-free region excludes its zeros near one,
and its pole is not counted as a zero.

See Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970),
329–339, (26), and Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18.
-/

public section

open DirichletCharacter Real

namespace TauCeti.LFunctions

-- A point left of the classical width `d / log (q * (|ρ.im| + 3))` satisfies the height-`T`
-- gap at half that width, since `q * (|ρ.im| + 3) ≤ (q * (T + 2)) ^ 2`.
private theorem gap_of_lt_classical {q : ℕ} [NeZero q] {c d T : ℝ} {ρ : ℂ} (hc : 0 ≤ c)
    (hcd : 2 * c ≤ d) (hT : |ρ.im| ≤ T) (hρ : ρ.re < 1 - d / log (q * (|ρ.im| + 3))) :
    c / log (q * (T + 2)) ≤ 1 - ρ.re := by
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hT₀ := (abs_nonneg ρ.im).trans hT
  have hLpos : 0 < log ((q : ℝ) * (T + 2)) := log_pos (by nlinarith)
  have hle : (q : ℝ) * (|ρ.im| + 3) ≤ ((q : ℝ) * (T + 2)) ^ 2 := by
    calc
      _ ≤ (q : ℝ) * (T + 2) ^ 2 := by gcongr; nlinarith
      _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith
  have hlog := log_le_log (by positivity) hle
  rw [log_pow, Nat.cast_ofNat] at hlog
  have hdiv : c / log (q * (T + 2)) ≤ d / log (q * (|ρ.im| + 3)) := by
    rw [div_le_div_iff₀ hLpos (log_pos (by nlinarith [abs_nonneg ρ.im]))]
    nlinarith [mul_le_mul_of_nonneg_left hlog hc, mul_le_mul_of_nonneg_right hcd hLpos.le]
  linarith

/-- At each modulus, choose the possible exceptional pair at a fixed absolute width `c`,
independently of height. The selected zero lies in `(1/2, 1)` and is simple. Every other zero
through height `T` satisfies the gap `c / log (q * (T + 2))`, including zeros of the principal
character. Positivity of meromorphic order excludes the principal pole at `1`. -/
theorem exists_exceptionalPair_split :
    ∃ c : ℝ, 0 < c ∧ c ≤ log 3 / 2 ∧
      ∀ (q : ℕ) [NeZero q], ∃ e : Option (DirichletCharacter ℂ q × ℝ),
        (∀ χ β, e = some (χ, β) ↔ χ.IsExceptionalPair c β) ∧
        (∀ χ β, e = some (χ, β) → β ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
          analyticOrderNatAt χ.LFunction β = 1) ∧
        ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ) (T : ℝ), |ρ.im| ≤ T →
          0 < meromorphicOrderAt χ.LFunction ρ →
          e.map (fun p ↦ (p.1, (p.2 : ℂ))) ≠ some (χ, ρ) →
          c / log (q * (T + 2)) ≤ 1 - ρ.re := by
  obtain ⟨a, ha, ha₃, hsplit⟩ := exists_exceptionalZero_split
  obtain ⟨b, hb, -, huniq⟩ := exists_isExceptionalPair_subsingleton
  obtain ⟨d, hd, -, hD⟩ := dirichletLFunction_zeroFreeRegion
  let c := min (min a b) (d / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hca : c ≤ a := by simp [c]
  refine ⟨c, hc, hca.trans ha₃, fun q _ ↦ ?_⟩
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hcut : 1 - a / log (q : ℝ) ≤ 1 - c / log (q : ℝ) :=
    sub_le_sub_left (div_le_div_of_nonneg_right hca (log_nonneg hq)) 1
  let S := {p : DirichletCharacter ℂ q × ℝ | p.1.IsExceptionalPair c p.2}
  have hS : S.Subsingleton := huniq (by simp [c]) q
  have hex : ∃ e : Option (DirichletCharacter ℂ q × ℝ), ∀ p, e = some p ↔ p ∈ S := by
    rcases hS.eq_empty_or_singleton with h | ⟨p, h⟩
    · exact ⟨none, by simp [h]⟩
    · exact ⟨some p, by simp [h, eq_comm]⟩
  obtain ⟨e, he⟩ := hex
  refine ⟨e, fun χ β ↦ he (χ, β), ?_, ?_⟩
  · intro χ β h
    have hp : χ.IsExceptionalPair c β := (he (χ, β)).mp h
    obtain ⟨_, hv, hsimple, -⟩ := hsplit q χ hp.ne_one
    have hvβ := (hv β).mpr ⟨hcut.trans_lt hp.cutoff_lt, hp.LFunction_eq_zero⟩
    obtain ⟨-, hl, hu, hm⟩ := hsimple β hvβ
    exact ⟨⟨hl, hu⟩, hm⟩
  · intro χ ρ T hT hz hexcl
    by_cases hχ : χ = 1
    · have hcd : c ≤ d / 2 := by simp [c]
      exact gap_of_lt_classical hc.le (by linarith) hT
        (lt_of_not_ge fun h ↦ ((hD q χ).1 ρ h hz).2.2.1 hχ)
    obtain ⟨v, hv, hsimple, hgap⟩ := hsplit q χ hχ
    have hq₃ : (3 : ℝ) ≤ q := by exact_mod_cast χ.three_le_level_of_ne_one hχ
    have hqlog : 0 < log (q : ℝ) := log_pos (by linarith)
    have hL : log (q : ℝ) ≤ log (q * (T + 2)) :=
      log_le_log (by positivity) (by nlinarith [(abs_nonneg ρ.im).trans hT])
    have hz' := (χ.meromorphicOrderAt_LFunction_pos_iff.mp hz).1
    by_contra! hr
    have heq : v.map Complex.ofReal = some ρ := by
      by_contra hne
      linarith [hgap T ρ hT hz' hne, div_le_div_of_nonneg_right hca (hqlog.le.trans hL)]
    obtain ⟨β, hβ, rfl⟩ := Option.map_eq_some_iff.mp heq
    have hdiv := div_le_div_of_nonneg_left hc.le hqlog hL
    rw [Complex.ofReal_re] at hr
    have hp : χ.IsExceptionalPair c β :=
      ⟨hχ, (hsimple β hβ).1, by linarith, ((hv β).mp hβ).2⟩
    exact hexcl (by rw [(he (χ, β)).mpr hp, Option.map_some])

end TauCeti.LFunctions
