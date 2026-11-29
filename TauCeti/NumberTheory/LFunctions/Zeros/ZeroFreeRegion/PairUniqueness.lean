/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ModulusRefinement
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionalSplit
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.LandauPage

/-!
# Uniqueness of exceptional Dirichlet pairs

The exceptional term in a prime progression count uses at most one character and one real zero
per modulus. Landau–Page separates the characters, and the classical zero-free region supplies
uniqueness for an individual character. Under refinement, a descending fine pair agrees with
the coarse pair, while a non-descending fine pair forces the coarse zero below the fine cutoff.

For the role of the exceptional term, see Gallagher, *A large sieve density estimate near
σ = 1*, Invent. Math. 11 (1970), 329–339. The refinement comparison is used in the quadratic
prime twist argument of [Levent Alpöge's formalization](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open DirichletCharacter

namespace TauCeti.LFunctions

/-- For all moduli, a sufficiently narrow exceptional window contains at most one pair of a
quadratic character and a real zero. Any smaller width has the same uniqueness property. -/
theorem exists_isExceptionalPair_subsingleton :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ Real.log 3 / 2 ∧
      ∀ {c : ℝ}, c ≤ c₀ → ∀ (q : ℕ) [NeZero q],
        Set.Subsingleton {p : DirichletCharacter ℂ q × ℝ | p.1.IsExceptionalPair c p.2} := by
  obtain ⟨a, ha, ha₃, hsplit⟩ := exists_exceptionalZero_split
  obtain ⟨b, hb, hsep⟩ := exists_min_lt_one_sub_div_log_level_of_real_zeros
  refine ⟨min a b, lt_min ha hb, (min_le_left a b).trans ha₃, fun {c} hc q _ ↦ ?_⟩
  rintro ⟨χ, β⟩ (hχ : χ.IsExceptionalPair c β) ⟨ψ, γ⟩ (hψ : ψ.IsExceptionalPair c γ)
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  have hcut (k : ℝ) (hk : c ≤ k) : 1 - k / Real.log q ≤ 1 - c / Real.log q :=
    sub_le_sub_left (div_le_div_of_nonneg_right hk hlog) 1
  have hsame : χ = ψ := by
    by_contra hne
    have hβ := (χ.meromorphicOrderAt_LFunction_pos_iff).2 ⟨hχ.LFunction_eq_zero, .inr hχ.ne_one⟩
    have hγ := (ψ.meromorphicOrderAt_LFunction_pos_iff).2 ⟨hψ.LFunction_eq_zero, .inr hψ.ne_one⟩
    exact (not_lt_of_ge ((hcut b (hc.trans (min_le_right a b))).trans
      (le_min hχ.cutoff_lt.le hψ.cutoff_lt.le)))
      (hsep hne (MulChar.isQuadratic_iff_sq_eq_one.mpr hψ.sq_eq_one) hβ hγ)
  subst ψ
  obtain ⟨e, he, _, _⟩ := hsplit q χ hχ.ne_one
  have hcutₐ := hcut a (hc.trans (min_le_left a b))
  have hβ := (he β).mpr ⟨hcutₐ.trans_lt hχ.cutoff_lt, hχ.LFunction_eq_zero⟩
  have hγ := (he γ).mpr ⟨hcutₐ.trans_lt hψ.cutoff_lt, hψ.LFunction_eq_zero⟩
  exact Prod.ext rfl (Option.some.inj (hβ.symm.trans hγ))

end TauCeti.LFunctions

namespace DirichletCharacter.IsExceptionalPair

variable {m M : ℕ} [NeZero m] [NeZero M] {χ : DirichletCharacter ℂ m}
  {ψ : DirichletCharacter ℂ M} {c β γ : ℝ}

/-- A fine exceptional pair that descends to the coarse modulus is the lift of the unique
coarse pair, with the same real zero. The fine zero must not be at zero, where deleted Euler
factors can introduce zeros. -/
theorem eq_changeLevel_and_eq_of_factorsThrough (hψ : ψ.IsExceptionalPair c γ)
    (hχ : χ.IsExceptionalPair c β) (hm : m ∣ M) (hγ : γ ≠ 0)
    (huniq : Set.Subsingleton {p : DirichletCharacter ℂ m × ℝ | p.1.IsExceptionalPair c p.2})
    (hfactor : ψ.FactorsThrough m) : ψ = χ.changeLevel hm ∧ γ = β := by
  obtain ⟨_, χ', rfl⟩ := hfactor
  have he : (χ', γ) = (χ, β) := huniq (hψ.of_changeLevel hγ) hχ
  exact ⟨congrArg (fun p : DirichletCharacter ℂ m × ℝ ↦ p.1.changeLevel hm) he,
    congrArg Prod.snd he⟩

/-- When both levels have unique exceptional pairs, the fine character descends exactly when
the coarse zero lies in the fine exceptional window. In particular, if the fine character
is new at the refinement, the coarse zero is at or below the fine cutoff. -/
theorem factorsThrough_iff_coarse_cutoff_lt (hψ : ψ.IsExceptionalPair c γ)
    (hχ : χ.IsExceptionalPair c β) (hm : m ∣ M) (hγ : γ ≠ 0)
    (hmuniq : Set.Subsingleton {p : DirichletCharacter ℂ m × ℝ | p.1.IsExceptionalPair c p.2})
    (hMuniq : Set.Subsingleton {p : DirichletCharacter ℂ M × ℝ | p.1.IsExceptionalPair c p.2}) :
    ψ.FactorsThrough m ↔ 1 - c / Real.log M < β := by
  refine ⟨fun hf ↦ (hψ.eq_changeLevel_and_eq_of_factorsThrough hχ hm hγ hmuniq hf).2 ▸ hψ.cutoff_lt,
    fun hβ ↦ ?_⟩
  have he : (χ.changeLevel hm, β) = (ψ, γ) := hMuniq (hχ.changeLevel hm hβ) hψ
  have hchar : χ.changeLevel hm = ψ := congrArg Prod.fst he
  rw [← hchar]
  exact χ.changeLevel_factorsThrough hm

end DirichletCharacter.IsExceptionalPair
