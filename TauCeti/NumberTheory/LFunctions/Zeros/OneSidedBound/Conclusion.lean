/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroFree
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FromMainInequality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Nonvanishing

/-!
# Dirichlet nonvanishing from the aggregate prime-sum inequality

The aggregate inequality at large cutoffs gives a one-sided estimate for the signed
prime remainder. The latter excludes Dirichlet zeros to the right of `1/2` at the
parameter modulus, and adding Euler factors does not change this zero-freeness. Thus
one only needs the aggregate inequality at a single suitable multiple of the level. For
Dirichlet GRH at all levels it suffices to supply one suitably scaled witness at each
large cutoff for each parameter pair and small exponent loss.

This is the passage from `New.star_inequality` to `New.grh` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction).
-/

public section

open DirichletCharacter Filter Real
open scoped NNReal

namespace TauCeti.OneSidedBound

/-- Suppose the aggregate prime-sum inequality holds for all admissible data at sufficiently
large cutoffs for each parameter pair of modulus `q`, a positive multiple of `1680`. Then
Dirichlet L-functions at every divisor level of `q` are zero-free right of `1/2`. The vacuum
bound and starting cutoff can depend on the parameter pair. In particular, to treat all
characters of level `N` it suffices to take `q = 1680 * N`. -/
theorem forall_zeroFreeRightOf_LFunction_of_mainInequality {q : ℕ} [NeZero q]
    (hq : 1680 ∣ q)
    (hmain : ∀ (P : Parameters), P.q₀ = q → ∃ vacuumBound : ℝ≥0,
      ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x,
        D.MainInequality) :
    ∀ (N : ℕ) [NeZero N], ∀ χ : DirichletCharacter ℂ N, N ∣ q →
      ZeroFreeRightOf (1 / 2) χ.LFunction := by
  have hqfree := forall_zeroFreeRightOf_LFunction_of_primeRemainder_le_at_level hq (by
    intro P hP ε hε
    obtain ⟨_, hPmain⟩ := hmain P hP
    exact P.eventually_primeRemainder_le_rpow_of_mainInequality hPmain ε hε)
  intro N _ χ hN
  exact (χ.zeroFreeRightOf_LFunction_changeLevel_iff hN (by norm_num)).mp
    (hqfree (χ.changeLevel hN))

/-- Dirichlet GRH follows if each quadratic parameter pair and each small exponent loss admit
witnesses of the main inequality at all sufficiently large integer cutoffs. The witnesses
must have the indicated growth of the two larger scales, but need not exhaust the admissible
data or share a uniform starting cutoff. -/
theorem grh_of_eventually_exists_mainInequality
    (hmain : ∀ (P : Parameters) (ε : ℝ), ε ∈ Set.Ioo 0 (1 / 100) →
      ∀ᶠ x : ℕ in atTop, ∃ (vacuumBound : ℝ≥0) (D : AdmissibleData P vacuumBound x),
        (x : ℝ) ^ (ε / 6) - 1 ≤ Real.log D.x₁ ∧ Real.log D.b ≤ (x : ℝ) ^ ε + 1 ∧
          D.MainInequality) : GRH := by
  rw [grh_def]
  intro N _ χ
  apply χ.dirichletGRH_iff_zeroFreeRightOf.mpr
  exact forall_zeroFreeRightOf_LFunction_of_primeRemainder_le
    (fun P ↦ P.eventually_primeRemainder_le_rpow_of_eventually_exists_mainInequality (hmain P)) N χ

end TauCeti.OneSidedBound
