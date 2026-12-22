/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.ZeroFree
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.TrivialZeros.Basic

/-!
# Reflection of the zeros of Dirichlet L-functions

In the open strip `0 < re s < 1` the functional equation carries the zeros of the continued
Dirichlet L-function `χ.LFunction`, with their multiplicities, to those of `χ⁻¹.LFunction`
under `s ↦ 1 - s`. Both the reflection and the order form of the conjugation identity
`L(χ⁻¹, conj s) = conj L(χ, s)` (`DirichletCharacter.meromorphicOrderAt_LFunction_inv_conj`) are
simp lemmas, so `simp` rewrites the order of `χ.LFunction` at `1 - conj s`, for `0 < re s < 1`, to
its order at `s`: the zeros in the open strip are invariant under `s ↦ 1 - conj s`. Orders are read
with `meromorphicOrderAt`, so the pole at `1` of the principal character, which lies outside the
open strip, needs no exception; for the character modulo `1` the statements are about
`riemannZeta`.

For a primitive character the reflection is read off Mathlib's functional equation
`DirichletCharacter.IsPrimitive.completedLFunction_one_sub`, whose factor `N ^ (s - 1 / 2)` times
the root number is analytic and nonzero, together with
`DirichletCharacter.meromorphicOrderAt_completedLFunction`: on `0 < re s` the
completed function and `χ.LFunction` have the same order. An arbitrary character has, in the open
strip, the orders of its primitive character, since the deleted Euler factors vanish only on
`re s = 0` (`DirichletCharacter.meromorphicOrderAt_LFunction_changeLevel`); so the reflection holds
for every character.

Off the line `re s = 0`, every zero `s` of `χ.LFunction` is either a pole of the gamma factor
`χ.gammaFactor s = Γℝ(s + j)` (`j = 0` for even and `j = 1` for odd `χ`, so `s + j` is one of
`0, -2, -4, …` by `DirichletCharacter.gammaFactor_eq_zero_iff_of_even` and
`DirichletCharacter.gammaFactor_eq_zero_iff_of_odd`), or `1 - s` is a zero of `χ⁻¹.LFunction`;
again primitivity is not needed. In the open strip this is the reflection above; in the open left
half-plane the zeros of every character are the poles of its gamma factor
(`DirichletCharacter.LFunction_eq_zero_iff_of_re_neg`); and there is no zero with `re s ≥ 1` apart
from, possibly, Mathlib's value at the pole `1` of the principal character. That point needs no
exception: modulo `1` the value is `riemannZeta 1 ≠ 0`, and modulo `N > 1` the principal character
vanishes at `1 - 1 = 0` through its Euler factors. The implication does not reverse: for `re s > 1`
the point `1 - s` may be a trivial zero of `χ⁻¹.LFunction`, but `s` is never a zero of
`χ.LFunction`.

The same reflection for the entire completion of a primitive character is
`TauCeti.LFunctions.analyticOrderAt_dirichletData_entireCompletion_one_sub`. Its comparison with
`χ.LFunction` on `re s > 0`,
`TauCeti.LFunctions.analyticOrderAt_dirichletData_entireCompletion_eq_LFunction`, needs `χ ≠ 1`,
so it does not cover `riemannZeta`; the order form here is read off Mathlib's functional
equation directly, uniformly in `χ`.

The half-plane predicate `TauCeti.ZeroFreeRightOf σ χ.LFunction` excludes points of positive
meromorphic order only, so it allows the pole `1` of the principal character even when `σ < 1`.
It holds for `χ⁻¹` exactly when it holds for `χ`, for every `σ`
(`DirichletCharacter.zeroFreeRightOf_LFunction_inv_iff`). The reflection turns it into a
statement about the zeros in the open strip: for `σ ≥ 0` it holds exactly when every zero `ρ` with
`0 < re ρ < 1` has `1 - σ ≤ re ρ ≤ σ`. At `σ = 1 / 2` this is the critical-line form of
the generalized Riemann hypothesis for `χ`; its form with the zeros in the half-plane `0 < re s`
reads pointwise values there, and so excludes the pole `1` of the principal character explicitly.

## Main results

* `DirichletCharacter.meromorphicOrderAt_LFunction_one_sub`: for `0 < re s < 1`, the order of
  `χ.LFunction` at `1 - s` is that of `χ⁻¹.LFunction` at `s`.
* `DirichletCharacter.LFunction_one_sub_eq_zero_iff`: the value form of the reflection.
* `DirichletCharacter.gammaFactor_eq_zero_or_LFunction_inv_one_sub_eq_zero`: for `re s ≠ 0`, a
  zero `s` of `χ.LFunction` is a pole of the gamma factor or reflects to a zero `1 - s`
  of `χ⁻¹.LFunction`.
* `DirichletCharacter.zeroFreeRightOf_LFunction_iff`: for `σ ≥ 0`, the strip form of
  `ZeroFreeRightOf σ χ.LFunction`.
* `DirichletCharacter.zeroFreeRightOf_one_half_LFunction_iff_re_eq_one_half`,
  `DirichletCharacter.zeroFreeRightOf_one_half_LFunction_iff_forall_re_pos`: the two forms at
  `σ = 1 / 2`, with the zeros in the open strip and with the zeros in `re s > 0` off the pole.

## References

* The statements follow `Claim.prim_reflect` and `Claim.strip`
  (`Development/AutomorphicArithmetic/CharacterBoxes/ClaimStrip.lean`), `Deduction.LFunction_conj`
  (`Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/LFunctionConj.lean`) and
  `Deduction.Gchi_conj_LFunction`
  (`Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/GchiConj.lean`) of the Lean
  formalization of the Riemann hypothesis for Dirichlet L-functions,
  https://github.com/leanprover-community/riemann-hypothesis.
* The reflection for every character off `re s = 0` follows
  `New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero` (`src/Lib/Analytic/ZeroSymmetry.lean`) of
  grh-lean, https://github.com/lsernau/grh-lean, commit `72fead1`.
* D. Loeffler, M. Stoll, `Mathlib.NumberTheory.LSeries.DirichletContinuation`, for the
  functional equation.
-/

public section

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

namespace DirichletCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- The reflection of orders in the open strip, for a primitive character, read off the orders of
the completed L-functions. -/
private theorem IsPrimitive.meromorphicOrderAt_LFunction_one_sub {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    meromorphicOrderAt χ.LFunction (1 - s) = meromorphicOrderAt χ⁻¹.LFunction s := by
  set g : ℂ → ℂ := fun z ↦ (N : ℂ) ^ (z - 1 / 2) * χ.rootNumber with hg_def
  have heq : (χ.completedLFunction ∘ fun z ↦ 1 - z) = g * χ⁻¹.completedLFunction :=
    funext fun z ↦ by
      simpa only [Function.comp_apply, Pi.mul_apply, hg_def] using hχ.completedLFunction_one_sub z
  have hg : AnalyticAt ℂ g s :=
    (analyticAt_const.cpow (by fun_prop) (by simp [NeZero.ne N])).mul analyticAt_const
  have hg0 : g s ≠ 0 :=
    mul_ne_zero (by simp [NeZero.ne N]) (rootNumber_ne_zero hχ)
  rw [← χ.meromorphicOrderAt_completedLFunction (by simpa using hs1),
    ← χ⁻¹.meromorphicOrderAt_completedLFunction hs0,
    ← meromorphicOrderAt_comp_of_deriv_ne_zero (f := χ.completedLFunction) (g := fun z ↦ 1 - z)
      (by fun_prop) (by simp), heq, meromorphicOrderAt_mul_of_ne_zero hg hg0]

/-- **Reflection of zeros in the critical strip.** For `0 < re s < 1`, the order of
`χ.LFunction` at `1 - s` is the order of `χ⁻¹.LFunction` at `s`. Primitivity is not needed: in the
open strip a character has the orders of its primitive character. -/
@[simp]
theorem meromorphicOrderAt_LFunction_one_sub {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    meromorphicOrderAt χ.LFunction (1 - s) = meromorphicOrderAt χ⁻¹.LFunction s := by
  have hdvd := χ.conductor_dvd_level
  calc meromorphicOrderAt χ.LFunction (1 - s)
      = meromorphicOrderAt χ.primitiveCharacter.LFunction (1 - s) := by
        conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
        exact meromorphicOrderAt_LFunction_changeLevel _ hdvd (by simpa using (sub_pos.mpr hs1).ne')
    _ = meromorphicOrderAt χ.primitiveCharacter⁻¹.LFunction s :=
        χ.primitiveCharacter_isPrimitive.meromorphicOrderAt_LFunction_one_sub hs0 hs1
    _ = meromorphicOrderAt χ⁻¹.LFunction s := by
        rw [← meromorphicOrderAt_LFunction_changeLevel _ hdvd hs0.ne', map_inv,
          changeLevel_primitiveCharacter]

/-- For `0 < re s < 1`, `χ.LFunction` vanishes at `1 - s` exactly when `χ⁻¹.LFunction` vanishes
at `s`. -/
@[simp]
theorem LFunction_one_sub_eq_zero_iff {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    χ.LFunction (1 - s) = 0 ↔ χ⁻¹.LFunction s = 0 := by
  have hs : s ≠ 1 := fun h ↦ by simp [h] at hs1
  have hs' : 1 - s ≠ 1 := fun h ↦ by simp [sub_eq_self.1 h] at hs0
  have h := congrArg (0 < ·) (χ.meromorphicOrderAt_LFunction_one_sub hs0 hs1)
  simpa [hs, hs'] using h

/-- **Reflection of the zeros for every character.** Let `s` with `re s ≠ 0` be a zero of
`χ.LFunction`, for a Dirichlet character `χ`, primitive or not. Then `s` is a pole of the gamma
factor of `χ` (where Mathlib's `χ.gammaFactor` vanishes: `s ∈ {0, -2, -4, …}` for even `χ` and
`s ∈ {-1, -3, -5, …}` for odd `χ`), or `1 - s` is a zero of `χ⁻¹.LFunction`. The first alternative
holds for the zeros with `re s < 0`, the second for those with `0 < re s < 1`; there are no zeros
with `re s ≥ 1` other than, possibly, Mathlib's value at the pole `s = 1` of the principal
character modulo `N > 1`, whose L-function vanishes at `1 - s = 0`. -/
theorem gammaFactor_eq_zero_or_LFunction_inv_one_sub_eq_zero {s : ℂ} (hs0 : s.re ≠ 0)
    (hs : χ.LFunction s = 0) :
    χ.gammaFactor s = 0 ∨ χ⁻¹.LFunction (1 - s) = 0 := by
  rcases hs0.lt_or_gt with hneg | hpos
  · exact .inl ((χ.LFunction_eq_zero_iff_of_re_neg hneg).mp hs)
  refine .inr ?_
  by_cases h1 : χ = 1 ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [inv_one, sub_self]
    obtain rfl | hN := eq_or_ne N 1
    · simp [riemannZeta_one_ne_zero] at hs
    refine (LFunctionTrivChar_eq_mul_riemannZeta zero_ne_one).trans
      (mul_eq_zero_of_left (Finset.prod_eq_zero (i := N.minFac) ?_ (by simp)) _)
    exact Nat.mem_primeFactors.2 ⟨Nat.minFac_prime hN, N.minFac_dvd, NeZero.ne N⟩
  · refine (χ⁻¹.LFunction_one_sub_eq_zero_iff hpos ?_).mpr (by rwa [inv_inv])
    exact χ.re_lt_one_of_LFunction_eq_zero (not_and_or.1 h1).symm hs

/-- **Strip form of a zero-free half-plane.** For `σ ≥ 0`, `χ.LFunction` is zero-free right of `σ`
exactly when every zero `ρ` in the open strip `0 < re ρ < 1` has `1 - σ ≤ re ρ ≤ σ`. For
`σ < 1 / 2` both sides say that there is no zero in the open strip, and for `σ ≥ 1` both hold.
The hypothesis `0 ≤ σ` excludes the zeros with `re ρ ≤ 0`, which the right side does not see.
`ZeroFreeRightOf` rules out points of positive meromorphic order only, so the pole `1` of the
principal character is allowed on the left even when `σ < 1`; the right side reads values only in
the open strip, which does not contain the pole. -/
theorem zeroFreeRightOf_LFunction_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    ZeroFreeRightOf σ χ.LFunction ↔ ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
      1 - σ ≤ ρ.re ∧ ρ.re ≤ σ := by
  rw [zeroFreeRightOf_iff]
  refine ⟨fun h ρ hρ0 hρ1 hρ ↦ ?_, fun h s hs ↦ ?_⟩
  · have hpos : 0 < meromorphicOrderAt χ.LFunction ρ :=
      (χ.meromorphicOrderAt_LFunction_pos_iff).2 ⟨hρ, .inl fun h1 ↦ by simp [h1] at hρ1⟩
    have hle (z : ℂ) (hz : 0 < meromorphicOrderAt χ.LFunction z) : z.re ≤ σ :=
      not_lt.1 fun hσz ↦ (h z hσz).not_gt hz
    have hconj := hle (1 - conj ρ)
      (by simpa [hρ0, hρ1] using hpos)
    have hre : (1 - conj ρ).re = 1 - ρ.re := by simp
    exact ⟨by linarith, hle ρ hpos⟩
  · refine not_lt.1 fun hpos ↦ ?_
    obtain ⟨h0, h1⟩ := (χ.meromorphicOrderAt_LFunction_pos_iff).1 hpos
    exact hs.not_ge (h s (hσ.trans_lt hs) (χ.re_lt_one_of_LFunction_eq_zero h1 h0) h0).2

/-- **Critical-line form.** `χ.LFunction` is zero-free right of `1 / 2` exactly when every zero
in the open strip `0 < re ρ < 1` lies on the critical line `re ρ = 1 / 2`. As in
`zeroFreeRightOf_LFunction_iff`, the left side excludes only points of positive order, so the pole
`1` of the principal character does not contradict it; the right side never reads the pole. -/
theorem zeroFreeRightOf_one_half_LFunction_iff_re_eq_one_half :
    ZeroFreeRightOf (1 / 2) χ.LFunction ↔
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1 / 2 := by
  rw [χ.zeroFreeRightOf_LFunction_iff (by norm_num)]
  refine forall₄_congr fun ρ _ _ _ ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    constructor <;> linarith

/-- **Critical-line form, without the strip.** `χ.LFunction` is zero-free right of `1 / 2` exactly
when every zero `s` with `0 < re s`, other than the pole `1` of the principal character, lies on
the critical line `re s = 1 / 2`. Unlike the left side, which reads orders, the right side reads
pointwise values on the half-plane `0 < re s`, which contains the pole; the guard `χ ≠ 1 ∨ s ≠ 1`
excludes the value Mathlib assigns at the pole. -/
theorem zeroFreeRightOf_one_half_LFunction_iff_forall_re_pos :
    ZeroFreeRightOf (1 / 2) χ.LFunction ↔
      ∀ s : ℂ, 0 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s = 0 → s.re = 1 / 2 := by
  rw [χ.zeroFreeRightOf_one_half_LFunction_iff_re_eq_one_half]
  refine ⟨fun h s hs0 h1 hs ↦ h s hs0 (χ.re_lt_one_of_LFunction_eq_zero h1.symm hs) hs,
    fun h ρ hρ0 hρ1 hρ ↦ h ρ hρ0 (.inr fun h1 ↦ by simp [h1] at hρ1) hρ⟩

end DirichletCharacter
