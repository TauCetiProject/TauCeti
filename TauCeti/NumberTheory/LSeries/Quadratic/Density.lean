/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.Basic
public import TauCeti.NumberTheory.LSeries.Quadratic.TwistSelection
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Analysis.Asymptotics.Sum.ThresholdCount
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.BadPrimes

/-!
# Counting bad quadratic twists from theta-tail estimates

A zero of a twist of an imprimitive character can be tested after replacing the character by
its primitive inducing character. For primes congruent to `7` modulo `8`, the coefficients of
that primitive twist are the Jacobi-numerator coefficients used in theta-tail mean bounds.
This links the analytic estimates for primitive characters to the set of primes used in the
zero-free twist selection theorem.

The reduction follows `New.zero_density_quadTwist` in lsernau/grh-lean (`72fead1`,
`grh/src/Lib/Analytic/QuadraticTwist.lean`).
-/

public section

open Asymptotics Filter DirichletCharacter
open scoped Nat

namespace TauCeti

/-- In a residue class modulo `q` whose primes are `7 mod 8` and coprime to `q`, the primitive
zero detector up to conductor `T²` and the mean bound for Jacobi-numerator tails give an
`O(x^(1 - δ/2))` count of bad primes up to `x`, a power saving when `δ > 0`. The count includes
zeros of twists of all characters modulo `q`, not just the primitive ones. -/
theorem isBigO_ncard_quadraticTwistBadPrimes_of_thetaTails {q : ℕ} [NeZero q]
    {a : ZMod q} {δ H : ℝ}
    (ha : ∀ {d : ℕ}, d.Prime → (d : ZMod q) = a → d % 8 = 7 ∧ q.Coprime d)
    (havg : ∀ (χ : DirichletCharacter ℂ q) (j : Fin 2),
      (fun T : ℝ ↦ ∑ d ∈ Finset.Icc 1 ⌊T ^ 2⌋₊, quadraticTwistGaussianThetaTailIntegral j
        (fun n ↦ χ.primitiveCharacter n * (jacobiSym (-(d : ℤ)) (ordCompl[2] n) : ℂ)) T)
        =O[atTop] (· ^ (2 + δ))) :
    (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a (1 / 2 + 9 * δ) H | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ (1 - δ / 2)) := by
  let S := quadraticTwistBadPrimes a (1 / 2 + 9 * δ) H
  have hprime {d : ℕ} (hd : d ∈ S) : d.Prime :=
    (mem_quadraticTwistBadPrimes_iff.mp hd).2.choose
  by_cases hδ : δ ≤ 0
  · -- If the exponent is at least one, count all positive integers up to `x`.
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hsub : {d ∈ S | (d : ℝ) ≤ x} ⊆ Set.Icc 1 ⌊x⌋₊ :=
      fun _ hd ↦ ⟨(hprime hd.1).one_lt.le, Nat.le_floor hd.2⟩
    have hcard := Set.ncard_le_ncard hsub (Set.finite_Icc ..)
    rw [Set.ncard_Icc_nat, Nat.add_sub_cancel] at hcard
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hexp : (1 : ℝ) ≤ 1 - δ / 2 := by linarith
    exact (Nat.cast_le.mpr hcard).trans ((Nat.floor_le (by linarith)).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hexp))
  let w (i : DirichletCharacter ℂ q × Fin 2) (T : ℝ) (d : ℕ) :=
    quadraticTwistGaussianThetaTailIntegral i.2
      (fun n ↦ i.1.primitiveCharacter n * (jacobiSym (-(d : ℤ)) (ordCompl[2] n) : ℂ)) T
  have hdetect :=
    eventually_exists_rpow_lt_quadraticTwistGaussianThetaTailIntegral_of_mem_quadraticTwistBadPrimes
      (a := a) H (lt_of_not_ge hδ)
  have hcount := Set.isBigO_ncard_of_threshold_sums S w q (2 + δ) (2 * δ)
    (.of_forall fun T _ _ _ ↦ quadraticTwistGaussianThetaTailIntegral_nonneg T)
    (fun i ↦ havg i.1 i.2) (by
      filter_upwards [hdetect] with T hT d hd _ hTd
      obtain ⟨he, hp, _⟩ := mem_quadraticTwistBadPrimes_iff.mp hd
      obtain ⟨h₈, hc⟩ := ha hp he
      obtain ⟨χ, j, hj⟩ := hT d hd h₈ hc hTd
      exact ⟨(χ, j), hj.le⟩)
  have hset (x : ℝ) : {d ∈ S | 1 ≤ d ∧ (d : ℝ) ≤ x} = {d ∈ S | (d : ℝ) ≤ x} := by
    ext d
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (hprime h.1).one_lt.le, h.2⟩⟩
  have hexp : (2 + δ - 2 * δ) / 2 = 1 - δ / 2 := by ring
  rwa [funext (fun x ↦ congrArg (fun s : Set ℕ ↦ (s.ncard : ℝ)) (hset x)), hexp] at hcount

end TauCeti
