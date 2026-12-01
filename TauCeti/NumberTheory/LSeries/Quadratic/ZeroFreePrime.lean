/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Quadratic.LegendreTwistSelection
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import TauCeti.NumberTheory.LSeries.Quadratic.Density
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.JacobiAverage
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.ZeroDetection

/-!
# Zero-free quadratic twists in a residue class

For a fixed modulus, the primes in a class that give a zero of some quadratic twist in a fixed
box to the right of `1/2` satisfy a power-saving counting estimate. In a reduced class this
allows the twisting prime to be chosen arbitrarily large, avoiding zeros for all the characters
of the modulus simultaneously.

The argument follows `New.zero_density_quadTwist` and `New.exists_entireL_quadTwist_ne_zero` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Analytic/QuadraticTwist.lean).
-/

public section

open Asymptotics DirichletCharacter Filter
open scoped Nat

namespace TauCeti

/-- Count primes up to `x` at which some quadratic twist has a zero in the box
`β ≤ Re s`, `|Im s| ≤ H`. At fixed `q`, `β > 1/2` and `H`, the exponent saves
`(β - 1/2) / 18` over counting all integers. The class is assumed to have only primes
congruent to `7` modulo `8` and coprime to `q`. -/
theorem isBigO_ncard_quadraticTwistBadPrimes {q : ℕ} [NeZero q] {a : ZMod q} {β H : ℝ}
    (ha : ∀ ⦃d : ℕ⦄, d.Prime → (d : ZMod q) = a → d % 8 = 7 ∧ q.Coprime d)
    (hβ : 1 / 2 < β) :
    (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a β H | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ (1 - (β - 1 / 2) / 18)) := by
  let δ := (β - 1 / 2) / 9
  have hδ : 0 < δ := div_pos (sub_pos.mpr hβ) (by norm_num)
  have hbox : 1 / 2 + 9 * δ = β := by dsimp [δ]; ring
  have hexp : 1 - δ / 2 = 1 - (β - 1 / 2) / 18 := by dsimp [δ]; ring
  rw [← hexp, ← hbox]
  apply isBigO_ncard_quadraticTwistBadPrimes_of_thetaTails (fun {d} hd hda ↦ ha hd hda)
  · intro χ j
    obtain ⟨C, _, hC⟩ := exists_sum_quadraticTwistGaussianThetaTailIntegral_jacobiSym_le hδ
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      quadraticTwistGaussianThetaTailIntegral_nonneg T), Real.norm_of_nonneg (by positivity)]
    exact hC j _ (fun n ↦ χ.primitiveCharacter.norm_le_one n) T hT.le
  · -- Take one threshold for both parities before quantifying over conductors.
    have h := eventually_all.mpr fun j : Fin 2 ↦
      eventually_rpow_lt_quadraticTwistGaussianThetaTailIntegral j H hδ
    filter_upwards [h] with T hT N _ ψ j hp hn hj hN s hs him hz
    exact hT j hp hn hj hN hs him hz

/-- A reduced class whose primes are `7 mod 8` contains arbitrarily large twisting primes
for which all pole-removed Legendre-twisted L-functions at level `q * d` are zero-free in the
fixed box `β ≤ Re s`, `|Im s| ≤ H`, when `β > 1/2`. -/
theorem exists_prime_entireLFunction_legendreTwist_ne_zero {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (ha₈ : ∀ ⦃d : ℕ⦄, d.Prime → (d : ZMod q) = a → d % 8 = 7)
    {β : ℝ} (hβ : 1 / 2 < β) (H : ℝ) (N : ℕ) :
    ∃ d > N, ∃ hd : d.Prime, (d : ZMod q) = a ∧ Odd d ∧
      letI : Fact d.Prime := ⟨hd⟩
      ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
        β ≤ s.re → |s.im| ≤ H → (χ.legendreTwist d).entireLFunction s ≠ 0 := by
  refine exists_prime_entireLFunction_legendreTwist_ne_zero_of_density ha
    (B := 1 - (β - 1 / 2) / 18) (by linarith) ?_ N
  exact isBigO_ncard_quadraticTwistBadPrimes (fun {d} hd hda ↦
    ⟨ha₈ hd hda, ((ZMod.isUnit_iff_coprime _ _).mp (hda ▸ ha)).symm⟩) hβ

end TauCeti
