/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.CompatibleTower
public import TauCeti.NumberTheory.FrobeniusRiesz.Host.Degree
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.NumberTheory.NumberField.Cyclotomic.DyadicCompositum
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Choosing the dyadic layer of a cyclic host

For a fixed base field, choose the dyadic layer before choosing the two auxiliary primes.
The real degree of the host is twice the degree of the base-and-layer compositum,
independently of the primes. Thus a single layer puts the real degrees of all
these hosts in the same factor-two window. The lower bound on the layer degree and upper
bound on its level are used for Frobenius estimates and conductor bounds, respectively.

The host and the choice of its layer are those of Levent Alpöge's `UpperTheory.Top.IsChiField`
in `Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean` and
`UpperTheory.Top.GChi` in `Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean`
of his [published formalization](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Filter IntermediateField Module NumberField Real
open TauCeti.Cyclotomic

/-- The roots of the standard compatible tower in `ℂ` are the distinguished complex roots
`complexRoot m = exp (2πi/m)`. -/
theorem TauCeti.CompatibleCyclotomicTower.complex_root_eq_complexRoot (m : ℕ) [NeZero m] :
    CompatibleCyclotomicTower.complex.root m = complexRoot m := by
  rw [root_complex, complexRoot_def]

namespace TauCeti.FrobeniusRiesz

/-- For every sufficiently large target `X`, there is a dyadic layer `n` above the prescribed
cutoff with `2^n ≤ 2X` and host real degree in `[2X, 4X]`. The layer depends on the base field
but not on its cyclotomic presentation. The window holds for all pairs of distinct primes
`q, d ≡ 3 mod 4` not dividing the chosen base level and for every common ambient level. -/
theorem exists_finrank_maximalRealSubfield_dyadicHost_mem_Icc (M : IntermediateField ℚ ℂ)
    (nmin : ℕ) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ n ≥ nmin, (2 : ℝ) ^ n ≤ 2 * X ∧
      ∀ {N f q d : ℕ} [NeZero N], M ≤ complexField f → f ∣ N →
        ∀ (h₂ : 2 ^ (n + 2) ∣ N) (hqdN : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N),
        q.Prime → d.Prime → q % 4 = 3 → d % 4 = 3 → q ≠ d → ¬ q ∣ f → ¬ d ∣ f →
        (finrank ℚ (maximalRealSubfield
          ↥(dyadicHost (M.comap (complexField N).val) {q, d} h₂ hqdN)) : ℝ) ∈
          Set.Icc (2 * X) (4 * X) := by
  by_cases hfin : FiniteDimensional ℚ M
  · obtain ⟨X₀, hX₀⟩ :=
      CompatibleCyclotomicTower.complex.exists_finrank_sup_adjoin_add_inv_two_pow_mem_Icc M nmin
    refine ⟨X₀, fun X hX ↦ ?_⟩
    obtain ⟨n, hn, hwindow, hpow⟩ := hX₀ X hX
    refine ⟨n, hn, hpow, fun hM hf h₂ hqdN hq hd hq₄ hd₄ hqd hqf hdf ↦ ?_⟩
    rw [finrank_maximalRealSubfield_dyadicHost_pair hM hf h₂ hqdN hq hd hq₄ hd₄ hqd hqf hdf,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [CompatibleCyclotomicTower.complex_root_eq_complexRoot] at hwindow
    exact ⟨by linarith [hwindow.1], by linarith [hwindow.2]⟩
  · -- Without finite dimension, the base cannot be contained in any of the cyclotomic levels.
    refine ⟨(2 : ℝ) ^ nmin, fun X hX ↦ ⟨nmin, le_rfl, ?_, ?_⟩⟩
    · linarith [show (0 : ℝ) ≤ 2 ^ nmin by positivity]
    · intro N f q d _ hM hf
      have : NeZero f := NeZero.of_dvd hf
      exact (hfin (FiniteDimensional.of_injective (inclusion hM).toLinearMap
        (inclusion hM).injective)).elim

/-- Fix a cyclotomic base subfield `M ⊆ ℚ(ζ_f)` and exponents `A > 0`, `B < A`. For every
sufficiently large `x`, one can select a layer `n` above any prescribed cutoff with `x^B ≤ 2^n`
and `2^(n+2) ≤ x^(A+1)`. For every pair of distinct primes `q,d ≡ 3 mod 4` not dividing `f`, the
dyadic host has real degree in `[2x^A, 4x^A]`, in any common ambient cyclotomic field. -/
theorem eventually_exists_dyadicHost_layer_at_scale {f : ℕ} {M : IntermediateField ℚ ℂ}
    [NeZero f] (hM : M ≤ complexField f) (nmin : ℕ) {A B : ℝ} (hA : 0 < A) (hBA : B < A) :
    ∀ᶠ x : ℝ in atTop, ∃ n ≥ nmin, x ^ B ≤ (2 : ℝ) ^ n ∧
      (2 : ℝ) ^ (n + 2) ≤ x ^ (A + 1) ∧
      ∀ {q d N : ℕ} [NeZero N], q.Prime → d.Prime → q % 4 = 3 → d % 4 = 3 → q ≠ d →
        ¬ q ∣ f → ¬ d ∣ f → f ∣ N → ∀ (h₂ : 2 ^ (n + 2) ∣ N)
        (hqdN : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N),
        let E := dyadicHost (M.comap (complexField N).val) {q, d} h₂ hqdN
        (finrank ℚ (maximalRealSubfield E) : ℝ) ∈ Set.Icc (2 * x ^ A) (4 * x ^ A) := by
  have : FiniteDimensional ℚ M :=
    FiniteDimensional.of_injective (inclusion hM).toLinearMap (inclusion hM).injective
  let T := CompatibleCyclotomicTower.complex
  obtain ⟨c, hc, -, n₀, hdeg⟩ := T.exists_finrank_sup_adjoin_add_inv_two_pow_eq M
  obtain ⟨X₀, hX₀⟩ := T.exists_finrank_sup_adjoin_add_inv_two_pow_mem_Icc M (max nmin n₀)
  filter_upwards [(tendsto_rpow_atTop hA).eventually_ge_atTop X₀,
    eventually_const_mul_rpow_le_rpow hBA (c : ℝ),
    eventually_const_mul_rpow_le_rpow (lt_add_one A) 8] with x hx hlow hupp
  obtain ⟨n, hn, hwindow, hnupper⟩ := hX₀ (x ^ A) hx
  have hnlower : x ^ B ≤ (2 : ℝ) ^ n := by
    rw [hdeg n ((le_max_right ..).trans hn), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      at hwindow
    exact le_of_mul_le_mul_left (hlow.trans hwindow.1) (by exact_mod_cast hc.trans_lt' zero_lt_one)
  refine ⟨n, (le_max_left ..).trans hn, hnlower, ?_, ?_⟩
  · rw [pow_add]
    linarith
  intro q d N _ hq hd hq₄ hd₄ hqd hqf hdf hf h₂ hqdN
  dsimp only
  rw [finrank_maximalRealSubfield_dyadicHost_pair hM hf h₂ hqdN hq hd hq₄ hd₄ hqd hqf hdf,
    Nat.cast_mul, Nat.cast_ofNat, Set.mem_Icc]
  rw [CompatibleCyclotomicTower.complex_root_eq_complexRoot] at hwindow
  constructor <;> linarith [hwindow.1, hwindow.2]

end TauCeti.FrobeniusRiesz
