/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.FrobeniusRiesz.PrimeSide
public import TauCeti.NumberTheory.NumberField.Ideal.RamifiedLogWeight
import TauCeti.NumberTheory.FrobeniusRiesz.MissedTops
import TauCeti.NumberTheory.FrobeniusRiesz.NetGainBound
import TauCeti.NumberTheory.FrobeniusRiesz.ShortOrbitBudget

/-!
# The Frobenius Riesz loss of a served-prime ledger

A gain inequality at the served tops suffices to control the full Frobenius Riesz sum.
Primes excluded by the large bad share, short orbit, or narrow power band rules carry no
net gain. The short-orbit primes are those whose signed Frobenius has short or odd order; their
reciprocal-prime budget is
`TauCeti.eventually_sum_log_div_le_one_div_of_short_orbit_frobeniusCoset`. At the other primes
below the gain cutoff, only the unserved tops and the local ledger loss need to be charged.
The global gain is measured by the ramification-weighted logarithmic norms at the finite places
of the coefficient field.

This decomposition follows Levent Alpöge's `Formalism.RankGapBounds.WeightedMeanData.Data.LoP`
in [`MeanBoundSecondForm.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
-/

public section

open Finset Filter IsDedekindDomain NumberField Real
open scoped NNReal

namespace TauCeti

open scoped Classical in
/-- Bound the doubled Frobenius Riesz sum minus the net gain of the places of `F` above
undropped inert primes up to `X`. The gain `gain p` is the summed divisibility gain less the
served colength at `p`. The local comparison uses only the served tops, and the loss `loss p`
is charged only at those undropped primes. The three exclusion sets may overlap.

The short-orbit primes are the inert primes up to `X` whose signed Frobenius `f (-1) * g p` has
order at most `x ^ α` or odd order, where `max α 0 + 2 * max δ 0 < 1`. The kernel of `f` reduces
into the signs modulo `2 ^ (n + 2)` with `x ^ 2 ≤ 2 ^ n`. The narrow power band is centred at `Y`
with relative half-width `ρ`, and the scale bound on `log (2 * Y)` is separate from the bound on
`log (2 * X)` used for the tail. The bad shares have a reciprocal-prime budget `1 / x`; at
undropped primes we allow an unserved-top budget `2 * #T / x`. Thus in addition to the local
loss budget `C`, the missed tops cost at most `24` and the tail and ramified prime cost at most
`2`, in units of `#J * #T * b`. The threshold is uniform in the host, coefficient field, and
ledger. -/
theorem eventually_sum_frobeniusRieszSum_sub_netGain_le_of_served (L : ℝ) {α δ : ℝ}
    (hαδ : max α 0 + 2 * max δ 0 < 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {N : ℕ} [NeZero N] {G K F ι τ : Type*} [Group G] [Fintype G] [CommRing K] [IsDomain K]
        [Field F] [NumberField F] (f : (ZMod N)ˣ →* G) (q : G →* Kˣ), q * q = 1 →
      ∀ {n : ℕ} (h : 2 ^ (n + 2) ∣ N), x ^ 2 ≤ (2 : ℝ) ^ n →
      f.ker ≤ (Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)).comap (ZMod.unitsMap h) →
      ∀ {M d : ℕ}, d.Prime → ∀ g : ℕ → G,
      (∀ {p} (hp : p.Prime), p ≤ M → g p ∈ f.frobeniusCoset hp 1) →
      ∀ {σ : G}, (f.cyclotomicInertia d : Set G) = {1, σ} → q σ ≠ 1 →
      (∀ p ∈ Nat.primesLE M, p ≠ d → f.cyclotomicInertia p ≠ ⊥ →
        f.cyclotomicInertia p ≤ q.ker ∧ q (g p) = 1) →
      ∀ (J : Finset ι) (T : Finset τ) (a : τ → ℝ) (w : ι → τ → G → ℝ)
        (gain loss : ℕ → ℝ) (served : ℕ → Finset τ) (candidates band : Finset ℕ)
        (share : ℕ → ℝ≥0) {X Y ρ ε b C : ℝ},
      x ≤ X → log (2 * X) ≤ L * x ^ δ → x ^ 2 ≤ (d : ℝ) → 0 ≤ b →
      (∀ t ∈ T, a t ≤ (x + 1) * b) →
      (∀ j ∈ J, ∀ t ∈ T, ∀ z, q z ≠ 1 → 0 < w j t z) →
      (∀ j ∈ J, ∀ t ∈ T, ∀ z, q z ≠ 1 → ⌊a t / w j t z⌋₊ ≤ M) →
      let inert := (Nat.primesLE M).filter fun p ↦ f.cyclotomicInertia p = ⊥ ∧ q (g p) ≠ 1
      let low := inert.filter fun p : ℕ ↦ (p : ℝ) ≤ X
      let short := low.filter fun p ↦
        (orderOf (f (-1) * g p) : ℝ) ≤ x ^ α ∨ Odd (orderOf (f (-1) * g p))
      let drop := candidates.filter (fun p ↦ x ^ (-ε) < (share p : ℝ)) ∪ short ∪ band
      let active := low.filter (· ∉ drop)
      let ramp := fun (p : ℕ) j t ↦ ∑ k ∈ (Icc 1 (p.log M)).filter Odd,
        max (a t / (p : ℝ) ^ k - w j t (g p ^ k)) 0
      (∀ p ∈ inert, X < (p : ℝ) → ∀ j ∈ J, ∀ t ∈ T,
        ∀ k ∈ (Icc 1 (p.log M)).filter Odd, x * b / X ≤ w j t (g p ^ k)) →
      0 ≤ Y → ρ ≤ (x ^ 2)⁻¹ → log (2 * Y) ≤ L * x ^ δ →
      (∀ p ∈ band, x ^ 2 ≤ (p : ℝ) ∧
        ∃ k : ℕ, 0 < k ∧ (p : ℝ) ^ k ∈ Set.Icc ((1 - ρ) * Y) ((1 + ρ) * Y)) →
      (∑ p ∈ candidates, log p / p *
        ((if x ^ (-ε) < (share p : ℝ) then 2 else 0) + 4 * (share p : ℝ)) ≤ 1 / x) →
      (∑ p ∈ active, log p / p * (T \ served p).card ≤ 2 * T.card / x) →
      (∀ p ∈ active, (∑ j ∈ J, ∑ t ∈ T ∩ served p, ramp p j t) - gain p ≤ loss p) →
      (∑ p ∈ active, (2 * log p) * loss p) ≤ C * (J.card * T.card * b) →
      (∑ j ∈ J, ∑ t ∈ T, 2 * f.frobeniusRieszSum (univ.filter fun z ↦ q z ≠ 1) (w j t) (a t)) -
        (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | rationalPrimeBelow v ∈ active},
          ((v.asIdeal.ramificationIdx ℤ : ℝ) * log v.asIdeal.absNorm / Module.finrank ℚ F) *
            (2 * gain (rationalPrimeBelow v))) ≤ (C + 26) * (J.card * T.card * b) := by
  have hδ : δ < 1 / 2 := by
    linarith only [hαδ, le_max_left δ 0, le_max_right α 0]
  filter_upwards [eventually_sum_frobeniusRieszSum_sub_netGain_le L (hδ.trans (by norm_num)),
    eventually_sum_log_div_mul_card_missed_tops_le L hδ,
    eventually_sum_log_div_le_one_div_of_short_orbit_frobeniusCoset L α δ hαδ]
    with x hnet hmiss hbudget
  intro N _ G K F ι τ _ _ _ _ _ _ f q hq n h hn hker M d hd g hg σ hI hσ hsplit J T a w gain loss
    served candidates band share X Y ρ ε b C hX hlog hdsize hb ha hw hM inert low short drop
    active ramp hcap hY hρ hlogY hband hshare hserved hlocal hloss
  -- The short signed Frobenius orbits among the inert primes up to `X` have budget `1 / x`.
  have hshort : ∑ p ∈ short, log p / p ≤ 1 / x := hbudget hn hlog h hker fun p hp ↦ by
    obtain ⟨hlow, hord⟩ := mem_filter.mp hp
    obtain ⟨hinert, hpX⟩ := mem_filter.mp hlow
    obtain ⟨hpM, hIp, -⟩ := mem_filter.mp hinert
    have hpp := Nat.prime_of_mem_primesLE hpM
    exact ⟨hpp, hpX, hIp, hg hpp (Nat.le_of_mem_primesLE hpM), hord⟩
  let gain' (p : ℕ) := if p ∈ active then gain p else 0
  let loss' (p : ℕ) := if p ∈ active then loss p else 0
  let missed (p : ℕ) := if p ∈ drop then T else T \ served p
  have hactive : active ⊆ low := filter_subset ..
  have hsub : active ⊆ Nat.primesLE M := hactive.trans ((filter_subset ..).trans (filter_subset ..))
  -- Extend by zero off the served-prime ledger, charging all tops at dropped primes.
  have hzero (p : ℕ) (_ : p ∈ Nat.primesLE M) (hp : p ∉ low) : gain' p = 0 := by
    simp [gain', active, hp]
  have hlocal' (p : ℕ) (hp : p ∈ low) :
      (∑ j ∈ J, ∑ t ∈ T, ramp p j t) - gain' p ≤
        loss' p + ∑ j ∈ J, ∑ t ∈ missed p, ramp p j t := by
    by_cases h : p ∈ drop
    · simp [gain', loss', active, h, missed]
    have hp' : p ∈ active := mem_filter.mpr ⟨hp, h⟩
    have hsplit' (j : ι) : (∑ t ∈ T, ramp p j t) =
        (∑ t ∈ T ∩ served p, ramp p j t) + ∑ t ∈ T \ served p, ramp p j t := by
      rw [sum_inter_add_sum_sdiff]
    simpa only [gain', loss', hp', ite_true, missed, h, ite_false, hsplit', sum_add_distrib,
      add_sub_right_comm, add_le_add_iff_right] using hlocal p hp'
  have hloss' : (∑ p ∈ low, 2 * log p * loss' p) ≤ C * (J.card * T.card * b) := by
    simpa only [loss', mul_ite, mul_zero, sum_ite_mem, inter_eq_right.mpr hactive] using hloss
  have h := hnet f q hq hd g hg hI hσ hsplit J T a w gain' loss' missed hX hlog hdsize hb ha hw hM
    hzero hcap (fun p _ ↦ by by_cases hp : p ∈ drop <;> simp [missed, hp]) hlocal' hloss'
    (hmiss low candidates short band T served share ε Y ρ hY hρ hlogY hband hshort hshare hserved)
  have hgain : (∑ p ∈ Nat.primesLE M, (2 * log p) * gain' p) =
      ∑ p ∈ active, log p * (2 * gain p) := by
    simp only [gain', mul_ite, mul_zero, sum_ite_mem, inter_eq_right.mpr hsub]
    exact sum_congr rfl fun p _ ↦ by ring
  have hplace :=
    finsum_ramificationIdx_mul_log_absNorm_div_finrank_mul_comp_rationalPrimeBelow_eq_sum
      (K := F) active (fun p hp ↦ Nat.prime_of_mem_primesLE (hsub hp)) (fun p ↦ 2 * gain p)
  simp only [Set.mem_ofPred_eq] at hplace
  rw [hplace, ← hgain]
  exact h.trans_eq (by ring)

end TauCeti
