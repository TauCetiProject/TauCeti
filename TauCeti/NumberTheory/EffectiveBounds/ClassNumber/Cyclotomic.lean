/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalPowers
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# Class numbers of cyclotomic fields times indices of local powers

Let `K = ℚ(μ_M)` with `M ≠ 0`, of degree `φ(M)`. Its discriminant satisfies `|d_K| ≤ M ^ φ(M)`
(`IsCyclotomicExtension.Rat.natAbs_discr`), so `h_K ≤ M ^ φ(M) · 4 ^ φ(M)`
(`NumberField.classNumber_le_nat_of_abs_discr_le`). For a finite set `S` of finite places of `K`
with `#S ≤ φ(M)`, the finite ideles that are `M`-th powers at the places of `S` have index at most
`M ^ (2 #S + φ(M)) ≤ M ^ (3 φ(M))`
(`IsDedekindDomain.FiniteAdeleRing.index_localPowerSubgroup_le`). With `φ(M) ≤ M ≤ 2 ^ M` the
product of the class number and the index is at most `2 ^ (4 M² + 2 M)`.

The places above a rational prime `ℓ` are at most `[K : ℚ]` in number, so the bound applies to
them, and in particular the product is at most `2 ^ (M³ + 5 M² + M)`.

The product bounds the number of idelic detecting points needed to test the classes unramified
outside `ℓ`: for `M ≥ 3`, so that `K` is totally complex, class field theory detects the
homomorphisms from the absolute Galois group of `K` that are killed by `M` and unramified
outside the places `S` above `ℓ` by finitely many elements `pᵢ`, with integers `nᵢ ≥ 2` whose
product divides the class number times the index; so their number is at most the base-2
logarithm of that product.

## Main results

* `TauCeti.IsCyclotomicExtension.Rat.classNumber_mul_index_localPowerSubgroup_le_of_card_le`: for
  `M ≠ 0` and a finite set `S` of at most `[K : ℚ]` finite places of `K = ℚ(μ_M)`, the class
  number of `K` times the index of the finite ideles that are `M`-th powers at `S` is at most
  `2 ^ (4 M² + 2 M)`.
* `TauCeti.IsCyclotomicExtension.Rat.classNumber_mul_index_localPowerSubgroup_le`: for `M ≠ 0`, a
  prime `ℓ` and a finite set `S` of finite places of `K = ℚ(μ_M)` above `ℓ`, the same product is
  at most `2 ^ (M³ + 5 M² + M)`.

## References

* The corresponding statements are in the folder `grh` of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207, `Lib/Cyclotomic/OddSha`:
  `New.OddPart.classNumber_mul_index_idelesPowAt_le`, `New.ncard_placesDividing_le_finrank`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField IsCyclotomicExtension.Rat

namespace TauCeti.IsCyclotomicExtension.Rat

variable {K : Type*} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  [IsCyclotomicExtension {M} ℚ K]

/-- For `M ≠ 0`, `K = ℚ(μ_M)` and a finite set `S` of finite places of `K` with
`#S ≤ [K : ℚ]`, the class number of `K` times the index of the finite ideles that are `M`-th
powers at the places of `S` is at most `2 ^ (4 M² + 2 M)`. -/
theorem classNumber_mul_index_localPowerSubgroup_le_of_card_le
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : S.card ≤ Module.finrank ℚ K) :
    classNumber K * (localPowerSubgroup K (S : Set (HeightOneSpectrum (𝓞 K))) M).index ≤
      2 ^ (4 * M ^ 2 + 2 * M) := by
  have hφ : Module.finrank ℚ K ≤ M := (finrank M K).trans_le M.totient_le
  have hM : 1 ≤ M := NeZero.one_le
  -- `|d_K| = M ^ φ(M) / ∏_{p ∣ M} p ^ (φ(M) / (p - 1)) ≤ M ^ [K : ℚ]`
  have hD : |NumberField.discr K| ≤ ((M ^ Module.finrank ℚ K : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs, Nat.cast_le, natAbs_discr M K, finrank M K]
    exact Nat.div_le_self _ _
  calc classNumber K * (localPowerSubgroup K (S : Set (HeightOneSpectrum (𝓞 K))) M).index
      ≤ M ^ Module.finrank ℚ K * 4 ^ Module.finrank ℚ K *
          M ^ (2 * S.card + Module.finrank ℚ K) :=
        Nat.mul_le_mul (classNumber_le_nat_of_abs_discr_le K hD)
          (index_localPowerSubgroup_le S (NeZero.ne M))
    _ ≤ M ^ M * 4 ^ M * M ^ (3 * M) := by gcongr; omega
    _ = M ^ (4 * M) * 4 ^ M := by ring
    _ ≤ (2 ^ M) ^ (4 * M) * 4 ^ M := by gcongr; exact M.lt_two_pow_self.le
    _ = 2 ^ (4 * M ^ 2 + 2 * M) := by
      have h4 : (4 : ℕ) ^ M = 2 ^ (2 * M) := by rw [pow_mul]; norm_num
      rw [h4]
      ring

/-- For `M ≠ 0`, `K = ℚ(μ_M)`, a prime `ℓ` and a finite set `S` of finite places of `K` above
`ℓ`, the class number of `K` times the index of the finite ideles that are `M`-th powers at the
places of `S` is at most `2 ^ (M³ + 5 M² + M)`. -/
theorem classNumber_mul_index_localPowerSubgroup_le {ℓ : ℕ} (hℓ : ℓ.Prime)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : ∀ v ∈ S, (ℓ : 𝓞 K) ∈ v.asIdeal) :
    classNumber K * (localPowerSubgroup K (S : Set (HeightOneSpectrum (𝓞 K))) M).index ≤
      2 ^ (M ^ 3 + 5 * M ^ 2 + M) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  -- `S` lies in the set of places above `ℓ`, which has at most `[K : ℚ]` elements
  have hcard : S.card ≤ Module.finrank ℚ K :=
    (Finset.card_le_card fun v hv ↦
      TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.2 (hS v hv)).trans
      TauCeti.NumberField.card_heightOneSpectrumPrimesOverFinset_le_finrank
  refine (classNumber_mul_index_localPowerSubgroup_le_of_card_le S hcard).trans ?_
  exact Nat.pow_le_pow_right two_pos <| by
    linarith [Nat.le_self_pow two_ne_zero M, Nat.zero_le (M ^ 3)]

end TauCeti.IsCyclotomicExtension.Rat
