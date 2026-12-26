/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
public import TauCeti.Combinatorics.Young.Durfee
import TauCeti.Combinatorics.Young.Partitions

/-!
# Partitions with a given Durfee square

Cutting off the Durfee square of side `s` from a partition leaves two partitions with parts at most
`s`: the piece below the square, and the transpose of the piece to its right. The first has
`ℓ(λ) - s` parts and the second `λ₁ - s` parts, where `ℓ(λ)` is the number of parts of `λ` and `λ₁`
its largest part. So a sum over the partitions of `n` with Durfee square of side `s`, of a weight
depending on `λ₁` and `ℓ(λ)`, is a sum over pairs of partitions with parts at most `s`.

Weighting `λ` by `a ^ ℓ(λ)` gives the generating series of the partitions with Durfee square of
side `s`, namely `aˢ X^(s²) / ((X; X)_s (aX; X)_s)`, and summing over `s` gives the two-variable
Durfee identity `∑_λ a^ℓ(λ) X^|λ| = ∑ₛ aˢ X^(s²) / ((X; X)_s (aX; X)_s)`.

## Main definitions

* `Nat.Partition.durfeeGenFun a s`: the generating series of the partitions with Durfee square of
  side `s`, each part weighted by `a`.

## Main results

* `Nat.Partition.sum_filter_durfeeSize_eq`: sums over the partitions of `n` with Durfee square of
  side `s` as sums over pairs of partitions with parts at most `s`.
* `Nat.Partition.durfeeGenFun_eq` and `Nat.Partition.durfeeGenFun_mul_qPochhammer`: the series with
  fixed side, as a product of two bounded partition series and with denominators cleared.
* `Nat.Partition.durfeeGenFun_one_mul_qPochhammer_sq`: the count of the partitions with Durfee
  square of side `s` has generating series `X^(s²) / (X; X)_s²`.
* `Nat.Partition.partCountGenFun_eq_durfee` and `Nat.Partition.hasSum_durfeeGenFun`: the
  two-variable Durfee identity, coefficientwise and as a convergent sum.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Proposition 1.8.6(b) and Figure 1.18, p. 72.
* I. Pak, *Partition bijections, a survey*, Ramanujan J. 12 (2006), 5–75, §2.3.1.
-/

public section

open Finset PowerSeries YoungDiagram
open TauCeti (qPochhammer)

namespace Nat.Partition

variable {R M : Type*}

/-- **Cutting off the Durfee square.** The partitions of `n` with Durfee square of side `s`
correspond to the pairs of partitions of total size `n - s²` with all parts at most `s`: the
transpose of the piece to the right of the square, and the piece below it. The largest part is `s`
plus the number of parts of the first, and the number of parts is `s` plus that of the second. -/
theorem sum_filter_durfeeSize_eq [AddCommMonoid M] (n s : ℕ) (w : ℕ → ℕ → M) :
    ∑ p : n.Partition with (ofPartition p).durfeeSize = s, w p.parts.sup p.parts.card =
      if s ^ 2 ≤ n then
        ∑ k ∈ antidiagonal (n - s ^ 2), ∑ a ∈ restricted k.1 (· ≤ s),
          ∑ b ∈ restricted k.2 (· ≤ s), w (s + a.parts.card) (s + b.parts.card)
      else 0 := by
  split_ifs with hs
  swap
  · refine sum_eq_zero fun p hp ↦ (hs ?_).elim
    simpa [(mem_filter.1 hp).2] using (ofPartition p).durfeeSize_sq_le_card
  simp_rw [← sum_product', sum_sigma']
  symm
  -- Glue the two pieces onto the square of side `s`.
  refine sum_bij (fun z hz ↦ (durfeeDissection.symm ⟨s,
      ⟨ofPartition z.2.1, (mem_restricted_le_iff_rowLen_zero_ofPartition_le _).1
        (mem_product.1 (mem_sigma.1 hz).2).1⟩,
      ⟨ofPartition z.2.2, (mem_restricted_le_iff_rowLen_zero_ofPartition_le _).1
        (mem_product.1 (mem_sigma.1 hz).2).2⟩⟩).toPartition ?_)
    (fun z hz ↦ ?_) (fun z hz z' hz' h ↦ ?_) (fun p hp ↦ ?_) (fun z hz ↦ ?_)
  · have := mem_antidiagonal.1 (mem_sigma.1 hz).1
    simp only [card_durfeeDissection_symm, card_ofPartition]
    omega
  · simp
  · obtain ⟨⟨k, l⟩, a, b⟩ := z
    obtain ⟨⟨k', l'⟩, a', b'⟩ := z'
    replace h : ofPartition a = ofPartition a' ∧ ofPartition b = ofPartition b' := by
      simpa using congrArg ofPartition h
    -- The sizes of the pieces are read off their diagrams.
    obtain rfl : k = k' := by simpa using congrArg YoungDiagram.card h.1
    obtain rfl : l = l' := by simpa using congrArg YoungDiagram.card h.2
    rw [ofPartition_injective h.1, ofPartition_injective h.2]
  · obtain ⟨⟨d, ⟨a, ha⟩, ⟨b, hb⟩⟩, hz⟩ := durfeeDissection.symm.surjective (ofPartition p)
    obtain rfl : d = s := by simpa [← hz] using (mem_filter.1 hp).2
    have hcard : n = d ^ 2 + a.card + b.card := by
      simpa [hz] using card_durfeeDissection_symm ⟨d, ⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨(a.card, b.card), a.toPartition rfl, b.toPartition rfl⟩, ?_, ofPartition_injective ?_⟩
    · simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_product,
        mem_restricted_le_iff_rowLen_zero_ofPartition_le, ofPartition_toPartition]
      exact ⟨by omega, ha, hb⟩
    · simp only [ofPartition_toPartition, hz]
  · rw [← rowLen_zero_ofPartition (toPartition _ _), ← colLen_zero_ofPartition (toPartition _ _),
      ofPartition_toPartition, rowLen_zero_eq_durfeeSize_add (durfeeDissection.symm _),
      colLen_zero_eq_durfeeSize_add (durfeeDissection.symm _), durfeeSize_durfeeDissection_symm,
      Equiv.apply_symm_apply, colLen_zero_ofPartition, colLen_zero_ofPartition]

/-- A sum over the partitions of `n` splits by the side of the Durfee square, which is at most
`n`. -/
theorem sum_eq_sum_range_durfeeSize [AddCommMonoid M] {n : ℕ} (w : n.Partition → M) :
    ∑ p, w p = ∑ s ∈ range (n + 1), ∑ p with (ofPartition p).durfeeSize = s, w p := by
  refine (sum_fiberwise_of_maps_to (fun p _ ↦ mem_range_succ_iff.2 ?_) w).symm
  simpa using (ofPartition p).durfeeSize_le_card

/-- The generating series of the partitions with Durfee square of side `s`, in which a partition
`p` of `n` contributes `a ^ p.parts.card` in degree `n`. -/
def durfeeGenFun [Semiring R] (a : R) (s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ p : n.Partition with (ofPartition p).durfeeSize = s, a ^ p.parts.card

/-- The coefficient of degree `n` sums the weights of the partitions of `n` with Durfee square of
side `s`. -/
@[simp]
theorem coeff_durfeeGenFun [Semiring R] (a : R) (s n : ℕ) :
    coeff n (durfeeGenFun a s) =
      ∑ p : n.Partition with (ofPartition p).durfeeSize = s, a ^ p.parts.card :=
  coeff_mk _ _

/-- With weight `1`, the series counts the partitions with Durfee square of side `s`. -/
theorem coeff_durfeeGenFun_one [Semiring R] (s n : ℕ) :
    coeff n (durfeeGenFun (1 : R) s) =
      #{p : n.Partition | (ofPartition p).durfeeSize = s} := by
  simp

/-- **Fixed Durfee square, with a length marker**: the partitions with Durfee square of side `s`
have generating series `aˢ X^(s²)` times the product of the series of the partitions with parts at
most `s`, weighted by `1` for the piece to the right of the square and by `a` for the piece
below. -/
theorem durfeeGenFun_eq [Semiring R] (a : R) (s : ℕ) :
    durfeeGenFun a s = C (a ^ s) * X ^ (s ^ 2) *
      (boundedPartGenFun 1 s * boundedPartGenFun a s) := by
  ext n
  rw [coeff_durfeeGenFun, sum_filter_durfeeSize_eq n s fun _ l ↦ a ^ l, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  split_ifs with hs
  · simp only [coeff_mul, coeff_boundedPartGenFun, one_pow, mul_sum, sum_mul, one_mul, pow_add]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  · rw [mul_zero]

/-- The series of the partitions with Durfee square of side `0` is `1`: only the empty partition
contributes. -/
@[simp]
theorem durfeeGenFun_zero_right [Semiring R] (a : R) : durfeeGenFun a 0 = 1 := by
  simp [durfeeGenFun_eq]

/-- The series of the partitions with Durfee square of side `s`, with denominators cleared. -/
theorem durfeeGenFun_mul_qPochhammer [CommRing R] (a : R) (s : ℕ) :
    durfeeGenFun a s * (qPochhammer X X s * qPochhammer (C a * X) X s) =
      C (a ^ s) * X ^ (s ^ 2) := by
  have h := boundedPartGenFun_mul_qPochhammer (1 : R) s
  rw [map_one, one_mul] at h
  rw [durfeeGenFun_eq, mul_assoc, mul_mul_mul_comm (boundedPartGenFun 1 s), h,
    boundedPartGenFun_mul_qPochhammer, one_mul, mul_one]

/-- **Fixed Durfee square**: the number of partitions with Durfee square of side `s` has generating
series `X^(s²) / (X; X)_s²`, stated with denominators cleared. -/
theorem durfeeGenFun_one_mul_qPochhammer_sq [CommRing R] (s : ℕ) :
    durfeeGenFun (1 : R) s * qPochhammer X X s ^ 2 = X ^ (s ^ 2) := by
  simpa [sq] using durfeeGenFun_mul_qPochhammer (1 : R) s

/-- The coefficient of degree `n` of the series of all partitions, weighted by `a` per part, is the
sum over `s ≤ n` of the coefficients of the series of the partitions with Durfee square of side
`s`. -/
theorem coeff_partCountGenFun_eq_sum_durfeeGenFun [Semiring R] (a : R) (n : ℕ) :
    coeff n (partCountGenFun a) = ∑ s ∈ range (n + 1), coeff n (durfeeGenFun a s) := by
  simp only [coeff_partCountGenFun, coeff_durfeeGenFun, sum_eq_sum_range_durfeeSize]

/-- **The two-variable Durfee identity** (Stanley, Proposition 1.8.6(b)):
`∑_λ a^ℓ(λ) X^|λ| = ∑ₛ aˢ X^(s²) / ((X; X)_s (aX; X)_s)`. In degree `n` only the sides `s ≤ n`
contribute. -/
theorem partCountGenFun_eq_durfee [CommRing R] (a : R) :
    partCountGenFun a = PowerSeries.mk fun n ↦
      ∑ s ∈ range (n + 1), coeff n (C (a ^ s) * X ^ (s ^ 2) *
        ((qPochhammer X X s).invOfUnit 1 * (qPochhammer (C a * X) X s).invOfUnit 1)) := by
  ext n
  simp only [coeff_partCountGenFun_eq_sum_durfeeGenFun, durfeeGenFun_eq,
    boundedPartGenFun_eq_invOfUnit_qPochhammer, map_one, one_mul, coeff_mk]

open scoped PowerSeries.WithPiTopology in
/-- The series of the partitions with Durfee square of side `s` sum, over all `s`, to the series of
all partitions, for every topology on the coefficients. -/
theorem hasSum_durfeeGenFun [Semiring R] [TopologicalSpace R] (a : R) :
    HasSum (durfeeGenFun a) (partCountGenFun a) := by
  refine (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).2 fun n ↦ ?_
  rw [coeff_partCountGenFun_eq_sum_durfeeGenFun]
  refine hasSum_sum_of_ne_finset_zero fun s hs ↦ ?_
  rw [coeff_durfeeGenFun]
  refine sum_eq_zero fun p hp ↦ (hs ?_).elim
  simpa [(mem_filter.1 hp).2, Nat.lt_succ_iff] using (ofPartition p).durfeeSize_le_card

end Nat.Partition
