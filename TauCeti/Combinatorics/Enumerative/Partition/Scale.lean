/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Multiplying the parts of a partition

Multiplying every part of a partition of `n` by `m` gives a partition of `m * n`. For `m ≠ 0` this
identifies the partitions of `n` with the partitions of `m * n` all of whose parts are divisible by
`m`. For `m = 2` the image consists of the partitions of `2 * n` into even parts, usually written
`2λ`.

## Main definitions

* `Nat.Partition.scale`: the partition obtained by multiplying every part by `m`.

## Main results

* `Nat.Partition.scale_injective`: a partition is determined by its multiple by `m ≠ 0`.
* `Nat.Partition.exists_scale_eq_iff`: a partition of `m * n` is a multiple by `m` exactly when `m`
  divides all of its parts.
* `Nat.Partition.image_scale_univ`: the same statement as an equality of finite sets.
* `Nat.Partition.sum_filter_forall_dvd_parts` and `Nat.Partition.card_filter_forall_dvd_parts`: for
  `m ≠ 0`, a sum over the partitions of `m * n` with all parts divisible by `m` is a sum over the
  partitions of `n`, and there are as many of the former as of the latter.
-/

public section

namespace Nat.Partition

variable {m n : ℕ}

/-- The partition of `m * n` obtained by multiplying every part of a partition of `n` by `m`. For
`m = 0` it is the empty partition. -/
def scale (m : ℕ) (μ : n.Partition) : (m * n).Partition :=
  ofSums (m * n) (μ.parts.map (m * ·)) (by
    rw [Multiset.sum_map_mul_left, Multiset.map_id', μ.parts_sum])

/-- For `m ≠ 0`, the parts of `μ.scale m` are the products of `m` with the parts of `μ`. -/
@[simp]
theorem parts_scale (hm : m ≠ 0) (μ : n.Partition) :
    (μ.scale m).parts = μ.parts.map (m * ·) := by
  rw [scale, ofSums_parts, Multiset.filter_eq_self]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  exact Nat.mul_ne_zero hm (μ.parts_pos hb).ne'

/-- Multiplying every part by a nonzero number is injective on partitions. -/
theorem scale_injective (hm : m ≠ 0) :
    Function.Injective (scale m : n.Partition → (m * n).Partition) := fun μ ν h ↦ by
  have h := congrArg Nat.Partition.parts h
  rw [parts_scale hm, parts_scale hm] at h
  exact Nat.Partition.ext (Multiset.map_injective (mul_right_injective₀ hm) h)

/-- A partition of `m * n` is obtained from a partition of `n` by multiplying every part by `m`
exactly when `m` divides all of its parts. -/
theorem exists_scale_eq_iff {μ : (m * n).Partition} :
    (∃ ν : n.Partition, ν.scale m = μ) ↔ ∀ r ∈ μ.parts, m ∣ r := by
  rcases eq_or_ne m 0 with rfl | hm
  · have h0 (ν : (0 * n).Partition) : ν.parts = 0 := (parts_eq_zero_iff ν).2 (Nat.zero_mul n)
    exact ⟨fun _ ↦ by simp [h0], fun _ ↦ ⟨indiscrete n, Nat.Partition.ext (by rw [h0, h0])⟩⟩
  constructor
  · rintro ⟨ν, rfl⟩ r hr
    rw [parts_scale hm] at hr
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hr
    exact dvd_mul_right m b
  · intro h
    have hmap : (μ.parts.map (· / m)).map (m * ·) = μ.parts := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun r hr ↦ Nat.mul_div_cancel' (h r hr)).trans
        (Multiset.map_id' _)
    refine ⟨⟨μ.parts.map (· / m), ?_, ?_⟩, Nat.Partition.ext ?_⟩
    · intro i hi
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hi
      exact Nat.div_pos (Nat.le_of_dvd (μ.parts_pos hr) (h r hr)) (Nat.pos_of_ne_zero hm)
    · refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) ?_
      have hsum := congrArg Multiset.sum hmap
      rwa [Multiset.sum_map_mul_left, Multiset.map_id', μ.parts_sum] at hsum
    · rw [parts_scale hm, hmap]

/-- The partitions of `m * n` obtained by multiplying the parts of the partitions of `n` by `m` are
the partitions all of whose parts are divisible by `m`. -/
theorem image_scale_univ (m n : ℕ) :
    Finset.univ.image (scale m : n.Partition → (m * n).Partition) =
      ({μ | ∀ r ∈ μ.parts, m ∣ r} : Finset (m * n).Partition) := by
  ext μ
  simp [exists_scale_eq_iff]

/-- For `m ≠ 0`, a product over the partitions of `m * n` all of whose parts are divisible by `m` is
the product over the partitions `ν` of `n` of the factors at `ν.scale m`. -/
@[to_additive /-- For `m ≠ 0`, a sum over the partitions of `m * n` all of whose parts are divisible
by `m` is the sum over the partitions `ν` of `n` of the terms at `ν.scale m`. -/]
theorem prod_filter_forall_dvd_parts {M : Type*} [CommMonoid M] (hm : m ≠ 0)
    (f : (m * n).Partition → M) :
    ∏ μ with ∀ r ∈ μ.parts, m ∣ r, f μ = ∏ ν : n.Partition, f (ν.scale m) := by
  rw [← image_scale_univ, Finset.prod_image (scale_injective hm).injOn]

/-- For `m ≠ 0`, there are as many partitions of `m * n` with all parts divisible by `m` as there
are partitions of `n`. -/
theorem card_filter_forall_dvd_parts (hm : m ≠ 0) :
    Finset.card {μ : (m * n).Partition | ∀ r ∈ μ.parts, m ∣ r} = Fintype.card n.Partition := by
  rw [← image_scale_univ, Finset.card_image_of_injective _ (scale_injective hm), Finset.card_univ]

end Nat.Partition
