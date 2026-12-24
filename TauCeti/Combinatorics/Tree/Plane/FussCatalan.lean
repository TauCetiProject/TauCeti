/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Catalan.FussCatalan
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

import TauCeti.Combinatorics.Tree.Plane.Enumeration

/-!
# Fuss–Catalan numbers count `s`-ary plane trees

A plane tree or forest is `s`-ary when every vertex has `0` or `s` children. For `s ≠ 0` the
vertices with `s` children are its internal vertices and the others are its leaves. This module
counts these trees and forests by internal vertices:

* the `s`-ary trees with `n` internal vertices number `fussCatalan s n`;
* the `s`-ary forests of `r` trees with `n` internal vertices in total number `[Xⁿ] C_s ^ r`,
  where `C_s` is the Fuss–Catalan series `PowerSeries.fussCatalanSeries`.

There is no predicate for `s`-ary trees: the condition is written on the depth-first word of the
numbers of children, as `∀ d ∈ t.degrees, d = 0 ∨ d = s`, and the number of internal vertices is
`t.degrees.count s`.

An `s`-ary forest of `r` trees with `n` internal vertices has `s n + r` vertices, hence
`(s - 1) n + r` leaves, so these forests are exactly the forests of one type. Their number is then
the count of plane forests by type, `Finsupp.mul_card_planeForest_count_degrees`, whose multinomial
coefficient is here `C(s n + r, n)`.

## Main results

* `TauCeti.PlaneForest.size_eq_mul_count_degrees_add_length`,
  `TauCeti.PlaneForest.count_zero_degrees_eq`: the numbers of vertices and of leaves of an `s`-ary
  forest, with the case of one tree in `TauCeti.PlaneTree.size_eq_mul_count_degrees_add_one` and
  `TauCeti.PlaneTree.count_zero_degrees_eq`.
* `TauCeti.PlaneForest.mul_card_planeForest_count_degrees_eq`: `s n + r` times the number of
  `s`-ary forests of `r` trees with `n` internal vertices is `r C(s n + r, n)`.
* `TauCeti.PlaneForest.coeff_fussCatalanSeries_pow_eq_card`: this number is `[Xⁿ] C_s ^ r`.
* `TauCeti.PlaneTree.card_planeTree_count_degrees_eq_fussCatalan`: the number of `s`-ary trees with
  `n` internal vertices is `fussCatalan s n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  Proposition 6.2.2, p. 172.
* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, (5.60), p. 201, and (7.67), p. 362.

Adapted from C. Defant, `EnumerativeCombinatorics`
(<https://github.com/AxiomMath/EnumerativeCombinatorics>, Apache-2.0), commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
`EnumerativeCombinatorics/Tree/PlaneSTree.lean`: the numbers of vertices and of leaves
(`PlaneTree.forestNumVertices_eq_of_forestTypeCount_eq_zero`,
`PlaneTree.forestTypeCount_zero_eq_of_forestTypeCount_eq_zero`) and the count of trees by reduction
to one type (`numSTrees_singleton`), here for forests of any number of trees. The relation to the
powers of the Fuss–Catalan series is not in that file.
-/

public section

open Finset PowerSeries

namespace TauCeti.PlaneForest

variable {α : Type*} {s : ℕ}

/-- If every vertex of a plane forest has `0` or `s` children, the forest has `s n + r` vertices,
where `n` is the number of vertices with `s` children and `r` the number of trees. -/
theorem size_eq_mul_count_degrees_add_length {f : PlaneForest α}
    (hf : ∀ d ∈ degrees f, d = 0 ∨ d = s) :
    f.size = s * (degrees f).count s + f.length := by
  have hsub : (degrees f).toFinset ⊆ {0, s} := fun d hd ↦ by simpa using hf d (by simpa using hd)
  rw [← sum_degrees_add_length, sum_list_count_of_subset _ _ hsub]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [sum_pair hs.symm, smul_zero, zero_add, smul_eq_mul, Nat.mul_comm]

/-- If every vertex of a plane forest has `0` or `s` children, the forest has `(s - 1) n + r`
leaves, where `n` is the number of vertices with `s` children and `r` the number of trees. For
`s = 0`, where `s - 1 = 0` and all vertices are leaves, this says that there are `r` leaves. -/
theorem count_zero_degrees_eq {f : PlaneForest α}
    (hf : ∀ d ∈ degrees f, d = 0 ∨ d = s) :
    (degrees f).count 0 = (s - 1) * (degrees f).count s + f.length := by
  have hsize := size_eq_mul_count_degrees_add_length hf
  rcases eq_or_ne s 0 with rfl | hs
  · rw [Nat.zero_mul] at hsize
    rw [Nat.zero_sub, Nat.zero_mul, ← hsize, ← length_degrees, List.count_eq_length]
    exact fun d hd ↦ ((hf d hd).elim id id).symm
  have hlen : (degrees f).count 0 + (degrees f).count s = f.size := by
    rw [← length_degrees, ← Multiset.coe_card,
      ← Multiset.sum_count_eq_card (s := {0, s}) (by simpa using hf), sum_pair hs.symm,
      Multiset.coe_count, Multiset.coe_count]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  rw [Nat.succ_mul] at hsize
  rw [Nat.succ_sub_one]
  omega

/-- **The number of `s`-ary plane forests**, in multiplied form. For `s ≠ 0`, `s n + r` times the
number of plane forests of `r` trees in which every vertex has `0` or `s` children, and exactly `n`
vertices have `s` children, is `r C(s n + r, n)`. For `r = n = 0` both sides vanish. -/
theorem mul_card_planeForest_count_degrees_eq (hs : s ≠ 0) (r n : ℕ) :
    (s * n + r) * Nat.card {f : PlaneForest Unit //
        f.length = r ∧ (∀ d ∈ degrees f, d = 0 ∨ d = s) ∧ (degrees f).count s = n} =
      r * (s * n + r).choose n := by
  -- The forests in question are those of type `m`: `(s - 1) n + r` leaves and `n` other vertices.
  let m : ℕ →₀ ℕ := .single 0 ((s - 1) * n + r) + .single s n
  have hm0 : m 0 = (s - 1) * n + r := by simp [m, hs]
  have hms : m s = n := by simp [m, hs.symm]
  have hm (k : ℕ) (h0 : k ≠ 0) (hk : k ≠ s) : m k = 0 := by simp [m, h0.symm, hk.symm]
  have hadd : (s - 1) * n + r + n = s * n + r := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rw [Nat.succ_sub_one, Nat.succ_mul]
    omega
  have hcard : (m.sum fun _ c ↦ c) = s * n + r := by
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl, hadd]
  have hdeg : (m.sum fun k c ↦ k * c) + r = s * n + r := by
    rw [Finsupp.sum_add_index' (by simp) (by simp [Nat.mul_add]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), Nat.zero_mul,
      Nat.zero_add]
  have hmult : m.multinomial = (s * n + r).choose n := by
    have hsupp : m.support ⊆ {0, s} := fun k hk ↦ by
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      exact Finsupp.mem_support_iff.1 hk (hm k h.1 h.2)
    rw [← Finsupp.multinomial_of_support_subset hsupp, Nat.binomial_eq_choose hs.symm, hm0, hms,
      Nat.choose_symm_add, hadd]
  rw [← hmult, ← Finsupp.mul_card_planeForest_count_degrees m hcard hdeg]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ ⟨?_, ?_⟩)
  · rintro ⟨rfl, hf, rfl⟩
    refine ⟨rfl, size_eq_mul_count_degrees_add_length hf, fun k ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | h0
    · rw [hm0, count_zero_degrees_eq hf]
    rcases eq_or_ne k s with rfl | hk
    · rw [hms]
    · rw [hm k h0 hk, List.count_eq_zero]
      exact fun h ↦ (hf k h).elim h0 hk
  · rintro ⟨hr, -, hcount⟩
    refine ⟨hr, fun d hd ↦ ?_, by rw [hcount, hms]⟩
    by_contra h
    rw [not_or] at h
    exact List.count_eq_zero.1 ((hcount d).trans (hm d h.1 h.2)) hd

/-- **Powers of the Fuss–Catalan series count `s`-ary plane forests.** For `s ≠ 0`, the coefficient
of `Xⁿ` in the `r`-th power of the Fuss–Catalan series is the number of plane forests of `r` trees
in which every vertex has `0` or `s` children, and exactly `n` vertices have `s` children. -/
theorem coeff_fussCatalanSeries_pow_eq_card (R : Type*) [Semiring R] (hs : s ≠ 0) (r n : ℕ) :
    coeff n (fussCatalanSeries R s ^ r) = Nat.card {f : PlaneForest Unit //
        f.length = r ∧ (∀ d ∈ degrees f, d = 0 ∨ d = s) ∧ (degrees f).count s = n} := by
  -- It suffices to compare natural numbers, which can be done over `ℚ`.
  suffices h : coeff n (fussCatalanSeries ℕ s ^ r) = Nat.card {f : PlaneForest Unit //
      f.length = r ∧ (∀ d ∈ degrees f, d = 0 ∨ d = s) ∧ (degrees f).count s = n} by
    rw [← h, ← map_fussCatalanSeries (Nat.castRingHom R), ← map_pow, coeff_map, Nat.coe_castRingHom]
  rcases Nat.eq_zero_or_pos (s * n + r) with h0 | hpos
  · -- For `r = n = 0` the only forest is the empty one.
    obtain ⟨hn, rfl⟩ := Nat.add_eq_zero_iff.1 h0
    obtain rfl := (Nat.mul_eq_zero.1 hn).resolve_left hs
    rw [pow_zero, coeff_zero_one, eq_comm, Nat.card_eq_one_iff_exists]
    exact ⟨⟨[], by simp⟩, fun f ↦ Subtype.ext (List.length_eq_zero_iff.1 f.property.1)⟩
  · refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [mul_card_planeForest_count_degrees_eq hs]
    have h := add_mul_coeff_powOf_fussCatalanSeries (A := ℚ) s (r : ℚ) n
    rw [powOf_natCast (constantCoeff_fussCatalanSeries ℚ s), ← Nat.cast_add, Ring.choose_natCast,
      ← map_fussCatalanSeries (Nat.castRingHom ℚ), ← map_pow, coeff_map,
      Nat.coe_castRingHom] at h
    exact_mod_cast h

end TauCeti.PlaneForest

namespace TauCeti.PlaneTree

variable {α : Type*} {s : ℕ}

/-- If every vertex of a plane tree has `0` or `s` children, the tree has `s n + 1` vertices, where
`n` is the number of vertices with `s` children. -/
theorem size_eq_mul_count_degrees_add_one {t : PlaneTree α} (ht : ∀ d ∈ t.degrees, d = 0 ∨ d = s) :
    t.size = s * t.degrees.count s + 1 := by
  simpa using PlaneForest.size_eq_mul_count_degrees_add_length (f := [t]) (by simpa using ht)

/-- If every vertex of a plane tree has `0` or `s` children, the tree has `(s - 1) n + 1` leaves,
where `n` is the number of vertices with `s` children. -/
theorem count_zero_degrees_eq {t : PlaneTree α} (ht : ∀ d ∈ t.degrees, d = 0 ∨ d = s) :
    t.degrees.count 0 = (s - 1) * t.degrees.count s + 1 := by
  simpa using PlaneForest.count_zero_degrees_eq (f := [t]) (by simpa using ht)

/-- **The Fuss–Catalan numbers count `s`-ary plane trees** (Stanley, Proposition 6.2.2). For
`s ≠ 0`, the number of plane trees in which every vertex has `0` or `s` children, and exactly `n`
vertices have `s` children, is `fussCatalan s n = C(s n + 1, n) / (s n + 1)`. For
`s = 0` this fails at `n = 0`: every plane tree has a vertex without children, while
`fussCatalan 0 0 = 1`. -/
theorem card_planeTree_count_degrees_eq_fussCatalan (hs : s ≠ 0) (n : ℕ) :
    Nat.card {t : PlaneTree Unit // (∀ d ∈ t.degrees, d = 0 ∨ d = s) ∧ t.degrees.count s = n} =
      Nat.fussCatalan s n := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (s * n)) ?_
  rw [Nat.succ_eq_add_one, Nat.mul_fussCatalan, ← Nat.one_mul ((s * n + 1).choose n),
    ← PlaneForest.mul_card_planeForest_count_degrees_eq hs]
  congr 1
  -- A tree is a forest of one tree.
  refine Nat.card_congr
    (.ofBijective (fun t ↦ ⟨[t.val], by simpa using t.property⟩) ⟨fun t u h ↦ ?_, ?_⟩)
  · exact Subtype.ext (List.singleton_injective (congrArg Subtype.val h))
  · rintro ⟨f, hf, h⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hf
    exact ⟨⟨t, by simpa using h⟩, rfl⟩

end TauCeti.PlaneTree
