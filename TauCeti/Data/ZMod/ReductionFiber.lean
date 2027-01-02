/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Index
import TauCeti.Data.Nat.Totient

/-!
# Fibers of unit reduction with unchanged prime factors

Passing from `ℤ/(nk)` to `ℤ/n` gives exactly `k` unit lifts of each unit provided `n * k ≠ 0`
and `k` introduces no new prime factors. The fibers are cosets of the kernel, whose cardinality
is the ratio of the two totients, so every fiber has that many elements. When the prime support
is unchanged, `Nat.totient_mul_of_primeFactors_subset` identifies the totient ratio with the
modulus ratio, both for the kernel (`ZMod.card_ker_unitsMap_of_primeFactors_subset`) and for every
fiber (`ZMod.card_unitsMap_fiber_of_primeFactors_subset`).

Conversely, statements about finite samples of naturals descend from the unit lifts of a class to
the class itself: nonemptiness from a single lift, and a bound for the proportion of samples with a
given property from all lifts, provided the samples in the class are units modulo the larger
modulus.
-/

public section

namespace ZMod

/-- For `m ≠ 0`, the kernel of the reduction `(ZMod m)ˣ → (ZMod n)ˣ` along `n ∣ m` has
`φ m / φ n` elements, stated without division. -/
theorem card_ker_unitsMap_mul_totient {m n : ℕ} [NeZero m] (h : n ∣ m) :
    Nat.card (unitsMap h).ker * n.totient = m.totient := by
  have : NeZero n := ⟨fun hn ↦ NeZero.ne m (eq_zero_of_zero_dvd (hn ▸ h))⟩
  have hcard := Subgroup.card_ker_mul_card_of_surjective (unitsMap_surjective h)
  rwa [Nat.card_eq_fintype_card (α := (ZMod n)ˣ), Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
    card_units_eq_totient, card_units_eq_totient] at hcard

/-- If `m ≠ 0`, `n ∣ m`, and every prime factor of `m` divides `n`, the kernel of the reduction
`(ZMod m)ˣ → (ZMod n)ˣ` has `m / n` elements. -/
theorem card_ker_unitsMap_of_primeFactors_subset {m n : ℕ} [NeZero m] (hmn : n ∣ m)
    (hs : m.primeFactors ⊆ n.primeFactors) : Nat.card (unitsMap hmn).ker = m / n := by
  obtain ⟨k, rfl⟩ := hmn
  have hmn : n ∣ n * k := dvd_mul_right n k
  have hn : 0 < n := Nat.pos_of_dvd_of_pos hmn (NeZero.pos (n * k))
  have hk : k.primeFactors ⊆ n.primeFactors :=
    (Nat.primeFactors_mono (dvd_mul_left k n) (NeZero.ne (n * k))).trans hs
  have h := card_ker_unitsMap_mul_totient hmn
  rw [Nat.totient_mul_of_primeFactors_subset hk] at h
  rw [Nat.mul_div_cancel_left _ hn]
  exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hn) h

/-- If `m ≠ 0`, `n ∣ m`, and `m` and `n` have the same prime factors, each unit modulo `n`
has exactly `m / n` unit lifts modulo `m`. -/
theorem card_unitsMap_fiber_of_primeFactors_subset {m n : ℕ} [NeZero m] (hmn : n ∣ m)
    (hs : m.primeFactors ⊆ n.primeFactors) (u : (ZMod n)ˣ) :
    Nat.card {v : (ZMod m)ˣ // unitsMap hmn v = u} = m / n :=
  (Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective (unitsMap_surjective hmn) u)).trans
    (card_ker_unitsMap_of_primeFactors_subset hmn hs)

/-- Every fiber of the reduction `(ZMod m)ˣ → (ZMod n)ˣ` along `n ∣ m`, for `m ≠ 0`, has
`φ m / φ n` elements, stated without division. -/
theorem card_filter_unitsMap_mul_totient {m n : ℕ} [NeZero m] (h : n ∣ m) (w : (ZMod n)ˣ) :
    (Finset.univ.filter fun v : (ZMod m)ˣ ↦ unitsMap h v = w).card * n.totient = m.totient := by
  rw [← card_ker_unitsMap_mul_totient h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 1
  exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective (unitsMap_surjective h) w)

/-- A sample in the class of a unit lift `b` of `a` along `m ∣ M` lies in the class of `a`. -/
theorem filter_natCast_eq_nonempty_of_unitsMap_eq {m M : ℕ} (d : m ∣ M) {a : (ZMod m)ˣ}
    {b : (ZMod M)ˣ} (hb : unitsMap d b = a) {S : Finset ℕ}
    (h : (S.filter fun p : ℕ ↦ (p : ZMod M) = b).Nonempty) :
    (S.filter fun p : ℕ ↦ (p : ZMod m) = a).Nonempty := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨hpS, hpb⟩ := Finset.mem_filter.mp hp
  refine ⟨p, Finset.mem_filter.mpr ⟨hpS, ?_⟩⟩
  rw [← hb, unitsMap_val, ← hpb, cast_natCast d]

/-- Along `m ∣ M`, a bound `η` for the proportion of `bad` samples in every unit lift of `a`
gives the same bound in the class of `a`, provided the samples in the class of `a` are units
modulo `M`. There is no loss from the number of lifts. -/
theorem card_filter_le_of_forall_unitsMap_eq {m M : ℕ} [NeZero M] (d : m ∣ M) {a : (ZMod m)ˣ}
    {S : Finset ℕ} (hS : ∀ p ∈ S, (p : ZMod m) = a → IsUnit (p : ZMod M))
    (bad : ℕ → Prop) [DecidablePred bad] {η : ℝ}
    (h : ∀ b : (ZMod M)ˣ, unitsMap d b = a →
      let P := S.filter (fun p : ℕ ↦ (p : ZMod M) = b)
      ((P.filter bad).card : ℝ) ≤ η * P.card) :
    let P := S.filter (fun p : ℕ ↦ (p : ZMod m) = a)
    ((P.filter bad).card : ℝ) ≤ η * P.card := by
  classical
  let f : ZMod M →+* ZMod m := castHom d _
  let F := Finset.univ.filter fun b : ZMod M ↦ IsUnit b ∧ f b = a
  -- The samples in the class of `a` are partitioned by their classes in `F`.
  have hpartition (T : Finset ℕ) (hT : T ⊆ S) :
      ∑ b ∈ F, ((T.filter fun p : ℕ ↦ (p : ZMod M) = b).card : ℝ) =
        ((T.filter fun p : ℕ ↦ (p : ZMod m) = a).card : ℝ) := by
    rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
    congr 2
    refine Finset.filter_congr fun p hp ↦ ?_
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, map_natCast]
    exact and_iff_right_of_imp (hS p (hT hp))
  have hreduce (b : (ZMod M)ˣ) : unitsMap d b = a ↔ f (b : ZMod M) = a := by
    simp only [Units.ext_iff, unitsMap_val, f, castHom_apply]
  dsimp only
  rw [Finset.filter_comm _ bad, ← hpartition (S.filter bad) (Finset.filter_subset _ _),
    ← hpartition S subset_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  obtain ⟨hcunit, hca⟩ := (Finset.mem_filter.mp hc).2
  have hlift := (hreduce hcunit.unit).mpr (by simpa only [IsUnit.unit_spec] using hca)
  rw [Finset.filter_comm bad _ S, ← hcunit.unit_spec]
  exact h hcunit.unit hlift

end ZMod
