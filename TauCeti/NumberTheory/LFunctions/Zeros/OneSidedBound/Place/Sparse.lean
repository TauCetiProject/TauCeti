/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TowerUnits
import TauCeti.Combinatorics.Additive.NoRelation
import TauCeti.Data.ZMod.SignedPowers

/-!
# Sparse sets of cyclotomic place labels

`Parameters.exists_large_sparse_labels` produces a finite set of class `-1` labels with
the Behrend sphere-count bound and with no pair of short signed prime-power ratios from
any one label in the set. It uses the modular Behrend theorem
`exists_eq_and_eq_of_add_mul_modEq`, the cyclic family `Parameters.towerUnit`, and the
two signed-power obstructions in `ZMod`.

The construction is that of `New.Parameters.exists_large_isSparse` in
`grh/src/New/Reduction/Data/Existence.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti.OneSidedBound.Parameters

open Finset

variable (P : Parameters)

/-- A set of labels is sparse up to `L` if, for every prime `p ≤ L`, no two ratios
from the same label are simultaneously `±p^i` and `±p^j` modulo the prime-to-`p` part
of the tower modulus, with `0 < i < j < l₀ s`. Labels need not be distinct. The
equalities are written after multiplying through by the common denominator. -/
def IsSparse (s L : ℕ) (S : Set (ZMod (P.q₁ s))ˣ) : Prop :=
  ∀ ⦃p i j : ℕ⦄, p.Prime → p ≤ L → 0 < i → i < j → j < l₀ s →
    ∀ ⦃u v w⦄, u ∈ S → v ∈ S → w ∈ S →
      ¬ ∃ ε ε' : ℤ, ε ^ 2 = 1 ∧ ε' ^ 2 = 1 ∧
        ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) (ZMod (ordCompl[p] (P.q₁ s))) ↑v =
          ε * p ^ i * ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) _ ↑u ∧
        ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) (ZMod (ordCompl[p] (P.q₁ s))) ↑w =
          ε' * p ^ j * ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) _ ↑u

/-- Test sparsity by the two forbidden congruences after clearing the common denominator.
This equivalence is not a simp rule because it expands sparsity into a quantified formula. -/
theorem isSparse_iff {P : Parameters} {s L : ℕ} {S : Set (ZMod (P.q₁ s))ˣ} : P.IsSparse s L S ↔
      ∀ ⦃p i j : ℕ⦄, p.Prime → p ≤ L → 0 < i → i < j → j < l₀ s →
        ∀ ⦃u v w⦄, u ∈ S → v ∈ S → w ∈ S →
          ¬ ∃ ε ε' : ℤ, ε ^ 2 = 1 ∧ ε' ^ 2 = 1 ∧
            ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) (ZMod (ordCompl[p] (P.q₁ s))) ↑v =
              ε * p ^ i * ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) _ ↑u ∧
            ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) (ZMod (ordCompl[p] (P.q₁ s))) ↑w =
              ε' * p ^ j * ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) _ ↑u :=
  (Iff.rfl)

/-- The empty set of labels is sparse at every prime bound. -/
@[simp]
theorem IsSparse_empty (s L : ℕ) : P.IsSparse s L ∅ := by
  simp only [isSparse_iff, Set.notMem_empty, false_implies, implies_true]

private theorem not_exists_signed_pow_relations_towerUnit {s p i j a b c : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hi : 0 < i) (hij : i ≤ j)
    (hsize : 2 * i * (p + 1) < 2 ^ s)
    (hmean : (2 * j * b ≡ 2 * (j - i) * a + 2 * i * c [MOD 2 ^ s]) → a = b) :
    ¬ ∃ ε ε' : ZMod (ordCompl[p] (P.q₁ s)), ε ^ 2 = 1 ∧ ε' ^ 2 = 1 ∧
      (ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) _ (P.towerUnit s)) ^ b =
        ε * p ^ i * (ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) _ (P.towerUnit s)) ^ a ∧
      (ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) _ (P.towerUnit s)) ^ c =
        ε' * p ^ j * (ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) _ (P.towerUnit s)) ^ a := by
  let m := 3 * l₀ s * P.q₀
  have hm : m ≠ 0 := by
    have := P.q₀_pos
    dsimp only [m]
    rw [l₀_def]
    positivity
  have h₄ : 4 ∣ m := dvd_mul_of_dvd_right ((by decide : 4 ∣ 18480).trans P.dvd_q₀) _
  let v := m.factorization 2 - 2
  let u := ordCompl[2] m
  have hv : v + 2 = m.factorization 2 := by
    have h : 2 ≤ m.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp h₄
    exact Nat.sub_add_cancel h
  have hu : Odd u := Nat.not_even_iff_odd.mp
    (fun h ↦ Nat.not_dvd_ordCompl Nat.prime_two hm (even_iff_two_dvd.mp h))
  have hsplit : 2 ^ (v + 2) * u = m := by
    rw [hv]
    exact Nat.ordProj_mul_ordCompl_eq_self m 2
  have hq : P.q₁ s = m * 2 ^ s := by
    rw [q₁_def, towerDeg_def]
    dsimp only [m]
    ac_rfl
  have hdyadic : 2 ^ (s + (v + 2)) ∣ ordCompl[p] (P.q₁ s) := by
    refine Nat.dvd_ordCompl_of_dvd_not_dvd ?_ (fun hd ↦ hp₂ ?_)
    · rw [hq, add_comm s, pow_add]
      have hdiv : 2 ^ (v + 2) ∣ m := ⟨u, hsplit.symm⟩
      exact Nat.mul_dvd_mul_right hdiv _
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  have hg : ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) (ZMod (ordCompl[p] (P.q₁ s)))
        (P.towerUnit s) = 1 + 2 ^ (v + 2) * (u : ZMod (ordCompl[p] (P.q₁ s))) := by
    have hbase : 2 ^ (v + 2) * u = 3 * l₀ s * P.q₀ := hsplit
    rw [P.coe_towerUnit, map_add, map_one, map_natCast, ← hbase]
    push_cast
    rfl
  rw [hg]
  exact ZMod.not_exists_signed_pow_relations hu hdyadic hp.one_lt hi hij hsize hmean

private theorem not_exists_signed_two_pow_relation_towerUnit {s i a b : ℕ}
    (hi : 0 < i) (hil : i < l₀ s) :
    ¬ ∃ ε : ZMod (ordCompl[2] (P.q₁ s)), ε ^ 2 = 1 ∧
      (ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) 2) _ (P.towerUnit s)) ^ b =
        ε * 2 ^ i * (ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) 2) _ (P.towerUnit s)) ^ a := by
  let F := ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) 2) (ZMod (ordCompl[2] (P.q₁ s)))
  let k := Nat.log 3 s + 4
  have hbase : 3 ^ (k + 1) ∣ 3 * l₀ s * P.q₀ := by
    rw [l₀_def, pow_succ']
    exact dvd_mul_right _ _
  have h₃ : 3 ^ (k + 1) ∣ ordCompl[2] (P.q₁ s) := by
    refine Nat.dvd_ordCompl_of_dvd_not_dvd ?_ (fun h ↦ (by decide : ¬ 2 ∣ 3)
      (Nat.prime_two.dvd_of_dvd_pow h))
    rw [q₁_def, towerDeg_def]
    exact hbase.trans (by rw [← mul_assoc, mul_comm P.q₀]; exact dvd_mul_right _ _)
  have hg : ZMod.castHom h₃ (ZMod (3 ^ (k + 1))) (F (P.towerUnit s)) = 1 := by
    have h := congrArg Units.val
      ((P.unitsMap_towerUnit_eq_one_iff
        (h₃.trans (Nat.ordCompl_dvd (P.q₁ s) 2))).mpr hbase)
    dsimp only [F]
    rw [← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_apply]
    simpa only [ZMod.unitsMap_val, Units.val_one] using h
  have hi₃ : i < 3 ^ k := by simpa only [l₀_def] using hil
  exact ZMod.not_exists_signed_two_pow_relation h₃ hg hi hi₃

/-- If a Behrend digit box of dimension `n` and side `H` fits modulo `2^s`, there are
at least `H^n / (n * H^2)` labels of base class `-1` sparse for primes up to `L`,
provided `2 * l₀ s * (L + 1) < 2^s`. -/
theorem exists_large_sparse_labels {s n H L : ℕ} (hfit : (2 * l₀ s * H) ^ n ≤ 2 ^ s)
    (hsize : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ S : Finset (ZMod (P.q₁ s))ˣ, P.IsSparse s L (S : Set _) ∧
      (∀ u ∈ S, ZMod.unitsMap (P.q₀_dvd_q₁ s) u = -1) ∧
      (H : ℝ) ^ n / (n * H ^ 2) ≤ #S := by
  classical
  have hcap : 0 < 2 * l₀ s := by rw [l₀_def]; positivity
  obtain ⟨A, hA, hcard, hmean⟩ := exists_eq_and_eq_of_add_mul_modEq hcap hfit
  let f (e : ℕ) := -(P.towerUnit s ^ e)
  have hcount : (A.image f).card = A.card :=
    card_image_of_injOn (fun a ha b hb ↦ P.injOn_neg_pow_towerUnit s (hA a ha) (hA b hb))
  push_cast at hcard
  refine ⟨A.image f, ?_, ?_, by simpa only [hcount] using hcard⟩
  · rw [isSparse_iff]
    intro p i j hp hpL hi hij hj u v w hu hv hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hu)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hv)
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_coe.mp hw)
    rintro ⟨ε, ε', hε, hε', hv, hw⟩
    let F := ZMod.castHom (Nat.ordCompl_dvd (P.q₁ s) p) (ZMod (ordCompl[p] (P.q₁ s)))
    have hε₂ : (ε : ZMod (ordCompl[p] (P.q₁ s))) ^ 2 = 1 := by
      simpa only [Int.cast_pow, Int.cast_one] using
        congrArg (fun z : ℤ ↦ (z : ZMod (ordCompl[p] (P.q₁ s)))) hε
    have hε₂' : (ε' : ZMod (ordCompl[p] (P.q₁ s))) ^ 2 = 1 := by
      simpa only [Int.cast_pow, Int.cast_one] using
        congrArg (fun z : ℤ ↦ (z : ZMod (ordCompl[p] (P.q₁ s)))) hε'
    have hv' : F (P.towerUnit s) ^ b = ε * p ^ i * F (P.towerUnit s) ^ a := by
      simpa only [f, Units.val_neg, Units.val_pow_eq_pow_val, map_neg, map_pow, mul_neg, neg_inj]
        using hv
    have hw' : F (P.towerUnit s) ^ c = ε' * p ^ j * F (P.towerUnit s) ^ a := by
      simpa only [f, Units.val_neg, Units.val_pow_eq_pow_val, map_neg, map_pow, mul_neg, neg_inj]
        using hw
    by_cases hp₂ : p = 2
    · subst p
      exact P.not_exists_signed_two_pow_relation_towerUnit hi (hij.trans hj) ⟨ε, hε₂, hv'⟩
    · have hshort : 2 * i * (p + 1) < 2 ^ s :=
        (Nat.mul_le_mul (by omega) (by omega)).trans_lt hsize
      have hforce (he : 2 * j * b ≡ 2 * (j - i) * a + 2 * i * c [MOD 2 ^ s]) : a = b := by
        have hs : 2 * (j - i) + 2 * i = 2 * j := by omega
        rw [← hs] at he
        exact (hmean a ha b hb c hc _ _ (by omega) (by omega) (by omega) he).1
      exact P.not_exists_signed_pow_relations_towerUnit hp hp₂ hi hij.le hshort hforce
        ⟨ε, ε', hε₂, hε₂', hv', hw'⟩
  · intro u hu
    obtain ⟨e, _, rfl⟩ := mem_image.mp hu
    exact P.unitsMap_neg_pow_towerUnit (dvd_mul_left _ _) (P.q₀_dvd_q₁ s) e

end TauCeti.OneSidedBound.Parameters
