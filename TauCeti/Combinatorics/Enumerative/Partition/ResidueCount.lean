/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Residue counts of partition statistics

An integer-valued statistic on partitions determines a map to each `ZMod t`. Its finite
fibers give residue counts and their formal generating series. Modulus zero records the exact
integer statistic. For positive moduli, the counts sum to the partition number and are compatible
with reduction along a divisibility relation.

The finite residue-fiber construction has a precedent for higher Dyson ranks in
[Axiom Math, HigherDyson3](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Dyson/ResidueClasses.lean#L38-L62)
(Apache-2.0 statement reference).
-/

public section

open Finset PowerSeries

namespace Nat.Partition

/-- Count the partitions of `n` on which `stat` equals `r` modulo `t`. -/
def residueCount {n : ℕ} (stat : n.Partition → ℤ) (t : ℕ) (r : ZMod t) : ℕ :=
  (univ.filter fun p ↦ (stat p : ZMod t) = r).card

theorem residueCount_def {n : ℕ} (stat : n.Partition → ℤ) (t : ℕ) (r : ZMod t) :
    residueCount stat t r = (univ.filter fun p ↦ (stat p : ZMod t) = r).card := by
  rfl

/-- At modulus zero the count is the number of partitions with the exact statistic `r`. -/
theorem residueCount_modulus_zero {n : ℕ} (stat : n.Partition → ℤ) (r : ℤ) :
    residueCount stat 0 (Int.cast (R := ZMod 0) r) =
      (univ.filter fun p ↦ stat p = r).card := by
  simp only [residueCount_def, Int.cast_inj]

/-- At modulus one the only residue count is the total number of partitions. -/
@[simp]
theorem residueCount_modulus_one {n : ℕ} (stat : n.Partition → ℤ) (r : ZMod 1) :
    residueCount stat 1 r = Fintype.card n.Partition := by
  rw [residueCount_def, filter_true_of_mem]
  · exact Finset.card_univ
  · intro p _
    exact Subsingleton.elim _ _

/-- Summing all residue counts of a finite modulus counts every partition once. -/
@[simp]
theorem sum_residueCount {n t : ℕ} [NeZero t] (stat : n.Partition → ℤ) :
    ∑ r : ZMod t, residueCount stat t r = Fintype.card n.Partition := by
  simp only [residueCount_def, ← Finset.card_univ (α := n.Partition)]
  exact (card_eq_sum_card_fiberwise (f := fun p : n.Partition ↦ (stat p : ZMod t))
    (fun _ _ ↦ mem_univ _)).symm

/-- A residue count modulo `t` is the sum of all counts above it modulo a positive multiple
`u` of `t`. -/
theorem sum_residueCount_castHom {n t u : ℕ} [NeZero u] (h : t ∣ u)
    (stat : n.Partition → ℤ) (r : ZMod t) :
    (∑ s ∈ univ.filter (fun s : ZMod u ↦ ZMod.castHom h (ZMod t) s = r),
      residueCount stat u s) = residueCount stat t r := by
  simp only [residueCount_def]
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun p ↦ (stat p : ZMod u))]
  simp only [mem_filter, mem_univ, true_and, map_intCast]

/-- The generating series of a residue count, with coefficients in a chosen semiring. -/
def residueGenFun (R : Type*) [Semiring R] (stat : ∀ n : ℕ, n.Partition → ℤ)
    (t : ℕ) (r : ZMod t) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (residueCount (stat n) t r : R)

/-- Each coefficient is the cast of the natural residue count. -/
@[simp]
theorem coeff_residueGenFun {R : Type*} [Semiring R]
    (stat : ∀ n : ℕ, n.Partition → ℤ) (t : ℕ) (r : ZMod t) (n : ℕ) :
    coeff n (residueGenFun R stat t r) = (residueCount (stat n) t r : R) :=
  coeff_mk _ _

/-- At modulus one the residue generating series is the ordinary partition series. -/
@[simp]
theorem residueGenFun_modulus_one {R : Type*} [Semiring R]
    (stat : ∀ n : ℕ, n.Partition → ℤ) (r : ZMod 1) :
    residueGenFun R stat 1 r = PowerSeries.mk fun n ↦ (Fintype.card n.Partition : R) := by
  ext n
  simp only [coeff_residueGenFun, residueCount_modulus_one, coeff_mk]

/-- Changing the coefficient semiring does not change the underlying residue counts. -/
@[simp]
theorem map_residueGenFun {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (stat : ∀ n : ℕ, n.Partition → ℤ) (t : ℕ) (r : ZMod t) :
    map f (residueGenFun R stat t r) = residueGenFun S stat t r := by
  ext n
  rw [coeff_map, coeff_residueGenFun, coeff_residueGenFun, map_natCast]

end Nat.Partition
