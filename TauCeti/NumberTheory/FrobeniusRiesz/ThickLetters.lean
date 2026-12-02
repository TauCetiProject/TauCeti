/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.OrderOfElement.OrbitMarks
import TauCeti.Data.ZMod.Two

/-!
# Thick letters in split Frobenius orbits

Write the split host group as `A × C₂ × C₂`, with the two binary coordinates the exponents
of complex conjugation `c` and of the inertia generator `σ_d`. The two letters of a thick
place differ by `c`: both have nonzero `σ_d` coordinate, and their `A` coordinate belongs to
the translated thick set. Thus a Frobenius with nonzero `σ_d` coordinate can meet thick
letters at only one parity. In the other case the thick marks are either exactly the projected
marks on `A` or empty. This distinguishes the orbit of complex conjugation with two thick
letters from the orbits that necessarily contain an unmarked letter.

The orbit distinction is used in Levent Alpöge's formalization of the Riemann hypothesis for
Dirichlet L-functions, in `Formalism.HC.Frame.hostThickOrbit` and
`GlobalTheory.HTW.LongWindow.main`.
-/

public section

open Set Multiplicative
open scoped Pointwise

namespace TauCeti

local notation "C₂" => Multiplicative (ZMod 2)
local notation "ε₂" => Multiplicative.ofAdd (1 : ZMod 2)

variable {A : Type*} {S : Set A} {y φ : A × C₂ × C₂}

/-- In the split host coordinates `(a, c-bit, σ_d-bit)`, the letters of thick places have
`a ∈ S` and a nontrivial `σ_d` coordinate. Here `S` includes the translation of the thick set. -/
def thickLetters (S : Set A) : Set (A × C₂ × C₂) := {g | g.1 ∈ S ∧ g.2.2 ≠ 1}

/-- A thick letter lies over a point of `S` and has nontrivial inertia coordinate. -/
@[simp]
theorem mem_thickLetters_iff {g : A × C₂ × C₂} :
    g ∈ thickLetters S ↔ g.1 ∈ S ∧ g.2.2 ≠ 1 := (Iff.rfl)

variable [Monoid A] in
/-- Complex conjugation has order two in the split host. -/
theorem orderOf_conjugation : orderOf ((1, ε₂, 1) : A × C₂ × C₂) = 2 := by
  have hc : orderOf ε₂ = 2 := by
    apply orderOf_eq_prime (p := 2) (by decide)
    decide
  simp [Prod.orderOf_mk, hc]

variable [Group A] {N : ℕ}

/-- An integer position is thick exactly when its projection lands in the thick set and its
inertia coordinate is nontrivial. -/
theorem intCast_mem_orbitMarks_thickLetters_iff (hN : orderOf φ ∣ N) (i : ℤ) :
    (i : ZMod N) ∈ orbitMarks N y φ (thickLetters S) ↔
      (i : ZMod N) ∈ orbitMarks N y.1 φ.1 S ∧
        y.2.2 * φ.2.2 ^ i ≠ 1 := by
  have hproj : orderOf φ.1 ∣ N := (orderOf_map_dvd (MonoidHom.fst A _) φ).trans hN
  rw [intCast_mem_orbitMarks_iff hN, intCast_mem_orbitMarks_iff hproj, mem_thickLetters_iff]
  simp

/-- Projecting to `A` can only add marks. -/
theorem orbitMarks_thickLetters_subset (hN : orderOf φ ∣ N) :
    orbitMarks N y φ (thickLetters S) ⊆ orbitMarks N y.1 φ.1 S := by
  intro i hi
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  exact (intCast_mem_orbitMarks_thickLetters_iff hN k |>.mp hi).1

/-- When Frobenius fixes the inertia coordinate, all projected marks survive if the starting
letter has nontrivial inertia coordinate; otherwise none survives. -/
theorem orbitMarks_thickLetters_of_snd_snd_eq_one (hN : orderOf φ ∣ N) (hφ : φ.2.2 = 1) :
    orbitMarks N y φ (thickLetters S) =
      if y.2.2 = 1 then ∅ else orbitMarks N y.1 φ.1 S := by
  ext i
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  rw [intCast_mem_orbitMarks_thickLetters_iff hN]
  by_cases hy : y.2.2 = 1 <;> simp [hφ, hy]

/-- When Frobenius changes the inertia coordinate, exactly one parity of the projected marks
survives. The parity is even for a starting letter with nontrivial inertia coordinate. -/
theorem intCast_mem_orbitMarks_thickLetters_iff_of_snd_snd_ne_one
    (hN : orderOf φ ∣ N) (hφ : φ.2.2 ≠ 1) (i : ℤ) :
    (i : ZMod N) ∈ orbitMarks N y φ (thickLetters S) ↔
      (i : ZMod N) ∈ orbitMarks N y.1 φ.1 S ∧
        ((i : ZMod 2) = 1 ↔ y.2.2 = 1) := by
  rw [intCast_mem_orbitMarks_thickLetters_iff hN]
  have hbit : φ.2.2.toAdd = 1 := ZMod.ne_zero_iff_eq_one.mp
    ((not_congr (_root_.toAdd_eq_zero (x := φ.2.2))).mpr hφ)
  have hcoord : (y.2.2 * φ.2.2 ^ i).toAdd = y.2.2.toAdd + (i : ZMod 2) := by
    calc
      _ = y.2.2.toAdd + i • φ.2.2.toAdd := by
        rw [toAdd_mul, toAdd_zpow]
      _ = _ := by rw [← Int.cast_smul_eq_zsmul (ZMod 2), hbit, smul_eq_mul, mul_one]
  have hparity (b k : ZMod 2) : (b + k ≠ 0) ↔ (k = 1 ↔ b = 0) := by decide +revert
  refine and_congr_right fun _ ↦ ?_
  have hprod : y.2.2 * φ.2.2 ^ i ≠ 1 ↔ (y.2.2 * φ.2.2 ^ i).toAdd ≠ 0 :=
    (not_congr (_root_.toAdd_eq_zero (x := y.2.2 * φ.2.2 ^ i))).symm
  rw [hprod, hcoord, hparity, _root_.toAdd_eq_zero (x := y.2.2)]

/-- If Frobenius changes the inertia coordinate, a thick letter cannot have a thick
immediate predecessor. -/
theorem sub_one_notMem_orbitMarks_thickLetters (hN : orderOf φ ∣ N) (hφ : φ.2.2 ≠ 1) {i : ZMod N}
    (hi : i ∈ orbitMarks N y φ (thickLetters S)) :
    i - 1 ∉ orbitMarks N y φ (thickLetters S) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  intro hprev
  have hprev' : ((k - 1 : ℤ) : ZMod N) ∈
      orbitMarks N y φ (thickLetters S) := by simpa using hprev
  have hk := (intCast_mem_orbitMarks_thickLetters_iff_of_snd_snd_ne_one hN hφ k |>.mp hi).2
  have hk' :=
    (intCast_mem_orbitMarks_thickLetters_iff_of_snd_snd_ne_one hN hφ (k - 1) |>.mp hprev').2
  have himpossible (b : ZMod 2) : ¬ (b = 1 ↔ b - 1 = 1) := by decide +revert
  exact himpossible (k : ZMod 2) (hk.trans (by simpa using hk'.symm))

variable {T : Set ℤ} {a u : A} {L j : ℕ}

/-- The cluster bound for thick letters follows from the window bound on `A` in the long
case, and from separation by the projected order in the short case. -/
theorem NoRelation.hasMarkClusters_orbitMarks_thickLetters (hT : NoRelation L T)
    (hN : orderOf φ ∣ N)
    (hTM : ∀ s ∈ T, 0 ≤ s ∧ (s : ℝ) < orderOf a / (4 * L))
    (hdepth : (4 * L < orderOf φ.1 ∧ 2 * j < L) ∨ (orderOf φ.1 ≤ 4 * L ∧ j < orderOf φ.1)) :
    (orbitMarks N y φ (thickLetters (u • ((a ^ ·) '' T)))).HasMarkClusters j := by
  have hproj := (orderOf_map_dvd (MonoidHom.fst A (C₂ × C₂)) φ).trans hN
  apply Set.HasMarkClusters.mono _ (orbitMarks_thickLetters_subset hN)
  rcases hdepth with ⟨hlong, hj⟩ | ⟨hshort, hj⟩
  · exact hT.hasMarkClusters_orbitMarks hproj hTM hlong hj
  · exact hasMarkClusters_orbitMarks_of_lt_orderOf hproj
      (subsingleton_smul_zpowers_inter_smul_image_zpow_of_orderOf_le hTM hshort _ _) hj

open scoped Classical in
/-- The conjugation orbit is wholly thick exactly when its starting letter is thick. -/
theorem orbitMarks_thickLetters_conjugation (hN : 2 ∣ N) :
    orbitMarks N y (1, ε₂, 1) (thickLetters S) =
      if y ∈ thickLetters S then univ else ∅ := by
  ext i
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  rw [intCast_mem_orbitMarks_iff (by simpa only [orderOf_conjugation] using hN)]
  have hsame : y * ((1, ε₂, 1) : A × C₂ × C₂) ^ k ∈ thickLetters S ↔ y ∈ thickLetters S := by
    simp
  rw [hsame]
  by_cases hy : y ∈ thickLetters S <;> simp [hy]

/-- Outside a wholly thick conjugation orbit, three consecutive positions cannot all be thick.
Only nontriviality of Frobenius is needed, not inertness in a distinguished quadratic field. -/
theorem NoRelation.sub_two_notMem_orbitMarks_thickLetters (hT : NoRelation L T)
    (hN : orderOf φ ∣ N) (hTM : ∀ s ∈ T, 0 ≤ s ∧ (s : ℝ) < orderOf a / (4 * L))
    (hL : 3 ≤ L) (hne : φ ≠ 1)
    (hex : ¬ (φ = (1, ε₂, 1) ∧ y ∈ thickLetters (u • ((a ^ ·) '' T))))
    {i : ZMod N} (hi : i ∈ orbitMarks N y φ (thickLetters (u • ((a ^ ·) '' T))))
    (hi₁ : i - 1 ∈ orbitMarks N y φ (thickLetters (u • ((a ^ ·) '' T)))) :
    i - 2 ∉ orbitMarks N y φ (thickLetters (u • ((a ^ ·) '' T))) := by
  by_cases hm : φ.2.2 = 1
  · by_cases hh : φ.1 = 1
    · have hf : φ.2.1 ≠ 1 := by
        intro hf
        exact hne (Prod.ext hh (Prod.ext hf hm))
      have hbit : φ.2.1.toAdd = 1 := ZMod.ne_zero_iff_eq_one.mp
        ((not_congr (_root_.toAdd_eq_zero (x := φ.2.1))).mpr hf)
      have hcoord : φ.2.1 = ε₂ := by
        simpa only [ofAdd_toAdd] using congrArg ofAdd hbit
      have hφ : φ = (1, ε₂, 1) := Prod.ext hh (Prod.ext hcoord hm)
      have hy := not_and.mp hex hφ
      have hperiod : 2 ∣ N := by simpa only [hφ, orderOf_conjugation] using hN
      have hmarks := orbitMarks_thickLetters_conjugation
        (y := y) (S := u • ((a ^ ·) '' T)) hperiod
      rw [hφ, hmarks, ite_eq_right hy] at hi
      exact (Set.notMem_empty _ hi).elim
    · have hproj := (orderOf_map_dvd (MonoidHom.fst A (C₂ × C₂)) φ).trans hN
      intro hi₂
      exact hT.sub_two_notMem_orbitMarks hproj hTM hL hh
        (orbitMarks_thickLetters_subset hN hi) (orbitMarks_thickLetters_subset hN hi₁)
        (orbitMarks_thickLetters_subset hN hi₂)
  · exact (sub_one_notMem_orbitMarks_thickLetters hN hm hi hi₁).elim

/-- Outside a wholly thick conjugation orbit, at least one orbit position is not thick. -/
theorem NoRelation.exists_notMem_orbitMarks_thickLetters (hT : NoRelation L T)
    (hN : orderOf φ ∣ N) (hTM : ∀ s ∈ T, 0 ≤ s ∧ (s : ℝ) < orderOf a / (4 * L))
    (hL : 3 ≤ L) (hne : φ ≠ 1)
    (hex : ¬ (φ = (1, ε₂, 1) ∧ y ∈ thickLetters (u • ((a ^ ·) '' T)))) :
    ∃ i : ZMod N, i ∉ orbitMarks N y φ (thickLetters (u • ((a ^ ·) '' T))) := by
  by_contra! hall
  exact hT.sub_two_notMem_orbitMarks_thickLetters hN hTM hL hne hex
    (hall 0) (hall (0 - 1)) (hall (0 - 2))

end TauCeti
