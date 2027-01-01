/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Potential
import TauCeti.Data.Int.Interval
import TauCeti.Probability.Gibbs.Potential.FiniteRange

/-!
# Site-dependent nearest-neighbour potentials on the integer line

`TauCeti.intChainPotential` allows the one-site and bond energies to vary along the chain.
`TauCeti.hamiltonian_intChainPotential` sums the site energies in a finite volume and the
bond energies over all bonds meeting it, including bonds crossing its boundary.
-/

public section

noncomputable section

namespace TauCeti

variable {E : Type*} (φ₁ : ℤ → E → ℝ) (φ₂ : ℤ → E → E → ℝ)

/-- The potential with energy `φ₁ i` at site `i`, energy `φ₂ i` on the ordered spins at
`i` and `i + 1`, and zero energy on all other sets. -/
def intChainPotential : Potential ℤ E where
  toFun B ω :=
    if h : B.Nonempty then
      if B = {B.min' h} then φ₁ (B.min' h) (ω (B.min' h))
      else if B = {B.min' h, B.min' h + 1} then
        φ₂ (B.min' h) (ω (B.min' h)) (ω (B.min' h + 1)) else 0
    else 0
  dependsOn' B ω η hωη := by
    dsimp only
    split_ifs with h h₁ h₂
    · rw [hωη _ (B.min'_mem h)]
    · rw [hωη _ (B.min'_mem h), hωη _ (Finset.mem_coe.2 <| (Finset.ext_iff.1 h₂ _).2 (by simp))]
    · rfl
    · rfl
  toFun_empty' := by ext ω; simp

/-- The defining formula of `intChainPotential φ₁ φ₂`. -/
theorem intChainPotential_apply (B : Finset ℤ) (ω : ℤ → E) :
    intChainPotential φ₁ φ₂ B ω =
      if h : B.Nonempty then
        if B = {B.min' h} then φ₁ (B.min' h) (ω (B.min' h))
        else if B = {B.min' h, B.min' h + 1} then
          φ₂ (B.min' h) (ω (B.min' h)) (ω (B.min' h + 1)) else 0
      else 0 :=
  (rfl)

@[simp]
theorem intChainPotential_singleton (i : ℤ) (ω : ℤ → E) :
    intChainPotential φ₁ φ₂ {i} ω = φ₁ i (ω i) := by
  simp [intChainPotential_apply]

@[simp]
theorem intChainPotential_pair (i : ℤ) (ω : ℤ → E) :
    intChainPotential φ₁ φ₂ {i, i + 1} ω = φ₂ i (ω i) (ω (i + 1)) := by
  have hne : ({i, i + 1} : Finset ℤ).Nonempty := ⟨i, by simp⟩
  have hmin : ({i, i + 1} : Finset ℤ).min' hne = i := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp)
    · rw [Finset.le_min'_iff]
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
  have hnot : ({i, i + 1} : Finset ℤ) ≠ {i} := by
    intro h
    have : i + 1 ∈ ({i} : Finset ℤ) := h ▸ (by simp)
    simp at this
  simp [intChainPotential_apply, hne, hmin, hnot]

/-- The energy of `intChainPotential φ₁ φ₂` vanishes on every finite set that is neither a
singleton `{i}` nor a nearest-neighbour pair `{i, i + 1}`. -/
theorem intChainPotential_eq_zero {B : Finset ℤ}
    (h₁ : ∀ i, B ≠ {i}) (h₂ : ∀ i, B ≠ {i, i + 1}) (ω : ℤ → E) :
    intChainPotential φ₁ φ₂ B ω = 0 := by
  by_cases h : B.Nonempty
  · simp [intChainPotential_apply, h, h₁ (B.min' h), h₂ (B.min' h)]
  · simp [intChainPotential_apply, h]

/-- The energy of `intChainPotential φ₁ φ₂` vanishes on every finite set containing two sites
at distance greater than `1`. -/
theorem intChainPotential_eq_zero_of_one_lt_abs_sub {B : Finset ℤ}
    (h : ∃ i ∈ B, ∃ j ∈ B, (1 : ℤ) < |i - j|) (ω : ℤ → E) :
    intChainPotential φ₁ φ₂ B ω = 0 := by
  refine intChainPotential_eq_zero φ₁ φ₂ (fun k hk ↦ ?_) (fun k hk ↦ ?_) ω
  · obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [hk, Finset.mem_singleton] at hi hj
    subst hi; subst hj
    simp at hij
  · obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [hk, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp at hij

/-- Every site-dependent nearest-neighbour potential on `ℤ` is absolutely summable. -/
theorem isAbsSummable_intChainPotential :
    (intChainPotential φ₁ φ₂).IsAbsSummable :=
  Potential.isAbsSummable_of_finiteRange_int (R := 1) fun _ _ h ↦
    intChainPotential_eq_zero_of_one_lt_abs_sub φ₁ φ₂ h _

/-- The Hamiltonian counts each site in the volume and each bond meeting it once. -/
theorem hamiltonian_intChainPotential (Λ : Finset ℤ) (ω : ℤ → E) :
    (intChainPotential φ₁ φ₂).hamiltonian Λ ω =
      (∑ i ∈ Λ, φ₁ i (ω i)) + ∑ i ∈ Λ ∪ Λ.image (· - 1), φ₂ i (ω i) (ω (i + 1)) := by
  have hbond (i : ℤ) : i ∈ Λ ∪ Λ.image (· - 1) ↔ ¬Disjoint ({i, i + 1} : Finset ℤ) Λ := by
    simp [Finset.disjoint_left, sub_eq_iff_eq_add]
    tauto
  let S₁ : Finset (Finset ℤ) := Λ.image fun i ↦ ({i} : Finset ℤ)
  let S₂ : Finset (Finset ℤ) := (Λ ∪ Λ.image (· - 1)).image fun i ↦ ({i, i + 1} : Finset ℤ)
  let P : Finset ℤ → Prop := fun B ↦ B ∈ {B : Finset ℤ | ¬Disjoint B Λ}
  let T : Finset {B : Finset ℤ // P B} := (S₁ ∪ S₂).subtype P
  rw [Potential.hamiltonian_def, tsum_eq_sum (s := T)]
  · have hmem (B : Finset ℤ) (hB : B ∈ S₁ ∪ S₂) : P B := by
      rcases Finset.mem_union.1 hB with hB | hB
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hB
        exact Finset.not_disjoint_iff.2 ⟨i, by simp, hi⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hB
        exact (hbond i).1 hi
    dsimp only [T]
    rw [Finset.sum_subtype_of_mem (f := fun B ↦ intChainPotential φ₁ φ₂ B ω) hmem,
      Finset.sum_union]
    · congr 1
      · rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
        exact Finset.sum_congr rfl fun i _ ↦ intChainPotential_singleton φ₁ φ₂ i ω
      · rw [Finset.sum_image Int.finset_pair_add_one_injective.injOn]
        exact Finset.sum_congr rfl fun i _ ↦ intChainPotential_pair φ₁ φ₂ i ω
    · refine Finset.disjoint_left.2 fun B hB₁ hB₂ ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB₁
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hB₂
      have hcard := congrArg Finset.card hj
      rw [Finset.card_singleton, Finset.card_pair (by omega : j ≠ j + 1)] at hcard
      omega
  · intro B hBT
    refine intChainPotential_eq_zero φ₁ φ₂ (fun i hi ↦ hBT ?_) (fun i hi ↦ hBT ?_) ω
    · obtain ⟨k, hkB, hkI⟩ := Finset.not_disjoint_iff.1 B.property
      rw [hi, Finset.mem_singleton] at hkB
      exact Finset.mem_subtype.2 (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨k, hkI, hkB ▸ hi.symm⟩))
    · have hB : ¬Disjoint B.val Λ := B.property
      rw [hi] at hB
      exact Finset.mem_subtype.2 (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨i, (hbond i).2 hB, hi.symm⟩))

end TauCeti
