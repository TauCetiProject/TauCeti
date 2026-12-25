/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Potential.Specification
import TauCeti.Probability.Gibbs.Potential.Boundary
import TauCeti.Probability.Gibbs.Potential.FiniteRange

/-!
# Homogeneous nearest-neighbour potentials on `ℤ`

A homogeneous nearest-neighbour potential `TauCeti.homogeneousPotential φ₁ φ₂` on the integer
line `ℤ` assigns one-site energy `φ₁ (ω i)` to each singleton `{i}`, bond energy
`φ₂ (ω i) (ω (i + 1))` to each nearest-neighbour pair `{i, i + 1}`, and zero energy to all other
finite sets of sites (Georgii, Chapter 3, before Corollary (3.9)).

Such a potential is translation invariant (`TauCeti.homogeneousPotential_smul`) and has finite
range `1`, so it is automatically absolutely summable
(`TauCeti.isAbsSummable_homogeneousPotential`). Its Hamiltonian on a nonempty interval `Icc a b`
is the sum of `φ₁ (ω i)` over `i ∈ Icc a b` and `φ₂ (ω i) (ω (i + 1))` over `i ∈ Icc (a - 1) b`
(`TauCeti.hamiltonian_homogeneousPotential_Icc`). Over a finite spin space, its Gibbsian
specification is translation equivariant
(`TauCeti.isEquivariant_gibbsSpecification_homogeneousPotential`) and has at most one Gibbs
probability measure (`TauCeti.subsingleton_gibbsMeasures_gibbsSpecification_homogeneousPotential`),
by one-dimensional finite-range uniqueness
(`TauCeti.Potential.subsingleton_gibbsMeasures_of_finiteRange_int`).

## Main definitions

* `TauCeti.homogeneousPotential φ₁ φ₂`: the homogeneous nearest-neighbour potential on `ℤ` with
  one-site energy `φ₁` and bond energy `φ₂`.

## Main results

* `TauCeti.homogeneousPotential_smul`: a homogeneous nearest-neighbour potential on `ℤ` is
  translation invariant.
* `TauCeti.isAbsSummable_homogeneousPotential`: every homogeneous nearest-neighbour potential
  on `ℤ` is absolutely summable.
* `TauCeti.hamiltonian_homogeneousPotential_Icc`,
  `TauCeti.hamiltonian_homogeneousPotential_singleton`: explicit Hamiltonians on intervals and
  singletons.
* `TauCeti.isEquivariant_gibbsSpecification_homogeneousPotential`: the Gibbsian specification of
  a homogeneous nearest-neighbour potential on `ℤ` over a finite spin space is translation
  equivariant.
* `TauCeti.subsingleton_gibbsMeasures_gibbsSpecification_homogeneousPotential`: a homogeneous
  nearest-neighbour potential on `ℤ` over a finite spin space has at most one Gibbs probability
  measure.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd edition, de Gruyter, 2011,
  Chapter 3, before Corollary (3.9), p. 49.
-/

public section

noncomputable section

namespace TauCeti

variable {E : Type*}

/-- The homogeneous nearest-neighbour potential on `ℤ` with one-site energy `φ₁` on `{i}`,
bond energy `φ₂` on `{i, i + 1}` and zero energy on all other finite sets (Georgii, before
Corollary (3.9)). -/
def homogeneousPotential (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) : Potential ℤ E where
  toFun B ω :=
    if h : B.Nonempty then
      if B = {B.min' h} then φ₁ (ω (B.min' h))
      else if B = {B.min' h, B.min' h + 1} then φ₂ (ω (B.min' h)) (ω (B.min' h + 1)) else 0
    else 0
  dependsOn' B ω η hωη := by
    dsimp only
    split_ifs with h h₁ h₂
    · rw [hωη _ (B.min'_mem h)]
    · rw [hωη _ (B.min'_mem h), hωη _ (Finset.mem_coe.2 <| (Finset.ext_iff.1 h₂ _).2 (by simp))]
    · rfl
    · rfl
  toFun_empty' := by ext ω; simp

/-- The defining formula of `homogeneousPotential φ₁ φ₂`. -/
theorem homogeneousPotential_apply (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (B : Finset ℤ) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ B ω =
      if h : B.Nonempty then
        if B = {B.min' h} then φ₁ (ω (B.min' h))
        else if B = {B.min' h, B.min' h + 1} then φ₂ (ω (B.min' h)) (ω (B.min' h + 1)) else 0
      else 0 :=
  (rfl)

@[simp]
theorem homogeneousPotential_singleton (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (i : ℤ) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ {i} ω = φ₁ (ω i) := by
  simp [homogeneousPotential_apply]

@[simp]
theorem homogeneousPotential_pair (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (i : ℤ) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ {i, i + 1} ω = φ₂ (ω i) (ω (i + 1)) := by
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
  simp [homogeneousPotential_apply, hne, hmin, hnot]

/-- The energy of `homogeneousPotential φ₁ φ₂` vanishes on every finite set that is neither a
singleton `{i}` nor a nearest-neighbour pair `{i, i + 1}`. -/
theorem homogeneousPotential_eq_zero (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) {B : Finset ℤ}
    (h₁ : ∀ i, B ≠ {i}) (h₂ : ∀ i, B ≠ {i, i + 1}) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ B ω = 0 := by
  by_cases h : B.Nonempty
  · simp [homogeneousPotential_apply, h, h₁ (B.min' h), h₂ (B.min' h)]
  · simp [homogeneousPotential_apply, h]

/-- The energy of `homogeneousPotential φ₁ φ₂` vanishes on every finite set containing two sites
at distance greater than `1`. -/
theorem homogeneousPotential_eq_zero_of_one_lt_abs_sub (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) {B : Finset ℤ}
    (h : ∃ i ∈ B, ∃ j ∈ B, (1 : ℤ) < |i - j|) (ω : ℤ → E) :
    homogeneousPotential φ₁ φ₂ B ω = 0 := by
  refine homogeneousPotential_eq_zero φ₁ φ₂ (fun k hk ↦ ?_) (fun k hk ↦ ?_) ω
  · obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [hk, Finset.mem_singleton] at hi hj
    subst hi; subst hj
    simp at hij
  · obtain ⟨i, hi, j, hj, hij⟩ := h
    rw [hk, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp at hij

open scoped Pointwise in
/-- A homogeneous nearest-neighbour potential on `ℤ` is translation invariant. -/
theorem homogeneousPotential_smul (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (g : Multiplicative ℤ)
    (B : Finset ℤ) (x : ℤ → E) :
    homogeneousPotential φ₁ φ₂ (g • B) (fun i ↦ x (g⁻¹ • i)) = homogeneousPotential φ₁ φ₂ B x := by
  have hsucc (g : Multiplicative ℤ) (i : ℤ) : g • (i + 1) = g • i + 1 := by
    simp [← toAdd_vadd, add_assoc]
  have hpair (g : Multiplicative ℤ) (i : ℤ) :
      g • ({i, i + 1} : Finset ℤ) = {g • i, g • i + 1} := by
    rw [Finset.smul_finset_insert, Finset.smul_finset_singleton, hsucc]
  by_cases h₁ : ∃ i, B = {i}
  · obtain ⟨i, rfl⟩ := h₁
    rw [Finset.smul_finset_singleton, homogeneousPotential_singleton,
      homogeneousPotential_singleton, inv_smul_smul]
  by_cases h₂ : ∃ i, B = {i, i + 1}
  · obtain ⟨i, rfl⟩ := h₂
    rw [hpair, homogeneousPotential_pair, homogeneousPotential_pair, ← hsucc,
      inv_smul_smul, inv_smul_smul]
  push Not at h₁ h₂
  rw [homogeneousPotential_eq_zero φ₁ φ₂ h₁ h₂, homogeneousPotential_eq_zero]
  · intro i hi
    exact h₁ (g⁻¹ • i) (by rw [← Finset.smul_finset_singleton, ← hi, inv_smul_smul])
  · intro i hi
    exact h₂ (g⁻¹ • i) (by rw [← hpair, ← hi, inv_smul_smul])

/-- Every homogeneous nearest-neighbour potential on `ℤ` is absolutely summable. -/
theorem isAbsSummable_homogeneousPotential (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) :
    (homogeneousPotential φ₁ φ₂).IsAbsSummable :=
  Potential.isAbsSummable_of_finiteRange_int (R := 1) fun _ _ h ↦
    homogeneousPotential_eq_zero_of_one_lt_abs_sub φ₁ φ₂ h _

/-- The Hamiltonian of `homogeneousPotential φ₁ φ₂` on a nonempty interval `Icc a b` is the sum of
`φ₁ (ω i)` over `i ∈ Icc a b` and `φ₂ (ω i) (ω (i + 1))` over `i ∈ Icc (a - 1) b`. -/
theorem hamiltonian_homogeneousPotential_Icc (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) {a b : ℤ}
    (hab : a ≤ b) (ω : ℤ → E) :
    (homogeneousPotential φ₁ φ₂).hamiltonian (Finset.Icc a b) ω =
      (∑ i ∈ Finset.Icc a b, φ₁ (ω i)) + ∑ i ∈ Finset.Icc (a - 1) b, φ₂ (ω i) (ω (i + 1)) := by
  let S₁ : Finset (Finset ℤ) := (Finset.Icc a b).image fun i ↦ ({i} : Finset ℤ)
  let S₂ : Finset (Finset ℤ) := (Finset.Icc (a - 1) b).image fun i ↦ ({i, i + 1} : Finset ℤ)
  let P : Finset ℤ → Prop := fun B ↦ B ∈ {B : Finset ℤ | ¬Disjoint B (Finset.Icc a b)}
  let T : Finset {B : Finset ℤ // P B} := (S₁ ∪ S₂).subtype P
  rw [Potential.hamiltonian_def, tsum_eq_sum (s := T)]
  · have hmem (B : Finset ℤ) (hB : B ∈ S₁ ∪ S₂) : P B := by
      rcases Finset.mem_union.1 hB with hB | hB
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hB
        exact Finset.not_disjoint_iff.2 ⟨i, by simp, hi⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hB
        rw [Finset.mem_Icc] at hi
        by_cases hia : i = a - 1
        · exact Finset.not_disjoint_iff.2 ⟨a, by simp [hia], Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩
        · exact Finset.not_disjoint_iff.2 ⟨i, by simp, Finset.mem_Icc.2 ⟨by omega, hi.2⟩⟩
    dsimp only [T]
    rw [Finset.sum_subtype_of_mem (f := fun B ↦ homogeneousPotential φ₁ φ₂ B ω) hmem,
      Finset.sum_union]
    · congr 1
      · rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
        exact Finset.sum_congr rfl fun i _ ↦ homogeneousPotential_singleton φ₁ φ₂ i ω
      · rw [Finset.sum_image]
        · exact Finset.sum_congr rfl fun i _ ↦ homogeneousPotential_pair φ₁ φ₂ i ω
        · intro i _ j _ h
          dsimp only at h
          have hi : i ∈ ({j, j + 1} : Finset ℤ) := h ▸ (by simp)
          have hj : j ∈ ({i, i + 1} : Finset ℤ) := h.symm ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          omega
    · refine Finset.disjoint_left.2 fun B hB₁ hB₂ ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB₁
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hB₂
      have hcard := congrArg Finset.card hj
      rw [Finset.card_singleton, Finset.card_pair (by omega : j ≠ j + 1)] at hcard
      omega
  · intro B hBT
    refine homogeneousPotential_eq_zero φ₁ φ₂ (fun i hi ↦ hBT ?_) (fun i hi ↦ hBT ?_) ω
    · obtain ⟨k, hkB, hkI⟩ := Finset.not_disjoint_iff.1 B.property
      rw [hi, Finset.mem_singleton] at hkB
      exact Finset.mem_subtype.2 (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨k, hkI, hkB ▸ hi.symm⟩))
    · obtain ⟨k, hkB, hkI⟩ := Finset.not_disjoint_iff.1 B.property
      rw [hi, Finset.mem_insert, Finset.mem_singleton] at hkB
      rw [Finset.mem_Icc] at hkI
      exact Finset.mem_subtype.2 (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 (by omega), hi.symm⟩))

/-- The single-site Hamiltonian of `homogeneousPotential φ₁ φ₂` at `i` is
`φ₁ (ω i) + φ₂ (ω (i - 1)) (ω i) + φ₂ (ω i) (ω (i + 1))`. -/
theorem hamiltonian_homogeneousPotential_singleton (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) (i : ℤ)
    (ω : ℤ → E) :
    (homogeneousPotential φ₁ φ₂).hamiltonian {i} ω =
      φ₁ (ω i) + φ₂ (ω (i - 1)) (ω i) + φ₂ (ω i) (ω (i + 1)) := by
  have hIcc := Int.Icc_eq_pair (a := i - 1)
  rw [sub_add_cancel] at hIcc
  rw [← Finset.Icc_self i, hamiltonian_homogeneousPotential_Icc φ₁ φ₂ le_rfl ω,
    Finset.Icc_self, Finset.sum_singleton, hIcc, Finset.sum_pair (by omega : i - 1 ≠ i)]
  ring_nf

/-- The Gibbsian specification of a homogeneous nearest-neighbour potential on `ℤ` over a finite
spin space is translation equivariant. -/
theorem isEquivariant_gibbsSpecification_homogeneousPotential [Finite E] [TopologicalSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) :
    (Potential.gibbsSpecification (Multiplicative ℤ)
      (isAbsSummable_homogeneousPotential φ₁ φ₂)).IsEquivariant :=
  Potential.isEquivariant_gibbsSpecification _ (homogeneousPotential_smul φ₁ φ₂)

/-- A homogeneous nearest-neighbour potential on `ℤ` over a finite spin space has at most one
Gibbs probability measure. -/
theorem subsingleton_gibbsMeasures_gibbsSpecification_homogeneousPotential [Finite E]
    [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (φ₁ : E → ℝ) (φ₂ : E → E → ℝ) :
    (Potential.gibbsSpecification (Multiplicative ℤ)
      (isAbsSummable_homogeneousPotential φ₁ φ₂)).gibbsMeasures.Subsingleton := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact Potential.subsingleton_gibbsMeasures_of_finiteRange_int (Multiplicative ℤ) (R := 1)
      (fun _ _ hr ↦ homogeneousPotential_eq_zero_of_one_lt_abs_sub φ₁ φ₂ hr _)
      (M := 0) fun _ ω ↦ hE.elim (ω 0)
  · have := Fintype.ofFinite E
    let M : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun x ↦ |φ₁ x|)
      (Finset.univ.sup' Finset.univ_nonempty fun p : E × E ↦ |φ₂ p.1 p.2|)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (φ₁ (Classical.arbitrary E)))
      (le_trans (Finset.le_sup' (f := fun x ↦ |φ₁ x|) (Finset.mem_univ _)) (le_max_left _ _))
    refine Potential.subsingleton_gibbsMeasures_of_finiteRange_int (Multiplicative ℤ) (R := 1)
      (fun _ _ hr ↦ homogeneousPotential_eq_zero_of_one_lt_abs_sub φ₁ φ₂ hr _) (M := M) fun B ω ↦ ?_
    rw [homogeneousPotential_apply]
    split_ifs with h h₁ h₂
    · exact le_trans (Finset.le_sup' (f := fun x ↦ |φ₁ x|) (Finset.mem_univ _)) (le_max_left _ _)
    · exact le_trans (Finset.le_sup' (f := fun p : E × E ↦ |φ₂ p.1 p.2|)
        (Finset.mem_univ (_, _))) (le_max_right _ _)
    · simp [hM0]
    · simp [hM0]

end TauCeti
