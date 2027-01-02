/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Basic.ENNReal.Action

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Bohr sets of characters

A *Bohr set* of a topological additive group `G` is given by finitely many continuous characters
`ψ : G → Circle`, its *frequencies*, each with a width `w ψ`. Its *chord set* is the set of `x : G`
at which `‖ψ x - 1‖ ≤ w ψ` for every frequency `ψ`. The widths measure chords of the unit circle,
not arcs: every width at least `2` is no condition at all.

Bohr sets are the neighbourhoods of zero that Fourier analysis on a compact abelian group
produces. Bogolyubov-type theorems find them inside iterated sumsets, and they take over the role
that subspaces have in vector spaces over a finite field.

Different data can have the same chord set, and dilation is an operation on the data: the chord set
of `ρ • B` is not determined by `ρ` and the chord set of `B`. So `TauCeti.BohrSet` is a structure
that records the widths. It is a single function `ewidth : AddChar G Circle → ℝ≥0∞`, with the value
`⊤` at the characters that are not frequencies, so that two Bohr sets are equal as soon as they have
the same frequencies with the same widths, and the order is the pointwise order of the widths.

## Main definitions

* `TauCeti.BohrSet G`: Bohr sets, with `BohrSet.frequencies`, `BohrSet.width`, `BohrSet.rank` (the
  number of frequencies) and `BohrSet.chordSet`.
* The partial order in which `B ≤ B'` when every width of `B` is at most the corresponding width of
  `B'`. It has a largest element `⊤`, without frequencies, and infima `B ⊓ B'`, whose chord set is
  the intersection of the chord sets.
* The dilation action of `ℝ≥0`: `ρ • B` has the frequencies of `B`, with widths scaled by `ρ`.
* `TauCeti.BohrSet.ofFinset Γ hΓ ρ`: the Bohr set with frequencies `Γ` and constant width `ρ`.

## Main results

* `TauCeti.BohrSet.chordSet_smul_add_chordSet_smul_subset`: the sum rule
  `(ρ • B).chordSet + (ρ' • B).chordSet ⊆ ((ρ + ρ') • B).chordSet`.
* `TauCeti.BohrSet.isClosed_chordSet`, `TauCeti.BohrSet.chordSet_mem_nhds_zero`: chord sets are
  closed, and they are neighbourhoods of zero when all widths are positive.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press (2006), Section 4.4.
* The encoding of a Bohr set by its extended widths follows the `BohrSet` structure of LeanAPAP
  (Yaël Dillies and Bhavik Mehta, https://github.com/YaelDillies/LeanAPAP), which treats finite
  abelian groups.
-/

public noncomputable section

open Filter Topology
open scoped ENNReal NNReal Pointwise

namespace TauCeti

/-- A **Bohr set** of a topological additive monoid `G`: each character `ψ : AddChar G Circle`
carries a width in `[0, ∞]`. The width is finite at only finitely many characters, the
*frequencies*, and these are continuous. The associated subset of `G` is `BohrSet.chordSet`. -/
@[ext]
structure BohrSet (G : Type*) [AddMonoid G] [TopologicalSpace G] where
  /-- The width at each character. The value `⊤` means that the character imposes no condition. -/
  ewidth : AddChar G Circle → ℝ≥0∞
  /-- Only finitely many characters impose a condition. -/
  finite_frequencies : {ψ | ewidth ψ ≠ ⊤}.Finite
  /-- Every character that imposes a condition is continuous. -/
  continuous_of_ne_top : ∀ ψ, ewidth ψ ≠ ⊤ → Continuous ψ

namespace BohrSet

section AddMonoid

variable {G : Type*} [AddMonoid G] [TopologicalSpace G] {B B' : BohrSet G}
  {ψ : AddChar G Circle} {ρ ρ' : ℝ≥0} {x y : G}

/-! ### Frequencies, widths and the rank -/

/-- The **frequencies** of a Bohr set: the characters of finite width. -/
def frequencies (B : BohrSet G) : Finset (AddChar G Circle) :=
  B.finite_frequencies.toFinset

@[simp]
theorem mem_frequencies : ψ ∈ B.frequencies ↔ B.ewidth ψ ≠ ⊤ :=
  Set.Finite.mem_toFinset _

theorem ewidth_eq_top_iff : B.ewidth ψ = ⊤ ↔ ψ ∉ B.frequencies := by
  simp

/-- The frequencies of a Bohr set are continuous. -/
theorem continuous_of_mem_frequencies (hψ : ψ ∈ B.frequencies) : Continuous ψ :=
  B.continuous_of_ne_top ψ (mem_frequencies.1 hψ)

/-- The width of a Bohr set at a character, as a nonnegative real number. It is meaningful at the
frequencies; at all other characters it has the junk value `0`. -/
def width (B : BohrSet G) (ψ : AddChar G Circle) : ℝ≥0 :=
  (B.ewidth ψ).toNNReal

theorem coe_width (hψ : ψ ∈ B.frequencies) : (B.width ψ : ℝ≥0∞) = B.ewidth ψ :=
  ENNReal.coe_toNNReal (mem_frequencies.1 hψ)

/-- The width at a character that is not a frequency is the junk value `0`. -/
theorem width_of_notMem_frequencies (hψ : ψ ∉ B.frequencies) : B.width ψ = 0 := by
  rw [width, ewidth_eq_top_iff.2 hψ, ENNReal.toNNReal_top]

/-- At a frequency, the width is positive exactly when the extended width is. -/
theorem width_pos_iff (hψ : ψ ∈ B.frequencies) : 0 < B.width ψ ↔ 0 < B.ewidth ψ := by
  rw [← coe_width hψ, ENNReal.coe_pos]

/-- The **rank** of a Bohr set: its number of frequencies. -/
def rank (B : BohrSet G) : ℕ :=
  B.frequencies.card

@[simp]
theorem card_frequencies : B.frequencies.card = B.rank :=
  (rfl)

/-! ### The chord set -/

/-- The **chord set** of a Bohr set: the points at which the value of every frequency is within its
width of `1`. -/
def chordSet (B : BohrSet G) : Set G :=
  {x | ∀ ψ, ‖(ψ x : ℂ) - 1‖ₑ ≤ B.ewidth ψ}

theorem mem_chordSet : x ∈ B.chordSet ↔ ∀ ψ, ‖(ψ x : ℂ) - 1‖ₑ ≤ B.ewidth ψ :=
  Iff.rfl

/-- Membership in the chord set, in terms of the frequencies and their real widths. -/
theorem mem_chordSet_iff_norm_le :
    x ∈ B.chordSet ↔ ∀ ψ ∈ B.frequencies, ‖(ψ x : ℂ) - 1‖ ≤ B.width ψ := by
  refine forall_congr' fun ψ ↦ ⟨fun h hψ ↦ ?_, fun h ↦ ?_⟩
  · rwa [← coe_width hψ, eNorm_le_coe] at h
  · by_cases hψ : ψ ∈ B.frequencies
    · rw [← coe_width hψ, eNorm_le_coe]
      exact h hψ
    · rw [ewidth_eq_top_iff.2 hψ]
      exact le_top

/-- The chord set contains zero. -/
@[simp]
theorem zero_mem_chordSet (B : BohrSet G) : 0 ∈ B.chordSet := fun ψ ↦ by simp

theorem nonempty_chordSet (B : BohrSet G) : B.chordSet.Nonempty :=
  ⟨0, B.zero_mem_chordSet⟩

/-- The chord set as a finite intersection over the frequencies. -/
theorem chordSet_eq_biInter :
    B.chordSet = ⋂ ψ ∈ B.frequencies, {x | ‖(ψ x : ℂ) - 1‖ ≤ B.width ψ} := by
  ext x
  simp only [mem_chordSet_iff_norm_le, Set.mem_iInter, Set.mem_ofPred_eq]

/-- The chord set is closed. -/
theorem isClosed_chordSet (B : BohrSet G) : IsClosed B.chordSet := by
  rw [chordSet_eq_biInter]
  refine isClosed_biInter fun ψ hψ ↦ isClosed_le ?_ continuous_const
  have := continuous_of_mem_frequencies hψ
  fun_prop

/-- The chord set of a Bohr set with positive widths is a neighbourhood of zero. -/
theorem chordSet_mem_nhds_zero (hB : ∀ ψ, 0 < B.ewidth ψ) : B.chordSet ∈ 𝓝 (0 : G) := by
  rw [chordSet_eq_biInter, biInter_finset_mem]
  intro ψ hψ
  have hcont : Continuous fun x ↦ ‖(ψ x : ℂ) - 1‖ := by
    have := continuous_of_mem_frequencies hψ
    fun_prop
  have h0 : ‖(ψ 0 : ℂ) - 1‖ < B.width ψ := by
    simpa using (width_pos_iff hψ).2 (hB ψ)
  exact (hcont.continuousAt.eventually_lt_const h0).mono fun x ↦ le_of_lt

/-! ### Order -/

/-- Bohr sets are ordered by their widths. -/
instance : PartialOrder (BohrSet G) :=
  PartialOrder.lift ewidth fun _ _ ↦ BohrSet.ext

theorem le_def : B ≤ B' ↔ ∀ ψ, B.ewidth ψ ≤ B'.ewidth ψ :=
  Iff.rfl

theorem ewidth_mono : Monotone (ewidth : BohrSet G → AddChar G Circle → ℝ≥0∞) :=
  fun _ _ h ↦ h

/-- A smaller Bohr set has more frequencies. -/
theorem frequencies_anti : Antitone (frequencies : BohrSet G → Finset (AddChar G Circle)) :=
  fun _ _ h ψ hψ ↦ mem_frequencies.2 (ne_top_of_le_ne_top (mem_frequencies.1 hψ) (h ψ))

/-- A smaller Bohr set has larger rank. -/
theorem rank_anti : Antitone (rank : BohrSet G → ℕ) :=
  fun _ _ h ↦ Finset.card_le_card (frequencies_anti h)

theorem chordSet_mono : Monotone (chordSet : BohrSet G → Set G) :=
  fun _ _ h _ hx ψ ↦ (hx ψ).trans (h ψ)

/-- The largest Bohr set has no frequencies. -/
instance : OrderTop (BohrSet G) where
  top := ⟨⊤, by simp, by simp⟩
  le_top _ _ := le_top

@[simp]
theorem ewidth_top : (⊤ : BohrSet G).ewidth = ⊤ :=
  (rfl)

@[simp]
theorem frequencies_top : (⊤ : BohrSet G).frequencies = ∅ := by
  ext ψ
  simp

@[simp]
theorem rank_top : (⊤ : BohrSet G).rank = 0 := by
  rw [← card_frequencies, frequencies_top, Finset.card_empty]

@[simp]
theorem chordSet_top : (⊤ : BohrSet G).chordSet = Set.univ := by
  ext x
  simp [mem_chordSet]

/-- A Bohr set of rank zero is `⊤`. -/
@[simp]
theorem rank_eq_zero_iff : B.rank = 0 ↔ B = ⊤ := by
  refine ⟨fun h ↦ BohrSet.ext (funext fun ψ ↦ ?_), fun h ↦ h ▸ rank_top⟩
  rw [← card_frequencies, Finset.card_eq_zero] at h
  exact ewidth_eq_top_iff.2 (h ▸ Finset.notMem_empty ψ)

/-- The infimum of two Bohr sets has at each character the smaller of the two widths. -/
instance : SemilatticeInf (BohrSet G) where
  inf B B' :=
    { ewidth := B.ewidth ⊓ B'.ewidth
      finite_frequencies :=
        (B.finite_frequencies.union B'.finite_frequencies).subset fun ψ hψ ↦ by
          simpa [← not_and_or] using hψ
      continuous_of_ne_top := fun ψ hψ ↦ by
        by_cases h : B.ewidth ψ = ⊤
        · exact B'.continuous_of_ne_top ψ fun h' ↦ hψ (by simp [h, h'])
        · exact B.continuous_of_ne_top ψ h }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' ψ := le_inf (h ψ) (h' ψ)

@[simp]
theorem ewidth_inf (B B' : BohrSet G) : (B ⊓ B').ewidth = B.ewidth ⊓ B'.ewidth :=
  (rfl)

@[simp]
theorem frequencies_inf [DecidableEq (AddChar G Circle)] (B B' : BohrSet G) :
    (B ⊓ B').frequencies = B.frequencies ∪ B'.frequencies := by
  ext ψ
  simp [← not_and_or]

theorem rank_inf_le (B B' : BohrSet G) : (B ⊓ B').rank ≤ B.rank + B'.rank := by
  classical
  simpa only [← card_frequencies, frequencies_inf] using Finset.card_union_le _ _

/-- The chord set of an infimum is the intersection of the chord sets. -/
@[simp]
theorem chordSet_inf (B B' : BohrSet G) : (B ⊓ B').chordSet = B.chordSet ∩ B'.chordSet := by
  ext x
  simp [mem_chordSet, forall_and]

/-! ### Dilation -/

open Classical in
/-- The dilate `ρ • B` has the same frequencies as `B`, with widths scaled by `ρ`. -/
instance : SMul ℝ≥0 (BohrSet G) where
  smul ρ B :=
    { ewidth := fun ψ ↦ if B.ewidth ψ = ⊤ then ⊤ else ρ * B.ewidth ψ
      finite_frequencies := B.finite_frequencies.subset fun _ hψ h ↦
        hψ (ite_eq_left h)
      continuous_of_ne_top := fun ψ hψ ↦ B.continuous_of_ne_top ψ fun h ↦
        hψ (ite_eq_left h) }

open Classical in
theorem ewidth_smul (ρ : ℝ≥0) (B : BohrSet G) (ψ : AddChar G Circle) :
    (ρ • B).ewidth ψ = if B.ewidth ψ = ⊤ then ⊤ else ρ * B.ewidth ψ :=
  (rfl)

@[simp]
theorem frequencies_smul (ρ : ℝ≥0) (B : BohrSet G) : (ρ • B).frequencies = B.frequencies := by
  ext ψ
  by_cases h : B.ewidth ψ = ⊤ <;> simp [ewidth_smul, h, ENNReal.mul_eq_top]

@[simp]
theorem rank_smul (ρ : ℝ≥0) (B : BohrSet G) : (ρ • B).rank = B.rank := by
  rw [← card_frequencies, frequencies_smul, card_frequencies]

@[simp]
theorem width_smul (ρ : ℝ≥0) (B : BohrSet G) (ψ : AddChar G Circle) :
    (ρ • B).width ψ = ρ * B.width ψ := by
  by_cases h : B.ewidth ψ = ⊤ <;> simp [width, ewidth_smul, h]

/-- Scaling by a nonzero factor scales the extended widths, including the value `⊤`. -/
theorem ewidth_smul_of_ne_zero (hρ : ρ ≠ 0) (B : BohrSet G) :
    (ρ • B).ewidth = ρ • B.ewidth := by
  ext1 ψ
  by_cases h : B.ewidth ψ = ⊤ <;> simp [ewidth_smul, h, ENNReal.smul_def, ENNReal.mul_top, hρ]

instance : MulAction ℝ≥0 (BohrSet G) where
  one_smul B := BohrSet.ext (funext fun ψ ↦ by simp +contextual [ewidth_smul, eq_comm])
  mul_smul ρ ρ' B := BohrSet.ext (funext fun ψ ↦ by
    by_cases h : B.ewidth ψ = ⊤ <;> simp [ewidth_smul, h, ENNReal.mul_eq_top, mul_assoc])

@[simp]
theorem smul_top (ρ : ℝ≥0) : ρ • (⊤ : BohrSet G) = ⊤ := by
  rw [← rank_eq_zero_iff, rank_smul, rank_top]

/-- Dilation is monotone in the factor and in the Bohr set. -/
@[gcongr]
theorem smul_le_smul (hρ : ρ ≤ ρ') (hB : B ≤ B') : ρ • B ≤ ρ' • B' := fun ψ ↦ by
  by_cases h' : B'.ewidth ψ = ⊤
  · simp [ewidth_smul, h']
  · have h : B.ewidth ψ ≠ ⊤ := ne_top_of_le_ne_top h' (hB ψ)
    rw [ewidth_smul, ewidth_smul, ite_eq_right h, ite_eq_right h']
    exact mul_le_mul' (ENNReal.coe_le_coe.2 hρ) (hB ψ)

theorem smul_le_self (hρ : ρ ≤ 1) (B : BohrSet G) : ρ • B ≤ B :=
  (smul_le_smul hρ le_rfl).trans_eq (one_smul _ B)

theorem le_smul_self (hρ : 1 ≤ ρ) (B : BohrSet G) : B ≤ ρ • B :=
  (one_smul ℝ≥0 B).symm.trans_le (smul_le_smul hρ le_rfl)

/-- Membership in the chord set of a dilate. -/
theorem mem_chordSet_smul :
    x ∈ (ρ • B).chordSet ↔ ∀ ψ ∈ B.frequencies, ‖(ψ x : ℂ) - 1‖ ≤ ρ * B.width ψ := by
  simp [mem_chordSet_iff_norm_le, -mem_frequencies]

/-- **The sum rule**, for points: a sum of a point of the `ρ`-dilate and a point of the
`ρ'`-dilate lies in the `(ρ + ρ')`-dilate. -/
theorem add_mem_chordSet_smul (hx : x ∈ (ρ • B).chordSet) (hy : y ∈ (ρ' • B).chordSet) :
    x + y ∈ ((ρ + ρ') • B).chordSet := by
  rw [mem_chordSet_smul] at hx hy ⊢
  intro ψ hψ
  have h : ((ψ (x + y) : Circle) : ℂ) - 1 = ψ x * ((ψ y : ℂ) - 1) + ((ψ x : ℂ) - 1) := by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  calc ‖((ψ (x + y) : Circle) : ℂ) - 1‖
      ≤ ‖(ψ x : ℂ) * ((ψ y : ℂ) - 1)‖ + ‖(ψ x : ℂ) - 1‖ := h ▸ norm_add_le _ _
    _ = ‖(ψ y : ℂ) - 1‖ + ‖(ψ x : ℂ) - 1‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    _ ≤ ρ' * B.width ψ + ρ * B.width ψ := add_le_add (hy ψ hψ) (hx ψ hψ)
    _ = (ρ + ρ' : ℝ≥0) * B.width ψ := by push_cast; ring

/-- **The sum rule** for Bohr sets. -/
theorem chordSet_smul_add_chordSet_smul_subset (ρ ρ' : ℝ≥0) (B : BohrSet G) :
    (ρ • B).chordSet + (ρ' • B).chordSet ⊆ ((ρ + ρ') • B).chordSet := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact add_mem_chordSet_smul hx hy

/-! ### Bohr sets of constant width -/

open Classical in
/-- The Bohr set with frequencies the finite set `Γ` of continuous characters, all of
width `ρ`. -/
def ofFinset (Γ : Finset (AddChar G Circle)) (hΓ : ∀ ψ ∈ Γ, Continuous ψ) (ρ : ℝ≥0) :
    BohrSet G where
  ewidth ψ := if ψ ∈ Γ then ρ else ⊤
  finite_frequencies := Γ.finite_toSet.subset fun ψ hψ ↦ by
    by_contra h
    exact hψ (ite_eq_right h)
  continuous_of_ne_top ψ hψ := hΓ ψ <| by
    by_contra h
    exact hψ (ite_eq_right h)

section ofFinset

variable {Γ : Finset (AddChar G Circle)} {hΓ : ∀ ψ ∈ Γ, Continuous ψ}

open Classical in
theorem ewidth_ofFinset : (ofFinset Γ hΓ ρ).ewidth ψ = if ψ ∈ Γ then (ρ : ℝ≥0∞) else ⊤ :=
  (rfl)

@[simp]
theorem frequencies_ofFinset : (ofFinset Γ hΓ ρ).frequencies = Γ := by
  ext ψ
  simp [ewidth_ofFinset]

@[simp]
theorem rank_ofFinset : (ofFinset Γ hΓ ρ).rank = Γ.card := by
  rw [← card_frequencies, frequencies_ofFinset]

theorem width_ofFinset (hψ : ψ ∈ Γ) : (ofFinset Γ hΓ ρ).width ψ = ρ := by
  simp [width, ewidth_ofFinset, hψ]

@[simp]
theorem mem_chordSet_ofFinset :
    x ∈ (ofFinset Γ hΓ ρ).chordSet ↔ ∀ ψ ∈ Γ, ‖(ψ x : ℂ) - 1‖ ≤ ρ := by
  rw [mem_chordSet_iff_norm_le, frequencies_ofFinset]
  exact forall₂_congr fun ψ hψ ↦ by rw [width_ofFinset hψ]

/-- The Bohr set without frequencies is `⊤`, whatever the width. -/
@[simp]
theorem ofFinset_empty {h : ∀ ψ ∈ (∅ : Finset (AddChar G Circle)), Continuous ψ} :
    ofFinset ∅ h ρ = ⊤ := by
  rw [← rank_eq_zero_iff, rank_ofFinset, Finset.card_empty]

/-- Dilating a Bohr set of constant width scales the width. -/
@[simp]
theorem smul_ofFinset (ρ' : ℝ≥0) : ρ' • ofFinset Γ hΓ ρ = ofFinset Γ hΓ (ρ' * ρ) := by
  refine BohrSet.ext (funext fun ψ ↦ ?_)
  by_cases h : ψ ∈ Γ <;> simp [ewidth_smul, ewidth_ofFinset, h]

end ofFinset

end AddMonoid

section AddGroup

variable {G : Type*} [AddGroup G] [TopologicalSpace G] {B : BohrSet G} {x y : G}

/-- The chord set is symmetric. -/
@[simp]
theorem neg_mem_chordSet : -x ∈ B.chordSet ↔ x ∈ B.chordSet := by
  refine forall_congr' fun ψ ↦ ?_
  have h : ((ψ (-x) : Circle) : ℂ) - 1 = starRingEnd ℂ ((ψ x : ℂ) - 1) := by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, map_sub, map_one]
  rw [h, ← ofReal_norm, Complex.norm_conj, ofReal_norm]

/-- The chord set is symmetric, as a set. -/
@[simp]
theorem neg_chordSet (B : BohrSet G) : -B.chordSet = B.chordSet :=
  Set.ext fun _ ↦ neg_mem_chordSet

/-- Two points differ by a point of the chord set exactly when the values of every frequency at
them are within its width of each other. -/
theorem neg_add_mem_chordSet_iff :
    -y + x ∈ B.chordSet ↔ ∀ ψ ∈ B.frequencies, ‖(ψ x : ℂ) - ψ y‖ ≤ B.width ψ := by
  rw [mem_chordSet_iff_norm_le]
  refine forall₂_congr fun ψ _ ↦ ?_
  have h : (ψ x : ℂ) - ψ y = ψ y * (((ψ (-y + x) : Circle) : ℂ) - 1) := by
    rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  rw [h, norm_mul, Circle.norm_coe, one_mul]

end AddGroup

end BohrSet

end TauCeti
