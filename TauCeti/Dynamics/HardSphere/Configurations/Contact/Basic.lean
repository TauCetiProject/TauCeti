/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import TauCeti.Data.Sym.Sym2
public import TauCeti.Dynamics.HardSphere.Configurations
import TauCeti.Data.Fin.Basic

/-!
# Contact pairs in hard-sphere phase space

Contact pairs record the distinct particle labels whose positions are exactly one diameter apart.
A contact matching has no two different contact pairs sharing a particle. The definitions apply
to arbitrary pseudometric positions and arbitrary velocity labels.

Particles added without contacts (`Fin.append Z Z'`) change neither the contact pairs nor whether
these form a matching (`TauCeti.HardSphere.contactPairs_append`,
`TauCeti.HardSphere.isContactMatching_append_iff`).

The contact partner of a particle `i` (`TauCeti.HardSphere.contactPartner`) is a particle at
contact with `i`, or `i` itself when there is none. For a contact matching it is the unique
particle at contact with `i`, and the partner function is an involution
(`TauCeti.HardSphere.contactPartner_involutive`).
-/

public section

namespace TauCeti.HardSphere

open _root_.HardSphere Set

variable {X V : Type*} [PseudoMetricSpace X] {N : ℕ}

/-- The unordered contact pairs of a phase point at diameter `ε`. -/
def contactPairs (ε : ℝ) (Z : Fin N → X × V) : Set (Sym2 (Fin N)) :=
  Sym2.fromRel (r := fun i j ↦ i ≠ j ∧ dist (Z i).1 (Z j).1 = ε)
    ⟨fun _ _ h ↦ ⟨h.1.symm, (dist_comm _ _).trans h.2⟩⟩

/-- Membership of a represented pair means distinct labels at separation exactly `ε`. -/
@[simp] theorem mk_mem_contactPairs {ε : ℝ} {Z : Fin N → X × V} {i j : Fin N} :
    s(i, j) ∈ contactPairs ε Z ↔ i ≠ j ∧ dist (Z i).1 (Z j).1 = ε :=
  Sym2.fromRel_prop

/-- A phase point has a contact matching when no particle belongs to two different contact pairs. -/
def IsContactMatching (ε : ℝ) (Z : Fin N → X × V) : Prop :=
  (contactPairs ε Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q

/-- A contact matching has no common label in two distinct unordered contacts. -/
theorem isContactMatching_iff (ε : ℝ) (Z : Fin N → X × V) :
    IsContactMatching ε Z ↔ (contactPairs ε Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q :=
  Iff.rfl

/-- A configuration has no contact pairs exactly when no distinct positions are at contact. -/
theorem contactPairs_eq_empty_iff {ε : ℝ} {Z : Fin N → X × V} :
    contactPairs ε Z = ∅ ↔ ¬ ∃ i j, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε := by
  simp only [contactPairs, Sym2.fromRel_bot_iff, funext_iff, Pi.bot_apply, Prop.bot_eq_false,
    eq_iff_iff, iff_false, not_exists]

/-- At weak separation, the absence of contacts is equivalent to strict separation. -/
theorem contactPairs_eq_empty_iff_mem_openHardCoreSet {ε : ℝ} {Z : Fin N → X × V}
    (hZ : Z ∈ hardCoreSet ε N) :
    contactPairs ε Z = ∅ ↔ Z ∈ openHardCoreSet ε N := by
  rw [contactPairs_eq_empty_iff, mem_openHardCoreSet_iff]
  constructor
  · intro hempty i j hij
    exact lt_of_le_of_ne ((mem_hardCoreSet_iff.mp hZ) hij) fun he ↦ hempty ⟨i, j, hij, he.symm⟩
  · rintro hstrict ⟨i, j, hij, hdist⟩
    exact (ne_of_gt (hstrict hij)) hdist

/-- Relabelling a phase point transforms contact pairs by the inverse permutation. -/
theorem contactPairs_comp (ε : ℝ) (Z : Fin N → X × V) (e : Equiv.Perm (Fin N)) :
    contactPairs ε (Z ∘ e) = Sym2.map (e.symm : Fin N → Fin N) '' contactPairs ε Z := by
  ext q
  induction q using Sym2.ind with
  | mk i j =>
    have hinj : Function.Injective (Sym2.map (e.symm : Fin N → Fin N)) :=
      Sym2.map.injective e.symm.injective
    have he : Sym2.map (e.symm : Fin N → Fin N) s(e i, e j) = s(i, j) := by simp
    calc
      s(i, j) ∈ contactPairs ε (Z ∘ e) ↔ s(e i, e j) ∈ contactPairs ε Z := by
        simp only [mk_mem_contactPairs, Function.comp_apply, e.injective.ne_iff]
      _ ↔ s(i, j) ∈ Sym2.map (e.symm : Fin N → Fin N) '' contactPairs ε Z := by
        rw [← he, hinj.mem_set_image]

/-- Contact pairs depend only on the positions. -/
theorem contactPairs_congr {ε : ℝ} {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    contactPairs ε Z = contactPairs ε Z' := by
  ext q
  induction q using Sym2.ind with
  | mk i j => simp only [mk_mem_contactPairs, h]

/-- Being a contact matching depends only on the positions. -/
theorem isContactMatching_congr {ε : ℝ} {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    IsContactMatching ε Z ↔ IsContactMatching ε Z' := by
  rw [isContactMatching_iff, isContactMatching_iff, contactPairs_congr h]

/-- Changing the sign of the velocities keeps the contact pairs. -/
@[simp]
theorem contactPairs_negVelocities [Neg V] (ε : ℝ) (Z : Fin N → X × V) :
    contactPairs ε (negVelocities Z) = contactPairs ε Z :=
  contactPairs_congr fun i ↦ by rw [negVelocities_apply]

/-- Changing the sign of the velocities keeps contact matchings. -/
@[simp]
theorem isContactMatching_negVelocities [Neg V] {ε : ℝ} (Z : Fin N → X × V) :
    IsContactMatching ε (negVelocities Z) ↔ IsContactMatching ε Z :=
  isContactMatching_congr fun i ↦ by rw [negVelocities_apply]

/-- Relabelling preserves contact matchings. -/
theorem IsContactMatching.comp {ε : ℝ} {Z : Fin N → X × V} (hM : IsContactMatching ε Z)
    (e : Equiv.Perm (Fin N)) : IsContactMatching ε (Z ∘ e) := by
  rw [isContactMatching_iff, contactPairs_comp]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq a ha haq
  have hne : p ≠ q := fun h ↦ hpq (h ▸ rfl)
  obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 ha
  obtain ⟨c, hc, hcb⟩ := Sym2.mem_map.1 haq
  rw [e.symm.injective hcb] at hc
  exact (isContactMatching_iff ε Z).1 hM hp hq hne b hb hc

/-- A pair of particles from the first block contains no particle of the second block. -/
theorem natAdd_notMem_of_mem_image {s m : ℕ} {S : Set (Sym2 (Fin s))} {p : Sym2 (Fin (s + m))}
    (hp : p ∈ Sym2.map (Fin.castAdd m) '' S) {k : Fin m} : Fin.natAdd s k ∉ p := by
  obtain ⟨q, -, rfl⟩ := hp
  rw [Sym2.mem_map]
  rintro ⟨i, -, hi⟩
  exact Fin.castAdd_ne_natAdd i k hi

/-- Two given particles are at contact in a larger configuration exactly when they are at contact
among the given ones. -/
theorem mk_castAdd_mem_contactPairs_append {ε : ℝ} {s m : ℕ} {Z : Fin s → X × V}
    {Z' : Fin m → X × V} {i j : Fin s} :
    s(Fin.castAdd m i, Fin.castAdd m j) ∈ contactPairs ε (Fin.append Z Z') ↔
      s(i, j) ∈ contactPairs ε Z := by
  simp

/-- When no added particle is at contact with another particle, the contact pairs are those of the
given particles. -/
theorem contactPairs_append {ε : ℝ} {s m : ℕ} {Z : Fin s → X × V} {Z' : Fin m → X × V}
    (h : ∀ i k, dist (Z i).1 (Z' k).1 ≠ ε) (h' : ∀ k l, k ≠ l → dist (Z' k).1 (Z' l).1 ≠ ε) :
    contactPairs ε (Fin.append Z Z') = Sym2.map (Fin.castAdd m) '' contactPairs ε Z := by
  ext p
  induction p using Sym2.ind with
  | mk a b =>
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) a <;>
      refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) b
    · rw [mk_castAdd_mem_contactPairs_append, ← Sym2.map_mk,
        (Sym2.map.injective (Fin.castAdd_injective s m)).mem_set_image]
    · exact iff_of_false (by simpa using h i l)
        fun hq ↦ natAdd_notMem_of_mem_image hq (Sym2.mem_mk_right _ _)
    · exact iff_of_false (by simpa [dist_comm] using h j k)
        fun hq ↦ natAdd_notMem_of_mem_image hq (Sym2.mem_mk_left _ _)
    · exact iff_of_false (by simpa using fun hkl ↦ h' k l hkl)
        fun hq ↦ natAdd_notMem_of_mem_image hq (Sym2.mem_mk_left _ _)

/-- If the contact pairs are those of the given particles, then they form a matching exactly when
those of the given particles do. -/
theorem isContactMatching_append_iff {ε : ℝ} {s m : ℕ} {Z : Fin s → X × V} {Z' : Fin m → X × V}
    (h : contactPairs ε (Fin.append Z Z') = Sym2.map (Fin.castAdd m) '' contactPairs ε Z) :
    IsContactMatching ε (Fin.append Z Z') ↔ IsContactMatching ε Z := by
  have hinj := Fin.castAdd_injective s m
  rw [isContactMatching_iff, isContactMatching_iff, h,
    (Sym2.map.injective hinj).injOn.pairwise_image]
  refine ⟨fun H p hp q hq hpq i hi hi' ↦ ?_, fun H p hp q hq hpq a ha ha' ↦ ?_⟩
  · exact H hp hq hpq _ (Sym2.mem_map.2 ⟨i, hi, rfl⟩) (Sym2.mem_map.2 ⟨i, hi', rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨j, hj, hij⟩ := Sym2.mem_map.1 ha'
    exact H hp hq hpq i hi (hinj hij ▸ hj)

/-- A common translation of the positions keeps the contact pairs. -/
@[simp]
theorem contactPairs_translatePositions {Y : Type*} [SeminormedAddCommGroup Y] (ε : ℝ) (y : Y)
    (Z : Fin N → Y × V) : contactPairs ε (translatePositions y Z) = contactPairs ε Z := by
  ext q
  induction q using Sym2.ind with
  | mk i j => simp only [mk_mem_contactPairs, translatePositions_apply, dist_eq_norm,
      add_sub_add_right_eq_sub]

/-- A common translation of the positions keeps contact matchings. -/
@[simp]
theorem isContactMatching_translatePositions {Y : Type*} [SeminormedAddCommGroup Y] {ε : ℝ}
    (y : Y) (Z : Fin N → Y × V) :
    IsContactMatching ε (translatePositions y Z) ↔ IsContactMatching ε Z := by
  rw [isContactMatching_iff, isContactMatching_iff, contactPairs_translatePositions]

/-- A common boost of the velocities keeps the contact pairs. -/
@[simp]
theorem contactPairs_boostVelocities [Add V] (ε : ℝ) (c : V) (Z : Fin N → X × V) :
    contactPairs ε (boostVelocities c Z) = contactPairs ε Z :=
  contactPairs_congr fun i ↦ by rw [boostVelocities_apply]

/-- A common boost of the velocities keeps contact matchings. -/
@[simp]
theorem isContactMatching_boostVelocities [Add V] {ε : ℝ} (c : V) (Z : Fin N → X × V) :
    IsContactMatching ε (boostVelocities c Z) ↔ IsContactMatching ε Z :=
  isContactMatching_congr fun i ↦ by rw [boostVelocities_apply]

/-- A configuration with at most one contact pair has a contact matching. -/
theorem isContactMatching_of_subsingleton {ε : ℝ} {Z : Fin N → X × V}
    (h : (contactPairs ε Z).Subsingleton) : IsContactMatching ε Z :=
  h.pairwise _

/-! ### Contact partners -/

/-- The **contact partner** of `i`: a particle at contact with `i`, or `i` itself if there is
none. When the contact pairs form a matching it is the unique particle at contact with `i`. -/
noncomputable def contactPartner (ε : ℝ) (Z : Fin N → X × V) : Fin N → Fin N :=
  (contactPairs ε Z).pairPartner

/-- A particle with a contact is at contact with its partner. -/
theorem mk_contactPartner_mem_contactPairs {ε : ℝ} {Z : Fin N → X × V} {i : Fin N}
    (h : ∃ j, s(i, j) ∈ contactPairs ε Z) : s(i, contactPartner ε Z i) ∈ contactPairs ε Z :=
  Set.mk_pairPartner_mem h

/-- A particle without contacts is its own partner. -/
theorem contactPartner_of_not_exists {ε : ℝ} {Z : Fin N → X × V} {i : Fin N}
    (h : ¬ ∃ j, s(i, j) ∈ contactPairs ε Z) : contactPartner ε Z i = i :=
  Set.pairPartner_of_not_exists h

/-- A particle different from its partner is at contact with it. -/
theorem mk_contactPartner_mem_contactPairs_of_ne {ε : ℝ} {Z : Fin N → X × V} {i : Fin N}
    (h : contactPartner ε Z i ≠ i) : s(i, contactPartner ε Z i) ∈ contactPairs ε Z := by
  by_contra h'
  exact h (contactPartner_of_not_exists fun hex ↦ h' (mk_contactPartner_mem_contactPairs hex))

/-- For a contact matching, the partner of `i` is the particle at contact with `i`. -/
theorem contactPartner_eq_of_mem {ε : ℝ} {Z : Fin N → X × V} (hM : IsContactMatching ε Z)
    {i j : Fin N} (h : s(i, j) ∈ contactPairs ε Z) : contactPartner ε Z i = j := by
  have hk := mk_contactPartner_mem_contactPairs ⟨j, h⟩
  by_contra hne
  have hpq : s(i, contactPartner ε Z i) ≠ s(i, j) := fun he ↦ hne (Sym2.congr_right.1 he)
  exact (isContactMatching_iff ε Z).1 hM hk h hpq i (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)

/-- For a contact matching, the partner function is an involution. -/
theorem contactPartner_involutive {ε : ℝ} {Z : Fin N → X × V} (hM : IsContactMatching ε Z) :
    Function.Involutive (contactPartner ε Z) := by
  intro i
  by_cases h : ∃ j, s(i, j) ∈ contactPairs ε Z
  · have hk := mk_contactPartner_mem_contactPairs h
    exact contactPartner_eq_of_mem hM (Sym2.eq_swap ▸ hk)
  · rw [contactPartner_of_not_exists h, contactPartner_of_not_exists h]

/-- Without contacts every particle is its own partner. -/
theorem contactPartner_of_contactPairs_eq_empty {ε : ℝ} {Z : Fin N → X × V}
    (h : contactPairs ε Z = ∅) (i : Fin N) : contactPartner ε Z i = i :=
  contactPartner_of_not_exists fun ⟨j, hj⟩ ↦ by simp [h] at hj

/-- The contact partner depends only on the contact pairs. -/
theorem contactPartner_eq_of_contactPairs_eq {ε : ℝ} {Z Z' : Fin N → X × V}
    (h : contactPairs ε Z = contactPairs ε Z') : contactPartner ε Z = contactPartner ε Z' := by
  rw [contactPartner, contactPartner, h]

/-- The contact partner depends only on the positions. -/
theorem contactPartner_congr {ε : ℝ} {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    contactPartner ε Z = contactPartner ε Z' :=
  contactPartner_eq_of_contactPairs_eq (contactPairs_congr h)

/-- For a contact matching, relabelling by `e` conjugates the partner function by `e`. -/
theorem contactPartner_comp {ε : ℝ} {Z : Fin N → X × V} (hM : IsContactMatching ε Z)
    (e : Equiv.Perm (Fin N)) (i : Fin N) :
    contactPartner ε (Z ∘ e) i = e.symm (contactPartner ε Z (e i)) := by
  by_cases h : ∃ j, s(e i, j) ∈ contactPairs ε Z
  · refine contactPartner_eq_of_mem (hM.comp e) ?_
    have hk := mk_mem_contactPairs.1 (mk_contactPartner_mem_contactPairs h)
    rw [mk_mem_contactPairs]
    refine ⟨fun hi ↦ hk.1 ?_, by simpa using hk.2⟩
    have := congrArg e hi
    rwa [Equiv.apply_symm_apply] at this
  · rw [contactPartner_of_not_exists h, Equiv.symm_apply_apply]
    refine contactPartner_of_not_exists fun ⟨j, hj⟩ ↦ h ⟨e j, ?_⟩
    simpa [mk_mem_contactPairs, e.injective.ne_iff] using hj

end TauCeti.HardSphere
