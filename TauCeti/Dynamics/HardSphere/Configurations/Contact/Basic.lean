/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import TauCeti.Dynamics.HardSphere.Configurations

/-!
# Contact pairs in hard-sphere phase space

Contact pairs record the distinct particle labels whose positions are exactly one diameter apart.
A contact matching has no two different contact pairs sharing a particle; its partner function
is the involution sending each member of a contact pair to the other and fixing every unpaired
label. The definitions apply to arbitrary pseudometric positions and arbitrary velocity labels.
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
  | h i j =>
    have hinj : Function.Injective (Sym2.map (e.symm : Fin N → Fin N)) :=
      Sym2.map.injective e.symm.injective
    have he : Sym2.map (e.symm : Fin N → Fin N) s(e i, e j) = s(i, j) := by simp
    calc
      s(i, j) ∈ contactPairs ε (Z ∘ e) ↔ s(e i, e j) ∈ contactPairs ε Z := by
        simp only [mk_mem_contactPairs, Function.comp_apply, e.injective.ne_iff]
      _ ↔ s(i, j) ∈ Sym2.map (e.symm : Fin N → Fin N) '' contactPairs ε Z := by
        rw [← he, hinj.mem_set_image]

/-- A relabelled pair is in contact exactly when the corresponding original pair is. -/
theorem mk_mem_contactPairs_comp (ε : ℝ) (Z : Fin N → X × V) (e : Equiv.Perm (Fin N))
    {i j : Fin N} :
    s(i, j) ∈ contactPairs ε (Z ∘ e) ↔ s(e i, e j) ∈ contactPairs ε Z := by
  have he : Sym2.map (e.symm : Fin N → Fin N) s(e i, e j) = s(i, j) := by simp
  rw [contactPairs_comp, ← he, (Sym2.map.injective e.symm.injective).mem_set_image]

/-- Contact pairs depend only on positions: phase points with the same positions, even with
different velocity types, have the same contact pairs. -/
theorem contactPairs_congr_fst {V' : Type*} {ε : ℝ} {Z : Fin N → X × V} {Z' : Fin N → X × V'}
    (h : ∀ i, (Z' i).1 = (Z i).1) : contactPairs ε Z' = contactPairs ε Z := by
  ext q
  induction q using Sym2.ind with
  | h i j => simp only [mk_mem_contactPairs, h]

/-- The contact-matching condition depends only on positions. -/
theorem isContactMatching_congr_fst {V' : Type*} {ε : ℝ} {Z : Fin N → X × V}
    {Z' : Fin N → X × V'} (h : ∀ i, (Z' i).1 = (Z i).1) :
    IsContactMatching ε Z' ↔ IsContactMatching ε Z := by
  rw [isContactMatching_iff, isContactMatching_iff, contactPairs_congr_fst h]

/-- Negating velocities leaves the contact pairs unchanged. -/
@[simp]
theorem contactPairs_negateVelocities [Neg V] (ε : ℝ) (Z : Fin N → X × V) :
    contactPairs ε (negateVelocities Z) = contactPairs ε Z :=
  contactPairs_congr_fst (negateVelocities_fst Z)

/-- Negating velocities preserves and reflects the contact-matching condition. -/
@[simp]
theorem isContactMatching_negateVelocities [Neg V] (ε : ℝ) (Z : Fin N → X × V) :
    IsContactMatching ε (negateVelocities Z) ↔ IsContactMatching ε Z :=
  isContactMatching_congr_fst (negateVelocities_fst Z)

/-- Translating all positions leaves the unordered contact pairs unchanged. -/
theorem contactPairs_translate {Y : Type*} [SeminormedAddCommGroup Y]
    (ε : ℝ) (Z : Fin N → Y × V) (a : Y) :
    contactPairs ε (fun i ↦ (a + (Z i).1, (Z i).2)) = contactPairs ε Z := by
  ext q
  induction q using Sym2.ind with
  | h i j => simp only [mk_mem_contactPairs, dist_eq_norm, add_sub_add_left_eq_sub]

/-- A configuration with no contacts has a contact matching. -/
theorem isContactMatching_of_contactPairs_eq_empty {ε : ℝ} {Z : Fin N → X × V}
    (h : contactPairs ε Z = ∅) : IsContactMatching ε Z := by
  rw [IsContactMatching, h]
  exact Set.pairwise_empty _

/-- A particle in a contact matching has at most one partner. -/
theorem IsContactMatching.partner_unique {ε : ℝ} {Z : Fin N → X × V}
    (hm : IsContactMatching ε Z) {i j k : Fin N}
    (hj : s(i, j) ∈ contactPairs ε Z) (hk : s(i, k) ∈ contactPairs ε Z) : j = k := by
  have hp : (s(i, j) : Sym2 (Fin N)) = s(i, k) := by
    by_contra h
    have hm' := (isContactMatching_iff ε Z).mp hm
    exact hm' hj hk h i (by simp) (by simp)
  rcases Sym2.eq_iff.mp hp with ⟨_, h⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact h₂.trans h₁

/-- Contact matching is equivalent to uniqueness of each particle's contact partner. -/
theorem isContactMatching_iff_partner_unique {ε : ℝ}
    {Z : Fin N → X × V} :
    IsContactMatching ε Z ↔ ∀ i j k : Fin N, s(i, j) ∈ contactPairs ε Z →
      s(i, k) ∈ contactPairs ε Z → j = k := by
  constructor
  · intro hm i j k
    exact hm.partner_unique
  · intro h
    apply (isContactMatching_iff ε Z).mpr
    intro p hp q hq hpq i hp_i hq_i
    obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hp_i
    obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp hq_i
    exact hpq (congrArg (fun l ↦ s(i, l)) (h i j k hp hq))

/-- Relabelling preserves and reflects the contact-matching condition. -/
@[simp]
theorem isContactMatching_comp (ε : ℝ) (Z : Fin N → X × V) (e : Equiv.Perm (Fin N)) :
    IsContactMatching ε (Z ∘ e) ↔ IsContactMatching ε Z := by
  rw [isContactMatching_iff_partner_unique, isContactMatching_iff_partner_unique]
  constructor
  · intro h i j k hj hk
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨k, rfl⟩ := e.surjective k
    exact congrArg e (h i j k ((mk_mem_contactPairs_comp ε Z e).2 hj)
      ((mk_mem_contactPairs_comp ε Z e).2 hk))
  · intro h i j k hj hk
    exact e.injective (h _ _ _ ((mk_mem_contactPairs_comp ε Z e).1 hj)
      ((mk_mem_contactPairs_comp ε Z e).1 hk))

/-- The partner function of a contact matching: each label in a contact pair goes to the other
member of its pair, and every other label is fixed. Every label is fixed when the contacts do not
form a matching. -/
noncomputable def contactPartner (ε : ℝ) (Z : Fin N → X × V) (i : Fin N) : Fin N := by
  classical
  exact if h : IsContactMatching ε Z ∧ ∃ j, s(i, j) ∈ contactPairs ε Z then h.2.choose else i

/-- In a contact matching, the partner of a label in a contact pair is the other member. -/
theorem contactPartner_eq_of_mem {ε : ℝ} {Z : Fin N → X × V} (hm : IsContactMatching ε Z)
    {i j : Fin N} (hj : s(i, j) ∈ contactPairs ε Z) : contactPartner ε Z i = j := by
  have h : IsContactMatching ε Z ∧ ∃ j, s(i, j) ∈ contactPairs ε Z := ⟨hm, j, hj⟩
  rw [contactPartner, dite_eq_left h]
  exact hm.partner_unique h.2.choose_spec hj

/-- A label in no contact pair is its own partner. -/
theorem contactPartner_eq_self_of_forall_notMem {ε : ℝ} {Z : Fin N → X × V} {i : Fin N}
    (hi : ∀ j, s(i, j) ∉ contactPairs ε Z) : contactPartner ε Z i = i := by
  rw [contactPartner, dite_eq_right fun h ↦ hi _ h.2.choose_spec]

/-- Without a contact matching, every label is its own partner. -/
theorem contactPartner_eq_self_of_not_isContactMatching {ε : ℝ} {Z : Fin N → X × V}
    (hm : ¬ IsContactMatching ε Z) (i : Fin N) : contactPartner ε Z i = i := by
  rw [contactPartner, dite_eq_right fun h ↦ hm h.1]

/-- A label that is not its own partner forms a contact pair with it. -/
theorem mk_mem_contactPairs_contactPartner {ε : ℝ} {Z : Fin N → X × V} {i : Fin N}
    (hi : contactPartner ε Z i ≠ i) : s(i, contactPartner ε Z i) ∈ contactPairs ε Z := by
  by_cases hm : IsContactMatching ε Z
  · by_cases h : ∃ j, s(i, j) ∈ contactPairs ε Z
    · obtain ⟨j, hj⟩ := h
      rwa [contactPartner_eq_of_mem hm hj]
    · exact absurd (contactPartner_eq_self_of_forall_notMem fun j hj ↦ h ⟨j, hj⟩) hi
  · exact absurd (contactPartner_eq_self_of_not_isContactMatching hm i) hi

/-- The contact partner function is an involution. -/
theorem contactPartner_involutive (ε : ℝ) (Z : Fin N → X × V) :
    Function.Involutive (contactPartner ε Z) := by
  intro i
  by_cases hi : contactPartner ε Z i = i
  · rw [hi, hi]
  have hm : IsContactMatching ε Z :=
    by_contra fun hm ↦ hi (contactPartner_eq_self_of_not_isContactMatching hm i)
  have hj := mk_mem_contactPairs_contactPartner hi
  exact contactPartner_eq_of_mem hm (by rwa [Sym2.eq_swap])

/-- The contact partner function depends only on the contact pairs. -/
theorem contactPartner_congr {V' : Type*} {ε : ℝ} {Z : Fin N → X × V} {Z' : Fin N → X × V'}
    (h : contactPairs ε Z' = contactPairs ε Z) : contactPartner ε Z' = contactPartner ε Z := by
  have hm : IsContactMatching ε Z' ↔ IsContactMatching ε Z := by
    rw [isContactMatching_iff, isContactMatching_iff, h]
  funext i
  by_cases hmZ : IsContactMatching ε Z
  · by_cases hi : ∃ j, s(i, j) ∈ contactPairs ε Z
    · obtain ⟨j, hj⟩ := hi
      rw [contactPartner_eq_of_mem hmZ hj, contactPartner_eq_of_mem (hm.2 hmZ) (h ▸ hj)]
    · rw [contactPartner_eq_self_of_forall_notMem fun j hj ↦ hi ⟨j, hj⟩,
        contactPartner_eq_self_of_forall_notMem fun j hj ↦ hi ⟨j, h ▸ hj⟩]
  · rw [contactPartner_eq_self_of_not_isContactMatching hmZ,
      contactPartner_eq_self_of_not_isContactMatching fun h' ↦ hmZ (hm.1 h')]

/-- The contact partner function depends only on positions. -/
theorem contactPartner_congr_fst {V' : Type*} {ε : ℝ} {Z : Fin N → X × V}
    {Z' : Fin N → X × V'} (h : ∀ i, (Z' i).1 = (Z i).1) :
    contactPartner ε Z' = contactPartner ε Z :=
  contactPartner_congr (contactPairs_congr_fst h)

/-- Relabelling a phase point conjugates its contact partner function. -/
theorem contactPartner_comp (ε : ℝ) (Z : Fin N → X × V) (e : Equiv.Perm (Fin N)) :
    contactPartner ε (Z ∘ e) = e.symm ∘ contactPartner ε Z ∘ e := by
  funext i
  simp only [Function.comp_apply]
  by_cases hm : IsContactMatching ε Z
  · by_cases h : ∃ j, s(i, j) ∈ contactPairs ε (Z ∘ e)
    · obtain ⟨j, hj⟩ := h
      rw [contactPartner_eq_of_mem ((isContactMatching_comp ε Z e).2 hm) hj,
        contactPartner_eq_of_mem hm ((mk_mem_contactPairs_comp ε Z e).1 hj),
        Equiv.symm_apply_apply]
    · rw [contactPartner_eq_self_of_forall_notMem fun j hj ↦ h ⟨j, hj⟩,
        contactPartner_eq_self_of_forall_notMem fun j hj ↦ ?_, Equiv.symm_apply_apply]
      obtain ⟨k, rfl⟩ := e.surjective j
      exact h ⟨k, (mk_mem_contactPairs_comp ε Z e).2 hj⟩
  · rw [contactPartner_eq_self_of_not_isContactMatching
      (fun h ↦ hm ((isContactMatching_comp ε Z e).1 h)),
      contactPartner_eq_self_of_not_isContactMatching hm, Equiv.symm_apply_apply]

end TauCeti.HardSphere
