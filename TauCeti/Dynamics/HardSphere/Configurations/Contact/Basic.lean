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
A contact matching has no two different contact pairs sharing a particle. The definitions apply
to arbitrary pseudometric positions and arbitrary velocity labels.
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

/-- Contact pairs depend only on the positions. -/
theorem contactPairs_congr {ε : ℝ} {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    contactPairs ε Z = contactPairs ε Z' := by
  ext q
  induction q using Sym2.ind with
  | h i j => simp only [mk_mem_contactPairs, h]

/-- Being a contact matching depends only on the positions. -/
theorem isContactMatching_congr {ε : ℝ} {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    IsContactMatching ε Z ↔ IsContactMatching ε Z' := by
  rw [isContactMatching_iff, isContactMatching_iff, contactPairs_congr h]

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

end TauCeti.HardSphere
