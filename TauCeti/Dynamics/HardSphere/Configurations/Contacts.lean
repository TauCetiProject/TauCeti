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

namespace HardSphere

open Set

variable {X V : Type*} [PseudoMetricSpace X] {N : ℕ}

/-- The unordered contact pairs of a phase point at diameter `ε`. -/
def contactPairs (ε : ℝ) (Z : Fin N → X × V) : Set (Sym2 (Fin N)) :=
  {q | ∃ i j, i ≠ j ∧ s(i, j) = q ∧ dist (Z i).1 (Z j).1 = ε}

/-- Membership of a represented pair means distinct labels at separation exactly `ε`. -/
@[simp] theorem mk_mem_contactPairs {ε : ℝ} {Z : Fin N → X × V} {i j : Fin N} :
    s(i, j) ∈ contactPairs ε Z ↔ i ≠ j ∧ dist (Z i).1 (Z j).1 = ε := by
  constructor
  · rintro ⟨a, b, hab, hpair, hdist⟩
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, hdist⟩
    · exact ⟨hab.symm, (dist_comm _ _).trans hdist⟩
  · rintro ⟨hne, hdist⟩
    exact ⟨i, j, hne, rfl, hdist⟩

/-- A phase point has a contact matching when no particle belongs to two different contact pairs. -/
def IsContactMatching (ε : ℝ) (Z : Fin N → X × V) : Prop :=
  (contactPairs ε Z).Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q

/-- At weak separation, the absence of contacts is equivalent to strict separation. -/
theorem contactPairs_eq_empty_iff_mem_openHardCoreSet {ε : ℝ} {Z : Fin N → X × V}
    (hZ : Z ∈ hardCoreSet ε N) :
    contactPairs ε Z = ∅ ↔ Z ∈ openHardCoreSet ε N := by
  rw [mem_openHardCoreSet_iff]
  constructor
  · intro hempty i j hij
    refine lt_of_le_of_ne ((mem_hardCoreSet_iff.mp hZ) hij) fun he ↦ ?_
    have hmem := mk_mem_contactPairs.mpr ⟨hij, he.symm⟩
    rw [hempty] at hmem
    exact hmem
  · intro hstrict
    apply Set.eq_empty_of_forall_notMem
    rintro q ⟨i, j, hij, _, hdist⟩
    exact (ne_of_gt (hstrict hij)) hdist

/-- Relabelling a phase point transforms contact pairs by the inverse permutation. -/
theorem contactPairs_comp (ε : ℝ) (Z : Fin N → X × V) (e : Equiv.Perm (Fin N)) :
    contactPairs ε (Z ∘ e) = Sym2.map (e.symm : Fin N → Fin N) '' contactPairs ε Z := by
  ext q
  constructor
  · rintro ⟨i, j, hij, rfl, hdist⟩
    exact ⟨s(e i, e j), mk_mem_contactPairs.mpr ⟨e.injective.ne hij, hdist⟩,
      by simp⟩
  · rintro ⟨q, ⟨i, j, hij, rfl, hdist⟩, rfl⟩
    refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, by simp, ?_⟩
    simpa only [Function.comp_apply, e.apply_symm_apply] using hdist

/-- Translating all positions leaves the unordered contact pairs unchanged. -/
theorem contactPairs_translate {Y : Type*} [SeminormedAddCommGroup Y]
    (ε : ℝ) (Z : Fin N → Y × V) (a : Y) :
    contactPairs ε (fun i ↦ (a + (Z i).1, (Z i).2)) = contactPairs ε Z := by
  ext q
  simp only [contactPairs, mem_ofPred_eq, dist_eq_norm, add_sub_add_left_eq_sub]

/-- A configuration has no contact pairs exactly when no distinct positions are at contact. -/
theorem contactPairs_eq_empty_iff {ε : ℝ} {Z : Fin N → X × V} :
    contactPairs ε Z = ∅ ↔ ¬ ∃ i j, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε := by
  constructor
  · rintro h ⟨i, j, hij, hdist⟩
    have hmem := mk_mem_contactPairs.mpr ⟨hij, hdist⟩
    rw [h] at hmem
    exact hmem
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro q ⟨i, j, hij, _, hdist⟩
    exact h ⟨i, j, hij, hdist⟩

/-- A configuration with no contacts has a contact matching. -/
theorem isContactMatching_of_contactPairs_eq_empty {ε : ℝ} {Z : Fin N → X × V}
    (h : contactPairs ε Z = ∅) : IsContactMatching ε Z := by
  rw [IsContactMatching, h]
  exact Set.pairwise_empty _

end HardSphere
