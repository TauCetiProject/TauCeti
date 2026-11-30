/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.Dynamics.HardSphere.Configurations

/-!
# Contact pairs in hard-sphere phase space

Contact pairs record the distinct particle labels whose positions are exactly one diameter apart.
A contact matching has no two different contact pairs sharing a particle. The definitions apply
to arbitrary pseudometric positions and arbitrary velocity labels.
-/

public section

namespace TauCeti.HardSphere

open _root_.HardSphere MeasureTheory Set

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
theorem contact_partner_unique {ε : ℝ} {Z : Fin N → X × V}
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
theorem contactMatching_iff_partner_unique {ε : ℝ}
    {Z : Fin N → X × V} :
    IsContactMatching ε Z ↔ ∀ i j k : Fin N, s(i, j) ∈ contactPairs ε Z →
      s(i, k) ∈ contactPairs ε Z → j = k := by
  constructor
  · intro hm i j k
    exact contact_partner_unique hm
  · intro h
    apply (isContactMatching_iff ε Z).mpr
    intro p hp q hq hpq i hp_i hq_i
    obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hp_i
    obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp hq_i
    exact hpq (congrArg (fun l ↦ s(i, l)) (h i j k hp hq))

section Measurability

variable [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace V]

/-- The phases having a specified unordered contact pair form a measurable set. -/
theorem measurableSet_isContactPair (ε : ℝ) (i j : Fin N) :
    MeasurableSet {Z : Fin N → X × V | s(i, j) ∈ contactPairs ε Z} := by
  by_cases hne : i ≠ j
  · have hd : Measurable fun Z : Fin N → X × V ↦ dist (Z i).fst (Z j).fst :=
      ((measurable_pi_apply i).fst).dist (measurable_pi_apply j).fst
    simpa [mk_mem_contactPairs, hne] using measurableSet_eq_fun hd measurable_const
  · simp [mk_mem_contactPairs, hne]

/-- The phases whose contacts form a matching are measurable. -/
theorem measurableSet_isContactMatching (ε : ℝ) :
    MeasurableSet {Z : Fin N → X × V | IsContactMatching ε Z} := by
  have h (i j k : Fin N) : MeasurableSet {Z : Fin N → X × V |
      s(i, j) ∈ contactPairs ε Z → s(i, k) ∈ contactPairs ε Z → j = k} := by
    by_cases he : j = k
    · simp [he]
    · have hi := (measurableSet_isContactPair (X := X) (V := V) ε i j).inter
        (measurableSet_isContactPair (X := X) (V := V) ε i k)
      convert hi.compl using 1
      ext Z
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, he]
      tauto
  have hset : {Z : Fin N → X × V | IsContactMatching ε Z} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ k : Fin N, {Z | s(i, j) ∈ contactPairs ε Z →
        s(i, k) ∈ contactPairs ε Z → j = k} := by
    ext Z
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using
      (contactMatching_iff_partner_unique (Z := Z) (ε := ε))
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun k ↦ h i j k

end Measurability

end TauCeti.HardSphere
