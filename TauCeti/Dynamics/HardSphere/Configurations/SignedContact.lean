/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Basic
public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Normal
public import TauCeti.Dynamics.HardSphere.Configurations.CollisionNull

/-!
# Signed single-contact pieces

A signed single-contact piece consists of weakly separated phase points with exactly the indicated
unordered contact and a strict sign for normal relative velocity. This convention is from
Bodineau, Gallagher, Saint-Raymond and Simonella, *Statistical dynamics of a hard sphere gas:
fluctuating Boltzmann equation and large deviations* (2023), §1.1.
-/

public section

namespace TauCeti.HardSphere

open _root_.HardSphere MeasureTheory Metric Set

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
    [BorelSpace X] [FlatPositionSpace d X]

/-- The signed normal velocity of a labelled pair. At positive contact below the injectivity
radius, its positive sign means that the relative velocity points away from contact. -/
noncomputable def normalVelocity (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i j : Fin N) : ℝ :=
  inner ℝ ((Z i).2 - (Z j).2) (contactNormal d ε (Z i).1 (Z j).1)

/-- The normal velocity is the inner product of relative velocity with the contact normal. -/
theorem normalVelocity_def (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    normalVelocity d ε Z i j =
      inner ℝ ((Z i).2 - (Z j).2) (contactNormal d ε (Z i).1 (Z j).1) := (rfl)

/-- In Euclidean space the normal velocity is the inner product of the relative position and the
relative velocity, divided by the diameter. -/
theorem normalVelocity_euclidean (ε : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    normalVelocity d ε Z i j = ε⁻¹ * inner ℝ ((Z i).1 - (Z j).1) ((Z i).2 - (Z j).2) := by
  rw [normalVelocity_def, contactNormal_euclidean, real_inner_smul_right, real_inner_comm]

/-- Normal relative velocity is unchanged by exchanging the two labels. -/
theorem normalVelocity_swap (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    normalVelocity d ε Z j i = normalVelocity d ε Z i j := by
  rw [normalVelocity, contactNormal_swap, ← neg_sub (Z i).2 (Z j).2, inner_neg_left,
    inner_neg_right, neg_neg, normalVelocity]

/-- Negating every velocity negates the normal relative velocity. -/
@[simp]
theorem normalVelocity_negVelocities (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : normalVelocity d ε (negVelocities Z) i j = -normalVelocity d ε Z i j := by
  rw [normalVelocity_def, normalVelocity_def, negVelocities_apply, negVelocities_apply, neg_sub_neg,
    ← neg_sub, inner_neg_left]

/-- Relabelling the particles relabels the normal relative velocities. -/
theorem normalVelocity_comp {M : ℕ} (ε : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Fin M → Fin N) (i j : Fin M) :
    normalVelocity d ε (Z ∘ e) i j = normalVelocity d ε Z (e i) (e j) := by
  simp only [normalVelocity_def, Function.comp_apply]

/-- Phase points with only the prescribed contact and with normal relative velocity of the
prescribed strict sign. Use `sign = 1` for separating contact and `sign = -1` for approaching. -/
def signedContact (d : ℕ) [FlatPositionSpace d X] (ε sign : ℝ) (i j : Fin N) :
    Set (Fin N → X × EuclideanSpace ℝ (Fin d)) :=
  {Z | Z ∈ hardCoreSet ε N ∧ contactPairs ε Z = {s(i, j)} ∧ 0 < sign * normalVelocity d ε Z i j}

/-- Membership requires weak separation, a unique unordered contact, and the stated sign. -/
@[simp] theorem mem_signedContact_iff {ε sign : ℝ} {i j : Fin N}
    {Z : Fin N → X × EuclideanSpace ℝ (Fin d)} :
    Z ∈ signedContact (X := X) d ε sign i j ↔
      Z ∈ hardCoreSet ε N ∧ contactPairs ε Z = {s(i, j)} ∧
        0 < sign * normalVelocity d ε Z i j :=
  Iff.rfl

/-- A phase point with the positions of a point of `∂^s(i, j)` lies in `∂^{s'}(i, j)` once its
normal relative velocity has the sign `s'`. -/
theorem mem_signedContact_of_fst_eq {ε sign sign' : ℝ} {i j : Fin N}
    {Z Z' : Fin N → X × EuclideanSpace ℝ (Fin d)} (h : ∀ k, (Z k).1 = (Z' k).1)
    (hZ : Z ∈ signedContact (X := X) d ε sign i j) (hv : 0 < sign' * normalVelocity d ε Z' i j) :
    Z' ∈ signedContact (X := X) d ε sign' i j := by
  obtain ⟨hcore, hpairs, -⟩ := mem_signedContact_iff.1 hZ
  refine mem_signedContact_iff.2 ⟨?_, ?_, hv⟩
  · simpa [mem_hardCoreSet_iff, h] using hcore
  · rw [← contactPairs_congr h, hpairs]

/-- The sign and the piece are independent of how the unordered pair is presented. -/
theorem signedContact_swap (ε sign : ℝ) (i j : Fin N) :
    signedContact (X := X) d ε sign j i = signedContact (X := X) d ε sign i j := by
  ext Z
  rw [mem_signedContact_iff, mem_signedContact_iff, normalVelocity_swap, Sym2.eq_swap]

/-- Pieces for different unordered pairs are disjoint regardless of their signs. -/
theorem disjoint_signedContact_of_ne_pair (ε a b : ℝ) {i j k l : Fin N}
    (h : s(i, j) ≠ s(k, l)) :
    Disjoint (signedContact (X := X) d ε a i j) (signedContact (X := X) d ε b k l) := by
  refine Set.disjoint_left.mpr fun Z hi hj ↦ h ?_
  have he := (mem_signedContact_iff.mp hi).2.1.symm.trans (mem_signedContact_iff.mp hj).2.1
  exact Set.singleton_injective he

/-- Opposite signs give disjoint pieces for the same pair. -/
theorem disjoint_signedContact_neg (ε sign : ℝ) (i j : Fin N) :
    Disjoint (signedContact (X := X) d ε sign i j) (signedContact (X := X) d ε (-sign) i j) := by
  refine Set.disjoint_left.mpr fun Z hi hj ↦ ?_
  have hp := (mem_signedContact_iff.mp hi).2.2
  have hn := (mem_signedContact_iff.mp hj).2.2
  rw [neg_mul] at hn
  exact (not_lt_of_ge (neg_nonpos.mpr hp.le)) hn

/-- A strict configuration belongs to no signed contact piece. -/
theorem disjoint_signedContact_openHardCoreSet (ε sign : ℝ) (i j : Fin N) :
    Disjoint (signedContact (X := X) d ε sign i j) (openHardCoreSet ε N) := by
  refine Set.disjoint_left.mpr fun Z hz hopen ↦ ?_
  obtain ⟨hweak, hsingle, _⟩ := mem_signedContact_iff.mp hz
  have he := (contactPairs_eq_empty_iff_mem_openHardCoreSet hweak).mpr hopen
  have hmem : s(i, j) ∈ contactPairs ε Z := hsingle ▸ Set.mem_singleton _
  rw [he] at hmem
  exact hmem

/-- Relabelling a phase point relabels both indices of its signed contact piece. -/
theorem comp_mem_signedContact_iff (ε sign : ℝ) (Z : Fin N → X × EuclideanSpace ℝ (Fin d))
    (e : Equiv.Perm (Fin N)) (i j : Fin N) :
    Z ∘ e ∈ signedContact (X := X) d ε sign i j ↔
      Z ∈ signedContact (X := X) d ε sign (e i) (e j) := by
  rw [mem_signedContact_iff, mem_signedContact_iff, comp_mem_hardCoreSet_iff, contactPairs_comp]
  have hi : Function.Injective (Sym2.map (e.symm : Fin N → Fin N)) :=
    Sym2.map.injective e.symm.injective
  have hsingle :
      Sym2.map (e.symm : Fin N → Fin N) '' ({s(e i, e j)} : Set (Sym2 (Fin N))) =
        {s(i, j)} := by simp
  rw [← hsingle, hi.image_injective.eq_iff]
  rfl

/-- A common translation of the positions keeps the normal relative velocities. -/
@[simp]
theorem normalVelocity_translatePositions (ε : ℝ) (y : X)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    normalVelocity d ε (translatePositions y Z) i j = normalVelocity d ε Z i j := by
  simp only [normalVelocity_def, translatePositions_apply, contactNormal_add]

/-- A common boost of the velocities keeps the normal relative velocities. -/
@[simp]
theorem normalVelocity_boostVelocities (ε : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    normalVelocity d ε (boostVelocities c Z) i j = normalVelocity d ε Z i j := by
  simp only [normalVelocity_def, boostVelocities_apply, add_sub_add_right_eq_sub]

/-- Common position translations preserve and reflect membership in a signed contact piece. -/
theorem translatePositions_mem_signedContact_iff (ε sign : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) (a : X) (i j : Fin N) :
    translatePositions a Z ∈ signedContact (X := X) d ε sign i j ↔
      Z ∈ signedContact (X := X) d ε sign i j := by
  rw [mem_signedContact_iff, mem_signedContact_iff, translatePositions_mem_hardCoreSet_iff,
    contactPairs_translatePositions, normalVelocity_translatePositions]

end TauCeti.HardSphere

namespace MeasureTheory.Measure

open TauCeti.HardSphere

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
    [BorelSpace X] [FlatPositionSpace d X]

/-- A signed contact piece is null for product laws with sphere-null position marginal. -/
theorem pi_signedContact_eq_zero (μ : Measure X) [SigmaFinite μ]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] {ε : ℝ}
    (hSphere : ∀ x, μ (Metric.sphere x ε) = 0) (sign : ℝ) (i j : Fin N) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν) (signedContact (X := X) d ε sign i j) = 0 := by
  apply measure_mono_null _ (μ.pi_anyContact_eq_zero ν hSphere N)
  intro Z hZ
  have hsingle := (mem_signedContact_iff.mp hZ).2.1
  have hmem : s(i, j) ∈ contactPairs ε Z := hsingle ▸ Set.mem_singleton _
  exact ⟨i, j, (mk_mem_contactPairs.mp hmem).1, (mk_mem_contactPairs.mp hmem).2⟩

end MeasureTheory.Measure
