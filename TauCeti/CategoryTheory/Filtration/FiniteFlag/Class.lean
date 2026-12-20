/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact

/-!
# Classes and labels of finite flags

An additive invariant on an exact category can be evaluated on the successive factors
of any finite flag. In particular this computes the class of the filtered object in exact
`K₀`. A labelling records a representative of each factor up to isomorphism. Its counts
give natural coefficients for the class, even for an infinite family of representatives.

The sum formula for an invariant does not require essential smallness. We use that
assumption only when working with the Grothendieck group itself.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {X Y : C} {n m : ℕ}
  {ι : Type*} {Θ : ι → C}

namespace FiniteFlag

/-- Evaluate an additive invariant by summing the contributions of the individual steps. -/
theorem obj_eq_sum_piece (F : FiniteFlag E P X n) {G : Type*} [AddCommGroup G]
    (a : ExactK0.AdditiveInvariant E G) :
    a.obj X = ∑ i, a.obj (F.piece i) := by
  let v : Fin (n + 1) → G := fun i ↦ a.obj (F.filtration.obj i)
  have step (i : Fin n) : a.obj (F.piece i) = v i.succ - v i.castSucc :=
    (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (a.map_conflation (F.conflation i)).symm))
  have := F.top
  have top : v (Fin.last n) = a.obj X :=
    a.map_iso (asIso (F.filtration.ι.app (Fin.last n)))
  have bot : v 0 = 0 := a.obj_eq_zero_of_isZero F.bottom
  have eq := (Fin.sum_univ_succ v).symm.trans (Fin.sum_univ_castSucc v)
  rw [bot, zero_add, top] at eq
  simp_rw [step]
  rw [Finset.sum_sub_distrib, eq, add_comm, add_sub_cancel_right]

/-- A labelling assigns to each quotient a label whose object is isomorphic to it. -/
def IsLabelling (F : FiniteFlag E P X n) (Θ : ι → C) (l : Fin n → ι) : Prop :=
  ∀ i, Nonempty (F.piece i ≅ Θ (l i))

/-- A labelling is valid exactly when each step is represented by its label. -/
lemma isLabelling_iff (F : FiniteFlag E P X n) (Θ : ι → C) (l : Fin n → ι) :
    F.IsLabelling Θ l ↔ ∀ i, Nonempty (F.piece i ≅ Θ (l i)) := Iff.rfl

/-- The factor property supplies labels, with no choice of a global inverse to `Θ`. -/
theorem exists_labelling (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n) :
    ∃ l, F.IsLabelling Θ l := by
  unfold IsLabelling
  refine Classical.axiomOfChoice (r := fun i j ↦ Nonempty (F.piece i ≅ Θ j)) ?_
  intro i
  obtain ⟨_, ⟨j⟩, e⟩ := F.factor i
  exact ⟨j, e⟩

/-- A labelling witnesses filtration by the corresponding family up to isomorphism. -/
theorem IsLabelling.hasFiniteFlag {F : FiniteFlag E P X n} {l : Fin n → ι}
    (hl : F.IsLabelling Θ l) :
    E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X := by
  apply F.hasFiniteFlag_of_factors
  intro i
  exact E.le_hasFiniteFlag _ _ ⟨_, ⟨l i⟩, (isLabelling_iff ..).mp hl i⟩

/-- Transport the factor sum to the chosen representatives. -/
theorem IsLabelling.obj_eq_sum {F : FiniteFlag E P X n} {l : Fin n → ι}
    (hl : F.IsLabelling Θ l) {G : Type*} [AddCommGroup G]
    (a : ExactK0.AdditiveInvariant E G) :
    a.obj X = ∑ k, a.obj (Θ (l k)) := by
  rw [F.obj_eq_sum_piece a]
  exact Finset.sum_congr rfl fun k _ ↦ a.map_iso (hl k).some

/-- Collect the individual contributions by label. The coefficient at a label is the
number of times it occurs, independently of any relations in the target group. -/
theorem IsLabelling.obj_eq_linearCombination {F : FiniteFlag E P X n} {l : Fin n → ι}
    (hl : F.IsLabelling Θ l) {G : Type*} [AddCommGroup G]
    (a : ExactK0.AdditiveInvariant E G) :
    a.obj X = Finsupp.linearCombination ℕ (fun i ↦ a.obj (Θ i))
      (∑ k, Finsupp.single (l k) 1) := by
  rw [hl.obj_eq_sum a, map_sum]
  simp

variable [EssentiallySmall.{w} C]

/-- The class of a filtered object is the sum of the classes of its successive factors. -/
theorem of_eq_sum_piece (F : FiniteFlag E P X n) :
    (ExactK0.of X : ExactK0 E) = ∑ i, ExactK0.of (F.piece i) :=
  F.obj_eq_sum_piece (G := ExactK0 E) ⟨ExactK0.of, fun _ ↦ ExactK0.of_conflation⟩

/-- Compute the class from the vector of label counts. -/
theorem IsLabelling.of_eq_linearCombination {F : FiniteFlag E P X n} {l : Fin n → ι}
    (hl : F.IsLabelling Θ l) :
    (ExactK0.of X : ExactK0 E) =
      Finsupp.linearCombination ℕ (fun i ↦ (ExactK0.of (Θ i) : ExactK0 E))
        (∑ k, Finsupp.single (l k) 1) :=
  hl.obj_eq_linearCombination (G := ExactK0 E) ⟨ExactK0.of, fun _ ↦ ExactK0.of_conflation⟩

end FiniteFlag

end TauCeti.ExactStructure
