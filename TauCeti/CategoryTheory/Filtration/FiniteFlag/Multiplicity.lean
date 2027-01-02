/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import TauCeti.Data.Finsupp.Multiset
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Class

/-!
# Multiplicities of a filtered object

For a family `Θ` we choose counts from an actual flag, so the resulting vector has finite
support and nonnegative entries. Without independence it is only one possible vector.
If the classes are independent, every labeling of every flag gives this vector. The
argument works even when it is the images under an additive invariant that are known
to be independent.

In applications one can use integral linear independence in exact `K₀` by restricting
scalars to `ℕ` with `LinearIndependent.restrict_scalars'`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {X Y : C} {n m : ℕ}
  {ι : Type*} {Θ : ι → C}

namespace hasFiniteFlag

private theorem exists_counts (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    ∃ c : ι →₀ ℕ, ∃ (n : ℕ) (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n)
      (l : Fin n → ι), F.IsLabeling Θ l ∧ c = ∑ k, Finsupp.single (l k) 1 := by
  obtain ⟨n, ⟨F⟩⟩ := (prop_hasFiniteFlag_iff _ _ _).mp hX
  obtain ⟨l, hl⟩ := F.exists_labeling
  exact ⟨_, n, F, l, hl, rfl⟩

/-- A finitely supported vector of multiplicities obtained from a flag of `X`.
Use `multiplicities_eq_of_isLabeling` to compute it from any flag under independence. -/
noncomputable def multiplicities (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    ι →₀ ℕ :=
  hX.exists_counts.choose

/-- The multiplicities are realized by a single labeled flag. -/
theorem exists_labeling_multiplicities
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    ∃ (n : ℕ) (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n)
      (l : Fin n → ι), F.IsLabeling Θ l ∧
        hX.multiplicities = ∑ k, Finsupp.single (l k) 1 :=
  hX.exists_counts.choose_spec

/-- The labels with nonzero chosen multiplicity suffice to filter the object, even
when the multiplicities depend on the choice of flag. -/
theorem hasFiniteFlag_support (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    E.hasFiniteFlag (ObjectProperty.ofObjOn Θ hX.multiplicities.support) X := by
  obtain ⟨_, F, l, hl, he⟩ := hX.exists_labeling_multiplicities
  refine F.hasFiniteFlag_of_factors fun i ↦ E.le_hasFiniteFlag _ _ ?_
  refine (ObjectProperty.ofObjOn_iff Θ).mpr ⟨l i, ?_, (FiniteFlag.isLabeling_iff ..).mp hl i⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff, he, Finsupp.sum_single_one_apply_ne_zero_iff]
  exact ⟨i, Finset.mem_univ _, rfl⟩

variable {G : Type*} [AddCommGroup G]

/-- Every additive invariant is computed by the same multiplicities. -/
theorem obj_eq_linearCombination (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (a : ExactK0.AdditiveInvariant E G) :
    a.obj X = Finsupp.linearCombination ℕ (fun i ↦ a.obj (Θ i)) hX.multiplicities := by
  obtain ⟨_, _, _, hl, he⟩ := hX.exists_labeling_multiplicities
  rw [he]
  exact hl.obj_eq_linearCombination a

/-- A single additive invariant detecting all coefficients suffices for uniqueness. -/
theorem multiplicities_eq_iff (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (a : ExactK0.AdditiveInvariant E G) (ha : LinearIndependent ℕ (fun i ↦ a.obj (Θ i)))
    (c : ι →₀ ℕ) :
    hX.multiplicities = c ↔ a.obj X = Finsupp.linearCombination ℕ (fun i ↦ a.obj (Θ i)) c := by
  rw [hX.obj_eq_linearCombination a,
    (linearIndependent_iff_injective_finsuppLinearCombination.mp ha).eq_iff]

variable [EssentiallySmall.{w} C]

/-- Expansion in exact `K₀` with the chosen natural multiplicities. -/
theorem exactK0_of_eq_linearCombination
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    (ExactK0.of X : ExactK0 E) =
      Finsupp.linearCombination ℕ (fun i ↦ ExactK0.of (Θ i)) hX.multiplicities :=
  hX.obj_eq_linearCombination (G := ExactK0 E) ⟨ExactK0.of, fun _ ↦ ExactK0.of_conflation⟩

variable (h : LinearIndependent ℕ (fun i ↦ (ExactK0.of (Θ i) : ExactK0 E)))

include h

/-- Under independence the multiplicity vector is characterized by the class expansion. -/
theorem multiplicities_eq_iff_exactK0_of_eq
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) (c : ι →₀ ℕ) :
    hX.multiplicities = c ↔ (ExactK0.of X : ExactK0 E) =
      Finsupp.linearCombination ℕ (fun i ↦ ExactK0.of (Θ i)) c :=
  hX.multiplicities_eq_iff (G := ExactK0 E) ⟨ExactK0.of, fun _ ↦ ExactK0.of_conflation⟩ h c

/-- Every labeling, even of a flag originally given with another factor property,
computes the same vector. -/
theorem multiplicities_eq_of_isLabeling
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    {F : FiniteFlag E P X n} {l : Fin n → ι} (hl : F.IsLabeling Θ l) :
    hX.multiplicities = ∑ k, Finsupp.single (l k) 1 :=
  (hX.multiplicities_eq_iff_exactK0_of_eq h _).2 hl.exactK0_of_eq_linearCombination

/-- The entry at `i` counts exactly the steps labeled by `i`. -/
theorem multiplicities_apply_eq_card [DecidableEq ι]
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    {F : FiniteFlag E P X n} {l : Fin n → ι} (hl : F.IsLabeling Θ l) (i : ι) :
    hX.multiplicities i = (Finset.univ.filter fun k ↦ l k = i).card := by
  rw [hX.multiplicities_eq_of_isLabeling h hl, Finsupp.sum_single_one_apply, Nat.cast_id]

/-- The multiplicities distinguish precisely the classes of filtered objects. -/
theorem multiplicities_eq_multiplicities_iff
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (hY : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure Y) :
    hX.multiplicities = hY.multiplicities ↔
      (ExactK0.of X : ExactK0 E) = ExactK0.of Y := by
  rw [hX.multiplicities_eq_iff_exactK0_of_eq h, ← hY.exactK0_of_eq_linearCombination]

/-- Isomorphic objects have the same multiplicities. -/
theorem multiplicities_eq_of_iso (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (hY : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure Y) (e : X ≅ Y) :
    hX.multiplicities = hY.multiplicities :=
  (hX.multiplicities_eq_multiplicities_iff h hY).2 (ExactK0.of_congr e)

end hasFiniteFlag

end TauCeti.ExactStructure
