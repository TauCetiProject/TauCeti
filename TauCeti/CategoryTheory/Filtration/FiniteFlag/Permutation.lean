/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Multiplicity

/-!
# Uniqueness up to permutation

If the classes of a family are linearly independent in exact `K₀`, flags by this family
on objects of the same class have the same factors up to permutation and isomorphism.
We first compare the labels, and then pass to the lists of isomorphism classes carried
by `FiniteFlag.factors`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {X Y : C} {n m : ℕ}
  {ι : Type*} {Θ : ι → C}

namespace FiniteFlag

variable {Q : ObjectProperty C} {F : FiniteFlag E P X n} {G : FiniteFlag E Q Y m}
  {l : Fin n → ι} {r : Fin m → ι}

/-- Additive invariants agree on objects whose flags have the same factors up to
permutation and isomorphism. -/
theorem obj_eq_of_perm_factors {A : Type*} [AddCommGroup A] (a : ExactK0.AdditiveInvariant E A)
    (hp : F.factors.Perm G.factors) : a.obj X = a.obj Y := by
  let v : Skeleton C → A := fun s ↦ a.obj ((fromSkeleton C).obj s)
  have aux {Z : C} {R : ObjectProperty C} {k : ℕ} (H : FiniteFlag E R Z k) :
      (H.factors.map v).sum = a.obj Z := by
    rw [factors_def, List.map_ofFn, List.sum_ofFn, H.obj_eq_sum_piece a]
    exact Finset.sum_congr rfl fun i _ ↦ a.map_iso (fromSkeletonToSkeletonIso _)
  rw [← aux F, ← aux G]
  exact (hp.map v).sum_eq

variable [EssentiallySmall.{w} C]

/-- A permutation of factors preserves the class of the filtered object, regardless
of whether the classes of the individual factors are independent. -/
theorem exactK0_of_eq_of_perm_factors (hp : F.factors.Perm G.factors) :
    (ExactK0.of X : ExactK0 E) = ExactK0.of Y :=
  obj_eq_of_perm_factors (A := ExactK0 E) ⟨ExactK0.of, fun _ ↦ ExactK0.of_conflation⟩ hp

variable (h : LinearIndependent ℕ (fun i ↦ (ExactK0.of (Θ i) : ExactK0 E)))

include h

/-- With independent classes the multiset of labels depends only on the class of the
filtered object. In particular this compares flags of different lengths a priori. -/
theorem IsLabeling.perm_of_eq (hl : F.IsLabeling Θ l) (hr : G.IsLabeling Θ r)
    (he : (ExactK0.of X : ExactK0 E) = ExactK0.of Y) : (List.ofFn l).Perm (List.ofFn r) := by
  classical
  have eq := (hl.hasFiniteFlag.multiplicities_eq_multiplicities_iff h hr.hasFiniteFlag).mpr he
  refine List.perm_iff_count.mpr fun i ↦ ?_
  rw [List.count_ofFn, List.count_ofFn, ← hl.hasFiniteFlag.multiplicities_apply_eq_card h hl,
    ← hr.hasFiniteFlag.multiplicities_apply_eq_card h hr, eq]

/-- For flags in an independent family, equality in `K₀` is equivalent to agreement
of the factor classes up to permutation. -/
theorem perm_factors_iff_exactK0_of_eq
    (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n)
    (G : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure Y m) :
    F.factors.Perm G.factors ↔ (ExactK0.of X : ExactK0 E) = ExactK0.of Y := by
  refine ⟨exactK0_of_eq_of_perm_factors, fun he ↦ ?_⟩
  obtain ⟨_, hl⟩ := F.exists_labeling
  obtain ⟨_, hr⟩ := G.exists_labeling
  exact hl.perm_factors hr (hl.perm_of_eq h hr he)

/-- Isomorphic objects filtered by independent classes have the same factors up to
permutation and isomorphism. -/
theorem perm_factors_of_iso
    (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n)
    (G : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure Y m) (e : X ≅ Y) :
    F.factors.Perm G.factors :=
  (F.perm_factors_iff_exactK0_of_eq h G).mpr (ExactK0.of_congr e)

end FiniteFlag

end TauCeti.ExactStructure
