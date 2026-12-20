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

/-- Reading off the objects of the labels recovers the ordered list of factor classes. -/
theorem IsLabelling.factors_eq_map (hl : F.IsLabelling Θ l) :
    F.factors = (List.ofFn l).map (fun i ↦ toSkeleton (Θ i)) := by
  rw [factors_def, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i ↦
    toSkeleton_eq_toSkeleton_iff.mpr ((isLabelling_iff ..).mp hl i))

/-- If the labels agree up to permutation then so do the factors up to isomorphism. -/
theorem IsLabelling.perm_factors (hl : F.IsLabelling Θ l) (hr : G.IsLabelling Θ r)
    (hp : (List.ofFn l).Perm (List.ofFn r)) : F.factors.Perm G.factors := by
  rw [hl.factors_eq_map, hr.factors_eq_map]
  exact hp.map _

variable [EssentiallySmall.{w} C]

/-- A permutation of factors preserves the class of the filtered object, regardless
of whether the classes of the individual factors are independent. -/
theorem of_eq_of_perm_factors (hp : F.factors.Perm G.factors) :
    (ExactK0.of X : ExactK0 E) = ExactK0.of Y := by
  let v : Skeleton C → ExactK0 E := fun s ↦ ExactK0.of ((fromSkeleton C).obj s)
  have aux {Z : C} {R : ObjectProperty C} {k : ℕ} (H : FiniteFlag E R Z k) :
      (H.factors.map v).sum = (ExactK0.of Z : ExactK0 E) := by
    rw [factors_def, List.map_ofFn, List.sum_ofFn, H.of_eq_sum_piece]
    exact Finset.sum_congr rfl fun i _ ↦ ExactK0.of_congr (fromSkeletonToSkeletonIso _)
  rw [← aux F, ← aux G]
  exact (hp.map v).sum_eq

variable (h : LinearIndependent ℕ (fun i ↦ (ExactK0.of (Θ i) : ExactK0 E)))

include h

/-- With independent classes the multiset of labels depends only on the class of the
filtered object. In particular this compares flags of different lengths a priori. -/
theorem IsLabelling.perm_of_eq (hl : F.IsLabelling Θ l) (hr : G.IsLabelling Θ r)
    (he : (ExactK0.of X : ExactK0 E) = ExactK0.of Y) : (List.ofFn l).Perm (List.ofFn r) := by
  classical
  have eq := (hl.hasFiniteFlag.multiplicities_eq_multiplicities_iff h hr.hasFiniteFlag).mpr he
  refine List.perm_iff_count.mpr fun i ↦ ?_
  rw [List.count_ofFn, List.count_ofFn, ← hl.hasFiniteFlag.multiplicities_apply_eq_card h hl,
    ← hr.hasFiniteFlag.multiplicities_apply_eq_card h hr, eq]

/-- For flags in an independent family, equality in `K₀` is equivalent to agreement
of the factor classes up to permutation. -/
theorem perm_factors_iff_of_eq
    (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n)
    (G : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure Y m) :
    F.factors.Perm G.factors ↔ (ExactK0.of X : ExactK0 E) = ExactK0.of Y := by
  refine ⟨of_eq_of_perm_factors, fun he ↦ ?_⟩
  obtain ⟨_, hl⟩ := F.exists_labelling
  obtain ⟨_, hr⟩ := G.exists_labelling
  exact hl.perm_factors hr (hl.perm_of_eq h hr he)

/-- Isomorphic objects filtered by independent classes have the same factors up to
permutation and isomorphism. -/
theorem perm_factors_of_iso
    (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n)
    (G : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure Y m) (e : X ≅ Y) :
    F.factors.Perm G.factors :=
  (F.perm_factors_iff_of_eq h G).mpr (ExactK0.of_congr e)

end FiniteFlag

end TauCeti.ExactStructure
