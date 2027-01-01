/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Root.AllGenerators
import TauCeti.LinearAlgebra.Dimension.Free
import TauCeti.LinearAlgebra.Pi

/-!
# Roots of the split even orthogonal Lie algebra

This file classifies the nonzero roots of the split type-`D` Lie algebra relative to its diagonal
Cartan. When `2` is regular, the root space of `εᵢ - εⱼ`, for `i ≠ j`, is spanned by the standard
paired diagonal-block matrix, while those of `εᵢ + εⱼ` and `-εᵢ - εⱼ` are spanned by the standard
skew matrices in the two off-diagonal blocks. Over a ring without zero divisors, every nonzero
function whose root space is nontrivial belongs to one of these three families.

These line descriptions provide the concrete root spaces needed to describe the positive
nilradical, construct a compatible Borel subalgebra, and match the resulting split Cartan data to
the abstract type-`D` root datum.

## Main results

The first three results assume that `2` is regular and `i ≠ j`.

* `TauCeti.TypeDStd.rootSpace_typeDWeightSub_eq_span`: the root space of `εᵢ - εⱼ` is the
  line through `differenceRootGenerator i j`.
* `TauCeti.TypeDStd.rootSpace_typeDWeightAdd_eq_span`: the root space of `εᵢ + εⱼ` is the
  line through `sumRootGenerator i j`.
* `TauCeti.TypeDStd.rootSpace_neg_typeDWeightAdd_eq_span`: the root space of `-εᵢ - εⱼ` is
  the line through `negSumRootGenerator i j`.
* `TauCeti.TypeDStd.rootSpace_typeDDiagonalCartan_ne_bot_iff`: without zero divisors, the three
  displayed families exhaust the nonzero roots.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate IV.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§8, 12.
-/

open _root_.Matrix _root_.LieAlgebra.Orthogonal

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι : Type*} [CommRing K] [DecidableEq ι] [Fintype ι]

/-! ## Root-space lines -/

namespace TypeDStd

private theorem rootSpace_entry_eq_zero_of_isRegular_coordinate
    {chi : Module.Dual K (typeDDiagonalCartan K ι)}
    {X : LieAlgebra.Orthogonal.typeD ι K}
    (hX : X ∈ LieAlgebra.rootSpace (typeDDiagonalCartan K ι) chi)
    (a b : ι ⊕ ι) (k : ι)
    (hreg : IsRegular
      ((typeDWeightEquiv (K := K)).symm (typeDMatrixWeight a b - chi) k)) :
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b = 0 := by
  let A := typeDDiagonalCartanBasis (K := K) (ι := ι) k
  have hcoeff :
      (typeDWeightEquiv (K := K)).symm (typeDMatrixWeight a b - chi) k =
        typeDMatrixWeight a b A - chi A := by
    simp [typeDWeightEquiv_symm_apply, A]
  exact rootSpace_typeDDiagonalCartan_apply_eq_zero_of_isRegular hX a b A
    (hcoeff ▸ hreg)

private theorem rootSpace_typeDWeightSub_apply_eq_zero
    (h2 : IsRegular (2 : K)) {i j : ι} (hij : i ≠ j)
    (X : LieAlgebra.Orthogonal.typeD ι K)
    (hX : X ∈ LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (typeDWeightSub i j)) :
    ∀ a b, typeDMatrixWeight (K := K) a b ≠ typeDWeightSub i j →
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b = 0 := by
  intro a b hne
  rcases a with a | a <;> rcases b with b | b
  · have hp : ¬(a = i ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      exact hne (typeDMatrixWeight_inl_inl a b)
    obtain ⟨k, hk⟩ := exists_isRegular_single_sub_single_sub h2 hij a b hp
    apply rootSpace_entry_eq_zero_of_isRegular_coordinate hX (.inl a) (.inl b) k
    simpa [typeDWeightSub_def, Pi.single_apply, eq_comm] using hk
  · apply rootSpace_typeDDiagonalCartan_apply_eq_zero_of_isRegular hX (.inl a) (.inr b)
      (typeDDiagonalEquiv (K := K) (fun _ => 1))
    simpa [typeDWeightSub_apply, typeDWeightAdd_apply, coe_typeDDiagonalEquiv_apply,
      one_add_one_eq_two] using h2
  · apply rootSpace_typeDDiagonalCartan_apply_eq_zero_of_isRegular hX (.inr a) (.inl b)
      (typeDDiagonalEquiv (K := K) (fun _ => 1))
    have hneg2 : IsRegular (-(2 : K)) := by
      simpa using isUnit_neg_one.isRegular.mul h2
    simpa [typeDWeightSub_apply, typeDWeightAdd_apply, coe_typeDDiagonalEquiv_apply,
      one_add_one_eq_two] using hneg2
  · have hp : ¬(b = i ∧ a = j) := by
      rintro ⟨rfl, rfl⟩
      exact hne (typeDMatrixWeight_inr_inr a b)
    obtain ⟨k, hk⟩ := exists_isRegular_single_sub_single_sub h2 hij b a hp
    apply rootSpace_entry_eq_zero_of_isRegular_coordinate hX (.inr a) (.inr b) k
    simpa [typeDWeightSub_def, Pi.single_apply, eq_comm] using hk

private theorem rootSpace_typeDWeightAdd_apply_eq_zero
    (h2 : IsRegular (2 : K)) {i j : ι} (hij : i ≠ j)
    (X : LieAlgebra.Orthogonal.typeD ι K)
    (hX : X ∈ LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (typeDWeightAdd i j)) :
    ∀ a b, typeDMatrixWeight (K := K) a b ≠ typeDWeightAdd i j →
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b = 0 := by
  intro a b hne
  have hneg2 : IsRegular (-(2 : K)) := by
    simpa using isUnit_neg_one.isRegular.mul h2
  rcases a with a | a <;> rcases b with b | b
  · apply rootSpace_typeDDiagonalCartan_apply_eq_zero_of_isRegular hX (.inl a) (.inl b)
      (typeDDiagonalEquiv (K := K) (fun _ => 1))
    simpa [typeDWeightSub_apply, typeDWeightAdd_apply, coe_typeDDiagonalEquiv_apply,
      one_add_one_eq_two] using hneg2
  · have hp : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := fun hp => hne (by
      rw [typeDMatrixWeight_inl_inr]
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact typeDWeightAdd_comm _ _)
    obtain ⟨k, hk⟩ := exists_isRegular_single_add_single_sub (K := K) hij a b hp
    apply rootSpace_entry_eq_zero_of_isRegular_coordinate hX (.inl a) (.inr b) k
    simpa [typeDWeightAdd_def, Pi.single_apply, eq_comm] using hk
  · obtain ⟨k, hk⟩ :=
      exists_isRegular_neg_single_add_single_sub_single_add_single h2 i j a b
    apply rootSpace_entry_eq_zero_of_isRegular_coordinate hX (.inr a) (.inl b) k
    simpa [typeDWeightAdd_def, Pi.single_apply, eq_comm] using hk
  · apply rootSpace_typeDDiagonalCartan_apply_eq_zero_of_isRegular hX (.inr a) (.inr b)
      (typeDDiagonalEquiv (K := K) (fun _ => 1))
    simpa [typeDWeightSub_apply, typeDWeightAdd_apply, coe_typeDDiagonalEquiv_apply,
      one_add_one_eq_two] using hneg2

private theorem rootSpace_neg_typeDWeightAdd_apply_eq_zero
    (h2 : IsRegular (2 : K)) {i j : ι} (hij : i ≠ j)
    (X : LieAlgebra.Orthogonal.typeD ι K)
    (hX : X ∈ LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (-typeDWeightAdd i j)) :
    ∀ a b, typeDMatrixWeight (K := K) a b ≠ -typeDWeightAdd i j →
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b = 0 := by
  intro a b hne
  rcases a with a | a <;> rcases b with b | b
  · apply rootSpace_typeDDiagonalCartan_apply_eq_zero_of_isRegular hX (.inl a) (.inl b)
      (typeDDiagonalEquiv (K := K) (fun _ => 1))
    simpa [typeDWeightSub_apply, typeDWeightAdd_apply, coe_typeDDiagonalEquiv_apply,
      one_add_one_eq_two] using h2
  · apply rootSpace_typeDDiagonalCartan_apply_eq_zero_of_isRegular hX (.inl a) (.inr b)
      (typeDDiagonalEquiv (K := K) (fun _ => 1))
    have h4 : IsRegular ((2 : K) + 2) := by
      rw [← two_mul]
      exact h2.mul h2
    simpa [typeDWeightAdd_apply, coe_typeDDiagonalEquiv_apply,
      one_add_one_eq_two] using h4
  · have hp : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := fun hp => hne (by
      rw [typeDMatrixWeight_inr_inl]
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact congrArg Neg.neg (typeDWeightAdd_comm _ _))
    obtain ⟨k, hk⟩ := exists_isRegular_single_add_single_sub (K := K) hij a b hp
    apply rootSpace_entry_eq_zero_of_isRegular_coordinate hX (.inr a) (.inl b) k
    convert isUnit_neg_one.isRegular.mul hk using 1
    simp only [typeDMatrixWeight_inr_inl, map_sub, map_neg, typeDWeightAdd_def,
      map_add, typeDWeightEquiv_symm_epsilon, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    ring
  · apply rootSpace_typeDDiagonalCartan_apply_eq_zero_of_isRegular hX (.inr a) (.inr b)
      (typeDDiagonalEquiv (K := K) (fun _ => 1))
    simpa [typeDWeightSub_apply, typeDWeightAdd_apply, coe_typeDDiagonalEquiv_apply,
      one_add_one_eq_two] using h2

private theorem smul_differenceRootGenerator_eq_of_support
    (h2 : (2 : K) ≠ 0) {i j : ι} (hij : i ≠ j)
    (X : LieAlgebra.Orthogonal.typeD ι K)
    (hs : ∀ a b, typeDMatrixWeight (K := K) a b ≠ typeDWeightSub i j →
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b = 0) :
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inl i) (.inl j) •
      differenceRootGenerator (K := K) i j = X := by
  apply Subtype.ext
  ext (a | a) (b | b)
  · by_cases hab : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hab
      simp [val_differenceRootGenerator, differenceRootMatrix_def]
    · have hz := hs (.inl a) (.inl b) (fun hw => by
        have hp := (typeDMatrixWeight_eq_typeDWeightSub_iff h2 hij (.inl a) (.inl b)).mp hw
        simp only [Sum.inl.injEq, Sum.inl_ne_inr, false_and, or_false] at hp
        exact hab hp)
      rw [hz]
      have hpos : ¬(i = a ∧ j = b) := fun h => hab ⟨h.1.symm, h.2.symm⟩
      simp [val_differenceRootGenerator, differenceRootMatrix_def, hpos]
  · have hz := hs (.inl a) (.inr b) (fun hw => by
        have := (typeDMatrixWeight_eq_typeDWeightSub_iff h2 hij (.inl a) (.inr b)).mp hw
        simp at this)
    rw [hz]
    simp [val_differenceRootGenerator, differenceRootMatrix_def]
  · have hz := hs (.inr a) (.inl b) (fun hw => by
        have := (typeDMatrixWeight_eq_typeDWeightSub_iff h2 hij (.inr a) (.inl b)).mp hw
        simp at this)
    rw [hz]
    simp [val_differenceRootGenerator, differenceRootMatrix_def]
  · -- The lower-right block is determined by the transpose of the upper-left block.
    rw [typeD.apply_inr_inr X a b]
    by_cases hab : b = i ∧ a = j
    · obtain ⟨rfl, rfl⟩ := hab
      simp [val_differenceRootGenerator, differenceRootMatrix_def]
    · have hz := hs (.inl b) (.inl a) (fun hw => by
        have hp := (typeDWeightSub_eq_typeDWeightSub_iff h2 hij b a).mp (by simpa using hw)
        exact hab hp)
      rw [hz]
      have hpos : ¬(i = b ∧ j = a) := fun h => hab ⟨h.1.symm, h.2.symm⟩
      simp [typeD.apply_inr_inr, val_differenceRootGenerator, differenceRootMatrix_def, hpos]

/-- Over a ring in which `2` is regular, the root space of `εᵢ - εⱼ`, for `i ≠ j`,
is the line through the standard difference-root generator. -/
@[simp]
theorem rootSpace_typeDWeightSub_eq_span
    (h2 : IsRegular (2 : K))
    {i j : ι} (hij : i ≠ j) :
    (LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (typeDWeightSub i j)).toSubmodule =
      K ∙ differenceRootGenerator (K := K) i j := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · ext X
    have hX : X = 0 := Subtype.ext (Subsingleton.elim _ _)
    simp [hX]
  · refine le_antisymm (fun X hX => ?_) ?_
    · rw [Submodule.mem_span_singleton]
      exact ⟨(X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inl i) (.inl j),
        smul_differenceRootGenerator_eq_of_support h2.ne_zero hij X
          (rootSpace_typeDWeightSub_apply_eq_zero h2 hij X hX)⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact differenceRootGenerator_mem_rootSpace i j

private theorem smul_sumRootGenerator_eq_of_support
    (h2 : (2 : K) ≠ 0) {i j : ι} (hij : i ≠ j)
    (X : LieAlgebra.Orthogonal.typeD ι K)
    (hs : ∀ a b, typeDMatrixWeight (K := K) a b ≠ typeDWeightAdd i j →
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b = 0) :
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inl i) (.inr j) •
      sumRootGenerator (K := K) i j = X := by
  apply Subtype.ext
  ext (a | a) (b | b)
  · have hz := hs (.inl a) (.inl b) (fun hw => by
        have := (typeDMatrixWeight_eq_typeDWeightAdd_iff h2 hij (.inl a) (.inl b)).mp hw
        simp at this)
    rw [hz]
    simp [val_sumRootGenerator, sumRootMatrix_def]
  · -- Skew-symmetry determines the second supported upper-right entry from the first.
    by_cases h₁ : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h₁
      simp [val_sumRootGenerator, sumRootMatrix_def, hij]
    · by_cases h₂ : a = j ∧ b = i
      · rw [typeD.apply_inl_inr X a b, h₂.2, h₂.1]
        simp [val_sumRootGenerator, sumRootMatrix_def, hij]
      · have hz := hs (.inl a) (.inr b) (fun hw => by
            rcases (typeDMatrixWeight_eq_typeDWeightAdd_iff h2 hij (.inl a) (.inr b)).mp hw
                with h | h
            · exact h₁ ⟨Sum.inl.inj h.1, Sum.inr.inj h.2⟩
            · exact h₂ ⟨Sum.inl.inj h.1, Sum.inr.inj h.2⟩)
        rw [hz]
        have hn₁ : ¬(i = a ∧ j = b) := fun h => h₁ ⟨h.1.symm, h.2.symm⟩
        have hn₂ : ¬(j = a ∧ i = b) := fun h => h₂ ⟨h.1.symm, h.2.symm⟩
        simp [val_sumRootGenerator, sumRootMatrix_def, hn₁, hn₂]
  · have hz := hs (.inr a) (.inl b) (fun hw => by
        have := (typeDMatrixWeight_eq_typeDWeightAdd_iff h2 hij (.inr a) (.inl b)).mp hw
        simp at this)
    rw [hz]
    simp [val_sumRootGenerator, sumRootMatrix_def]
  · have hz := hs (.inr a) (.inr b) (fun hw => by
        have := (typeDMatrixWeight_eq_typeDWeightAdd_iff h2 hij (.inr a) (.inr b)).mp hw
        simp at this)
    rw [hz]
    simp [val_sumRootGenerator, sumRootMatrix_def]

/-- Over a ring in which `2` is regular, the root space of `εᵢ + εⱼ`, for `i ≠ j`,
is the line through the standard positive sum-root generator. -/
@[simp]
theorem rootSpace_typeDWeightAdd_eq_span
    (h2 : IsRegular (2 : K))
    {i j : ι} (hij : i ≠ j) :
    (LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (typeDWeightAdd i j)).toSubmodule =
      K ∙ sumRootGenerator (K := K) i j := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · ext X
    have hX : X = 0 := Subtype.ext (Subsingleton.elim _ _)
    simp [hX]
  · refine le_antisymm (fun X hX => ?_) ?_
    · rw [Submodule.mem_span_singleton]
      exact ⟨(X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inl i) (.inr j),
        smul_sumRootGenerator_eq_of_support h2.ne_zero hij X
          (rootSpace_typeDWeightAdd_apply_eq_zero h2 hij X hX)⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact sumRootGenerator_mem_rootSpace i j

private theorem smul_negSumRootGenerator_eq_of_support
    (h2 : (2 : K) ≠ 0) {i j : ι} (hij : i ≠ j)
    (X : LieAlgebra.Orthogonal.typeD ι K)
    (hs : ∀ a b, typeDMatrixWeight (K := K) a b ≠ -typeDWeightAdd i j →
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b = 0) :
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inr i) (.inl j) •
      negSumRootGenerator (K := K) i j = X := by
  apply Subtype.ext
  ext (a | a) (b | b)
  · have hz := hs (.inl a) (.inl b) (fun hw => by
        have := (typeDMatrixWeight_eq_neg_typeDWeightAdd_iff h2 hij (.inl a) (.inl b)).mp hw
        simp at this)
    rw [hz]
    simp [val_negSumRootGenerator, negSumRootMatrix_def]
  · have hz := hs (.inl a) (.inr b) (fun hw => by
        have := (typeDMatrixWeight_eq_neg_typeDWeightAdd_iff h2 hij (.inl a) (.inr b)).mp hw
        simp at this)
    rw [hz]
    simp [val_negSumRootGenerator, negSumRootMatrix_def]
  · -- Skew-symmetry determines the second supported lower-left entry from the first.
    by_cases h₁ : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h₁
      simp [val_negSumRootGenerator, negSumRootMatrix_def, hij]
    · by_cases h₂ : a = j ∧ b = i
      · rw [typeD.apply_inr_inl X a b, h₂.2, h₂.1]
        simp [val_negSumRootGenerator, negSumRootMatrix_def, hij]
      · have hz := hs (.inr a) (.inl b) (fun hw => by
            rcases (typeDMatrixWeight_eq_neg_typeDWeightAdd_iff h2 hij (.inr a) (.inl b)).mp hw
                with h | h
            · exact h₁ ⟨Sum.inr.inj h.1, Sum.inl.inj h.2⟩
            · exact h₂ ⟨Sum.inr.inj h.1, Sum.inl.inj h.2⟩)
        rw [hz]
        have hn₁ : ¬(i = a ∧ j = b) := fun h => h₁ ⟨h.1.symm, h.2.symm⟩
        have hn₂ : ¬(j = a ∧ i = b) := fun h => h₂ ⟨h.1.symm, h.2.symm⟩
        simp [val_negSumRootGenerator, negSumRootMatrix_def, hn₁, hn₂]
  · have hz := hs (.inr a) (.inr b) (fun hw => by
        have := (typeDMatrixWeight_eq_neg_typeDWeightAdd_iff h2 hij (.inr a) (.inr b)).mp hw
        simp at this)
    rw [hz]
    simp [val_negSumRootGenerator, negSumRootMatrix_def]

/-- Over a ring in which `2` is regular, the root space of `-εᵢ - εⱼ`, for `i ≠ j`,
is the line through the standard negative sum-root generator. -/
@[simp]
theorem rootSpace_neg_typeDWeightAdd_eq_span
    (h2 : IsRegular (2 : K))
    {i j : ι} (hij : i ≠ j) :
    (LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (-⇑(typeDWeightAdd i j))).toSubmodule =
      K ∙ negSumRootGenerator (K := K) i j := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · ext X
    have hX : X = 0 := Subtype.ext (Subsingleton.elim _ _)
    simp [hX]
  · refine le_antisymm (fun X hX => ?_) ?_
    · rw [Submodule.mem_span_singleton]
      exact ⟨(X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inr i) (.inl j),
        smul_negSumRootGenerator_eq_of_support h2.ne_zero hij X
          (rootSpace_neg_typeDWeightAdd_apply_eq_zero h2 hij X hX)⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact negSumRootGenerator_mem_rootSpace i j

/-! ## Exhaustion of the nonzero roots -/

/-- If the root space of the diagonal Cartan for `chi` is nontrivial, then some element of the
even orthogonal Lie algebra has a nonzero entry at a position whose weight is `chi`. -/
private theorem exists_entry_weight_eq_of_rootSpace_ne_bot [NoZeroDivisors K]
    (chi : typeDDiagonalCartan K ι → K)
    (hroot : LieAlgebra.rootSpace (typeDDiagonalCartan K ι) chi ≠ ⊥) :
    ∃ (X : LieAlgebra.Orthogonal.typeD ι K) (a b : ι ⊕ ι),
      (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) a b ≠ 0 ∧
        (typeDMatrixWeight a b : typeDDiagonalCartan K ι → K) = chi := by
  rw [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at hroot
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hroot
  rw [LieSubmodule.mem_toSubmodule] at hX
  have hmatrix : (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) ≠ 0 := by
    intro hzero
    exact hX0 (Subtype.ext hzero)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hmatrix
  obtain ⟨b, hab⟩ := Function.ne_iff.mp ha
  have hweight : (typeDMatrixWeight a b : typeDDiagonalCartan K ι → K) = chi := by
    by_contra hne
    exact hab ((mem_rootSpace_typeDDiagonalCartan_iff chi X).mp hX a b hne)
  exact ⟨X, a, b, hab, hweight⟩

/-- A nonzero function on the diagonal Cartan with a nontrivial root space is `εᵢ - εⱼ`, `εᵢ + εⱼ`,
or `-εᵢ - εⱼ` for two distinct coordinates. This is the forward direction of
`TauCeti.TypeDStd.rootSpace_typeDDiagonalCartan_ne_bot_iff`. -/
private theorem exists_eq_weight_of_rootSpace_ne_bot [NoZeroDivisors K]
    (chi : typeDDiagonalCartan K ι → K) (hchi : chi ≠ 0)
    (hroot : LieAlgebra.rootSpace (typeDDiagonalCartan K ι) chi ≠ ⊥) :
    ∃ i j : ι, i ≠ j ∧
      (chi = typeDWeightSub i j ∨ chi = typeDWeightAdd i j ∨
        chi = -⇑(typeDWeightAdd i j)) := by
  obtain ⟨X, a, b, hab, hweight⟩ := exists_entry_weight_eq_of_rootSpace_ne_bot chi hroot
  have eq_zero_of_eq_neg_self {x : K} (h2 : (2 : K) ≠ 0) (hx : x = -x) : x = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left h2
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hx
  rcases a with i | i <;> rcases b with j | j
  · refine ⟨i, j, ?_, Or.inl ?_⟩
    · intro hij
      subst j
      exact hchi (by rw [← hweight, LinearMap.coe_zero_iff, typeDMatrixWeight_self])
    · simpa using hweight.symm
  · refine ⟨i, j, ?_, Or.inr (Or.inl ?_)⟩
    · intro hij
      subst j
      by_cases h2 : (2 : K) = 0
      · refine hchi ?_
        rw [← hweight, typeDMatrixWeight_inl_inr]
        ext A
        simp [typeDWeightAdd_apply, ← two_mul, h2]
      · exact hab (eq_zero_of_eq_neg_self h2 (typeD.apply_inl_inr X i i))
    · simpa using hweight.symm
  · refine ⟨i, j, ?_, Or.inr (Or.inr ?_)⟩
    · intro hij
      subst j
      by_cases h2 : (2 : K) = 0
      · refine hchi ?_
        rw [← hweight, typeDMatrixWeight_inr_inl]
        ext A
        simp [typeDWeightAdd_apply, ← two_mul, h2]
      · exact hab (eq_zero_of_eq_neg_self h2 (typeD.apply_inr_inl X i i))
    · simpa using hweight.symm
  · refine ⟨j, i, ?_, Or.inl ?_⟩
    · intro hij
      subst j
      exact hchi (by rw [← hweight, LinearMap.coe_zero_iff, typeDMatrixWeight_self])
    · simpa using hweight.symm

/-- **The nonzero roots of the split even orthogonal Lie algebra are exactly the type-`D` roots.**

Over a commutative ring without zero divisors, a nonzero function on the diagonal Cartan, linear or
not, has a nontrivial root space precisely when it is `εᵢ - εⱼ`, `εᵢ + εⱼ`, or `-εᵢ - εⱼ` for two
distinct coordinates. -/
theorem rootSpace_typeDDiagonalCartan_ne_bot_iff [NoZeroDivisors K]
    (chi : typeDDiagonalCartan K ι → K) (hchi : chi ≠ 0) :
    LieAlgebra.rootSpace (typeDDiagonalCartan K ι) chi ≠ ⊥ ↔
      ∃ i j : ι, i ≠ j ∧
        (chi = typeDWeightSub i j ∨ chi = typeDWeightAdd i j ∨
          chi = -⇑(typeDWeightAdd i j)) := by
  obtain ⟨A₀, hA₀⟩ := Function.ne_iff.mp hchi
  have : Nontrivial K := nontrivial_of_ne _ _ hA₀
  refine ⟨exists_eq_weight_of_rootSpace_ne_bot chi hchi, ?_⟩
  rintro ⟨i, j, hij, rfl | rfl | rfl⟩ <;> intro hbot
  · have hmem := differenceRootGenerator_mem_rootSpace (K := K) i j
    rw [hbot] at hmem
    exact differenceRootGenerator_ne_zero i j (by simpa using hmem)
  · have hmem := sumRootGenerator_mem_rootSpace (K := K) i j
    rw [hbot] at hmem
    exact sumRootGenerator_ne_zero i j hij (by simpa using hmem)
  · have hmem : negSumRootGenerator i j ∈
        LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (-⇑(typeDWeightAdd i j)) := by
      rw [← LinearMap.coe_neg]
      exact negSumRootGenerator_mem_rootSpace i j
    rw [hbot] at hmem
    exact negSumRootGenerator_ne_zero i j hij (by simpa using hmem)

/-! ## Dimensions -/

-- In the three proofs below there is no propositional equality to rewrite: a Lie submodule and
-- its underlying submodule have definitionally the same carrier type. The `change` exposes the
-- underlying submodule so that the corresponding root-space classification can rewrite it.

/-- When `2` is regular, the root space of a coordinate-difference root
`εᵢ - εⱼ` with `i ≠ j` has rank one. -/
@[simp]
theorem finrank_rootSpace_typeDWeightSub_eq_one
    (h2 : IsRegular (2 : K)) {i j : ι} (hij : i ≠ j) :
    Module.finrank K (LieAlgebra.rootSpace
      (typeDDiagonalCartan K ι) (typeDWeightSub i j)) = 1 := by
  change Module.finrank K
    (LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (typeDWeightSub i j)).toSubmodule = 1
  rw [rootSpace_typeDWeightSub_eq_span h2 hij]
  refine Module.finrank_span_singleton_of_injective fun a b hab => ?_
  -- Compare the entries at `(inl i, inl j)`, where the generator is `±1`.
  have hentry := congrArg (fun X : LieAlgebra.Orthogonal.typeD ι K =>
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inl i) (.inl j)) hab
  simpa [differenceRootMatrix_def] using hentry

/-- When `2` is regular, the root space of a positive coordinate-sum root
`εᵢ + εⱼ` with `i ≠ j` has rank one. -/
@[simp]
theorem finrank_rootSpace_typeDWeightAdd_eq_one
    (h2 : IsRegular (2 : K)) {i j : ι} (hij : i ≠ j) :
    Module.finrank K (LieAlgebra.rootSpace
      (typeDDiagonalCartan K ι) (typeDWeightAdd i j)) = 1 := by
  change Module.finrank K
    (LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (typeDWeightAdd i j)).toSubmodule = 1
  rw [rootSpace_typeDWeightAdd_eq_span h2 hij]
  refine Module.finrank_span_singleton_of_injective fun a b hab => ?_
  -- Compare the entries at `(inl i, inr j)`, where the generator is `±1`.
  have hentry := congrArg (fun X : LieAlgebra.Orthogonal.typeD ι K =>
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inl i) (.inr j)) hab
  simpa [sumRootMatrix_def, hij] using hentry

/-- When `2` is regular, the root space of a negative coordinate-sum root
`-εᵢ - εⱼ` with `i ≠ j` has rank one. -/
@[simp]
theorem finrank_rootSpace_neg_typeDWeightAdd_eq_one
    (h2 : IsRegular (2 : K)) {i j : ι} (hij : i ≠ j) :
    Module.finrank K (LieAlgebra.rootSpace
      (typeDDiagonalCartan K ι) (-⇑(typeDWeightAdd i j))) = 1 := by
  change Module.finrank K
    (LieAlgebra.rootSpace (typeDDiagonalCartan K ι) (-⇑(typeDWeightAdd i j))).toSubmodule = 1
  rw [rootSpace_neg_typeDWeightAdd_eq_span h2 hij]
  refine Module.finrank_span_singleton_of_injective fun a b hab => ?_
  -- Compare the entries at `(inr i, inl j)`, where the generator is `±1`.
  have hentry := congrArg (fun X : LieAlgebra.Orthogonal.typeD ι K =>
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (.inr i) (.inl j)) hab
  simpa [negSumRootMatrix_def, hij] using hentry

end TypeDStd

end TauCeti
