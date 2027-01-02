/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn

/-!
# Labelings of finite flags

A labeling by a family `Θ` records a representative of each successive quotient up
to isomorphism. Every flag with factors in `(ObjectProperty.ofObj Θ).isoClosure`
admits a labeling. Mapping the labels to isomorphism classes recovers the ordered
factor list, so permutations of the labels induce permutations of the factors.
Since a flag has finitely many steps, it uses only finitely many labels
(`TauCeti.ExactStructure.hasFiniteFlag.exists_finite_labels`).

A labeling survives transport of a flag along an isomorphism. For concatenation
and refinement, concatenate the label sequences in the same order as the factors.
The resulting counts are sums of the counts in the individual blocks. These are
statements about chosen flags and require no independence in a Grothendieck group.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure.FiniteFlag

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P Q : ObjectProperty C} {X Y : C} {S : ShortComplex C}
  {m n : ℕ} {ι : Type*} {Θ : ι → C}

/-- A labeling assigns to each quotient a label whose object is isomorphic to it. -/
def IsLabeling (F : FiniteFlag E P X n) (Θ : ι → C) (l : Fin n → ι) : Prop :=
  ∀ i, Nonempty (F.piece i ≅ Θ (l i))

/-- A labeling is valid exactly when each step is represented by its label. -/
lemma isLabeling_iff (F : FiniteFlag E P X n) (Θ : ι → C) (l : Fin n → ι) :
    F.IsLabeling Θ l ↔ ∀ i, Nonempty (F.piece i ≅ Θ (l i)) := Iff.rfl

/-- The factor property supplies labels, with no choice of a global inverse to `Θ`. -/
theorem exists_labeling (F : FiniteFlag E (ObjectProperty.ofObj Θ).isoClosure X n) :
    ∃ l, F.IsLabeling Θ l := by
  unfold IsLabeling
  refine Classical.axiomOfChoice (r := fun i j ↦ Nonempty (F.piece i ≅ Θ j)) ?_
  intro i
  obtain ⟨_, ⟨j⟩, e⟩ := F.factor i
  exact ⟨j, e⟩

/-- A labeling witnesses filtration by the corresponding family up to isomorphism. -/
theorem IsLabeling.hasFiniteFlag {F : FiniteFlag E P X n} {l : Fin n → ι}
    (hl : F.IsLabeling Θ l) :
    E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X := by
  apply F.hasFiniteFlag_of_factors
  intro i
  exact E.le_hasFiniteFlag _ _ ⟨_, ⟨l i⟩, (isLabeling_iff ..).mp hl i⟩

/-- An object with a finite flag by the `Θ i`, `i ∈ S`, has one by the `Θ i`, `i ∈ T`, for a finite
subset `T` of `S`. -/
theorem _root_.TauCeti.ExactStructure.hasFiniteFlag.exists_finite_labels {S : Set ι}
    (hX : E.hasFiniteFlag (ObjectProperty.ofObjOn Θ S) X) :
    ∃ T ⊆ S, T.Finite ∧ E.hasFiniteFlag (ObjectProperty.ofObjOn Θ T) X := by
  obtain ⟨n, ⟨F⟩⟩ := (prop_hasFiniteFlag_iff _ _ _).mp hX
  obtain ⟨l, hl⟩ := F.exists_labeling
  let a : Fin n → ι := fun i ↦ l i
  refine ⟨Set.range a, Set.range_subset_iff.mpr fun i ↦ (l i).property, Set.finite_range a, ?_⟩
  have ha : F.IsLabeling (fun j : Set.range a ↦ Θ j) (Set.rangeFactorization a) := by
    simpa only [isLabeling_iff, Set.rangeFactorization, a] using hl
  exact ha.hasFiniteFlag

section

variable {F : FiniteFlag E P X n} {G : FiniteFlag E Q Y m} {l : Fin n → ι} {r : Fin m → ι}

/-- Reading off the objects of the labels recovers the ordered list of factor classes. -/
theorem IsLabeling.factors_eq_map (hl : F.IsLabeling Θ l) :
    F.factors = (List.ofFn l).map (fun i ↦ toSkeleton (Θ i)) := by
  rw [factors_def, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i ↦
    toSkeleton_eq_toSkeleton_iff.mpr ((isLabeling_iff ..).mp hl i))

/-- If the labels agree up to permutation then so do the factors up to isomorphism. -/
theorem IsLabeling.perm_factors (hl : F.IsLabeling Θ l) (hr : G.IsLabeling Θ r)
    (hp : (List.ofFn l).Perm (List.ofFn r)) : F.factors.Perm G.factors := by
  rw [hl.factors_eq_map, hr.factors_eq_map]
  exact hp.map _

end

/-- An empty flag has no conditions on its labels. -/
@[simp]
lemma isLabeling_zero (F : FiniteFlag E P X 0) (Θ : ι → C) (l : Fin 0 → ι) :
    F.IsLabeling Θ l := by
  rw [isLabeling_iff]
  exact fun i ↦ Fin.elim0 i

/-- Transport of the ambient object preserves precisely the same labelings. -/
@[simp]
lemma isLabeling_ofIso (F : FiniteFlag E P X n) (e : X ≅ Y) (Θ : ι → C) (l : Fin n → ι) :
    (F.ofIso e).IsLabeling Θ l ↔ F.IsLabeling Θ l := by
  simp only [isLabeling_iff, piece_ofIso]

/-- Enlarging the allowed factor class leaves all labelings unchanged. -/
@[simp]
lemma isLabeling_ofLE (F : FiniteFlag E P X n) (h : P ≤ Q) (Θ : ι → C) (l : Fin n → ι) :
    (F.ofLE h).IsLabeling Θ l ↔ F.IsLabeling Θ l := by
  simp only [isLabeling_iff, piece_ofLE]

/-- A one-step flag is labeled by a representative of its ambient object. -/
@[simp]
lemma isLabeling_single (E : ExactStructure C) (hX : P X) (Θ : ι → C) (l : Fin 1 → ι) :
    (single E hX).IsLabeling Θ l ↔ Nonempty (X ≅ Θ (l 0)) := by
  simp only [isLabeling_iff, piece_single, Fin.forall_fin_one]

/-- The extra label of a flag extended by one step represents the new quotient. -/
@[simp]
lemma isLabeling_snoc (F : FiniteFlag E P S.X₁ n) (hS : E.Conflation S) (h : P S.X₃)
    (Θ : ι → C) (l : Fin n → ι) (j : ι) :
    (F.snoc hS h).IsLabeling Θ (Fin.snoc l j) ↔
      F.IsLabeling Θ l ∧ Nonempty (S.X₃ ≅ Θ j) := by
  rw [isLabeling_iff, piece_snoc, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, isLabeling_iff]

/-- Concatenation of labels matches concatenation of flags along a conflation. -/
@[simp]
lemma isLabeling_append (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) (Θ : ι → C) (l : Fin m → ι) (r : Fin n → ι) :
    (F.append hS G).IsLabeling Θ (Fin.append l r) ↔
      F.IsLabeling Θ l ∧ G.IsLabeling Θ r := by
  rw [isLabeling_iff, piece_append, Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right, isLabeling_iff]

variable (F : FiniteFlag E Q X n) {k : Fin n → ℕ}
  (G : ∀ i, FiniteFlag E P (F.piece i) (k i))

/-- The labels of the refined flag, in block order, are valid exactly when they label
each block separately. -/
@[simp]
lemma isLabeling_refinement (Θ : ι → C) (l : ∀ i, Fin (k i) → ι) :
    (F.refinement G).IsLabeling Θ (Sigma.uncurry l ∘ finSigmaFinEquiv.symm) ↔
      ∀ i, (G i).IsLabeling Θ (l i) := by
  rw [isLabeling_iff, ← finSigmaFinEquiv.forall_congr_right, Sigma.forall]
  simp only [piece_refinement, Function.comp_apply, Equiv.symm_apply_apply,
    isLabeling_iff]
  -- Cancel the equivalence first. On the resulting pair, Sigma.uncurry l computes to l i j.
  rfl

/-- Any choice of labelings of the successive blocks gives a labeling of the refinement
whose count vector is the sum of the individual count vectors. -/
theorem exists_labeling_refinement (l : ∀ i, Fin (k i) → ι)
    (hl : ∀ i, (G i).IsLabeling Θ (l i)) :
    ∃ r, (F.refinement G).IsLabeling Θ r ∧
      (∑ t, Finsupp.single (r t) 1 : ι →₀ ℕ) = ∑ i, ∑ j, Finsupp.single (l i j) 1 := by
  refine ⟨_, (F.isLabeling_refinement G Θ l).mpr hl, ?_⟩
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  -- After cancellation, Sigma.uncurry l on each pair reduces inside Finsupp.single.
  rfl

/-- If every representative has a chosen labeled flag, replace each occurrence of that
representative by its chosen flag. The count vector of the resulting flag is the linear
combination of the inner count vectors with the outer counts as coefficients. -/
theorem IsLabeling.exists_refinement {κ : Type*} {Ψ : κ → C} {F : FiniteFlag E Q X n}
    {l : Fin n → ι} (hl : F.IsLabeling Θ l) {d : ι → ℕ}
    (H : ∀ i, FiniteFlag E P (Θ i) (d i)) (r : ∀ i, Fin (d i) → κ)
    (hr : ∀ i, (H i).IsLabeling Ψ (r i)) :
    ∃ (e : ∀ i, F.piece i ≅ Θ (l i)) (t : Fin (∑ i, d (l i)) → κ),
      (F.refinement fun i ↦ (H (l i)).ofIso (e i).symm).IsLabeling Ψ t ∧
      (∑ j, Finsupp.single (t j) 1 : κ →₀ ℕ) =
        Finsupp.linearCombination ℕ (fun i ↦ ∑ j, Finsupp.single (r i j) 1)
          (∑ i, Finsupp.single (l i) 1) := by
  let e (i : Fin n) := ((isLabeling_iff ..).mp hl i).some
  obtain ⟨t, ht, he⟩ := F.exists_labeling_refinement
    (fun i ↦ (H (l i)).ofIso (e i).symm) (fun i ↦ r (l i))
    (Θ := Ψ) (fun i ↦ (isLabeling_ofIso ..).mpr (hr (l i)))
  exact ⟨e, t, ht, by simp only [he, map_sum, Finsupp.linearCombination_single, one_smul]⟩

end TauCeti.ExactStructure.FiniteFlag
