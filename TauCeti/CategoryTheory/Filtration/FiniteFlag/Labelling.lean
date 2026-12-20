/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Class

/-!
# Labellings under concatenation and refinement

A labelling survives transport of a flag along an isomorphism. For concatenation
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

/-- Transport of the ambient object preserves precisely the same labellings. -/
@[simp]
lemma isLabelling_ofIso (F : FiniteFlag E P X n) (e : X ≅ Y) (Θ : ι → C) (l : Fin n → ι) :
    (F.ofIso e).IsLabelling Θ l ↔ F.IsLabelling Θ l := by
  simp only [isLabelling_iff, piece_ofIso]

/-- Enlarging the allowed factor class leaves all labellings unchanged. -/
@[simp]
lemma isLabelling_ofLE (F : FiniteFlag E P X n) (h : P ≤ Q) (Θ : ι → C) (l : Fin n → ι) :
    (F.ofLE h).IsLabelling Θ l ↔ F.IsLabelling Θ l := by
  simp only [isLabelling_iff, piece_ofLE]

/-- A one-step flag is labelled by a representative of its ambient object. -/
@[simp]
lemma isLabelling_single (E : ExactStructure C) (hX : P X) (Θ : ι → C) (l : Fin 1 → ι) :
    (single E hX).IsLabelling Θ l ↔ Nonempty (X ≅ Θ (l 0)) := by
  simp only [isLabelling_iff, piece_single, Fin.forall_fin_one]

/-- The extra label of a flag extended by one step represents the new quotient. -/
@[simp]
lemma isLabelling_snoc (F : FiniteFlag E P S.X₁ n) (hS : E.Conflation S) (h : P S.X₃)
    (Θ : ι → C) (l : Fin n → ι) (j : ι) :
    (F.snoc hS h).IsLabelling Θ (Fin.snoc l j) ↔
      F.IsLabelling Θ l ∧ Nonempty (S.X₃ ≅ Θ j) := by
  rw [isLabelling_iff, piece_snoc, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, isLabelling_iff]

/-- Concatenation of labels matches concatenation of flags along a conflation. -/
@[simp]
lemma isLabelling_append (F : FiniteFlag E P S.X₁ m) (hS : E.Conflation S)
    (G : FiniteFlag E P S.X₃ n) (Θ : ι → C) (l : Fin m → ι) (r : Fin n → ι) :
    (F.append hS G).IsLabelling Θ (Fin.append l r) ↔
      F.IsLabelling Θ l ∧ G.IsLabelling Θ r := by
  rw [isLabelling_iff, piece_append, Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right, isLabelling_iff]

variable (F : FiniteFlag E Q X n) {k : Fin n → ℕ}
  (G : ∀ i, FiniteFlag E P (F.piece i) (k i))

/-- The labels of the refined flag, in block order, are valid exactly when they label
each block separately. -/
@[simp]
lemma isLabelling_refinement (Θ : ι → C) (l : ∀ i, Fin (k i) → ι) :
    (F.refinement G).IsLabelling Θ (Sigma.uncurry l ∘ finSigmaFinEquiv.symm) ↔
      ∀ i, (G i).IsLabelling Θ (l i) := by
  rw [isLabelling_iff, ← finSigmaFinEquiv.forall_congr_right, Sigma.forall]
  simp only [piece_refinement, Function.comp_apply, Equiv.symm_apply_apply,
    isLabelling_iff]
  rfl

/-- Any choice of labellings of the successive blocks gives a labelling of the refinement
whose count vector is the sum of the individual count vectors. -/
theorem exists_labelling_refinement (l : ∀ i, Fin (k i) → ι)
    (hl : ∀ i, (G i).IsLabelling Θ (l i)) :
    ∃ r, (F.refinement G).IsLabelling Θ r ∧
      (∑ t, Finsupp.single (r t) 1 : ι →₀ ℕ) = ∑ i, ∑ j, Finsupp.single (l i j) 1 := by
  refine ⟨_, (F.isLabelling_refinement G Θ l).mpr hl, ?_⟩
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

/-- If every representative has a chosen labelled flag, replace each occurrence of that
representative by its chosen flag. The count vector of the resulting flag is the linear
combination of the inner count vectors with the outer counts as coefficients. -/
theorem IsLabelling.exists_refinement {κ : Type*} {Ψ : κ → C} {F : FiniteFlag E Q X n}
    {l : Fin n → ι} (hl : F.IsLabelling Θ l) {d : ι → ℕ}
    (H : ∀ i, FiniteFlag E P (Θ i) (d i)) (r : ∀ i, Fin (d i) → κ)
    (hr : ∀ i, (H i).IsLabelling Ψ (r i)) :
    ∃ (e : ∀ i, F.piece i ≅ Θ (l i)) (t : Fin (∑ i, d (l i)) → κ),
      (F.refinement fun i ↦ (H (l i)).ofIso (e i).symm).IsLabelling Ψ t ∧
      (∑ j, Finsupp.single (t j) 1 : κ →₀ ℕ) =
        Finsupp.linearCombination ℕ (fun i ↦ ∑ j, Finsupp.single (r i j) 1)
          (∑ i, Finsupp.single (l i) 1) := by
  let e (i : Fin n) := ((isLabelling_iff ..).mp hl i).some
  obtain ⟨t, ht, he⟩ := F.exists_labelling_refinement
    (fun i ↦ (H (l i)).ofIso (e i).symm) (fun i ↦ r (l i))
    (Θ := Ψ) (fun i ↦ (isLabelling_ofIso ..).mpr (hr (l i)))
  exact ⟨e, t, ht, by simp only [he, map_sum, Finsupp.linearCombination_single, one_smul]⟩

end TauCeti.ExactStructure.FiniteFlag
