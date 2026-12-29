/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.UnipotentChar
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# The graded Bessel group and unipotent character of the split form

For a string of odd length `2ϱ + 1`, the graded Gram matrix `gradedGram X (2ϱ + 1) N` is the split
form `splitGram ϱ (middleGram N)` read in the basis `gradedSplitEquiv X ϱ`
(`TauCeti.splitGramGrading`). In these coordinates the grade of a basis vector is `2ϱ - 2ℓ`, for
`ℓ` its level (`TauCeti.two_mul_splitLevel_gradedSplitEquiv`), the string vectors of grade `≥ 0` are
the frame `e₀, …, e_{ϱ-1}, z` (`TauCeti.gradedSplitEquiv_inr_eq_besselFrame`), and the graded
Bessel group is the Bessel subgroup `S` of the split form.

Moreover, the graded shift `gradedShift X (2ϱ + 1) N c`, read in the split-form coordinates, is
`c • besselTraceMatrix ϱ (middleGram N)` (`TauCeti.submatrix_gradedShift_gradedSplitEquiv_symm`).
Consequently, for `g ∈ besselS`, the graded unipotent character of `g` is
`ψ (c * (σ(g) - star σ(g)))` (`TauCeti.gradedUnipotentChar_splitGramGrading_of_mem_besselS`), and
when `ψ` is invariant under `star`, `2` is invertible, `star j = -j`, and `star c = c`, twisting
`ψ` by `⅟2 * j` identifies the graded unipotent character with the simple-root character
`ψ (j * c * σ(g))` (`TauCeti.gradedUnipotentChar_mulShift_splitGramGrading_of_mem_besselS`).

## Main results

* `TauCeti.splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff`: an isometry of the split
  form lies in `besselS` if and only if its graded coordinates lie in the graded Bessel group.
* `TauCeti.map_besselS_splitGramGrading_unitaryGroupEquiv`: the graded coordinates carry `besselS`
  onto `gradedBesselGroup X (2ϱ + 1) N`.
* `TauCeti.submatrix_gradedShift_gradedSplitEquiv_symm`: the graded shift in split-form coordinates
  is `c • besselTraceMatrix ϱ (middleGram N)`.
* `TauCeti.trace_gradedShift_mul_splitGramGrading`,
  `TauCeti.trace_gradedShift_mul_splitGramGrading_of_mem_besselS`: the trace of the graded shift
  against an isometry of the split form in terms of `besselSimpleRootSum`.
* `TauCeti.gradedUnipotentChar_splitGramGrading`,
  `TauCeti.gradedUnipotentChar_splitGramGrading_of_mem_besselS`,
  `TauCeti.gradedUnipotentChar_mulShift_splitGramGrading_of_mem_besselS`: identification of the
  graded unipotent character with the Bessel simple-root character on `besselS`.

## Attribution

This compares two forms of the Bessel group `R = U ⋊ H` and its unipotent character that
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean) uses side by
side: the global Bessel group of a grading (`New.Grading.besselGroup` in
`src/Lib/Weil/Periods/Grading.lean`) and the local group `𝔰.besselGraph` at a real place, which
`New.Filling.Fits.besselRealToPi` in `src/New/Spanning/Unfolding/BesselFormula.lean` matches place
by place. The shift and unipotent-character comparisons are adapted from
`New.Filling.Fits.shift_eq_smul_besselCharMatrix` and
`New.Filling.Fits.besselChar_eq_unipotentChar` in `src/New/Spanning/Unfolding/SeriesPeriod.lean` of
the same repository and commit, here formulated over any commutative star ring.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {X : Type*} [Fintype X] [DecidableEq X] {ϱ : ℕ}
  {N : R}

/-- **The graded Bessel group of the split form is `besselS`.** An isometry `g` of
`splitGram ϱ (middleGram N)` lies in the Bessel subgroup `besselS` if and only if its matrix in the
graded coordinates of `splitGramGrading X ϱ N` lies in the graded Bessel group. -/
theorem splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))} :
    (splitGramGrading X ϱ N).unitaryGroupEquiv g ∈ gradedBesselGroup X (2 * ϱ + 1) N ↔
      g ∈ besselS ϱ (middleGram (κ := X) N) := by
  simp only [mem_gradedBesselGroup_iff, Matrix.Grading.coe_unitaryGroupEquiv,
    splitGramGrading_indexEquiv, Equiv.symm_symm, submatrix_apply, gradedGrade_inr]
  constructor
  · refine fun h ↦ mem_partialUnitriangularSubgroup.2 fun i j hij hj ↦ ?_
    obtain ⟨hjf, hjl⟩ := hj.resolve_right (lt_irrefl _)
    obtain ⟨b, -, rfl⟩ := exists_besselFrame_eq_of_besselFloor_lt hjf hjl le_rfl
    obtain ⟨i, rfl⟩ := (gradedSplitEquiv X ϱ).surjective i
    have hb : (b : ℕ) ≤ ϱ := Nat.lt_succ_iff.1 b.isLt
    have ha := gradedSplitEquiv_inr_eq_besselFrame (X := X) (a := ⟨b, by omega⟩) hb
    have hi := two_mul_splitLevel_gradedSplitEquiv ϱ i
    rw [splitLevel_besselFrame] at hij
    rw [← ha]
    simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using
      h i ⟨b, by omega⟩ (by push_cast; omega) (by push_cast; omega)
  · intro hg i b hb0 hib
    have hb : b.val ≤ ϱ := by omega
    obtain ⟨i, rfl⟩ := (gradedSplitEquiv X ϱ).symm.surjective i
    have hi := two_mul_splitLevel_gradedSplitEquiv ϱ ((gradedSplitEquiv X ϱ).symm i)
    rw [Equiv.apply_symm_apply] at hi ⊢
    have h_eq := apply_besselFrame_of_mem_partialUnitriangularSubgroup hg
      (b := ⟨b, by omega⟩) (by simp; omega) (k := i) (by push_cast at hib ⊢; omega)
    rw [← gradedSplitEquiv_inr_eq_besselFrame hb] at h_eq
    rw [h_eq]
    simp only [Matrix.one_apply, Equiv.symm_apply_eq]

/-- The graded coordinates of `splitGramGrading X ϱ N` carry the Bessel subgroup `besselS` of the
split form onto the graded Bessel group. -/
theorem map_besselS_splitGramGrading_unitaryGroupEquiv :
    (besselS ϱ (middleGram (κ := X) N)).map
        (splitGramGrading X ϱ N).unitaryGroupEquiv.toMonoidHom =
      gradedBesselGroup X (2 * ϱ + 1) N := by
  ext g
  rw [Subgroup.mem_map_equiv, ← splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff,
    MulEquiv.apply_symm_apply]

/-! ### The graded shift and unipotent character in split-form coordinates -/

omit [StarRing R] [Fintype X] in
private lemma splitGram_middleGram_besselFrame_succ (a : Fin ϱ) (j : BesselIndex ϱ X) :
    splitGram ϱ (middleGram (κ := X) N) (besselFrame a.succ) j =
      match j with
      | .inr (.inl (.inr ())) => if (a : ℕ) + 1 = ϱ then -N else 0
      | .inr (.inr b) => if (b : ℕ) = a + 1 then 1 else 0
      | _ => 0 := by
  by_cases h : (a : ℕ) + 1 < ϱ
  · rw [besselFrame_eq_inl h, splitGram_apply_inl]
    rcases j with b | (y | ⟨⟩) | b <;>
      simp [Matrix.one_apply, Fin.ext_iff, show (a : ℕ) + 1 ≠ ϱ by omega, eq_comm]
  · have hlast : a.succ = Fin.last ϱ := Fin.ext (by simp; omega)
    rw [hlast, besselFrame_last, BesselIndex.z]
    rcases j with b | (y | ⟨⟩) | b
    · simp
    · simp
    · simp [show (a : ℕ) + 1 = ϱ by omega]
    · simp [show (b : ℕ) ≠ a + 1 by omega]

omit [StarRing R] in
/-- **The graded shift in split-form coordinates is `c • besselTraceMatrix ϱ (middleGram N)`.** -/
theorem submatrix_gradedShift_gradedSplitEquiv_symm (c : R) :
    (gradedShift X (2 * ϱ + 1) N c).submatrix (gradedSplitEquiv X ϱ).symm
        (gradedSplitEquiv X ϱ).symm =
      c • besselTraceMatrix ϱ (middleGram (κ := X) N) := by
  have hsingle (a : Fin ϱ) (i j : BesselIndex ϱ X) :
      (single (.inr (.inr a)) (besselFrame (κ := X) a.succ) (1 : R) *
          splitGram ϱ (middleGram (κ := X) N)) i j =
        if i = .inr (.inr a) then splitGram ϱ (middleGram (κ := X) N) (besselFrame a.succ) j
        else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (besselFrame a.succ)]
    · by_cases hi : i = .inr (.inr a) <;> simp [hi, eq_comm]
    · intro k _ hk; simp [hk.symm]
    · simp
  have hframe (a : Fin ϱ) :
      (∀ b : Fin ϱ, besselFrame (κ := X) a.succ = .inl b ↔ (b : ℕ) = a + 1) ∧
      (besselFrame (κ := X) a.succ = .inr (.inl (.inr ())) ↔ (a : ℕ) + 1 = ϱ) ∧
      (∀ x : X, besselFrame (κ := X) a.succ ≠ .inr (.inl (.inl x))) ∧
      (∀ b : Fin ϱ, besselFrame (κ := X) a.succ ≠ .inr (.inr b)) := by
    by_cases h : (a : ℕ) + 1 < ϱ
    · rw [besselFrame_eq_inl h]
      exact ⟨fun b ↦ by simp [Fin.ext_iff, eq_comm],
        by simp [show (a : ℕ) + 1 ≠ ϱ by omega], fun _ ↦ by simp, fun _ ↦ by simp⟩
    · rw [show a.succ = Fin.last ϱ from Fin.ext (by simp; omega), besselFrame_last, BesselIndex.z]
      exact ⟨fun b ↦ by simp [show (b : ℕ) ≠ a + 1 by omega],
        by simp; omega, fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hsum (P : Fin ϱ → Prop) [DecidablePred P] (b : Fin ϱ) :
      (∑ x : Fin ϱ, if P x ∧ x = b then (1 : R) else 0) = if P b then 1 else 0 := by
    rw [Finset.sum_eq_single b] <;> simp +contextual
  ext i j
  simp only [submatrix_apply, Matrix.smul_apply, smul_eq_mul, besselTraceMatrix_def,
    Matrix.sum_apply, Matrix.add_apply, hsingle, single_apply, besselFrame_castSucc,
    splitGram_middleGram_besselFrame_succ]
  rcases i with a | (x | ⟨⟩) | a <;> rcases j with b | (y | ⟨⟩) | b <;>
    simp only [gradedSplitEquiv_symm_inl, gradedSplitEquiv_symm_inr_inl_inl,
      gradedSplitEquiv_symm_inr_inl_inr, gradedSplitEquiv_symm_inr_inr,
      gradedShift_inl, gradedShift_inr_inl, gradedShift_inr_inr, gradedShiftCoeff_def,
      fun a ↦ (hframe a).1, fun a ↦ (hframe a).2.1, fun a ↦ (hframe a).2.2.1,
      fun a ↦ (hframe a).2.2.2, hsum, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
      and_false, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, mul_ite, mul_one, mul_zero, mul_neg]
  all_goals split_ifs <;> first | (ring; done) | (exfalso; omega)

/-- **The trace of the graded shift against an isometry of the split form** is
`c * (σ(g) + star σ(g⁻¹))`. -/
theorem trace_gradedShift_mul_splitGramGrading (c : R)
    (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))) :
    (gradedShift X (2 * ϱ + 1) N c *
        (((splitGramGrading X ϱ N).unitaryGroupEquiv g : GL (X ⊕ Fin (2 * ϱ + 1)) R) :
          Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) R)).trace =
      c * (besselSimpleRootSum g + star (besselSimpleRootSum g⁻¹)) := by
  rw [Matrix.Grading.coe_unitaryGroupEquiv, splitGramGrading_indexEquiv, Equiv.symm_symm,
    ← trace_reindex_self (gradedSplitEquiv X ϱ), reindex_apply,
    ← submatrix_mul_equiv _ _ _ (gradedSplitEquiv X ϱ).symm _,
    submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
    submatrix_gradedShift_gradedSplitEquiv_symm, smul_mul_assoc, trace_smul, smul_eq_mul,
    trace_besselTraceMatrix_mul]

/-- On `besselS`, the trace of the graded shift against `g` is `c * (σ(g) - star σ(g))`. -/
theorem trace_gradedShift_mul_splitGramGrading_of_mem_besselS (c : R)
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))}
    (hg : g ∈ besselS ϱ (middleGram (κ := X) N)) :
    (gradedShift X (2 * ϱ + 1) N c *
        (((splitGramGrading X ϱ N).unitaryGroupEquiv g : GL (X ⊕ Fin (2 * ϱ + 1)) R) :
          Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) R)).trace =
      c * (besselSimpleRootSum g - star (besselSimpleRootSum g)) := by
  rw [trace_gradedShift_mul_splitGramGrading, besselSimpleRootSum_inv hg, star_neg, sub_eq_add_neg]

/-- **The graded unipotent character on the split form** is `ψ (c * (σ(g) + star σ(g⁻¹)))`. -/
theorem gradedUnipotentChar_splitGramGrading {M : Type*} [Monoid M] (c : R) (ψ : AddChar R M)
    (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))) :
    gradedUnipotentChar X (2 * ϱ + 1) N c ψ ((splitGramGrading X ϱ N).unitaryGroupEquiv g) =
      ψ (c * (besselSimpleRootSum g + star (besselSimpleRootSum g⁻¹))) := by
  rw [gradedUnipotentChar_apply, trace_gradedShift_mul_splitGramGrading]

/-- On `besselS`, the graded unipotent character is `ψ (c * (σ(g) - star σ(g)))`. -/
theorem gradedUnipotentChar_splitGramGrading_of_mem_besselS {M : Type*} [Monoid M] (c : R)
    (ψ : AddChar R M) {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))}
    (hg : g ∈ besselS ϱ (middleGram (κ := X) N)) :
    gradedUnipotentChar X (2 * ϱ + 1) N c ψ ((splitGramGrading X ϱ N).unitaryGroupEquiv g) =
      ψ (c * (besselSimpleRootSum g - star (besselSimpleRootSum g))) := by
  rw [gradedUnipotentChar_apply, trace_gradedShift_mul_splitGramGrading_of_mem_besselS c hg]

/-- **Identification of the twisted graded unipotent character with the Bessel simple-root
character.** When `2` is invertible in `R`, `ψ` is invariant under `star`, `star j = -j`, and
`star c = c`, twisting `ψ` by `⅟2 * j` turns the graded unipotent character on `besselS` into
`ψ (j * c * σ(g))`. -/
theorem gradedUnipotentChar_mulShift_splitGramGrading_of_mem_besselS {M : Type*} [CommMonoid M]
    [Invertible (2 : R)] {j c : R} (hj : star j = -j) (hc : star c = c) {ψ : AddChar R M}
    (hψ : ∀ a, ψ (star a) = ψ a)
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))}
    (hg : g ∈ besselS ϱ (middleGram (κ := X) N)) :
    gradedUnipotentChar X (2 * ϱ + 1) N c (ψ.mulShift (⅟2 * j))
        ((splitGramGrading X ϱ N).unitaryGroupEquiv g) =
      ψ (j * c * besselSimpleRootSum g) := by
  rw [gradedUnipotentChar_splitGramGrading_of_mem_besselS c _ hg, AddChar.mulShift_apply]
  have hstar : star (j * c * besselSimpleRootSum g) = -(j * c * star (besselSimpleRootSum g)) := by
    rw [star_mul, star_mul, hc, hj]
    ring
  have hhalf : ⅟2 * j * (c * (besselSimpleRootSum g - star (besselSimpleRootSum g))) =
      (⅟2 : R) • (j * c * besselSimpleRootSum g + star (j * c * besselSimpleRootSum g)) := by
    rw [hstar, smul_eq_mul]
    ring
  rw [hhalf, AddChar.map_invOf_two_smul_add_star R ψ hψ]

end TauCeti
