/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.FiniteType.Cartan

/-!
# Exceptional labels in positive definite Coxeter diagrams

For a connected positive definite diagram of finite rank, capping labels at four
sends any edge with a larger original label to the
double edge of B or F₄. The chains with labels 3,6 and 3,5,3 and 3,3,3,5 exclude
all such increases except the dihedral types, H₃ and H₄. This gives existence
in Davis, *The Geometry and Topology of Coxeter Groups*, Theorem C.1.2.
-/

public section

open Matrix Real TauCeti

namespace CoxeterMatrix

private def chain36 : CoxeterMatrix (Fin 3) where
  M := !![1, 3, 2; 3, 1, 6; 2, 6, 1]
  off_diagonal := by intro i j; fin_cases i <;> fin_cases j <;> decide

private def chain353 : CoxeterMatrix (Fin 4) where
  M := !![1, 3, 2, 2; 3, 1, 5, 2; 2, 5, 1, 3; 2, 2, 3, 1]
  off_diagonal := by intro i j; fin_cases i <;> fin_cases j <;> decide

private def chain3335 : CoxeterMatrix (Fin 5) where
  M := !![1, 3, 2, 2, 2; 3, 1, 3, 2, 2; 2, 3, 1, 3, 2; 2, 2, 3, 1, 5; 2, 2, 2, 5, 1]
  off_diagonal := by intro i j; fin_cases i <;> fin_cases j <;> decide

private theorem not_posDef_chain36 : ¬ chain36.geometricForm.toQuadraticMap.PosDef := by
  apply chain36.not_geometricForm_posDef_of_dotProduct_mulVec_nonpos ![1 / 2, 1, √3 / 2]
    (Function.ne_iff.mpr ⟨1, by simp⟩)
  apply le_of_eq
  norm_num [mulVec, dotProduct, Fin.sum_univ_three, chain36, cos_pi_div_three, cos_pi_div_six]
  linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem not_posDef_chain353 : ¬ chain353.geometricForm.toQuadraticMap.PosDef := by
  apply chain353.not_geometricForm_posDef_of_dotProduct_mulVec_nonpos ![1, 2, 2, 1]
    (Function.ne_iff.mpr ⟨0, by simp⟩)
  refine le_trans (le_of_eq (b := 4 - 2 * √5) ?_) ?_
  · norm_num [mulVec, dotProduct, Fin.sum_univ_four, chain353, cos_pi_div_three, cos_pi_div_five]
    ring
  · nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem not_posDef_chain3335 : ¬ chain3335.geometricForm.toQuadraticMap.PosDef := by
  apply chain3335.not_geometricForm_posDef_of_dotProduct_mulVec_nonpos ![1, 2, 3, 4, 3]
    (Function.ne_iff.mpr ⟨0, by simp⟩)
  refine le_trans (le_of_eq (b := 13 - 6 * √5) ?_) ?_
  · norm_num [mulVec, dotProduct, Fin.sum_univ_five, chain3335, cos_pi_div_three, cos_pi_div_five]
    ring
  · nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

variable {ι : Type*}

private theorem apply_eq_of_min_eq {M N : CoxeterMatrix ι}
    (he : ∀ i j, min (M i j) 4 = N i j)
    (hu : ∀ i j a b, N i j = 4 → N a b = 4 → i = a ∧ j = b ∨ i = b ∧ j = a)
    {a b : ι} (hab : 4 ≤ M a b) (i j : ι) :
    M i j = if N i j = 4 then M a b else N i j := by
  split_ifs with h
  · rcases hu i j a b h (by rw [← he]; omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact M.symmetric _ _
  · rw [← he] at h ⊢
    omega

private theorem bounds_of_B {n m : ℕ} {M : CoxeterMatrix (Fin n)}
    (hp : M.geometricForm.toQuadraticMap.PosDef) (hm : 5 ≤ m)
    (he : ∀ i j, M i j = if CoxeterMatrix.B n i j = 4 then m else CoxeterMatrix.B n i j) :
    n ≤ 4 ∧ (3 ≤ n → m = 5) := by
  constructor
  · by_contra! h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    apply not_posDef_chain3335
    refine chain3335.geometricForm_posDef_of_le (f := Fin.natAdd k) ?_ hp
    intro i j
    rw [he, B_natAdd]
    fin_cases i <;> fin_cases j <;> norm_num [chain3335, CoxeterMatrix.B] <;> omega
  · intro hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    by_contra h
    apply not_posDef_chain36
    refine chain36.geometricForm_posDef_of_le (f := Fin.natAdd k) ?_ hp
    intro i j
    rw [he, B_natAdd]
    fin_cases i <;> fin_cases j <;> norm_num [chain36, CoxeterMatrix.B] <;> omega

private theorem exists_of_min_B {n : ℕ} {M : CoxeterMatrix (Fin n)}
    (hp : M.geometricForm.toQuadraticMap.PosDef)
    (he : ∀ i j, min (M i j) 4 = CoxeterMatrix.B n i j)
    {a b : Fin n} (hab : 5 ≤ M a b) :
    ∃ t : FiniteCoxeterType, t.Valid ∧
      ∃ e : Fin n ≃ Fin t.rank, ∀ i j, M i j = t.coxeterMatrix (e i) (e j) := by
  have h := apply_eq_of_min_eq he (@B_apply_eq_four_unique n) (le_trans (by decide : 4 ≤ 5) hab)
  obtain ⟨hu, hm⟩ := bounds_of_B hp hab h
  have hne : a ≠ b := by rintro rfl; simp at hab
  have hl : 2 ≤ n := by omega
  interval_cases n
  · refine ⟨.I (M a b), FiniteCoxeterType.valid_I.mpr hab, Equiv.refl _, fun i j ↦ ?_⟩
    obtain rfl | hij := eq_or_ne i j
    · simp
    have h4 : CoxeterMatrix.B 2 i j = 4 := by
      revert hij
      fin_cases i <;> fin_cases j <;> decide
    rw [h i j, ite_eq_left h4]
    exact (FiniteCoxeterType.coxeterMatrix_I_apply_of_ne (m := M a b) (by omega)
      ((Equiv.refl (Fin 2)).injective.ne hij)).symm
  · refine ⟨.H3, by simp, Equiv.refl _, fun i j ↦ ?_⟩
    rw [h, hm (by decide), FiniteCoxeterType.coxeterMatrix_H3]
    fin_cases i <;> fin_cases j <;> decide
  · refine ⟨.H4, by simp, Equiv.refl _, fun i j ↦ ?_⟩
    rw [h, hm (by decide), FiniteCoxeterType.coxeterMatrix_H4]
    fin_cases i <;> fin_cases j <;> decide

private theorem le_four_of_min_F₄ {M : CoxeterMatrix (Fin 4)}
    (hp : M.geometricForm.toQuadraticMap.PosDef)
    (he : ∀ i j, min (M i j) 4 = F₄ i j) (a b : Fin 4) : M a b ≤ 4 := by
  by_contra! h
  have he' := apply_eq_of_min_eq he @F₄_apply_eq_four_unique h.le
  apply not_posDef_chain353
  refine chain353.geometricForm_posDef_of_le (f := id) ?_ hp
  intro i j
  rw [id_eq, id_eq, he' i j]
  fin_cases i <;> fin_cases j <;> norm_num [chain353, F₄] <;> omega

/-- Every connected positive definite Coxeter matrix of finite rank is a standard
finite type up to relabelling. -/
theorem exists_finiteCoxeterType [Finite ι] (M : CoxeterMatrix ι)
    (hc : M.graph.Connected) (hp : M.geometricForm.toQuadraticMap.PosDef) :
    ∃ t : FiniteCoxeterType, t.Valid ∧
      ∃ e : ι ≃ Fin t.rank, ∀ i j, M i j = t.coxeterMatrix (e i) (e j) := by
  obtain ⟨t, ht, e, he⟩ := M.exists_dynkinType_min_four hc hp
  by_cases hb : ∀ i j, M i j ≤ 4
  · refine ⟨t.toFiniteCoxeterType, ht.toFiniteCoxeterType,
      e.trans (finCongr t.rank_toFiniteCoxeterType.symm), fun i j ↦ ?_⟩
    simpa only [Equiv.trans_apply, finCongr_apply,
      DynkinType.coxeterMatrix_toFiniteCoxeterType_apply,
      min_eq_left (hb i j)] using he i j
  push Not at hb
  obtain ⟨a, b, hab⟩ := hb
  have h4 : t.coxeterMatrix (e a) (e b) = 4 := by rw [← he, min_eq_right hab.le]
  have hn : ¬t.IsSimplyLaced := by
    intro hs
    have hne : e a ≠ e b := by intro h; rw [h, diagonal] at h4; omega
    have h3 := DynkinType.coxeterMatrix_apply_eq_three_of_adj hs
      (t.coxeterMatrix.graph_adj.mpr ⟨hne, by omega⟩)
    omega
  have hp' := (M.reindex e).geometricForm_posDef_of_eq (f := e.symm)
    (M.reindex_apply e) hp
  have he' (i j) : min (M.reindex e i j) 4 = t.coxeterMatrix i j := by
    rw [reindex_apply, he, e.apply_symm_apply, e.apply_symm_apply]
  have hab' : 5 ≤ M.reindex e (e a) (e b) := by simpa [reindex_apply] using Nat.succ_le_of_lt hab
  cases t with
  | B n | C n =>
    simp only [DynkinType.coxeterMatrix_B, DynkinType.coxeterMatrix_C] at he'
    obtain ⟨u, hu, f, hf⟩ := exists_of_min_B hp' he' hab'
    refine ⟨u, hu, e.trans f, fun i j ↦ ?_⟩
    simpa only [reindex_apply, Equiv.symm_apply_apply, Equiv.trans_apply] using hf (e i) (e j)
  | F4 =>
    rw [DynkinType.coxeterMatrix_F4] at he'
    exact absurd (le_four_of_min_F₄ hp' he' (e a) (e b)) (by omega)
  | G2 =>
    have h := he' (0 : Fin 2) (1 : Fin 2)
    rw [DynkinType.coxeterMatrix_G2, G₂_eq_I, I_apply_of_ne _ (by decide)] at h
    omega
  | _ => simp at hn

end CoxeterMatrix
