/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.Orientation
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic

import TauCeti.Algebra.Cluster.ExchangeMatrix.Symmetrizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-type Cartan companions and 2-finiteness

This file applies the mutation invariance of positive definite quasi-Cartan companions and
chordless-cycle orientation from `TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.Orientation`
to deduce that every finite-rank skew-symmetrizable integer matrix whose mutation class contains a
matrix with a finite-type Cartan companion is 2-finite.

## Main results

* `Matrix.IsSkewSymmetrizer.posDef_symmetrization_cartanCompanion_of_isFiniteType`: a finite-type
  Cartan companion `B.cartanCompanion` has positive definite symmetrization under any positive
  skew-symmetrizer `s` of `B`.
* `Matrix.IsSkewSymmetrizer.exists_posDef_isQuasiCartanCompanion_matrixMutationWord`: every matrix
  in the mutation class of `B` admits a positive definite quasi-Cartan companion and has all
  chordless cycles coherently oriented when `B.cartanCompanion` is of finite type.
* `Matrix.IsSkewSymmetrizer.isTwoFinite_diagram_of_isFiniteType`: if `B.cartanCompanion` is of
  finite type, then `h.diagram` is 2-finite.
* `Matrix.IsSkewSymmetrizer.forall_abs_matrixMutationWord_mul_le_three_of_exists_isFiniteType` and
  `TauCeti.ExchangeMatrix.forall_abs_matrixMutationWord_mul_le_three_of_exists_isFiniteType`:
  if some matrix in the mutation class of `B` has a finite-type Cartan companion, then every matrix
  in the mutation class satisfies `|B' i j * B' j i| ≤ 3` for all `i ≠ j`.
* `TauCeti.exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff` and
  `TauCeti.exists_isFiniteType_cartanCompanion_matrixMutationWord_submatrix_iff`: reaching a
  finite-type Cartan companion is invariant under mutation and simultaneous relabelling.
* `Matrix.IsSkewSymmetrizer.det_cartanCompanion_matrixMutationWord_eq`: when a finite-type
  mutation class reaches another acyclic Cartan companion, the two Cartan companions have the same
  determinant.

## References

* M. Barot, C. Geiss, and A. Zelevinsky, *Cluster algebras of finite type and positive
  symmetrizable matrices*, J. London Math. Soc. (2) 73 (2006), 545–564.
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Invent. Math. 154 (2003), 63–121, Theorem 1.8.
-/

public section

open Matrix TauCeti

namespace Matrix.IsSkewSymmetrizer

section FiniteTypeTwoFinite

variable {K : Type*} {B : Matrix K K ℤ} {s : K → ℤ}

private theorem skew_of_cartanCompanion_posDef [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) {d : K → ℚ}
    (hpd : (Matrix.of fun i j ↦ d i * (B.cartanCompanion i j : ℚ)).PosDef) (i j : K) :
    d i * (B i j : ℚ) = -(d j * (B j i : ℚ)) := by
  have hsym := hpd.isHermitian.apply i j
  simp only [Matrix.of_apply, star_trivial] at hsym
  by_cases hij : i = j
  · subst hij; simp [h.apply_self i]
  · rcases lt_trichotomy (B i j) 0 with hneg | hz | hpos
    · have hji : 0 < B j i := (h.apply_pos_iff (i := j) (j := i)).mpr hneg
      simp only [cartanCompanion_apply_of_ne _ hij, cartanCompanion_apply_of_ne _ (Ne.symm hij),
        abs_of_neg hneg, abs_of_pos hji, Int.cast_neg] at hsym
      linarith
    · have hji : B j i = 0 := h.apply_eq_zero_iff.mp hz
      simp [hz, hji]
    · have hji : B j i < 0 := (h.apply_pos_iff (i := i) (j := j)).mp hpos
      simp only [cartanCompanion_apply_of_ne _ hij, cartanCompanion_apply_of_ne _ (Ne.symm hij),
        abs_of_pos hpos, abs_of_neg hji, neg_neg, Int.cast_neg] at hsym
      linarith

open scoped Classical in
private theorem quad_symmetrization_cartanCompanion_eq [Fintype K] [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) {d : K → ℚ}
    (c : (SimpleGraph.fromRel (fun i j : K ↦ B i j ≠ 0)).ConnectedComponent → ℚ)
    (hs_eq : ∀ i : K, (s i : ℚ) =
      c ((SimpleGraph.fromRel (fun i j : K ↦ B i j ≠ 0)).connectedComponentMk i) * d i)
    (x : K → ℚ) :
    let G := SimpleGraph.fromRel (fun i j : K ↦ B i j ≠ 0)
    let xC : G.ConnectedComponent → K → ℚ :=
      fun C i ↦ if G.connectedComponentMk i = C then x i else 0
    star x ⬝ᵥ ((Matrix.of fun i j ↦ (s i : ℚ) * (B.cartanCompanion i j : ℚ)) *ᵥ x) =
      ∑ C : G.ConnectedComponent, c C *
        (star (xC C) ⬝ᵥ ((Matrix.of fun i j ↦ d i * (B.cartanCompanion i j : ℚ)) *ᵥ xC C)) := by
  intro G xC
  have hcomp_eq (i j : K) (hij : B.cartanCompanion i j ≠ 0) :
      G.connectedComponentMk i = G.connectedComponentMk j := by
    by_cases hne : i = j
    · rw [hne]
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        ((h.fromRel_adj_iff i j).mpr (by simpa [hne] using hij))
  simp only [Matrix.dot_mulVec_eq_sum_sum, Matrix.of_apply, star_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ j, x i * ((s i : ℚ) * (B.cartanCompanion i j : ℚ)) * x j
      = ∑ i, ∑ j, c (G.connectedComponentMk i) *
          (x i * (d i * (B.cartanCompanion i j : ℚ)) * x j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hs_eq i]; ring
    _ = ∑ i, ∑ j, ∑ C : G.ConnectedComponent,
          if G.connectedComponentMk i = C then
            c C * (xC C i * (d i * (B.cartanCompanion i j : ℚ)) * xC C j)
          else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ite_true]
        by_cases hij : B.cartanCompanion i j = 0
        · simp [hij]
        · simp only [xC, hcomp_eq i j hij, ite_true]
    _ = ∑ C : G.ConnectedComponent, ∑ j, ∑ i,
          c C * (xC C i * (d i * (B.cartanCompanion i j : ℚ)) * xC C j) := by
        trans ∑ i : K, ∑ C : G.ConnectedComponent, ∑ j : K,
            if G.connectedComponentMk i = C then
              c C * (xC C i * (d i * (B.cartanCompanion i j : ℚ)) * xC C j)
            else 0
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hC
        · rfl
        · simp only [xC, hC, ite_false, zero_mul, mul_zero]

private theorem symmetrization_cartanCompanion_posDef_of_exists [Finite K] [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) {d : K → ℚ} (hd : ∀ i, 0 < d i)
    (hpd : (Matrix.of fun i j ↦ d i * (B.cartanCompanion i j : ℚ)).PosDef) :
    (Matrix.of fun i j ↦ (s i : ℚ) * (B.cartanCompanion i j : ℚ)).PosDef := by
  classical
  let _ := Fintype.ofFinite K
  let G := SimpleGraph.fromRel (fun i j : K ↦ B i j ≠ 0)
  have hd_skew := skew_of_cartanCompanion_posDef h hpd
  have hd_inv (i j : K) : (B i j : ℚ) * (d j)⁻¹ = -((B j i : ℚ) * (d i)⁻¹) := by
    field_simp [(hd i).ne', (hd j).ne']
    linear_combination hd_skew i j
  obtain ⟨c, hc⟩ := h.exists_forall_connectedComponentMk_eq_intCast_mul hd_inv
  have hc_pos : ∀ C : G.ConnectedComponent, 0 < c C :=
    SimpleGraph.ConnectedComponent.forall.mpr fun i ↦ by
      rw [hc]
      exact mul_pos (Int.cast_pos.mpr (h.pos i)) (inv_pos.mpr (hd i))
  have hs_eq (i : K) : (s i : ℚ) = c (G.connectedComponentMk i) * d i := by
    rw [hc, mul_assoc, inv_mul_cancel₀ (hd i).ne', mul_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr h.isQuasiCartanCompanion_cartanCompanion.isSymm_symmetrization)
    fun x hx ↦ ?_
  rw [quad_symmetrization_cartanCompanion_eq h c hs_eq x]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  refine Finset.sum_pos' (fun C _ ↦ mul_nonneg (hc_pos C).le
    (hpd.posSemidef.dotProduct_mulVec_nonneg _))
    ⟨G.connectedComponentMk i₀, Finset.mem_univ _, mul_pos (hc_pos _) (hpd.dotProduct_mulVec_pos
      (Function.ne_iff.mpr ⟨i₀, by simpa [G] using hi₀⟩))⟩

/-- If `B.cartanCompanion` is of finite type, then the symmetrization of `B.cartanCompanion` by
any positive skew-symmetrizer `s` of `B` is positive definite. -/
theorem posDef_symmetrization_cartanCompanion_of_isFiniteType [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) (hft : TauCeti.IsFiniteType B.cartanCompanion) :
    (Matrix.of fun i j ↦ (s i : ℚ) * (B.cartanCompanion i j : ℚ)).PosDef := by
  have := hft.finite
  obtain ⟨d, hd, hpd⟩ := hft.exists_symmetrizer
  exact symmetrization_cartanCompanion_posDef_of_exists h hd hpd

private theorem exists_posDef_isQuasiCartanCompanion_matrixMutationWord_aux [Fintype K]
    [DecidableEq K] (w : List K) :
    ∀ {B : Matrix K K ℤ} (h : B.IsSkewSymmetrizer s) {A : Matrix K K ℤ},
      B.IsQuasiCartanCompanion s A →
      (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef →
      h.diagram.AllChordlessCyclesOriented →
      ∃ A', (matrixMutationWord (Function.Embedding.refl K) B w).IsQuasiCartanCompanion s A' ∧
        (Matrix.of fun i j ↦ (s i : ℚ) * (A' i j : ℚ)).PosDef ∧
        (h.matrixMutationWord w).diagram.AllChordlessCyclesOriented ∧
        A'.det = A.det := by
  induction w with
  | nil =>
    intro B h A hA hpd hori
    refine ⟨A, by simpa only [matrixMutationWord_nil] using hA, hpd, ?_, rfl⟩
    rw [h.diagram_matrixMutationWord [], ExchangeDiagram.mutationWord_nil]
    exact hori
  | cons k w ih =>
    intro B h A hA hpd hori
    have htri : ∀ {v : Fin 3 → K}, h.diagram.IsChordlessCycle v →
        (∀ a : Fin 3, h.diagram.edge (v a) (v (a + 1))) ∨
          (∀ a : Fin 3, h.diagram.edge (v (a + 1)) (v a)) :=
      fun hv ↦ (ExchangeDiagram.allChordlessCyclesOriented_def _).mp hori hv
    have hA' := hA.matrixMutation h hpd htri k
    have hpd' := hA.posDef_quasiCartanMutation h hpd k
    have hori' := h.allChordlessCyclesOriented_matrixMutation hA hpd hori k
    obtain ⟨A', hA'_comp, hpd'', hori'', hdet'⟩ := ih (h.matrixMutation k) hA' hpd' hori'
    refine ⟨A', by simpa only [matrixMutationWord_cons] using hA'_comp, hpd'', ?_,
      hdet'.trans (hA.det_quasiCartanMutation h k)⟩
    rw [h.diagram_matrixMutationWord (k :: w), ExchangeDiagram.mutationWord_cons,
      ← h.diagram_matrixMutation k, ← (h.matrixMutation k).diagram_matrixMutationWord w]
    exact hori''

/-- If `B.cartanCompanion` is of finite type, every matrix in the mutation class of `B` admits a
positive definite quasi-Cartan companion and has all chordless cycles coherently oriented. -/
theorem exists_posDef_isQuasiCartanCompanion_matrixMutationWord [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) (hft : TauCeti.IsFiniteType B.cartanCompanion) (w : List K) :
    ∃ A, (matrixMutationWord (Function.Embedding.refl K) B w).IsQuasiCartanCompanion s A ∧
      (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef ∧
      (h.matrixMutationWord w).diagram.AllChordlessCyclesOriented := by
  have := hft.finite
  have := Fintype.ofFinite K
  obtain ⟨A, hA, hpd, hori, -⟩ := exists_posDef_isQuasiCartanCompanion_matrixMutationWord_aux w h
    h.isQuasiCartanCompanion_cartanCompanion
    (h.posDef_symmetrization_cartanCompanion_of_isFiniteType hft)
    (ExchangeDiagram.AllChordlessCyclesOriented.of_isAcyclic
      (h.diagram_graph ▸ hft.isAcyclic_diagramGraph))
  exact ⟨A, hA, hpd, hori⟩

/-- A skew-symmetrizable integer matrix whose Cartan companion is of finite type has a 2-finite
exchange diagram. -/
theorem isTwoFinite_diagram_of_isFiniteType [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (hft : TauCeti.IsFiniteType B.cartanCompanion) : h.diagram.IsTwoFinite := by
  rw [h.isTwoFinite_diagram_iff]
  intro w i j hij
  obtain ⟨A, hA, hpd, _⟩ := h.exists_posDef_isQuasiCartanCompanion_matrixMutationWord hft w
  exact hA.abs_mul_le_three_of_posDef (h.matrixMutationWord w) hpd hij

/-- If some matrix in the mutation class of `B` has a finite-type Cartan companion, then every
matrix in the mutation class satisfies `|B' i j * B' j i| ≤ 3` for all `i ≠ j`.
This is the implication (2) ⇒ (3) of Barot–Geiss–Zelevinsky, Theorem 1.1. -/
theorem forall_abs_matrixMutationWord_mul_le_three_of_exists_isFiniteType [DecidableEq K]
    (h : B.IsSkewSymmetrizer s)
    (hft : ∃ w, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    ∀ w : List K, ∀ i j : K, i ≠ j →
      |matrixMutationWord (Function.Embedding.refl K) B w i j *
        matrixMutationWord (Function.Embedding.refl K) B w j i| ≤ 3 := by
  obtain ⟨w₀, hw₀⟩ := hft
  have h2 := (h.matrixMutationWord w₀).isTwoFinite_diagram_of_isFiniteType hw₀
  rw [(h.matrixMutationWord w₀).isTwoFinite_diagram_iff] at h2
  intro w i j hij
  have heq : matrixMutationWord (Function.Embedding.refl K) B w =
      matrixMutationWord (Function.Embedding.refl K)
        (matrixMutationWord (Function.Embedding.refl K) B w₀) (w₀.reverse ++ w) := by
    rw [matrixMutationWord_append, matrixMutationWord_matrixMutationWord_reverse]
  rw [heq]
  exact h2 (w₀.reverse ++ w) i j hij

end FiniteTypeTwoFinite

end Matrix.IsSkewSymmetrizer

namespace Matrix.IsSkewSymmetrizer

section AcyclicMutationDeterminant

variable {K : Type*} [Fintype K] [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

/-- If `B` has a finite-type Cartan companion and a mutation word `w` reaches a matrix whose
Cartan companion has an acyclic diagram, then the mutated Cartan companion has the same determinant
as `B.cartanCompanion`. -/
theorem det_cartanCompanion_matrixMutationWord_eq (h : B.IsSkewSymmetrizer s)
    (hft : TauCeti.IsFiniteType B.cartanCompanion) (w : List K)
    (hacyc : (diagramGraph
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).IsAcyclic) :
    (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion.det =
      B.cartanCompanion.det := by
  obtain ⟨A', hA', -, -, hdet'⟩ := exists_posDef_isQuasiCartanCompanion_matrixMutationWord_aux w h
    h.isQuasiCartanCompanion_cartanCompanion
    (h.posDef_symmetrization_cartanCompanion_of_isFiniteType hft)
    (ExchangeDiagram.AllChordlessCyclesOriented.of_isAcyclic
      (h.diagram_graph ▸ hft.isAcyclic_diagramGraph))
  rw [← hdet']
  exact (hA'.det_eq_det_cartanCompanion_of_isAcyclic (h.matrixMutationWord w) hacyc).symm

end AcyclicMutationDeterminant

end Matrix.IsSkewSymmetrizer

namespace TauCeti

section FiniteTypeMutationClass

variable {K K₁ K₂ : Type*} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]

/-- Some matrix in the mutation class of a mutation of `B` has a finite-type Cartan companion iff
some matrix in the mutation class of `B` has one. -/
theorem exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff
    (B : Matrix K K ℤ) (u : List K) :
    (∃ w : List K, IsFiniteType (matrixMutationWord (Function.Embedding.refl K)
        (matrixMutationWord (Function.Embedding.refl K) B u) w).cartanCompanion) ↔
      ∃ w : List K, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨u ++ w, by rwa [matrixMutationWord_append]⟩, fun ⟨w, hw⟩ ↦
    ⟨u.reverse ++ w, ?_⟩⟩
  rwa [matrixMutationWord_append, matrixMutationWord_matrixMutationWord_reverse]

/-- Some matrix in the mutation class of a simultaneous relabelling of `B` has a finite-type Cartan
companion iff some matrix in the mutation class of `B` has one. -/
theorem exists_isFiniteType_cartanCompanion_matrixMutationWord_submatrix_iff (e : K₁ ≃ K₂)
    (B : Matrix K₂ K₂ ℤ) :
    (∃ w : List K₁, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K₁) (B.submatrix e e) w).cartanCompanion) ↔
      ∃ w : List K₂, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K₂) B w).cartanCompanion := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.map e, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w.map e.symm, ?_⟩⟩
  · rw [matrixMutationWord_refl_submatrix_equiv, cartanCompanion_submatrix _ e.injective] at hw
    simpa [Matrix.submatrix_submatrix, Equiv.self_comp_symm] using hw.submatrix e.symm.injective
  · rw [matrixMutationWord_refl_submatrix_equiv_map_symm, cartanCompanion_submatrix _ e.injective]
    exact hw.submatrix e.injective

end FiniteTypeMutationClass

end TauCeti

namespace TauCeti.ExchangeMatrix

/-- If some matrix in the mutation class of a square exchange matrix `B` has a finite-type Cartan
companion, then every matrix in the mutation class satisfies `|B' i j * B' j i| ≤ 3` for all
`i ≠ j`. -/
theorem forall_abs_matrixMutationWord_mul_le_three_of_exists_isFiniteType {K : Type*}
    [DecidableEq K] (B : ExchangeMatrix (Function.Embedding.refl K))
    (hft : ∃ w, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B.matrix w).cartanCompanion) :
    ∀ w : List K, ∀ i j : K, i ≠ j →
      |matrixMutationWord (Function.Embedding.refl K) B.matrix w i j *
        matrixMutationWord (Function.Embedding.refl K) B.matrix w j i| ≤ 3 :=
  B.isSkewSymmetrizer.forall_abs_matrixMutationWord_mul_le_three_of_exists_isFiniteType hft

end TauCeti.ExchangeMatrix

/-! ### Checks -/

section Checks

private def checkA3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

private theorem checkA3_skew : checkA3.IsSkewSymmetrizer ![1, 1, 1] :=
  ⟨by decide, by decide⟩

private def checkA3Mut1 : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 1; 1, 0, -1; -1, 1, 0]

private def checkA3Quasi1 : Matrix (Fin 3) (Fin 3) ℤ := !![2, 1, -1; 1, 2, -1; -1, -1, 2]

example : TauCeti.matrixMutation (Function.Embedding.refl (Fin 3)) checkA3 1 = checkA3Mut1 ∧
    Matrix.quasiCartanMutation checkA3 checkA3.cartanCompanion 1 = checkA3Quasi1 ∧
    checkA3Mut1.IsQuasiCartanCompanion ![1, 1, 1] checkA3Quasi1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [TauCeti.matrixMutation_apply, checkA3, checkA3Mut1, posPart, negPart]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.quasiCartanMutation_apply_self, Matrix.quasiCartanMutation_apply_row,
        Matrix.quasiCartanMutation_apply_col, Matrix.quasiCartanMutation_apply_of_ne,
        checkA3, checkA3Quasi1]
  · exact ⟨by decide, by decide, by decide⟩

example : checkA3_skew.diagram.IsTwoFinite := by
  refine checkA3_skew.isTwoFinite_diagram_of_isFiniteType ?_
  refine TauCeti.isFiniteType_of_posDef_map_intCast
    checkA3.cartanCompanion_apply_self (fun _ _ hij ↦ checkA3.cartanCompanion_nonpos_of_ne hij) ?_
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [checkA3]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.map_apply,
      Matrix.cartanCompanion_apply, checkA3]
    norm_num [Fin.ext_iff]
    have : x 0 * (2 * x 0 + -x 1) + x 1 * (-x 0 + 2 * x 1 + -x 2) +
        x 2 * (-x 1 + 2 * x 2) = x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + x 2 ^ 2 := by ring
    fin_cases i
    · have h0 := sq_pos_of_ne_zero (by simpa using hi : x 0 ≠ 0)
      linarith [sq_nonneg (x 2), sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2)]
    · have h1 := sq_pos_of_ne_zero (by simpa using hi : x 1 ≠ 0)
      have : 2 * (x 0 ^ 2 + (x 0 - x 1) ^ 2) = (2 * x 0 - x 1) ^ 2 + x 1 ^ 2 := by ring
      linarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    · have h2 := sq_pos_of_ne_zero (by simpa using hi : x 2 ≠ 0)
      linarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2)]

private def checkFourCycle : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 1; -1, 0, 1, 0; 0, -1, 0, -1; -1, 0, 1, 0]

private theorem checkFourCycle_skew : checkFourCycle.IsSkewSymmetrizer ![1, 1, 1, 1] :=
  ⟨by decide, by decide⟩

private def checkFourCycleQuasi : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 1; -1, 2, -1, 0; 0, -1, 2, -1; 1, 0, -1, 2]

example : checkFourCycle.IsQuasiCartanCompanion ![1, 1, 1, 1] checkFourCycleQuasi ∧
    ¬checkFourCycle_skew.diagram.AllChordlessCyclesOriented := by
  refine ⟨⟨by decide, by decide, by decide⟩, fun hori ↦ ?_⟩
  have hv : checkFourCycle_skew.diagram.IsChordlessCycle id := by
    refine ⟨by norm_num, Function.injective_id, fun a b ↦ ?_⟩
    rw [checkFourCycle_skew.diagram_graph_adj_iff]
    fin_cases a <;> fin_cases b <;> simp [checkFourCycle]
  rw [TauCeti.ExchangeDiagram.allChordlessCyclesOriented_def] at hori
  rcases hori hv with hfwd | hbwd
  · have h30 := hfwd 3
    rw [checkFourCycle_skew.diagram_edge_iff] at h30
    norm_num [checkFourCycle] at h30
  · have h01 := hbwd 0
    rw [checkFourCycle_skew.diagram_edge_iff] at h01
    norm_num [checkFourCycle] at h01

end Checks
