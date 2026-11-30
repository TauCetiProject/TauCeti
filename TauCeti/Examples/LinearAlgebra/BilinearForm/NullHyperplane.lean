/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.BilinearForm.NullHyperplane
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Orthogonal subspaces and null hyperplanes: checks

* In `diag(−1, −1, 1, 1)` the span of `e₀ + e₂` and `e₁ + e₃` is totally null of dimension two.
* `diag(−1, 1, 1)` has indices `(p, q) = (2, 1)`. For `ξ = dx` (the coordinate `x₁`),
  `ξ^♯ = e₁` has square `1` and `ker dx` has indices `(1, 1) = (p − 1, q)`; for `ξ = dt` (the
  coordinate `x₀`), `ξ^♯ = −e₀` has square `−1` and `ker dt` has indices `(2, 0) = (p, q − 1)`.
* In `diag(−1, 1)` the null line `W = ℝ (1, 1)` has `W^⊥ = W`, so `dim W + dim W^⊥ = 2` while
  `W + W^⊥ ≠ ℝ²`.
-/

public noncomputable section

open LinearMap.BilinForm Module

namespace TauCeti.Examples.NullHyperplane

/-- The diagonal form with entries `w`. -/
abbrev diagForm {n : ℕ} (w : Fin n → ℝ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  Matrix.toLinearMap₂' ℝ (Matrix.diagonal w)

private theorem diagForm_apply {n : ℕ} (w : Fin n → ℝ) (u v : Fin n → ℝ) :
    diagForm w u v = ∑ i, u i * (w i * v i) := by
  simp [Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec_diagonal]

/-- In `diag(−1, −1, 1, 1)`, the span of `e₀ + e₂` and `e₁ + e₃` is totally null of dimension
two. -/
example :
    (∀ u ∈ Submodule.span ℝ {![1, 0, 1, 0], ![0, 1, 0, 1]},
      ∀ v ∈ Submodule.span ℝ {![1, 0, 1, 0], ![0, 1, 0, 1]}, diagForm ![-1, -1, 1, 1] u v = 0) ∧
      finrank ℝ (Submodule.span ℝ {(![1, 0, 1, 0] : Fin 4 → ℝ), ![0, 1, 0, 1]}) = 2 := by
  refine ⟨fun u hu v hv ↦ ?_, ?_⟩
  · obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨a', c', rfl⟩ := Submodule.mem_span_pair.mp hv
    simp [diagForm_apply, Fin.sum_univ_four]
  · have hli : LinearIndependent ℝ ![(![1, 0, 1, 0] : Fin 4 → ℝ), ![0, 1, 0, 1]] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      exact ⟨by simpa using h0, by simpa using h1⟩
    have := finrank_span_eq_card hli
    rwa [Fintype.card_fin, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.singleton_union] at this

private theorem isSymm_diagForm {n : ℕ} (w : Fin n → ℝ) : (diagForm w).IsSymm :=
  ⟨fun u v ↦ by
    simp only [diagForm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring⟩

private theorem nondegenerate_diagForm {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) :
    (diagForm w).Nondegenerate := by
  refine LinearMap.nondegenerate_toLinearMap₂'_iff_det_ne_zero.mpr ?_
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i

private theorem nondegenerate_diagForm_three : (diagForm ![-1, 1, 1]).Nondegenerate :=
  nondegenerate_diagForm fun i ↦ by fin_cases i <;> norm_num

private theorem sigPos_sigNeg_diagForm_three :
    sigPos (diagForm ![-1, 1, 1]).toQuadraticMap = 2 ∧
      sigNeg (diagForm ![-1, 1, 1]).toQuadraticMap = 1 := by
  have h : (diagForm ![-1, 1, 1]).toQuadraticMap =
      QuadraticMap.weightedSumSquares ℝ (![-1, 1, 1] : Fin 3 → ℝ) := by
    ext v
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, diagForm_apply,
      QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpos : {i : Fin 3 | 0 < (![-1, 1, 1] : Fin 3 → ℝ) i} = {1, 2} := by
    ext i
    fin_cases i <;> simp
  have hneg : {i : Fin 3 | (![-1, 1, 1] : Fin 3 → ℝ) i < 0} = {0} := by
    ext i
    fin_cases i <;> simp
  rw [h, QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares, hpos,
    hneg, Set.ncard_pair (by decide), Set.ncard_singleton]
  exact ⟨rfl, rfl⟩

/-- In `diag(−1, 1, 1)`, of indices `(2, 1)`, the covector `dx = x₁` has `dx^♯ = e₁`, a positive
unit normal, and `ker dx` has indices `(1, 1) = (p − 1, q)`. -/
example :
    ((diagForm ![-1, 1, 1]).toDual nondegenerate_diagForm_three).symm (LinearMap.proj 1) =
        Pi.single 1 1 ∧
      diagForm ![-1, 1, 1] (Pi.single 1 1) (Pi.single 1 1) = 1 ∧
      sigPos ((diagForm ![-1, 1, 1]).restrict
        (LinearMap.ker (LinearMap.proj 1 : Module.Dual ℝ (Fin 3 → ℝ)))).toQuadraticMap = 1 ∧
      sigNeg ((diagForm ![-1, 1, 1]).restrict
        (LinearMap.ker (LinearMap.proj 1 : Module.Dual ℝ (Fin 3 → ℝ)))).toQuadraticMap = 1 := by
  have hsharp : ((diagForm ![-1, 1, 1]).toDual nondegenerate_diagForm_three).symm
      (LinearMap.proj 1) = Pi.single 1 1 := by
    rw [LinearEquiv.symm_apply_eq]
    ext v
    simp [toDual_def, diagForm_apply, Fin.sum_univ_three]
  have hsq : diagForm ![-1, 1, 1] (Pi.single 1 1) (Pi.single 1 1) = 1 := by
    simp [diagForm_apply, Fin.sum_univ_three]
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_restrict_ker_of_pos nondegenerate_diagForm_three
    (isSymm_diagForm _) (ξ := LinearMap.proj 1) (by rw [hsharp, hsq]; exact one_pos)
  obtain ⟨hp3, hn3⟩ := sigPos_sigNeg_diagForm_three
  exact ⟨hsharp, hsq, by rw [hp, hp3], by rw [hn, hn3]⟩

/-- In `diag(−1, 1, 1)`, of indices `(2, 1)`, the covector `dt = x₀` has `dt^♯ = −e₀`, a negative
unit normal, and `ker dt` has indices `(2, 0) = (p, q − 1)`. -/
example :
    ((diagForm ![-1, 1, 1]).toDual nondegenerate_diagForm_three).symm (LinearMap.proj 0) =
        -Pi.single 0 1 ∧
      diagForm ![-1, 1, 1] (-Pi.single 0 1) (-Pi.single 0 1) = -1 ∧
      sigPos ((diagForm ![-1, 1, 1]).restrict
        (LinearMap.ker (LinearMap.proj 0 : Module.Dual ℝ (Fin 3 → ℝ)))).toQuadraticMap = 2 ∧
      sigNeg ((diagForm ![-1, 1, 1]).restrict
        (LinearMap.ker (LinearMap.proj 0 : Module.Dual ℝ (Fin 3 → ℝ)))).toQuadraticMap = 0 := by
  have hsharp : ((diagForm ![-1, 1, 1]).toDual nondegenerate_diagForm_three).symm
      (LinearMap.proj 0) = -Pi.single 0 1 := by
    rw [LinearEquiv.symm_apply_eq]
    ext v
    simp [toDual_def, diagForm_apply, Fin.sum_univ_three]
  have hsq : diagForm ![-1, 1, 1] (-Pi.single 0 1) (-Pi.single 0 1) = -1 := by
    simp [diagForm_apply, Fin.sum_univ_three]
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_restrict_ker_of_neg nondegenerate_diagForm_three
    (isSymm_diagForm _) (ξ := LinearMap.proj 0) (by rw [hsharp, hsq]; norm_num)
  obtain ⟨hp3, hn3⟩ := sigPos_sigNeg_diagForm_three
  exact ⟨hsharp, hsq, by rw [hp, hp3], by rw [hn, hn3]⟩

/-- In `diag(−1, 1)`, the null line `W = ℝ (1, 1)` is its own orthogonal complement, so
`dim W + dim W^⊥ = 2` while `W + W^⊥ ≠ ℝ²`: the splitting `V = W ⊕ W^⊥` needs `b|W`
nondegenerate. -/
example :
    (diagForm ![-1, 1]).orthogonal (ℝ ∙ ![1, 1]) = ℝ ∙ ![1, 1] ∧
      finrank ℝ (ℝ ∙ (![1, 1] : Fin 2 → ℝ)) +
          finrank ℝ ((diagForm ![-1, 1]).orthogonal (ℝ ∙ ![1, 1])) = 2 ∧
      (ℝ ∙ (![1, 1] : Fin 2 → ℝ)) ⊔ (diagForm ![-1, 1]).orthogonal (ℝ ∙ ![1, 1]) ≠ ⊤ := by
  have horth : (diagForm ![-1, 1]).orthogonal (ℝ ∙ ![1, 1]) = ℝ ∙ ![1, 1] := by
    ext v
    simp only [mem_orthogonal_iff, Submodule.mem_span_singleton, forall_exists_index,
      forall_apply_eq_imp_iff, diagForm_apply, Fin.sum_univ_two]
    constructor
    · intro h
      have h1 := h 1
      simp at h1
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp
        linarith
    · rintro ⟨c, rfl⟩ a
      simp
  have hone : finrank ℝ (ℝ ∙ (![1, 1] : Fin 2 → ℝ)) = 1 :=
    finrank_span_singleton fun h ↦ by simpa using congrFun h 0
  refine ⟨horth, by rw [horth, hone], fun htop ↦ ?_⟩
  rw [horth, sup_idem] at htop
  have := congrArg (fun W : Submodule ℝ (Fin 2 → ℝ) ↦ finrank ℝ W) htop
  simp only [hone, finrank_top, Module.finrank_fin_fun] at this
  exact absurd this (by norm_num)

end TauCeti.Examples.NullHyperplane

end
