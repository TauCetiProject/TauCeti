/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Cartan.BaseChange
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Approximation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Perturbation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpanningColumns

/-!
# A common rational frame for completed lattices

At finitely many distinct places, prescribe invertible matrices in the completed
fields. A single rational matrix generates all the given column lattices after
completion. Its entries can simultaneously approximate the local frames to any
requested orders. In particular its signed Smith exponents at each marked place
are those of the prescribed frame. No condition is imposed at the other places.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}

/-- An approximation above the Cartan exponents generates the same lattice:
its columns differ from the original frame by an integral invertible matrix. -/
theorem exists_eq_mul_map_of_sub_mem_filtration (P : Place k F) (g : GL (Fin n) F)
    {A : Matrix (Fin n) (Fin n) F} {m : ℤ} (hm : ∀ i, g.cartanExponents P.integers i < m)
    (h : ∀ i j, g.val i j - A i j ∈ P.filtration m) :
    ∃ u : GL (Fin n) P.integers,
      A = (g * GeneralLinearGroup.map (algebraMap P.integers F) u).val := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  have hc (i j : Fin n) : (A i j - g.val i j) / t ^ m ∈ P.integers := by
    rw [← P.mul_mem_filtration_ord_iff (zpow_ne_zero m ht.ne_zero),
      mul_div_cancel₀ _ (zpow_ne_zero m ht.ne_zero), P.ord_zpow,
      P.isUniformizer_iff_ord_eq_one.mp ht, mul_one]
    exact (P.filtration m).neg_mem_iff.mp (by simpa using h i j)
  let C := Matrix.of fun i j ↦ (⟨_, hc i j⟩ : P.integers)
  obtain ⟨u, hu⟩ := g.exists_add_zpow_smul_eq_mul_map hϖ hπ hm C
  refine ⟨u, ?_⟩
  rw [← hu, ← sub_eq_iff_eq_add']
  ext i j
  exact (mul_div_cancel₀ _ (zpow_ne_zero m ht.ne_zero)).symm

variable {ι : Type*} [Finite ι] {P : ι → Place k F} (hP : Function.Injective P)
  (g : ∀ i, GL (Fin n) (P i).Completion)

include hP

/-- Weak approximation of completed frames by one rational frame, up to an
integral change of basis at each place and to prescribed entrywise orders. -/
theorem exists_forall_completionEmbedding_eq_mul_map (b : ι → ℤ) :
    ∃ A : GL (Fin n) F, ∀ i,
      (∀ j l, (g i).val j l - (P i).completionEmbedding (A.val j l) ∈
        (P i).completionPlace.filtration (b i)) ∧
      ∃ u : GL (Fin n) (P i).completionPlace.integers,
        GeneralLinearGroup.map ((P i).completionEmbedding : F →+* (P i).Completion) A =
          g i * GeneralLinearGroup.map
            (algebraMap (P i).completionPlace.integers (P i).Completion) u := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, fun i ↦ isEmptyElim i⟩
  | inr h =>
    choose d hd using fun i ↦
      (Set.finite_range ((g i).cartanExponents (P i).completionPlace.integers)).bddAbove
    let m (i : ι) := max (b i) (d i + 1)
    choose a ha using fun j l ↦
      exists_forall_sub_completionEmbedding_mem_filtration hP (fun i ↦ (g i).val j l) m
    let B := Matrix.of a
    have hu (i : ι) := (P i).completionPlace.exists_eq_mul_map_of_sub_mem_filtration (g i)
      (A := B.map (P i).completionEmbedding) (m := m i)
      (fun j ↦ lt_of_lt_of_le (Int.lt_add_one_of_le (hd i (Set.mem_range_self j)))
        (le_max_right _ _)) (fun j l ↦ ha j l i)
    obtain ⟨i⟩ := h
    obtain ⟨u, hB⟩ := hu i
    have hdet : IsUnit B.det := by
      apply IsUnit.of_map (P i).completionEmbedding.toRingHom
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      change IsUnit (B.map (P i).completionEmbedding).det
      rw [hB]
      exact Matrix.isUnits_det_units _
    refine ⟨mk'' B hdet, fun r ↦ ⟨fun j l ↦ ?_, ?_⟩⟩
    · exact (P r).completionPlace.filtration_antitone (le_max_left _ _) (ha j l r)
    · obtain ⟨v, hv⟩ := hu r
      exact ⟨v, Units.ext hv⟩

/-- A single rational frame realizes the prescribed completed column lattices.
At each marked place its Smith type over the original DVR agrees with the completed type. -/
theorem exists_forall_span_col_completionEmbedding_eq (b : ι → ℤ) :
    ∃ A : GL (Fin n) F, ∀ i,
      (∀ j l, (g i).val j l - (P i).completionEmbedding (A.val j l) ∈
        (P i).completionPlace.filtration (b i)) ∧
      Submodule.span (P i).completionPlace.integers
        (Set.range (A.val.map (P i).completionEmbedding).col) =
        Submodule.span (P i).completionPlace.integers (Set.range (g i).val.col) ∧
      A.cartanExponents (P i).integers = (g i).cartanExponents (P i).completionPlace.integers := by
  obtain ⟨A, hA⟩ := exists_forall_completionEmbedding_eq_mul_map hP g b
  refine ⟨A, fun i ↦ ⟨(hA i).1, ?_⟩⟩
  obtain ⟨u, hu⟩ := (hA i).2
  constructor
  · have he := congrArg Units.val hu
    simp only [Units.val_mul, val_map_apply] at he
    rw [show A.val.map (P i).completionEmbedding = _ from he, Matrix.span_col_mul_map_algebraMap]
  · rw [← (P i).cartanExponents_completionEmbedding A, hu, cartanExponents_mul_map_right]

end TauCeti.Place
