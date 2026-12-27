/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Completion.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice

/-!
# Simultaneous approximation of completed frames

At finitely many distinct places one rational frame can realize all the given column
lattices while approximating the entries of the given completed frames.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : Type*} [Fintype n] [DecidableEq n]

variable {ι : Type*} [Finite ι] {P : ι → Place k F} (hP : Function.Injective P)
  (g : ∀ i, GL n (P i).Completion)

include hP

/-- Weak approximation of completed frames by one rational frame, up to an
integral change of basis at each place and to prescribed entrywise orders. -/
theorem exists_forall_completionEmbedding_eq_mul_map (b : ι → ℤ) :
    ∃ A : GL n F, ∀ i,
      (∀ j l, (g i).val j l - (P i).completionEmbedding (A.val j l) ∈
        (P i).completionPlace.filtration (b i)) ∧
      ∃ u : GL n (P i).completionPlace.integers,
        GeneralLinearGroup.map ((P i).completionEmbedding : F →+* (P i).Completion) A =
          g i * GeneralLinearGroup.map
            (algebraMap (P i).completionPlace.integers (P i).Completion) u := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, fun i ↦ isEmptyElim i⟩
  | inr h =>
    choose d hd using fun i ↦
      (Set.finite_range fun p : n × n ↦
        -(P i).completionPlace.ord (((g i)⁻¹).val p.1 p.2)).bddAbove
    let m (i : ι) := max (b i) (d i + 1)
    choose a ha using fun j l ↦
      exists_forall_sub_completionEmbedding_mem_filtration hP (fun i ↦ (g i).val j l) m
    let B := Matrix.of a
    have hu (i : ι) := (P i).completionPlace.exists_eq_mul_map_of_sub_mem_filtration (g i)
      (A := B.map (P i).completionEmbedding) (m := m i)
      (fun j l ↦ by
        refine (P i).completionPlace.filtration_antitone ?_
          ((P i).completionPlace.mem_filtration_ord _)
        have hbound : -(P i).completionPlace.ord (((g i)⁻¹).val j l) ≤ d i :=
          hd i (Set.mem_range_self (j, l))
        unfold m
        omega) (fun j l ↦ by simpa only [B, Matrix.map_apply, Matrix.of_apply] using ha j l i)
    obtain ⟨i⟩ := h
    obtain ⟨u, hB⟩ := hu i
    have hdet : IsUnit B.det := by
      apply IsUnit.of_map (P i).completionEmbedding
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hB]
      exact Matrix.isUnits_det_units _
    refine ⟨mk'' B hdet, fun r ↦ ⟨fun j l ↦ ?_, ?_⟩⟩
    · rw [val_mk'', show B j l = a j l from Matrix.of_apply _ _ _]
      exact (P r).completionPlace.filtration_antitone (le_max_left _ _) (ha j l r)
    · obtain ⟨v, hv⟩ := hu r
      refine ⟨v, Units.ext ?_⟩
      simpa only [val_map_apply, val_mk'', RingHom.coe_coe] using hv

/-- A single rational frame realizes the prescribed completed column lattices. -/
theorem exists_forall_coefficientLattice_completionEmbedding_eq (b : ι → ℤ) :
    ∃ A : GL n F, ∀ i,
      (∀ j l, (g i).val j l - (P i).completionEmbedding (A.val j l) ∈
        (P i).completionPlace.filtration (b i)) ∧
      coefficientLattice (R := (P i).completionPlace.integers)
        (GeneralLinearGroup.map (P i).completionEmbedding A) = coefficientLattice (g i) := by
  obtain ⟨A, hA⟩ := exists_forall_completionEmbedding_eq_mul_map hP g b
  refine ⟨A, fun i ↦ ⟨(hA i).1, ?_⟩⟩
  obtain ⟨u, hu⟩ := (hA i).2
  rw [hu, GeneralLinearGroup.map_eq_unitsMap, coefficientLattice_mul]

end TauCeti.Place
