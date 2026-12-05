/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# General linear groups over valuation subrings

Basic valuation criteria relating `GL m A` and `GL m K` for a valuation subring `A` of a field `K`.

## Main declarations

* `ValuationSubring.exists_map_matrix_eq_of_valuation_le_one`: any matrix over `K` whose entries
  have valuation at most `1` lifts to a matrix over `A`.
* `ValuationSubring.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one`: an element of
  `GL m K` with integral entries and determinant of valuation `1` lifts to `GL m A`.
* `ValuationSubring.valuation_det_map_eq_one`: the image of any element of `GL m A` in `GL m K`
  has determinant of valuation `1`.
-/

public section

open Matrix

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- A matrix over `K` whose entries all have valuation at most `1` lifts to a matrix over `A`. -/
theorem exists_map_matrix_eq_of_valuation_le_one {m n : Type*} {M : Matrix m n K}
    (hM : ∀ a b, A.valuation (M a b) ≤ 1) :
    ∃ M' : Matrix m n A, M'.map (algebraMap A K) = M :=
  ⟨Matrix.of fun a b ↦ ⟨M a b, (A.valuation_le_one_iff _).mp (hM a b)⟩, by ext a b; simp⟩

/-- An element `c : GL m K` whose entries all have valuation at most `1` and whose determinant has
valuation `1` lifts to `GL m A`. -/
theorem exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one {m : Type*} [Fintype m]
    [DecidableEq m] {c : GL m K}
    (hc : ∀ a b : m, A.valuation ((c : Matrix m m K) a b) ≤ 1)
    (hdet : A.valuation (c : Matrix m m K).det = 1) :
    ∃ k : GL m A, GeneralLinearGroup.map (algebraMap A K) k = c := by
  obtain ⟨M, hM_map⟩ := A.exists_map_matrix_eq_of_valuation_le_one hc
  have hdet_eq : A.valuation (M.det : K) = 1 := by
    rw [← ValuationSubring.algebraMap_apply, RingHom.map_det, RingHom.mapMatrix_apply, hM_map, hdet]
  have hdet_unit : IsUnit M.det := (A.valuation_eq_one_iff _).mpr hdet_eq
  exact ⟨GeneralLinearGroup.mk'' M hdet_unit, by ext a b; simpa using congr_fun₂ hM_map a b⟩

/-- The determinant of an element of `GL m A` mapped into `GL m K` has valuation `1`. -/
theorem valuation_det_map_eq_one {m : Type*} [Fintype m] [DecidableEq m] (k : GL m A) :
    A.valuation ((GeneralLinearGroup.map (algebraMap A K) k : GL m K) : Matrix m m K).det = 1 := by
  have hmap : ((GeneralLinearGroup.map (algebraMap A K) k : GL m K) : Matrix m m K).det =
      ((k : Matrix m m A).det : K) := by
    simpa using (RingHom.map_det (algebraMap A K) (k : Matrix m m A)).symm
  rw [hmap]
  exact A.valuation_unit (GeneralLinearGroup.det k)

end ValuationSubring
