/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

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
* `Valuation.IsEquiv.map_mem_range_map_algebraMap_iff`: pullback characterization of `GL m B`
  under equivalent valuations.
* `ValuationSubring.matrix_sub_one_apply_mem_maximalIdeal_iff`: entrywise maximal-ideal
  criterion for `M - 1` via `A.valuation`.
* `ValuationSubring.exists_mem_ker_residue_map_eq_of_valuation_sub_one_lt_one`: a matrix over `K`
  entrywise congruent to `1` modulo valuation `< 1` lifts to `ker (GL_m(A) → GL_m(k))`.
* `ValuationSubring.mem_map_ker_residue_iff`: valuation criterion for membership in the
  principal congruence subgroup `ker (GL_m(A) → GL_m(k))` inside `GL_m(K)`.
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

/-- `(M - 1) i j` lies in `IsLocalRing.maximalIdeal A` iff
`(M i j : K) - (1 : Matrix m m K) i j` has `A.valuation` strictly less than `1`. -/
theorem matrix_sub_one_apply_mem_maximalIdeal_iff {m : Type*} [DecidableEq m]
    (M : Matrix m m A) (i j : m) :
    (M - 1) i j ∈ IsLocalRing.maximalIdeal A ↔
      A.valuation ((M i j : K) - (1 : Matrix m m K) i j) < 1 := by
  rw [A.valuation_lt_one_iff]
  simp [Matrix.one_apply, apply_ite Subtype.val]

/-- A matrix over `K` entrywise congruent to `1` modulo valuation `< 1` lifts to an element of
`ker (GL_m(A) → GL_m(k))` (in particular, to `GL_m(A)`). -/
theorem exists_mem_ker_residue_map_eq_of_valuation_sub_one_lt_one
    {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m K}
    (hM : ∀ i j : m, A.valuation (M i j - (1 : Matrix m m K) i j) < 1) :
    ∃ k : GL m A,
      k ∈ (GeneralLinearGroup.map (n := m) (IsLocalRing.residue A)).ker ∧
        ((GeneralLinearGroup.map (algebraMap A K) k : GL m K) : Matrix m m K) = M := by
  have h1 (i j : m) : A.valuation (M i j) ≤ 1 := by
    have hone : A.valuation ((1 : Matrix m m K) i j) ≤ 1 := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    simpa using (A.valuation.map_add (M i j - (1 : Matrix m m K) i j)
      ((1 : Matrix m m K) i j)).trans (max_le (hM i j).le hone)
  obtain ⟨M', hM_map⟩ := A.exists_map_matrix_eq_of_valuation_le_one h1
  have hM' (i j : m) : (M' i j : K) = M i j := by
    simpa using congr_fun₂ hM_map i j
  have hmem (i j : m) : (M' - 1) i j ∈ IsLocalRing.maximalIdeal A :=
    (A.matrix_sub_one_apply_mem_maximalIdeal_iff M' i j).mpr (by simpa [hM'] using hM i j)
  have hresM : (IsLocalRing.residue A).mapMatrix M' = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← sub_eq_zero]
    simpa [Matrix.one_apply, apply_ite (IsLocalRing.residue A)] using
      (IsLocalRing.residue_eq_zero_iff _).mpr (hmem i j)
  have hunit : IsUnit M'.det := IsLocalRing.notMem_maximalIdeal.mp <| by
    rw [← IsLocalRing.residue_eq_zero_iff, RingHom.map_det, hresM, Matrix.det_one]
    exact one_ne_zero
  refine ⟨GeneralLinearGroup.mk'' M' hunit,
    (GeneralLinearGroup.mem_ker_map_iff _).mpr fun i j ↦ ?_, ?_⟩
  · simpa [IsLocalRing.ker_residue] using hmem i j
  · ext i j
    simp [GeneralLinearGroup.map_apply, hM']

/-- **Valuation criterion for the principal congruence subgroup `ker (GL_m(A) → GL_m(k))`.**
An invertible matrix `g : GL m K` lies in the image of `ker (GL_m(A) → GL_m(k))` if and only if
every entry of `g - 1` has valuation strictly less than `1` (equivalently, `g` is entrywise
congruent to the identity matrix `1` modulo valuation `< 1`: diagonal entries in `1 + 𝔪`,
off-diagonal entries in `𝔪`). -/
theorem mem_map_ker_residue_iff {m : Type*} [Fintype m] [DecidableEq m] {g : GL m K} :
    g ∈ ((GeneralLinearGroup.map (n := m) (IsLocalRing.residue A)).ker.map
        (GeneralLinearGroup.map (algebraMap A K))) ↔
      ∀ i j : m, A.valuation ((g : Matrix m m K) i j - (1 : Matrix m m K) i j) < 1 := by
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩ i j
    have hmem : ((k : Matrix m m A) - 1) i j ∈ IsLocalRing.maximalIdeal A := by
      simpa [IsLocalRing.ker_residue] using (GeneralLinearGroup.mem_ker_map_iff _).mp hk i j
    simpa [GeneralLinearGroup.map_apply] using
      (A.matrix_sub_one_apply_mem_maximalIdeal_iff (k : Matrix m m A) i j).mp hmem
  · obtain ⟨k, hk, hmap⟩ := A.exists_mem_ker_residue_map_eq_of_valuation_sub_one_lt_one hlt
    exact Subgroup.mem_map.mpr ⟨k, hk, Units.ext hmap⟩

end ValuationSubring

namespace Valuation.IsEquiv

/-- Under `ι : K →+* L` with `(B.valuation.comap ι).IsEquiv A.valuation`, `g.map ι` lies in the
image of `GL_m(B)` in `GL_m(L)` iff `g` lies in the image of `GL_m(A)` in `GL_m(K)`. -/
theorem map_mem_range_map_algebraMap_iff {K L m : Type*} [Field K] [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {ι : K →+* L}
    [Fintype m] [DecidableEq m]
    (hι : (B.valuation.comap ι).IsEquiv A.valuation) {g : GL m K} :
    Matrix.GeneralLinearGroup.map ι g ∈ (Matrix.GeneralLinearGroup.map (algebraMap B L)).range ↔
      g ∈ (Matrix.GeneralLinearGroup.map (algebraMap A K)).range :=
  Matrix.GeneralLinearGroup.map_mem_range_map_subtype_iff (r := A.toSubring) (s := B.toSubring)
    fun x ↦ by simpa [← ValuationSubring.valuation_le_one_iff, Valuation.comap_apply] using
      hι.le_one_iff_le_one (x := x)

end Valuation.IsEquiv
