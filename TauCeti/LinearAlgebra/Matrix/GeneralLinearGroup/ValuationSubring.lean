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

Basic valuation criteria relating `GL m A` and `GL m K` for a valuation subring `A` of a field `K`,
or more generally for the ring `A` of integers of a valuation of a commutative ring `K`.

## Main declarations

* `Valuation.Integers.mem_range_map_algebraMap_iff`: for the ring `O` of integers of a valuation of
  `K`, the image of `GL m O` in `GL m K` consists of the matrices with integral entries and
  determinant of valuation `1`.
* `Valuation.Integers.range_map_algebraMap_integer`: this image is the same for all rings of
  integers of the valuation.
* `Valuation.map_mulVec_le`, `Valuation.map_mulVec_lt`: coordinate bounds for `A *ᵥ u` from
  bounds on the entries of `A` and the coordinates of `u`.
* `Valuation.Integers.forall_map_mulVec_le_iff`, `Valuation.Integers.forall_map_mulVec_lt_iff`:
  the image of `GL n O` in `GL n K` preserves the closed and open balls
  `{u | ∀ i, v (u i) ≤ γ}` and `{u | ∀ i, v (u i) < γ}` of `n → K`.
* `ValuationSubring.exists_map_matrix_eq_of_valuation_le_one`: any matrix over `K` whose entries
  have valuation at most `1` lifts to a matrix over `A`.
* `ValuationSubring.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one`: an element of
  `GL m K` with integral entries and determinant of valuation `1` lifts to `GL m A`.
* `ValuationSubring.map_algebraMap_eq_map_subtype`: the map `GL m A → GL m K` along `algebraMap`
  is the one along the inclusion `A.subtype`.
* `ValuationSubring.valuation_det_map_eq_one`: the image of any element of `GL m A` in `GL m K`
  has determinant of valuation `1`.
* `Valuation.IsEquiv.map_mem_range_map_algebraMap_iff`: pullback characterization of `GL m B`
  under equivalent valuations.
* `ValuationSubring.matrix_sub_one_apply_mem_maximalIdeal_iff`: entrywise maximal-ideal
  criterion for `M - 1` via `A.valuation`.
* `ValuationSubring.mem_map_ker_residue_iff`: valuation criterion for membership in the
  principal congruence subgroup `ker (GL_m(A) → GL_m(k))` inside `GL_m(K)`.
-/

public section

open Matrix

/-- **Valuation criterion for integral invertible matrices.** Let `O` be the ring of integers of a
valuation `v` of a commutative ring `K`, for instance a field. An invertible matrix over `K` comes
from an invertible matrix over `O` exactly when its entries have valuation at most `1` and its
determinant has valuation `1`. -/
theorem Valuation.Integers.mem_range_map_algebraMap_iff {K Γ₀ O m : Type*} [CommRing K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [CommRing O] [Algebra O K]
    [Fintype m] [DecidableEq m] (hv : v.Integers O) {g : GL m K} :
    g ∈ (GeneralLinearGroup.map (n := m) (algebraMap O K)).range ↔
      (∀ i j, v ((g : Matrix m m K) i j) ≤ 1) ∧ v (g : Matrix m m K).det = 1 := by
  refine ⟨?_, fun ⟨hg, hdet⟩ ↦ ?_⟩
  · rintro ⟨k, rfl⟩
    refine ⟨fun i j ↦ hv.map_le_one _, ?_⟩
    rw [GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hv.one_of_isUnit (isUnits_det_units k)
  · choose M hM using fun i j ↦ hv.exists_of_le_one (hg i j)
    have hM' : (algebraMap O K).mapMatrix (of M) = g := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, hM]
    refine ⟨GeneralLinearGroup.mk'' (of M) (hv.isUnit_of_one ?_ ?_), Units.ext ?_⟩
    · rw [RingHom.map_det, hM']
      exact isUnits_det_units g
    · rw [RingHom.map_det, hM', hdet]
    · rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'', ← RingHom.mapMatrix_apply,
        hM']

/-- The integral matrices over the integer subring of a valuation `v` and over any other ring of
integers `O` of `v` form the same subgroup of `GL m K`. -/
theorem Valuation.Integers.range_map_algebraMap_integer {K Γ₀ O m : Type*} [CommRing K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [CommRing O] [Algebra O K]
    [Fintype m] [DecidableEq m] (hv : v.Integers O) :
    (GeneralLinearGroup.map (n := m) (algebraMap v.integer K)).range =
      (GeneralLinearGroup.map (algebraMap O K)).range := by
  ext g
  rw [(Valuation.integer.integers v).mem_range_map_algebraMap_iff, hv.mem_range_map_algebraMap_iff]

/-- If the entries of `A` have valuation at most `C` and the coordinates of `u` have valuation at
most `γ`, then each coordinate of `A *ᵥ u` has valuation at most `C * γ`. -/
theorem Valuation.map_mulVec_le {K Γ₀ m n : Type*} [Ring K] [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation K Γ₀) [Fintype n] {A : Matrix m n K} {u : n → K} {C γ : Γ₀}
    (hA : ∀ i j, v (A i j) ≤ C) (hu : ∀ j, v (u j) ≤ γ) (i : m) : v ((A *ᵥ u) i) ≤ C * γ :=
  v.map_sum_le fun j _ ↦ (v.map_mul _ _).trans_le (mul_le_mul' (hA i j) (hu j))

/-- If the entries of `A` have valuation at most `1` and the coordinates of `u` have valuation
less than `γ ≠ 0`, then so do the coordinates of `A *ᵥ u`. -/
theorem Valuation.map_mulVec_lt {K Γ₀ m n : Type*} [Ring K] [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation K Γ₀) [Fintype n] {A : Matrix m n K} {u : n → K} {γ : Γ₀}
    (hA : ∀ i j, v (A i j) ≤ 1) (hγ : γ ≠ 0) (hu : ∀ j, v (u j) < γ) (i : m) :
    v ((A *ᵥ u) i) < γ :=
  v.map_sum_lt hγ fun j _ ↦
    (v.map_mul _ _).trans_lt ((mul_le_of_le_one_left' (hA i j)).trans_lt (hu j))

section Integers

variable {K Γ₀ O n : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
  [CommRing O] [Algebra O K] [Fintype n] [DecidableEq n]

/-- The image in `GL n K` of an element of `GL n O` has entries of valuation at most `1`. -/
theorem Valuation.Integers.map_map_algebraMap_apply_le_one (hv : v.Integers O) (g : GL n O)
    (i j : n) : v ((GeneralLinearGroup.map (algebraMap O K) g : GL n K) i j) ≤ 1 := by
  rw [GeneralLinearGroup.map_apply]
  exact hv.map_le_one _

/-- **Integral invertible matrices preserve closed balls.** For `O` the ring of integers of `v`,
an element of `GL n O` maps a vector of `n → K` into the closed ball
`{u | ∀ i, v (u i) ≤ γ}` exactly when the vector already lies in it. -/
theorem Valuation.Integers.forall_map_mulVec_le_iff (hv : v.Integers O) (g : GL n O)
    {u : n → K} {γ : Γ₀} :
    (∀ i, v ((((GeneralLinearGroup.map (algebraMap O K) g : GL n K) : Matrix n n K) *ᵥ u) i) ≤
      γ) ↔ ∀ i, v (u i) ≤ γ := by
  refine ⟨fun hu i ↦ ?_, fun hu i ↦ one_mul γ ▸ v.map_mulVec_le
    (hv.map_map_algebraMap_apply_le_one g) hu i⟩
  have hg := hv.map_map_algebraMap_apply_le_one g⁻¹
  rw [_root_.map_inv] at hg
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, one_mul] using v.map_mulVec_le hg hu i

/-- **Integral invertible matrices preserve open balls.** For `O` the ring of integers of `v`,
an element of `GL n O` maps a vector of `n → K` into the open ball `{u | ∀ i, v (u i) < γ}`
exactly when the vector already lies in it. -/
theorem Valuation.Integers.forall_map_mulVec_lt_iff (hv : v.Integers O) (g : GL n O)
    {u : n → K} {γ : Γ₀} :
    (∀ i, v ((((GeneralLinearGroup.map (algebraMap O K) g : GL n K) : Matrix n n K) *ᵥ u) i) <
      γ) ↔ ∀ i, v (u i) < γ := by
  -- a strict bound at any coordinate forces `γ ≠ 0`
  have key {A : Matrix n n K} (hA : ∀ a b, v (A a b) ≤ 1) {w : n → K} (hw : ∀ i, v (w i) < γ)
      (i : n) : v ((A *ᵥ w) i) < γ :=
    v.map_mulVec_lt hA (lt_of_le_of_lt zero_le (hw i)).ne' hw i
  refine ⟨fun hu i ↦ ?_, fun hu ↦ key (hv.map_map_algebraMap_apply_le_one g) hu⟩
  have hg := hv.map_map_algebraMap_apply_le_one g⁻¹
  rw [_root_.map_inv] at hg
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using key hg hu i

end Integers

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- The map `GL m A → GL m K` along `algebraMap A K` is the map along the inclusion `A.subtype`. -/
theorem map_algebraMap_eq_map_subtype {m : Type*} [Fintype m] [DecidableEq m] :
    GeneralLinearGroup.map (n := m) (algebraMap A K) = GeneralLinearGroup.map A.subtype :=
  congrArg _ (RingHom.ext A.algebraMap_apply)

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
    ∃ k : GL m A, GeneralLinearGroup.map (algebraMap A K) k = c :=
  (ValuationRing.integers A K).mem_range_map_algebraMap_iff.2 ⟨hc, hdet⟩

/-- The determinant of an element of `GL m A` mapped into `GL m K` has valuation `1`. -/
theorem valuation_det_map_eq_one {m : Type*} [Fintype m] [DecidableEq m] (k : GL m A) :
    A.valuation ((GeneralLinearGroup.map (algebraMap A K) k : GL m K) : Matrix m m K).det = 1 :=
  ((ValuationRing.integers A K).mem_range_map_algebraMap_iff.1 ⟨k, rfl⟩).2

/-- `(M - 1) i j` lies in `IsLocalRing.maximalIdeal A` iff
`(M i j : K) - (1 : Matrix m m K) i j` has `A.valuation` strictly less than `1`. -/
theorem matrix_sub_one_apply_mem_maximalIdeal_iff {m : Type*} [DecidableEq m]
    (M : Matrix m m A) (i j : m) :
    (M - 1) i j ∈ IsLocalRing.maximalIdeal A ↔
      A.valuation ((M i j : K) - (1 : Matrix m m K) i j) < 1 := by
  rw [A.valuation_lt_one_iff]
  simp [Matrix.one_apply, apply_ite Subtype.val]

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
  · have h1 (i j : m) : A.valuation ((g : Matrix m m K) i j) ≤ 1 := by
      have hone : A.valuation ((1 : Matrix m m K) i j) ≤ 1 := by
        simp only [Matrix.one_apply]; split_ifs <;> simp
      simpa using (A.valuation.map_add ((g : Matrix m m K) i j - (1 : Matrix m m K) i j)
        ((1 : Matrix m m K) i j)).trans (max_le (hlt i j).le hone)
    obtain ⟨M, hM_map⟩ := A.exists_map_matrix_eq_of_valuation_le_one h1
    have hM (i j : m) : (M i j : K) = (g : Matrix m m K) i j := by
      simpa using congr_fun₂ hM_map i j
    have hmem (i j : m) : (M - 1) i j ∈ IsLocalRing.maximalIdeal A :=
      (A.matrix_sub_one_apply_mem_maximalIdeal_iff M i j).mpr (by simpa [hM] using hlt i j)
    have hresM : (IsLocalRing.residue A).mapMatrix M = 1 := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← sub_eq_zero]
      simpa [Matrix.one_apply, apply_ite (IsLocalRing.residue A)] using
        (IsLocalRing.residue_eq_zero_iff _).mpr (hmem i j)
    have hunit : IsUnit M.det := IsLocalRing.notMem_maximalIdeal.mp <| by
      rw [← IsLocalRing.residue_eq_zero_iff, RingHom.map_det, hresM, Matrix.det_one]
      exact one_ne_zero
    refine Subgroup.mem_map.mpr ⟨GeneralLinearGroup.mk'' M hunit,
      (GeneralLinearGroup.mem_ker_map_iff _).mpr fun i j ↦ ?_, ?_⟩
    · simpa [IsLocalRing.ker_residue] using hmem i j
    · ext i j
      simp [GeneralLinearGroup.map_apply, hM]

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
