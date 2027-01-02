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
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.Valuation.Integer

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
* `Valuation.exists_map_mul_map_mul_apply_eq_sq`: if `g i j` is an entry of `g` of largest
  valuation, then some `k ∈ GL m O` makes the `(i, j)` entry of `g k g` of valuation
  `v (g i j) ^ 2`.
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
* `Valuation.mem_range_map_valuationSubring_iff`: an explicit valuation characterizes the image of
  the integral general linear group by its entries and determinant.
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

/-- **An entry of largest valuation can be squared.** Let `v` be a valuation of a commutative ring
`K`, let `g` be a square matrix over `K`, and let `g i j` be an entry of largest valuation. For any
commutative ring `O` mapping to `K` there is `k ∈ GL m O` such that the `(i, j)` entry of `g k g`
has valuation `v (g i j) ^ 2`.

So if a subgroup of `GL m K` contains the image of `GL m O` and the valuations of the entries of its
elements have a largest value, then this value is at most `1`. -/
theorem Valuation.exists_map_mul_map_mul_apply_eq_sq {K Γ₀ O m : Type*} [CommRing K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [CommRing O] (f : O →+* K)
    [Fintype m] [DecidableEq m] (g : Matrix m m K) {i j : m} (h : ∀ p q, v (g p q) ≤ v (g i j)) :
    ∃ k : GL m O, v ((g * (GeneralLinearGroup.map f k : Matrix m m K) * g) i j) =
      v (g i j) ^ 2 := by
  have hle (p q r s : m) : v (g p q * g r s) ≤ v (g i j) ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (h p q) (h r s)
  by_contra! hne
  have hS : v (∑ r, g i r * g r j) < v (g i j) ^ 2 :=
    lt_of_le_of_ne (v.map_sum_le fun r _ ↦ hle _ _ _ _)
      (by simpa [Matrix.mul_apply] using hne 1)
  -- Inserting the transvection `1 + E_{pq}` adds the single product `g i p * g q j` to the entry.
  have key {p q : m} (hpq : p ≠ q) : v (g i p * g q j) < v (g i j) ^ 2 := by
    refine lt_of_le_of_ne (hle _ _ _ _) fun he ↦ hne (TauCeti.transvectionUnit hpq 1) ?_
    rw [TauCeti.map_transvectionUnit, TauCeti.coe_transvectionUnit_eq_one_add_single, map_one,
      Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.add_apply, mul_single_mul_apply,
      mul_one, Matrix.mul_apply, v.map_add_eq_of_lt_right (by rwa [he]), he]
  have haa : v (g i j * g i j) = v (g i j) ^ 2 := by rw [map_mul, sq]
  rcases eq_or_ne i j with rfl | hij
  · have hrest : v (∑ r ∈ Finset.univ.erase i, g i r * g r i) < v (g i i) ^ 2 := by
      refine v.map_sum_lt (ne_zero_of_lt hS) fun r hr ↦ ?_
      refine lt_of_le_of_lt ?_ (key (Finset.ne_of_mem_erase hr).symm)
      simpa only [map_mul] using mul_le_mul_left (h i r) _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hS
    refine haa.not_lt ?_
    simpa using v.map_sub_lt hS hrest
  · exact (key hij.symm).ne haa

section Integers

variable {K Γ₀ O n : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
  [CommRing O] [Algebra O K] [Fintype n] [DecidableEq n]

/-- **Integral invertible matrices preserve closed balls.** For `O` the ring of integers of `v`,
an element of `GL n O` maps a vector of `n → K` into the closed ball
`{u | ∀ i, v (u i) ≤ γ}` exactly when the vector already lies in it. -/
theorem Valuation.Integers.forall_map_mulVec_le_iff (hv : v.Integers O) (g : GL n O)
    {u : n → K} {γ : Γ₀} :
    (∀ i, v ((((GeneralLinearGroup.map (algebraMap O K) g : GL n K) : Matrix n n K) *ᵥ u) i) ≤
      γ) ↔ ∀ i, v (u i) ≤ γ := by
  have hle (h : GL n O) := (hv.mem_range_map_algebraMap_iff.1 ⟨h, rfl⟩).1
  refine ⟨fun hu i ↦ ?_, fun hu i ↦ one_mul γ ▸ v.map_mulVec_le (hle g i) hu⟩
  have := v.map_mulVec_le (hle g⁻¹ i) hu
  rwa [_root_.map_inv, GeneralLinearGroup.inv_mulVec_mulVec, one_mul] at this

/-- **Integral invertible matrices preserve open balls.** For `O` the ring of integers of `v`,
an element of `GL n O` maps a vector of `n → K` into the open ball `{u | ∀ i, v (u i) < γ}`
exactly when the vector already lies in it. -/
theorem Valuation.Integers.forall_map_mulVec_lt_iff (hv : v.Integers O) (g : GL n O)
    {u : n → K} {γ : Γ₀} :
    (∀ i, v ((((GeneralLinearGroup.map (algebraMap O K) g : GL n K) : Matrix n n K) *ᵥ u) i) <
      γ) ↔ ∀ i, v (u i) < γ := by
  have hle (h : GL n O) := (hv.mem_range_map_algebraMap_iff.1 ⟨h, rfl⟩).1
  -- a strict bound at any coordinate forces `γ ≠ 0`
  refine ⟨fun hu i ↦ ?_, fun hu i ↦ v.map_mulVec_lt (hle g i) (zero_le.trans_lt (hu i)).ne' hu⟩
  have := v.map_mulVec_lt (hle g⁻¹ i) (zero_le.trans_lt (hu i)).ne' hu
  rwa [_root_.map_inv, GeneralLinearGroup.inv_mulVec_mulVec] at this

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

namespace Valuation

/-- An invertible matrix over a valued field lies in the image of the general linear group of
the valuation subring exactly when its entries are integral and its determinant has valuation one.
-/
theorem mem_range_map_valuationSubring_iff {K Γ n : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype n] [DecidableEq n]
    (w : Valuation K Γ) (g : GL n K) :
    (g ∈ (GeneralLinearGroup.map (algebraMap w.valuationSubring K)).range) ↔
      (∀ i j, w (g i j) ≤ 1) ∧ w g.val.det = 1 := by
  let A := w.valuationSubring
  have hle (x : K) : A.valuation x ≤ 1 ↔ w x ≤ 1 :=
    (A.valuation_le_one_iff x).trans (w.mem_valuationSubring_iff x)
  have hdet : A.valuation g.val.det = 1 ↔ w g.val.det = 1 :=
    w.isEquiv_valuation_valuationSubring.symm.eq_one_iff_eq_one
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨fun i j ↦ (k i j).property,
      (w.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one).2 (A.valuation_det_map_eq_one k)⟩
  · rintro ⟨hg, hd⟩
    exact A.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one
      (fun i j ↦ (hle _).2 (hg i j)) (hdet.2 hd)

end Valuation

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
