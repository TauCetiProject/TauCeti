/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.HyperplaneSubgroup
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Row shears and completed columns

Let `ι : r ↪ m` be an embedding of finite index types and `R` a commutative ring.

For a column `v : r → R` and a row `l : m → R`, the **row shear** `Matrix.rowShear ι v l` is the
`m × m` matrix `1 + v' l`, where `v'` is `v` on the range of `ι` and `0` elsewhere. It fixes every
matrix that `l` annihilates (`Matrix.one_add_vecMulVec_mul_eq_self`), its rows outside the range of
`ι` are those of the identity, and its block on the range of `ι` is `1 + v (l ∘ ι)`. Over a local
ring, every element of the subgroup of `GL_r` fixing the hyperplane of the reduced row `l ∘ ι`
(`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup`) is the reduction of the block of an
invertible row shear along `l`.

For an `m × r` matrix `u`, the **completed columns** `Matrix.completeColumns ι u` form the `m × m`
matrix whose columns at the range of `ι` are those of `u` and whose other columns are standard basis
vectors. Its determinant is that of the block `u.submatrix ι id`.

## Main definitions

* `Matrix.rowShear`: the row shear `1 + v' l`.
* `Matrix.completeColumns`: the completed columns of `u`.

## Main results

* `Matrix.det_rowShear`: `det (1 + v' l) = 1 + (l ∘ ι) ⬝ᵥ v`.
* `Matrix.inv_extendGL_mul_mem_columnRowFixingSubgroup`: a row shear whose block is `s` is
  `diag(s, 1)` times a matrix fixing the columns at the range of `ι`.
* `Matrix.exists_rowShear_of_mem_hyperplaneFixingSubgroup`: lifting the hyperplane-fixing subgroup
  over the residue field of a local ring to invertible row shears.
* `Matrix.det_completeColumns`: `det (completeColumns ι u) = det (u.submatrix ι id)`.
* `Matrix.det_toSquareBlock_eq_det_submatrix`: the determinant of the block of a labelling whose
  block `true` is the range of `ι`.

## Attribution

Adapted from `New.rowShear`, `New.det_rowShear`, `New.map_rowShear` and `New.completeColumns` in
`src/New/OneLift/FalseLifts/BottomOfTower.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
column `v'` is `inclMatrix R ι *ᵥ v`; here it is `Function.extend ι v 0`.
-/

public section

open TauCeti TauCeti.Matrix.GeneralLinearGroup

namespace Matrix

variable {R : Type*} [CommRing R] {m r : Type*} [DecidableEq m] (ι : r ↪ m)

/-- The row shear `1 + v' l`, with `v'` equal to `v` on the range of `ι` and to `0` elsewhere. -/
noncomputable def rowShear (v : r → R) (l : m → R) : Matrix m m R :=
  1 + vecMulVec (Function.extend ι v 0) l

/-- The defining formula of `rowShear`. -/
theorem rowShear_def (v : r → R) (l : m → R) :
    rowShear ι v l = 1 + vecMulVec (Function.extend ι v 0) l :=
  (rfl)

/-- Row shears are carried to row shears by ring homomorphisms. -/
theorem map_rowShear {S : Type*} [CommRing S] (f : R →+* S) (v : r → R) (l : m → R) :
    (rowShear ι v l).map f = rowShear ι (f ∘ v) (f ∘ l) := by
  ext i j
  by_cases hi : ∃ a, ι a = i
  · obtain ⟨a, rfl⟩ := hi
    simp [rowShear_def, Matrix.one_apply, vecMulVec_apply, ι.injective.extend_apply, apply_ite f]
  · simp [rowShear_def, Matrix.one_apply, vecMulVec_apply, Function.extend_apply' _ _ _ hi,
      apply_ite f]

/-- The determinant of a row shear: `det (1 + v' l) = 1 + (l ∘ ι) ⬝ᵥ v`. -/
theorem det_rowShear [Fintype m] [Fintype r] (v : r → R) (l : m → R) :
    (rowShear ι v l).det = 1 + (l ∘ ι) ⬝ᵥ v := by
  rw [rowShear_def, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp only [dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun i _ hi ↦ by
    rw [Finset.mem_map] at hi
    simp only [Finset.mem_univ, true_and, not_exists] at hi
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hi a ha, Pi.zero_apply, mul_zero]]
  simp [Finset.sum_map, ι.injective.extend_apply]

/-- The block of a row shear on the range of `ι` is `1 + v (l ∘ ι)`. -/
theorem rowShear_apply_embedding [DecidableEq r] (v : r → R) (l : m → R) (a b : r) :
    rowShear ι v l (ι a) (ι b) = (1 + vecMulVec v (l ∘ ι)) a b := by
  simp [rowShear_def, Matrix.one_apply, vecMulVec_apply, ι.injective.extend_apply]

/-- A row of a row shear outside the range of `ι` is a row of the identity. -/
theorem rowShear_apply_of_notMem_left (v : r → R) (l : m → R) {i : m} (hi : i ∉ Set.range ι)
    (j : m) : rowShear ι v l i j = (1 : Matrix m m R) i j := by
  rw [rowShear_def, Matrix.add_apply, vecMulVec_apply, Function.extend_apply' _ _ _ hi,
    Pi.zero_apply, zero_mul, add_zero]

/-- The entries of a row shear in a row of the range of `ι` and a column outside it. -/
theorem rowShear_apply_of_notMem_right (v : r → R) (l : m → R) (a : r) {j : m}
    (hj : j ∉ Set.range ι) : rowShear ι v l (ι a) j = v a * l j := by
  have hne : ι a ≠ j := fun h ↦ hj ⟨a, h⟩
  simp [rowShear_def, hne, vecMulVec_apply, ι.injective.extend_apply]

section Extend

variable [Fintype m] [Fintype r] [DecidableEq r]

/-- On the columns of the range of `ι`, a row shear whose block is `s` agrees with `diag(s, 1)`. -/
theorem rowShear_apply_eq_extendGL {s : GL r R} {v : r → R} {l : m → R}
    (hs : (s : Matrix r r R) = 1 + vecMulVec v (l ∘ ι)) (i : m) (b : r) :
    rowShear ι v l i (ι b) = (ι.extendGL R s : Matrix m m R) i (ι b) := by
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := hi
    rw [rowShear_apply_embedding, Function.Embedding.coe_extendGL_apply_apply, hs]
  · rw [rowShear_apply_of_notMem_left ι v l hi,
      Function.Embedding.coe_extendGL_apply_of_notMem_left s hi]

/-- A row shear `h` whose block is `s` is `diag(s, 1)` times a matrix fixing the columns of the
range of `ι`. -/
theorem inv_extendGL_mul_mem_columnRowFixingSubgroup {s : GL r R} {v : r → R} {l : m → R}
    (hs : (s : Matrix r r R) = 1 + vecMulVec v (l ∘ ι)) {h : GL m R}
    (hh : (h : Matrix m m R) = rowShear ι v l) :
    (ι.extendGL R s)⁻¹ * h ∈ columnRowFixingSubgroup R (Set.range ι) ∅ := by
  rw [mem_columnRowFixingSubgroup_iff]
  refine ⟨?_, fun i hi ↦ absurd hi (Set.notMem_empty i)⟩
  rintro _ ⟨b, rfl⟩ i
  -- The columns `ι b` of `h` and of `diag(s, 1)` agree.
  have hcol : (h : Matrix m m R) * (1 : Matrix m m R).submatrix id (fun _ : Unit ↦ ι b) =
      (ι.extendGL R s : Matrix m m R) * (1 : Matrix m m R).submatrix id (fun _ : Unit ↦ ι b) := by
    ext i' u
    simp only [Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hh]
    exact rowShear_apply_eq_extendGL ι hs i' b
  have := congrArg (fun M ↦ ((ι.extendGL R s)⁻¹ : GL m R).val * M) hcol
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
  have h' := congrFun (congrFun this i) ()
  simpa [Matrix.mul_apply, Matrix.one_apply] using h'

end Extend

/-- A row shear along a row vanishing off the range of `ι` is block triangular for a labelling
whose block `true` is the range of `ι`. -/
theorem blockTriangular_rowShear (v : r → R) {l : m → R} (hl : ∀ j ∉ Set.range ι, l j = 0)
    {b : m → Bool} (hb : ∀ i, b i = true ↔ i ∈ Set.range ι) :
    (rowShear ι v l).BlockTriangular b := by
  intro i j hij
  have hi : b i = true := by
    revert hij
    cases b j <;> cases b i <;> decide
  have hj : b j = false := by
    revert hij
    cases b j <;> cases b i <;> decide
  obtain ⟨a, rfl⟩ := (hb _).1 hi
  have hj' : j ∉ Set.range ι := fun h ↦ by simp [(hb j).2 h] at hj
  rw [rowShear_apply_of_notMem_right ι v l a hj', hl j hj', mul_zero]

/-- The determinant of the block `true` of a labelling `b` whose block `true` is the range of `ι`
is the determinant of `M.submatrix ι ι`. -/
theorem det_toSquareBlock_eq_det_submatrix [Fintype m] [Fintype r] [DecidableEq r]
    (M : Matrix m m R) {b : m → Bool} (hb : ∀ i, b i = true ↔ i ∈ Set.range ι) :
    (M.toSquareBlock b true).det = (M.submatrix ι ι).det := by
  rw [toSquareBlock_def]
  convert (det_submatrix_eq_of_range_eq ι.injective (s := {i | b i = true})
    (Set.ext fun i ↦ (hb i).symm) M).symm

/-- The determinant of the block `true` of a row shear, for a labelling whose block `true` is the
range of `ι`, is `det (1 + v (l ∘ ι))`. -/
theorem det_toSquareBlock_rowShear [Fintype m] [Fintype r] [DecidableEq r] (v : r → R)
    (l : m → R) {b : m → Bool} (hb : ∀ i, b i = true ↔ i ∈ Set.range ι) :
    ((rowShear ι v l).toSquareBlock b true).det = (1 + vecMulVec v (l ∘ ι)).det := by
  rw [det_toSquareBlock_eq_det_submatrix ι _ hb]
  congr 1
  ext a c
  exact rowShear_apply_embedding ι v l a c

/-- **Lifting the hyperplane-fixing subgroup to row shears.** Over a local ring, every element `s`
of the subgroup fixing the hyperplane of the reduced row `l ∘ ι` is the reduction of the block of an
invertible row shear along `l`. -/
theorem exists_rowShear_of_mem_hyperplaneFixingSubgroup [IsLocalRing R] [Fintype m] [Fintype r]
    [DecidableEq r] (l : m → R) {s : GL r (IsLocalRing.ResidueField R)}
    (hs : s ∈ hyperplaneFixingSubgroup ((IsLocalRing.residue R ∘ l) ∘ ι)) :
    ∃ v : r → R, IsUnit (rowShear ι v l).det ∧
      (s : Matrix r r _) = 1 + vecMulVec (IsLocalRing.residue R ∘ v)
        ((IsLocalRing.residue R ∘ l) ∘ ι) := by
  obtain ⟨v₀, hv₀⟩ := mem_hyperplaneFixingSubgroup_iff.1 hs
  choose v hv using fun b ↦ IsLocalRing.residue_surjective (v₀ b)
  have hv' : IsLocalRing.residue R ∘ v = v₀ := funext hv
  refine ⟨v, ?_, by rw [hv', hv₀]⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply,
    map_rowShear, det_rowShear]
  have hdet := Matrix.isUnits_det_units s
  rw [hv₀, ← hv', vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow] at hdet
  exact hdet.ne_zero

/-! ### Completed columns -/

/-- The `m × m` matrix whose columns at the range of `ι` are those of `u` and whose other columns
are those of the identity. -/
noncomputable def completeColumns (u : Matrix m r R) : Matrix m m R :=
  Matrix.of fun i j ↦ Function.extend ι (u i) (fun j ↦ (1 : Matrix m m R) i j) j

/-- The columns of `completeColumns ι u` at the range of `ι` are those of `u`. -/
theorem completeColumns_apply_embedding (u : Matrix m r R) (i : m) (a : r) :
    completeColumns ι u i (ι a) = u i a := by
  simp [completeColumns, ι.injective.extend_apply]

/-- The columns of `completeColumns ι u` outside the range of `ι` are those of the identity. -/
theorem completeColumns_apply_of_notMem (u : Matrix m r R) (i : m) {j : m}
    (hj : j ∉ Set.range ι) : completeColumns ι u i j = (1 : Matrix m m R) i j := by
  simp [completeColumns, Function.extend_apply' _ _ _ (by simpa using hj)]

/-- Keeping the columns at the range of `ι` of the completed columns of `u` gives `u`. -/
theorem completeColumns_mul_submatrix_one [Fintype m] (u : Matrix m r R) :
    completeColumns ι u * (1 : Matrix m m R).submatrix id ι = u := by
  ext i a
  simp [Matrix.mul_apply, Matrix.one_apply, completeColumns_apply_embedding]

/-- Completing the columns of the identity on the range of `ι` gives the identity. -/
theorem completeColumns_submatrix_one :
    completeColumns ι ((1 : Matrix m m R).submatrix id ι) = 1 := by
  ext i j
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := hj
    rw [completeColumns_apply_embedding, submatrix_apply, id]
  · rw [completeColumns_apply_of_notMem ι _ i hj]

/-- Completed columns are carried to completed columns by ring homomorphisms. -/
theorem map_completeColumns {S : Type*} [CommRing S] (f : R →+* S) (u : Matrix m r R) :
    (completeColumns ι u).map f = completeColumns ι (u.map f) := by
  ext i j
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := hj
    rw [Matrix.map_apply, completeColumns_apply_embedding, completeColumns_apply_embedding,
      Matrix.map_apply]
  · rw [Matrix.map_apply, completeColumns_apply_of_notMem ι _ i hj,
      completeColumns_apply_of_notMem ι _ i hj, Matrix.one_apply, Matrix.one_apply, apply_ite f,
      map_one, map_zero]

/-- The determinant of the completed columns of `u` is that of the block `u.submatrix ι id`. -/
theorem det_completeColumns [Fintype m] [Fintype r] [DecidableEq r] (u : Matrix m r R) :
    (completeColumns ι u).det = (u.submatrix ι id).det := by
  classical
  let e : r ⊕ {j // j ∉ Set.range ι} ≃ m :=
    (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range ι))
  have he₁ (a : r) : e (.inl a) = ι a := rfl
  have he₂ (j : {j // j ∉ Set.range ι}) : e (.inr j) = j := rfl
  have hblock : (completeColumns ι u).submatrix e e =
      fromBlocks (u.submatrix ι id) 0 (u.submatrix Subtype.val id) 1 := by
    ext (a | j) (b | j')
    · rw [submatrix_apply, he₁, he₁, completeColumns_apply_embedding, fromBlocks_apply₁₁,
        submatrix_apply, id]
    · rw [submatrix_apply, he₁, he₂, completeColumns_apply_of_notMem ι _ _ j'.prop,
        fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.one_apply_ne]
      exact fun h ↦ j'.prop ⟨a, h⟩
    · rw [submatrix_apply, he₂, he₁, completeColumns_apply_embedding, fromBlocks_apply₂₁,
        submatrix_apply, id]
    · rw [submatrix_apply, he₂, he₂, completeColumns_apply_of_notMem ι _ _ j'.prop,
        fromBlocks_apply₂₂]
      simp [Matrix.one_apply, Subtype.ext_iff]
  rw [← det_submatrix_equiv_self e, hblock, det_fromBlocks_zero₁₂, det_one, mul_one]

/-- Completed columns are block triangular for a labelling whose block `true` is the range of
`ι`. -/
theorem blockTriangular_completeColumns (u : Matrix m r R) {b : m → Bool}
    (hb : ∀ i, b i = true ↔ i ∈ Set.range ι) : (completeColumns ι u).BlockTriangular b := by
  intro i j hij
  have hi : b i = true := by
    revert hij
    cases b j <;> cases b i <;> decide
  have hj : b j = false := by
    revert hij
    cases b j <;> cases b i <;> decide
  have hj' : j ∉ Set.range ι := fun h ↦ by simp [(hb j).2 h] at hj
  rw [completeColumns_apply_of_notMem ι u i hj', Matrix.one_apply_ne]
  rintro rfl
  exact hj' ((hb i).1 hi)

omit [DecidableEq m] in
/-- If the rows of `g` at the range of `ι` vanish outside the range of `ι`, then the rows at the
range of `ι` of `g u` are the block `g.submatrix ι ι` times the rows of `u` there. -/
theorem submatrix_mul_of_forall_eq_zero [Fintype m] [Fintype r] {p : Type*} {g : Matrix m m R}
    (hg : ∀ a j, j ∉ Set.range ι → g (ι a) j = 0) (u : Matrix m p R) :
    (g * u).submatrix ι id = g.submatrix ι ι * u.submatrix ι id := by
  ext a c
  simp only [submatrix_apply, id, Matrix.mul_apply]
  refine (Fintype.sum_of_injective ι ι.injective _ _ (fun j hj ↦ ?_) fun b ↦ rfl).symm
  rw [hg a j hj, zero_mul]

end Matrix
