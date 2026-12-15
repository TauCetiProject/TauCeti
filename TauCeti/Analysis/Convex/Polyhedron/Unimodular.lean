/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.VectorPartition.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Convex.Polyhedron.HoffmanKruskal
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Logic.Function.Extend

/-!
# Unimodular matrices and integral vertices of `{x ≥ 0 | A x = b}`

For an integer matrix `A` with `r` rows and a real vector `b`, `Matrix.partitionPolyhedron A b` is
the polyhedron `{x | 0 ≤ x, A x = b}` of real vectors indexed by the columns of `A`. When `A` has
real rank `r`, all its `r × r` column minors lie in `{0, 1, -1}` exactly when, for every integer
vector `b`, every vertex of `partitionPolyhedron A b` has integer coordinates.

The forward direction extends the support columns of a vertex to `r` columns with a nonzero minor
(`Matrix.exists_det_submatrix_ne_zero_of_linearIndepOn`) and solves the square system by
Cramer's rule. The converse direction does not use the rank: for a nonsingular minor `B` and an
integer vector `v`, an integer shift of `B⁻¹ v` is a nonnegative vertex of a polyhedron, so `B⁻¹ v`
is integral, and `det B` is a unit.

## Main results

* `Matrix.mem_extremePoints_partitionPolyhedron_iff`: the vertex criterion for
  `partitionPolyhedron A b`.
* `Matrix.integral_of_mem_extremePoints_partitionPolyhedron`: if all maximal minors lie in
  `{0, 1, -1}` and `A` has rank `r`, every vertex of `partitionPolyhedron A b` is integral for
  integral `b`.
* `Matrix.extend_mem_extremePoints_partitionPolyhedron`: a nonnegative vector on the columns of a
  nonzero maximal minor is a vertex of its polyhedron.
* `Matrix.isUnit_det_submatrix_of_forall_extremePoints_partitionPolyhedron`: if all these vertices
  are integral, every nonzero maximal minor is `1` or `-1`.
* `Matrix.forall_det_mem_iff_forall_extremePoints_realFibre`: the theorem of Veinott and Dantzig.

## References

* Alexander Schrijver, *A Course in Combinatorial Optimization*, lecture notes, version of
  March 23, 2017, on the author's page (`homepages.cwi.nl/~lex/files/dict.pdf`): Theorem 8.2
  (pp. 136-137).
-/

public section

open Set Function

namespace Matrix

variable {r : ℕ} {ι : Type*} [Fintype ι]

/-- The polyhedron `partitionPolyhedron A b` is the nonnegative polyhedron cut out by the rows of
`A` and `-A`. -/
theorem partitionPolyhedron_eq_setOf_fromRows (A : Matrix (Fin r) ι ℤ) (b : Fin r → ℝ) :
    A.partitionPolyhedron b = {y | 0 ≤ y ∧
      fromRows (A.map ((↑) : ℤ → ℝ)) (-A.map ((↑) : ℤ → ℝ)) *ᵥ y ≤ Sum.elim b (-b)} := by
  ext y
  rw [mem_partitionPolyhedron, Set.mem_ofPred_eq, fromRows_mulVec, Sum.elim_le_elim_iff,
    neg_mulVec, neg_le_neg_iff, ← le_antisymm_iff]

/-- **Vertices of `partitionPolyhedron A b`.** A point `x` of the polyhedron is a vertex exactly
when the only vector `c` with `A c = 0` that vanishes on the zero coordinates of `x` is `c = 0`. -/
theorem mem_extremePoints_partitionPolyhedron_iff {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℝ}
    {x : ι → ℝ} (hx : x ∈ A.partitionPolyhedron b) :
    x ∈ extremePoints ℝ (A.partitionPolyhedron b) ↔
      ∀ c : ι → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ c = 0 → (∀ j, x j = 0 → c j = 0) → c = 0 := by
  have hAx := (mem_partitionPolyhedron.1 hx).2
  rw [partitionPolyhedron_eq_setOf_fromRows] at hx ⊢
  rw [mem_extremePoints_nonneg_iff_forall_tight hx]
  refine forall_congr' fun c ↦ ?_
  simp only [fromRows_mulVec, neg_mulVec, Sum.forall, Sum.elim_inl, Sum.elim_inr, hAx,
    Pi.neg_apply, forall_const, neg_eq_zero, and_self, funext_iff, Pi.zero_apply]

/-- If all maximal minors of an integer matrix `A` of real rank `r` lie in `{0, 1, -1}`, then
every vertex of `partitionPolyhedron A b` with `b` integral has integer coordinates. -/
theorem integral_of_mem_extremePoints_partitionPolyhedron {A : Matrix (Fin r) ι ℤ}
    (hrank : (A.map ((↑) : ℤ → ℝ)).rank = r)
    (hA : ∀ e : Fin r → ι, Injective e → (A.submatrix id e).det ∈ range SignType.cast)
    {b : Fin r → ℤ} {x : ι → ℝ}
    (hx : x ∈ extremePoints ℝ (A.partitionPolyhedron fun i ↦ (b i : ℝ))) :
    ∀ j, ∃ k : ℤ, x j = k := by
  classical
  set A' := A.map ((↑) : ℤ → ℝ)
  have hAx := (mem_partitionPolyhedron.1 hx.1).2
  have hker := (mem_extremePoints_partitionPolyhedron_iff hx.1).1 hx
  have hrow : LinearIndependent ℝ A'.row := vecMul_injective_iff.1
    ((rank_eq_card_iff_vecMul_injective A').1 (by rw [hrank, Fintype.card_fin]))
  -- The columns of `A` on the support of `x` are linearly independent.
  have hs : LinearIndepOn ℝ A'.col {j | x j ≠ 0} := by
    -- `LinearIndepOn` unfolds to the columns of a submatrix (`linearIndependent_set_coe_iff`).
    change LinearIndependent ℝ (A'.submatrix id ((↑) : {j // x j ≠ 0} → ι)).col
    rw [← mulVec_injective_iff]
    intro u v huv
    have h := hker (Subtype.val.extend (u - v) 0)
      (by rw [mulVec_extend_zero Subtype.val_injective, mulVec_sub, huv, sub_self])
      fun j hj ↦ extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ k.property (hk ▸ hj)
    funext k
    have hk := congrFun h k.val
    rw [Subtype.val_injective.extend_apply] at hk
    exact sub_eq_zero.1 hk
  -- They extend to `r` columns `e` with a nonzero minor, which is then `1` or `-1`.
  obtain ⟨e, hse, hdet⟩ := exists_det_submatrix_ne_zero_of_linearIndepOn hrow hs
  have hdet' : (A.submatrix id e).det ≠ 0 := det_submatrix_ne_zero_of_map (Int.castRingHom ℝ) hdet
  have hunit : IsUnit (A.submatrix id e).det := by
    obtain ⟨s, hs⟩ := hA e e.injective
    rw [Int.isUnit_iff]
    rcases s with _ | _ | _ <;> simp [← hs] at hdet' ⊢
  -- On the columns `e` the vector `x` solves the square system, so it is integral.
  have hsupp : ∀ j ∉ range e, x j = 0 := fun j hj ↦ by
    by_contra h
    exact hj (hse h)
  have hext : (⇑e).extend (x ∘ e) 0 = x := extend_comp_eq_of_forall_notMem_range hsupp
  have hBx : (A.submatrix id e).map ((↑) : ℤ → ℝ) *ᵥ (x ∘ e) = fun i ↦ (b i : ℝ) := by
    rw [← hAx, ← hext, mulVec_extend_zero e.injective, hext]
    rfl
  have hxe := (map_intCast_mulVec_eq_intCast_iff hunit).1 hBx
  intro j
  by_cases hj : j ∈ range e
  · obtain ⟨k, rfl⟩ := hj
    exact ⟨_, congrFun hxe k⟩
  · exact ⟨0, by simp [hsupp j hj]⟩

/-- A nonnegative vector `z`, extended by zero off the columns `e` of a nonzero maximal minor
`B` of `A`, is a vertex of the polyhedron `partitionPolyhedron A (B z)`. -/
theorem extend_mem_extremePoints_partitionPolyhedron {A : Matrix (Fin r) ι ℤ} {e : Fin r → ι}
    (hdet : (A.submatrix id e).det ≠ 0) {z : Fin r → ℝ} (hz : 0 ≤ z) :
    e.extend z 0 ∈
      extremePoints ℝ (A.partitionPolyhedron ((A.submatrix id e).map ((↑) : ℤ → ℝ) *ᵥ z)) := by
  classical
  have he : Injective e := fun i j hij ↦
    (linearIndependent_cols_of_det_ne_zero hdet).injective (by ext k; simp [hij])
  have hxF :
      e.extend z 0 ∈ A.partitionPolyhedron ((A.submatrix id e).map ((↑) : ℤ → ℝ) *ᵥ z) := by
    refine mem_partitionPolyhedron.2 ⟨fun j ↦ ?_, mulVec_extend_zero he _ _⟩
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      simpa [he.extend_apply] using hz k
    · simp [extend_apply', hj]
  have hAx := (mem_partitionPolyhedron.1 hxF).2
  rw [partitionPolyhedron_eq_setOf_fromRows] at hxF ⊢
  -- The rows of `A` are tight, and their minor on the columns `e` is nonsingular.
  exact mem_extremePoints_nonneg_of_isUnit_det_submatrix (f := Sum.inl) (g := e)
    (isUnit_det_map_intCast hdet) hxF (fun i ↦ by simp [fromRows_mulVec, hAx])
    fun j hj ↦ extend_apply' _ _ _ hj

/-- If every vertex of `partitionPolyhedron A b` is integral for every integral `b`, then every
nonzero maximal minor of `A` is a unit, that is `1` or `-1`. -/
theorem isUnit_det_submatrix_of_forall_extremePoints_partitionPolyhedron
    {A : Matrix (Fin r) ι ℤ}
    (hA : ∀ b : Fin r → ℤ, ∀ x ∈ extremePoints ℝ (A.partitionPolyhedron fun i ↦ (b i : ℝ)),
      ∀ j, ∃ k : ℤ, x j = k)
    {e : Fin r → ι} (hdet : (A.submatrix id e).det ≠ 0) :
    IsUnit (A.submatrix id e).det := by
  classical
  have he : Injective e := fun i j hij ↦
    (linearIndependent_cols_of_det_ne_zero hdet).injective (by ext k; simp [hij])
  -- A nonnegative solution `z` on the columns `e`, extended by zero, is a vertex of a polyhedron.
  refine isUnit_det_of_forall_nonneg_mulVec_eq_intCast hdet fun z hz d hd j ↦ ?_
  have hvert := extend_mem_extremePoints_partitionPolyhedron hdet hz
  rw [hd] at hvert
  obtain ⟨k, hk⟩ := hA d _ hvert (e j)
  exact ⟨k, by rwa [he.extend_apply] at hk⟩

/-- **Veinott and Dantzig.** An integer matrix `A` with `r` rows and real rank `r` has all its
`r × r` minors in `{0, 1, -1}` exactly when, for every integral `b`, every vertex of
`{x ≥ 0 | A x = b}` is integral. -/
theorem forall_det_mem_iff_forall_extremePoints_realFibre {r : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin r) ι ℤ) (hrank : (A.map ((↑) : ℤ → ℝ)).rank = r) :
    (∀ e : Fin r → ι, Function.Injective e →
        (A.submatrix id e).det ∈ Set.range SignType.cast) ↔
      ∀ b : Fin r → ℤ, ∀ x ∈ Set.extremePoints ℝ (partitionPolyhedron A fun i ↦ (b i : ℝ)),
        ∀ j, ∃ k : ℤ, x j = k := by
  refine ⟨fun hA b x hx ↦ integral_of_mem_extremePoints_partitionPolyhedron hrank hA hx,
    fun hA e _ ↦ ?_⟩
  by_cases hdet : (A.submatrix id e).det = 0
  · exact ⟨0, by simp [hdet]⟩
  · rcases Int.isUnit_iff.mp
      (isUnit_det_submatrix_of_forall_extremePoints_partitionPolyhedron hA hdet) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩

/-- With no rows the only maximal minor is the empty one, so every vertex of the
polyhedron is integral. -/
example {ι : Type*} [Fintype ι] (A : Matrix (Fin 0) ι ℤ) (b : Fin 0 → ℤ) {x : ι → ℝ}
    (hx : x ∈ extremePoints ℝ (A.partitionPolyhedron fun i ↦ (b i : ℝ))) :
    ∀ j, ∃ k : ℤ, x j = k :=
  (forall_det_mem_iff_forall_extremePoints_realFibre A
    (Nat.le_zero.1 (by simpa using rank_le_card_height (A.map ((↑) : ℤ → ℝ))))).1
    (fun e _ ↦ ⟨1, by simp⟩) b x hx

end Matrix
