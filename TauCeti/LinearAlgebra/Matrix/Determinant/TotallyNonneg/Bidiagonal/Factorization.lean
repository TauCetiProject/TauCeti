/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Bidiagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.TotallyPos

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Algebra.BigOperators.GroupWithZero.Finset
import TauCeti.Data.Fin.Cast
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Bidiagonal.Minors
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Density
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.InitialMinors
import TauCeti.LinearAlgebra.Matrix.LU
import TauCeti.Order.Fin.Basic

/-!
# Bidiagonal factorization of totally positive and totally nonnegative matrices

Every square matrix `imaxProduct s d u` is a product of `n (n + 1) / 2` lower elementary bidiagonal
matrices with parameters `s`, a diagonal matrix `diagonal d` and `n (n + 1) / 2` upper elementary
bidiagonal matrices with parameters `u`, in a fixed order given by the word `Matrix.imaxWord n`. The
totally positive matrices of size `n + 1` are exactly these products with positive parameters, and
the `(n + 1)²` positive parameters are unique. The invertible totally nonnegative real matrices are
exactly the products with `s, u ≥ 0` and `d > 0`; this is the theorem of Loewner and Whitney. So
total nonnegativity of an invertible matrix, a condition on all minors, can be replaced by an
explicit parametrization.

## Main definitions

* `Matrix.imaxProduct s d u`: the product of the lower factors along `Matrix.imaxWord n`, the
  diagonal matrix and the upper factors along `Matrix.imaxWord n`.

## Main results

* `Matrix.isTotallyPos_iff_exists_imaxProduct`: a matrix is totally positive if and only if it is
  `imaxProduct s d u` for positive `s`, `d` and `u`.
* `Matrix.imaxProduct_injective`: nonzero parameters are determined by the product.
* `Matrix.isTotallyNonneg_imaxProduct`: the product is totally nonnegative for nonnegative
  parameters.
* `Matrix.IsTotallyNonneg.exists_eq_imaxProduct`: the **Loewner–Whitney theorem**, every invertible
  totally nonnegative real matrix is `imaxProduct s d u` with `s, u ≥ 0` and `d > 0`.
* `Matrix.isTotallyNonneg_and_det_ne_zero_iff_exists_imaxProduct`: the characterization of the
  invertible totally nonnegative real matrices.

## Implementation notes

For the totally positive case, the initial minors of `imaxProduct s d u` are monomials in the
parameters, which can take any positive values, and a matrix is determined by its initial minors
when they do not vanish.

For the Loewner–Whitney theorem, a totally nonnegative matrix `A` is a limit of totally positive
matrices `imaxProduct s d u`. The parameters stay in a compact set: `d i` is at most the diagonal
entry, the product of the `d i` is the determinant, and `s k * d i` and `d i * u k` are at most
entries next to the diagonal.
Compactness is the reason for stating this theorem over `ℝ`.

## References

* S. Fomin and A. Zelevinsky, *Total positivity: tests and parametrizations*, Math. Intelligencer
  **22** (2000), 23–33, Theorems 13 and 14.
* C. Loewner, *On totally positive matrices*, Math. Z. **63** (1955), 338–340.
* A. M. Whitney, *A reduction theorem for totally positive matrices*, J. Analyse Math. **2**
  (1952), 88–92.
-/

public section
open Topology
namespace Matrix
variable {n m : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-- The product of the lower elementary bidiagonal matrices along `Matrix.imaxWord n` with
parameters `s`, the diagonal matrix with entries `d`, and the upper elementary bidiagonal matrices
along `Matrix.imaxWord n` with parameters `u`. -/
def imaxProduct (s : Fin (imaxWord n).length → R) (d : Fin (n + 1) → R)
    (u : Fin (imaxWord n).length → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  lowerBidiagProd ((imaxWord n).zip (List.ofFn s)) * diagonal d *
    upperBidiagProd ((imaxWord n).zip (List.ofFn u))

/-- The product `Matrix.imaxProduct` in terms of its lower, diagonal and upper parts. -/
theorem imaxProduct_def (s : Fin (imaxWord n).length → R) (d : Fin (n + 1) → R)
    (u : Fin (imaxWord n).length → R) : imaxProduct s d u =
      lowerBidiagProd ((imaxWord n).zip (List.ofFn s)) * diagonal d *
        upperBidiagProd ((imaxWord n).zip (List.ofFn u)) :=
  (rfl)

/-- The determinant of `imaxProduct s d u` is the product of the entries of `d`. -/
theorem det_imaxProduct (s : Fin (imaxWord n).length → R) (d : Fin (n + 1) → R)
    (u : Fin (imaxWord n).length → R) : (imaxProduct s d u).det = ∏ i, d i := by
  have h1 := BlockUnitriangular.det_eq_one
    (blockUnitriangular_lowerBidiagProd ((imaxWord n).zip (List.ofFn s)))
  have h2 := BlockUnitriangular.det_eq_one
    (blockUnitriangular_upperBidiagProd ((imaxWord n).zip (List.ofFn u)))
  simp [imaxProduct_def, h1, h2]

/-- The lower part and the product of the other two parts form an LU factorization. -/
private theorem isLU_imaxProduct (s : Fin (imaxWord n).length → R) (d : Fin (n + 1) → R)
    (u : Fin (imaxWord n).length → R) :
    IsLU (imaxProduct s d u) (lowerBidiagProd ((imaxWord n).zip (List.ofFn s)))
      (diagonal d * upperBidiagProd ((imaxWord n).zip (List.ofFn u))) := by
  have h1 := blockUnitriangular_lowerBidiagProd ((imaxWord n).zip (List.ofFn s))
  have h2 := blockUnitriangular_upperBidiagProd ((imaxWord n).zip (List.ofFn u))
  exact ⟨h1.blockTriangular, fun i ↦ by simpa using h1.apply_of_eq (i := i) (j := i) rfl,
    (blockTriangular_diagonal d).mul h2.blockTriangular, by rw [imaxProduct_def, Matrix.mul_assoc]⟩

/-- **Uniqueness of the parameters**: nonzero parameters `s`, `d` and `u`, in particular positive
ones, are determined by the product `imaxProduct s d u`. Nothing is assumed about the other
parameters. For vanishing parameters uniqueness fails, as the identity matrix of size `3` is a
product with lower parameters `(t, 0, -t)` for every `t`. -/
theorem imaxProduct_injective [IsDomain R] {s s' : Fin (imaxWord n).length → R}
    {d d' : Fin (n + 1) → R} {u u' : Fin (imaxWord n).length → R}
    (hs : ∀ i, s i ≠ 0) (hd : ∀ i, d i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (h : imaxProduct s d u = imaxProduct s' d' u') : s = s' ∧ d = d' ∧ u = u' := by
  have hLU := isLU_imaxProduct s d u
  have hLU' := isLU_imaxProduct s' d' u'
  rw [← h] at hLU'
  have hdiag (d : Fin (n + 1) → R) (w : List (Fin n × R)) (i : Fin (n + 1)) :
      (diagonal d * upperBidiagProd w) i i = d i := by
    rw [diagonal_mul, (blockUnitriangular_upperBidiagProd w).apply_of_eq rfl, one_apply_eq, mul_one]
  obtain ⟨hL, hU⟩ := hLU.unique hLU' fun k hk ↦ by
    rw [hLU.det_leadingBlock]
    simp only [hdiag]
    exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ hd _
  obtain rfl : d = d' := funext fun i ↦ by rw [← hdiag d, hU, hdiag]
  replace hU : upperBidiagProd ((imaxWord n).zip (List.ofFn u)) =
      upperBidiagProd ((imaxWord n).zip (List.ofFn u')) := by
    ext i j
    have := congrFun (congrFun hU i) j
    rw [diagonal_mul, diagonal_mul] at this
    exact mul_left_cancel₀ (hd i) this
  exact ⟨List.ofFn_injective (lowerBidiagProd_imaxWord_injective (by simp) (by simp)
      (by simpa [List.mem_ofFn] using hs) hL), rfl,
    List.ofFn_injective (upperBidiagProd_imaxWord_injective (by simp) (by simp)
      (by simpa [List.mem_ofFn] using hu) hU)⟩

/-- The minors of `imaxProduct s d u` on its first rows are those of the upper part, up to the
factors from `d`. -/
private theorem det_submatrix_castLE_imaxProduct (s : Fin (imaxWord n).length → R)
    (d : Fin (n + 1) → R) (u : Fin (imaxWord n).length → R) (hm : m ≤ n + 1)
    (cols : Fin m → Fin (n + 1)) :
    ((imaxProduct s d u).submatrix (Fin.castLE hm) cols).det = (∏ j, d (Fin.castLE hm j)) *
      ((upperBidiagProd ((imaxWord n).zip (List.ofFn u))).submatrix (Fin.castLE hm) cols).det := by
  have hL := (blockUnitriangular_lowerBidiagProd ((imaxWord n).zip (List.ofFn s))).blockTriangular
  rw [imaxProduct_def, Matrix.mul_assoc,
    IsLowerTriangular.submatrix_mul hL _ (Fin.castLE_injective hm)
      (Fin.isLowerSet_range_castLE hm),
    IsLowerTriangular.submatrix_mul (blockTriangular_diagonal d) _ (Fin.castLE_injective hm)
      (Fin.isLowerSet_range_castLE hm), det_mul, det_mul, det_submatrix_castLE_lowerBidiagProd,
    one_mul, submatrix_diagonal _ _ (Fin.castLE_injective hm), det_diagonal]
  rfl

/-- The minors of `imaxProduct s d u` on its first columns are those of the lower part, up to the
factors from `d`. -/
private theorem det_submatrix_imaxProduct_castLE (s : Fin (imaxWord n).length → R)
    (d : Fin (n + 1) → R) (u : Fin (imaxWord n).length → R) (hm : m ≤ n + 1)
    (rows : Fin m → Fin (n + 1)) :
    ((imaxProduct s d u).submatrix rows (Fin.castLE hm)).det =
      ((lowerBidiagProd ((imaxWord n).zip (List.ofFn s))).submatrix rows (Fin.castLE hm)).det *
        ∏ j, d (Fin.castLE hm j) := by
  have hU := (blockUnitriangular_upperBidiagProd
    ((imaxWord n).zip (List.ofFn u))).blockTriangular.transpose
  have h : (imaxProduct s d u)ᵀ = (upperBidiagProd ((imaxWord n).zip (List.ofFn u)))ᵀ *
      (diagonal d * (lowerBidiagProd ((imaxWord n).zip (List.ofFn s)))ᵀ) := by
    simp [imaxProduct_def, transpose_mul]
  rw [← det_transpose, transpose_submatrix, h,
    IsLowerTriangular.submatrix_mul hU _ (Fin.castLE_injective hm)
      (Fin.isLowerSet_range_castLE hm),
    IsLowerTriangular.submatrix_mul (blockTriangular_diagonal d) _ (Fin.castLE_injective hm)
      (Fin.isLowerSet_range_castLE hm), det_mul, det_mul, ← transpose_submatrix, det_transpose,
    det_submatrix_castLE_upperBidiagProd, one_mul, submatrix_diagonal _ _ (Fin.castLE_injective hm),
    det_diagonal, ← transpose_submatrix, det_transpose, mul_comm]
  rfl

end CommRing

section LinearOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A product `imaxProduct s d u` with positive parameters is totally positive. -/
theorem isTotallyPos_imaxProduct {s : Fin (imaxWord n).length → K} {d : Fin (n + 1) → K}
    {u : Fin (imaxWord n).length → K} (hs : ∀ i, 0 < s i) (hd : ∀ i, 0 < d i)
    (hu : ∀ i, 0 < u i) : (imaxProduct s d u).IsTotallyPos := by
  rw [isTotallyPos_iff_forall_initialMinor_pos]
  rintro m i₀ j₀ hi hj (rfl | rfl)
  · rw [Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_castLE_imaxProduct]
    exact mul_pos (Finset.prod_pos fun _ _ ↦ hd _)
      (det_submatrix_upperBidiagProd_imaxWord_pos (by simp) (by simpa [List.mem_ofFn] using hu) hj)
  · rw [Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_imaxProduct_castLE]
    exact mul_pos (det_submatrix_lowerBidiagProd_imaxWord_pos (by simp)
      (by simpa [List.mem_ofFn] using hs) hi) (Finset.prod_pos fun _ _ ↦ hd _)

/-- A list of length `N` lists the values of a family indexed by `Fin N`. -/
private theorem exists_ofFn_eq {α : Type*} {l : List α} {N : ℕ} (h : l.length = N) :
    ∃ s : Fin N → α, List.ofFn s = l :=
  h ▸ ⟨l.get, List.ofFn_get l⟩

/-- A totally positive matrix is a product with positive parameters. -/
private theorem IsTotallyPos.exists_eq_imaxProduct {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hA : A.IsTotallyPos) : ∃ (s : Fin (imaxWord n).length → K) (d : Fin (n + 1) → K)
      (u : Fin (imaxWord n).length → K),
      (∀ i, 0 < s i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < u i) ∧ A = imaxProduct s d u := by
  -- The solid minors of `A`, with junk value `1` outside the matrix.
  let M (i j m : ℕ) : K := if h : i + m ≤ n + 1 ∧ j + m ≤ n + 1 then
    (A.submatrix (fun r ↦ Fin.castLE h.1 (Fin.natAdd i r))
      (fun r ↦ Fin.castLE h.2 (Fin.natAdd j r))).det else 1
  have hM {i j m : ℕ} (hi : i + m ≤ n + 1) (hj : j + m ≤ n + 1) : M i j m =
      (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j r))).det := dite_eq_left ⟨hi, hj⟩
  have hpos (i j m : ℕ) : 0 < M i j m := by
    by_cases h : i + m ≤ n + 1 ∧ j + m ≤ n + 1
    · rw [hM h.1 h.2]
      exact hA.det_submatrix_pos ((Fin.strictMono_castLE _).comp (Fin.strictMono_natAdd i))
        ((Fin.strictMono_castLE _).comp (Fin.strictMono_natAdd j))
    · simp [M, h]
  have hzero (i j : ℕ) : M i j 0 = 1 := by simp [M]
  obtain ⟨l, hl, hlpos, hL⟩ := exists_det_submatrix_lowerBidiagProd_imaxWord_eq (n := n)
    (p := fun i m ↦ M i 0 m / M 0 0 m) (fun i m _ ↦ div_pos (hpos _ _ _) (hpos _ _ _))
    (fun m _ ↦ div_self (hpos _ _ _).ne') (fun i _ ↦ by simp [hzero])
  obtain ⟨l', hl', hlpos', hU⟩ := exists_det_submatrix_upperBidiagProd_imaxWord_eq (n := n)
    (p := fun j m ↦ M 0 j m / M 0 0 m) (fun i m _ ↦ div_pos (hpos _ _ _) (hpos _ _ _))
    (fun m _ ↦ div_self (hpos _ _ _).ne') (fun i _ ↦ by simp [hzero])
  obtain ⟨s, rfl⟩ := exists_ofFn_eq hl
  obtain ⟨u, rfl⟩ := exists_ofFn_eq hl'
  let d : Fin (n + 1) → K := fun i ↦ M 0 0 (i + 1) / M 0 0 i
  have hd (m : ℕ) (hm : m ≤ n + 1) : ∏ j : Fin m, d (Fin.castLE hm j) = M 0 0 m := by
    have h := Finset.prod_range_div₀ (f := M 0 0) (n := m) fun _ _ ↦ (hpos _ _ _).ne'
    rwa [hzero, div_one, ← Fin.prod_univ_eq_prod_range] at h
  refine ⟨s, d, u, by simpa [List.mem_ofFn] using hlpos, fun i ↦ div_pos (hpos _ _ _) (hpos _ _ _),
    by simpa [List.mem_ofFn] using hlpos', eq_of_forall_initialMinor_eq ?_ ?_⟩
  · rintro m i₀ j₀ hi hj (rfl | rfl)
    · rw [← hM hi hj, Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_castLE_imaxProduct, hd,
        hU j₀ m hj, mul_div_cancel₀ _ (hpos _ _ _).ne']
    · rw [← hM hi hj, Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_imaxProduct_castLE, hd,
        hL i₀ m hi, div_mul_cancel₀ _ (hpos _ _ _).ne']
  · exact fun m i₀ j₀ hi hj _ ↦ hM hi hj ▸ (hpos i₀ j₀ m).ne'

/-- **Parametrization of totally positive matrices**: a matrix over a linearly ordered field is
totally positive if and only if it is a product `imaxProduct s d u` with positive parameters. -/
theorem isTotallyPos_iff_exists_imaxProduct (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    A.IsTotallyPos ↔ ∃ (s : Fin (imaxWord n).length → K) (d : Fin (n + 1) → K)
      (u : Fin (imaxWord n).length → K),
      (∀ i, 0 < s i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < u i) ∧ A = imaxProduct s d u :=
  ⟨fun hA ↦ hA.exists_eq_imaxProduct,
    fun ⟨_, _, _, hs, hd, hu, h⟩ ↦ h ▸ isTotallyPos_imaxProduct hs hd hu⟩

end LinearOrderedField

section Topology

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The lower product depends continuously on its parameters. -/
private theorem continuous_lowerBidiagProd (w : List (Fin n)) :
    Continuous fun s : Fin w.length → R ↦ lowerBidiagProd (w.zip (List.ofFn s)) := by
  have h (s : Fin w.length → R) : w.zip (List.ofFn s) =
      (List.finRange w.length).map fun k ↦ (w.get k, s k) :=
    List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
  simp only [h, lowerBidiagProd_def, List.map_map, Function.comp_def, transvection]
  refine continuous_list_prod _ fun k _ ↦ ?_
  fun_prop

/-- The upper product depends continuously on its parameters. -/
private theorem continuous_upperBidiagProd (w : List (Fin n)) :
    Continuous fun s : Fin w.length → R ↦ upperBidiagProd (w.zip (List.ofFn s)) := by
  have h (s : Fin w.length → R) : w.zip (List.ofFn s) =
      (List.finRange w.length).map fun k ↦ (w.get k, s k) :=
    List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
  simp only [h, upperBidiagProd_def, List.map_map, Function.comp_def, transvection]
  refine continuous_list_prod _ fun k _ ↦ ?_
  fun_prop

/-- The product `imaxProduct s d u` depends continuously on its parameters. -/
theorem continuous_imaxProduct : Continuous fun p : (Fin (imaxWord n).length → R) ×
    (Fin (n + 1) → R) × (Fin (imaxWord n).length → R) ↦ imaxProduct p.1 p.2.1 p.2.2 := by
  simp only [imaxProduct_def]
  exact (((continuous_lowerBidiagProd _).comp continuous_fst).mul
    (continuous_fst.comp continuous_snd).matrix_diagonal).mul
      ((continuous_upperBidiagProd _).comp (continuous_snd.comp continuous_snd))

end Topology

section Nonneg

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A product `imaxProduct s d u` with nonnegative parameters is totally nonnegative. -/
theorem isTotallyNonneg_imaxProduct {s : Fin (imaxWord n).length → K} {d : Fin (n + 1) → K}
    {u : Fin (imaxWord n).length → K} (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, 0 ≤ u i) : (imaxProduct s d u).IsTotallyNonneg := by
  let : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  -- Increase all parameters by `ε > 0` and let `ε` tend to `0`.
  have hcont : Continuous fun ε : K ↦
      imaxProduct (fun i ↦ s i + ε) (fun i ↦ d i + ε) (fun i ↦ u i + ε) :=
    continuous_imaxProduct.comp (f := fun ε : K ↦
      ((fun i ↦ s i + ε), (fun i ↦ d i + ε), (fun i ↦ u i + ε))) (by fun_prop)
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at hlim
  exact isClosed_setOfPred_isTotallyNonneg.mem_of_tendsto hlim
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      (isTotallyPos_imaxProduct (fun i ↦ add_pos_of_nonneg_of_pos (hs i) hε)
        (fun i ↦ add_pos_of_nonneg_of_pos (hd i) hε)
        (fun i ↦ add_pos_of_nonneg_of_pos (hu i) hε)).isTotallyNonneg)

/-- For nonnegative `L`, `d` and `U`, an entry of `L * diagonal d * U` is at least each of the terms
whose sum it is. -/
private theorem mul_mul_le_mul_diagonal_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L U : Matrix ι ι K} {d : ι → K} (hL : ∀ i j, 0 ≤ L i j) (hd : ∀ i, 0 ≤ d i)
    (hU : ∀ i j, 0 ≤ U i j) (i j k : ι) : L i k * d k * U k j ≤ (L * diagonal d * U) i j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal]
  exact Finset.single_le_sum (f := fun k ↦ L i k * d k * U k j)
    (fun k _ ↦ mul_nonneg (mul_nonneg (hL i k) (hd k)) (hU k j)) (Finset.mem_univ k)

/-- Nonnegative parameters are bounded by the diagonal entries of `imaxProduct s d u` and the
entries next to them. -/
private theorem imaxProduct_bounds {s : Fin (imaxWord n).length → K} {d : Fin (n + 1) → K}
    {u : Fin (imaxWord n).length → K} (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, 0 ≤ u i) :
    (∀ i, d i ≤ imaxProduct s d u i i) ∧
    (∀ k, s k * d ((imaxWord n).get k).castSucc ≤
      imaxProduct s d u ((imaxWord n).get k).succ ((imaxWord n).get k).castSucc) ∧
    ∀ k, d ((imaxWord n).get k).castSucc * u k ≤
      imaxProduct s d u ((imaxWord n).get k).castSucc ((imaxWord n).get k).succ := by
  set wL := (imaxWord n).zip (List.ofFn s) with hwL
  set wU := (imaxWord n).zip (List.ofFn u) with hwU
  have hs' : ∀ p ∈ wL, 0 ≤ p.2 := fun p hp ↦ by
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 (List.of_mem_zip hp).2
    exact hk ▸ hs k
  have hu' : ∀ p ∈ wU, 0 ≤ p.2 := fun p hp ↦ by
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 (List.of_mem_zip hp).2
    exact hk ▸ hu k
  have hL := lowerBidiagProd_nonneg hs'
  have hU := upperBidiagProd_nonneg hu'
  have hL1 (i) : lowerBidiagProd wL i i = 1 := by
    simpa using (blockUnitriangular_lowerBidiagProd wL).apply_of_eq (i := i) (j := i) rfl
  have hU1 (i) : upperBidiagProd wU i i = 1 := by
    simpa using (blockUnitriangular_upperBidiagProd wU).apply_of_eq (i := i) (j := i) rfl
  have key := mul_mul_le_mul_diagonal_mul_apply hL hd hU
  rw [imaxProduct_def, ← hwL, ← hwU]
  refine ⟨fun i ↦ by simpa [hL1, hU1] using key i i i, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk : ((imaxWord n).get k, s k) ∈ wL :=
      List.mem_iff_getElem.2 ⟨k, by simp [hwL], by simp [hwL]⟩
    refine le_trans ?_ (key _ _ ((imaxWord n).get k).castSucc)
    rw [hU1, mul_one]
    exact mul_le_mul_of_nonneg_right (le_lowerBidiagProd_apply hs' hk) (hd _)
  · have hk : ((imaxWord n).get k, u k) ∈ wU :=
      List.mem_iff_getElem.2 ⟨k, by simp [hwU], by simp [hwU]⟩
    refine le_trans ?_ (key _ _ ((imaxWord n).get k).castSucc)
    rw [hL1, one_mul]
    exact mul_le_mul_of_nonneg_left (le_upperBidiagProd_apply hu' hk) (hd _)

/-- Positive parameters lie in a box that depends only on an upper bound `C` for the entries of
`imaxProduct s d u` and a lower bound `δ * C ^ n > 0` for its determinant. -/
private theorem imaxProduct_parameters_mem_Icc {s : Fin (imaxWord n).length → K}
    {d : Fin (n + 1) → K} {u : Fin (imaxWord n).length → K} (hs : ∀ i, 0 < s i)
    (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i) {C δ : K} (hδ : 0 < δ)
    (hC : ∀ i j, imaxProduct s d u i j ≤ C) (hdet : δ * C ^ n ≤ (imaxProduct s d u).det) :
    s ∈ Set.Icc (fun _ ↦ 0) (fun _ ↦ C / δ) ∧ d ∈ Set.Icc (fun _ ↦ δ) (fun _ ↦ C) ∧
      u ∈ Set.Icc (fun _ ↦ 0) (fun _ ↦ C / δ) := by
  obtain ⟨hd', hs', hu'⟩ := imaxProduct_bounds (fun i ↦ (hs i).le) (fun i ↦ (hd i).le)
    (fun i ↦ (hu i).le)
  have hdC (i) : d i ≤ C := (hd' i).trans (hC i i)
  have hC0 : 0 < C := (hd 0).trans_le (hdC 0)
  have hdδ (i) : δ ≤ d i := by
    refine le_of_mul_le_mul_right (hdet.trans ?_) (pow_pos hC0 n)
    rw [det_imaxProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_mul_of_nonneg_left ?_ (hd i).le
    refine (Finset.prod_le_prod₀ (fun j _ ↦ (hd j).le) fun j _ ↦ hdC j).trans_eq ?_
    simp
  have hsd {x y : K} {i} (hx : 0 < x) (h : x * d i ≤ y) (hy : y ≤ C) : x ≤ C / δ := by
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left (hdδ i) hx.le).trans (h.trans hy)
  exact ⟨⟨fun k ↦ (hs k).le, fun k ↦ hsd (hs k) (hs' k) (hC _ _)⟩, ⟨hdδ, hdC⟩,
    ⟨fun k ↦ (hu k).le, fun k ↦ hsd (hu k) (mul_comm (d _) _ ▸ hu' k) (hC _ _)⟩⟩

end Nonneg

/-- **The Loewner–Whitney theorem**: every invertible totally nonnegative real matrix is a product
`imaxProduct s d u` with nonnegative `s` and `u` and positive `d`. Invertibility is needed, since
the determinant of such a product is positive: the matrix `!![1, 1; 1, 1]` is totally nonnegative
and is not such a product. -/
theorem IsTotallyNonneg.exists_eq_imaxProduct {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) :
    ∃ (s : Fin (imaxWord n).length → ℝ) (d : Fin (n + 1) → ℝ) (u : Fin (imaxWord n).length → ℝ),
      (∀ i, 0 ≤ s i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 ≤ u i) ∧ A = imaxProduct s d u := by
  have hdet : 0 < A.det := hA.det_nonneg.lt_of_ne' hdet
  obtain ⟨C, hC⟩ : ∃ C, ∀ i j, A i j < C := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : Fin (n + 1) × Fin (n + 1) ↦ A p.1 p.2).bddAbove
    exact ⟨C + 1, fun i j ↦ (hC ⟨(i, j), rfl⟩).trans_lt (lt_add_one C)⟩
  have hC0 : 0 < C := (hA.nonneg 0 0).trans_lt (hC 0 0)
  set δ := A.det / 2 / C ^ n with hδ
  have hδ0 : 0 < δ := by positivity
  -- The parameters of the totally positive matrices near `A` lie in a compact box.
  let V : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    {B | (∀ i j, B i j < C) ∧ A.det / 2 < B.det}
  have hV : IsOpen V := by
    have h (i j) : IsOpen {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ | B i j < C} :=
      isOpen_lt (continuous_id.matrix_elem i j) continuous_const
    have h' : IsOpen {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ | A.det / 2 < B.det} :=
      isOpen_lt continuous_const continuous_id.matrix_det
    convert (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite (h i)).inter h' using 1
    ext B
    simp [V]
  let box : Set ((Fin (imaxWord n).length → ℝ) × (Fin (n + 1) → ℝ) ×
      (Fin (imaxWord n).length → ℝ)) :=
    Set.Icc (fun _ ↦ 0) (fun _ ↦ C / δ) ×ˢ Set.Icc (fun _ ↦ δ) (fun _ ↦ C) ×ˢ
      Set.Icc (fun _ ↦ 0) (fun _ ↦ C / δ)
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : V ∩ {B | B.IsTotallyPos} ⊆ (fun p ↦ imaxProduct p.1 p.2.1 p.2.2) '' box := by
    rintro B ⟨⟨hBC, hBdet⟩, hB⟩
    obtain ⟨s, d, u, hs, hd, hu, rfl⟩ := (isTotallyPos_iff_exists_imaxProduct B).1 hB
    obtain ⟨hs', hd', hu'⟩ := imaxProduct_parameters_mem_Icc hs hd hu hδ0
      (fun i j ↦ (hBC i j).le) (by rw [hδ, div_mul_cancel₀ _ (by positivity)]; exact hBdet.le)
    exact ⟨(s, d, u), ⟨hs', hd', hu'⟩, rfl⟩
  have hAV : A ∈ V := ⟨hC, half_lt_self hdet⟩
  obtain ⟨⟨s, d, u⟩, ⟨hs, hd, hu⟩, h⟩ :=
    closure_minimal hsub (hbox.image continuous_imaxProduct).isClosed
      (hV.inter_closure ⟨hAV, hA.mem_closure_isTotallyPos⟩)
  exact ⟨s, d, u, hs.1, fun i ↦ hδ0.trans_le (hd.1 i), hu.1, h.symm⟩

/-- A real matrix is totally nonnegative and invertible if and only if it is a product
`imaxProduct s d u` with nonnegative `s` and `u` and positive `d`. -/
theorem isTotallyNonneg_and_det_ne_zero_iff_exists_imaxProduct
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} : A.IsTotallyNonneg ∧ A.det ≠ 0 ↔
      ∃ (s : Fin (imaxWord n).length → ℝ) (d : Fin (n + 1) → ℝ)
        (u : Fin (imaxWord n).length → ℝ),
        (∀ i, 0 ≤ s i) ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 ≤ u i) ∧ A = imaxProduct s d u := by
  refine ⟨fun h ↦ h.1.exists_eq_imaxProduct h.2, ?_⟩
  rintro ⟨s, d, u, hs, hd, hu, rfl⟩
  exact ⟨isTotallyNonneg_imaxProduct hs (fun i ↦ (hd i).le) hu, by
    rw [det_imaxProduct]; exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (hd i).ne'⟩

end Matrix
