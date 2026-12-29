/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Bidiagonal.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.GroupWithZero.Finset
import TauCeti.Data.Fin.Cast
import TauCeti.Data.List.OfFn

/-!
# Initial minors of products of elementary bidiagonal matrices

For the products of elementary bidiagonal matrices along the word `Matrix.imaxWord n`, the minors on
consecutive rows and the first columns (for lower factors), and on the first rows and consecutive
columns (for upper factors), are monomials in the parameters. This file proves the recursions for
these minors and deduces that nonzero parameters are determined by the product, that the minors are
positive for positive parameters, and that they can take any positive values.

## Main results

* `Matrix.det_submatrix_cornerBlockSucc_mul_lowerBidiagProd_ofFn`,
  `Matrix.det_submatrix_cornerBlockSucc_mul_upperBidiagProd_ofFn`: the recursions for the minors.
* `Matrix.eq_of_lowerBidiagProd_imaxWord_eq`, `Matrix.eq_of_upperBidiagProd_imaxWord_eq`: nonzero
  parameters are determined by the product.
* `Matrix.det_submatrix_lowerBidiagProd_imaxWord_pos`,
  `Matrix.det_submatrix_upperBidiagProd_imaxWord_pos`: the minors are positive for positive
  parameters.
* `Matrix.exists_det_submatrix_lowerBidiagProd_imaxWord_eq`,
  `Matrix.exists_det_submatrix_upperBidiagProd_imaxWord_eq`: the minors take any positive values.

## References

* S. Fomin and A. Zelevinsky, *Total positivity: tests and parametrizations*, Math. Intelligencer
  **22** (2000), 23–33. The minors are computed there, in Lemma 6, from a planar network.
-/

public section

namespace Matrix

variable {n m : ℕ}

/-- A list of parameters for the word of order `n + 1` ends with the parameters of the last
block. -/
private theorem exists_eq_append_ofFn {R : Type*} {l : List R}
    (hl : l.length = (imaxWord (n + 1)).length) :
    ∃ (l' : List R) (t : Fin (n + 1) → R), l'.length = (imaxWord n).length ∧
      l = l' ++ List.ofFn t := by
  have h : l.length = (imaxWord n).length + (n + 1) := by simp [hl, imaxWord_succ]
  obtain ⟨t, ht⟩ := List.exists_ofFn_eq (w := l.drop (imaxWord n).length) (n := n + 1) (by simp [h])
  exact ⟨l.take (imaxWord n).length, t, by simp [h], by rw [ht, List.take_append_drop]⟩

section CommRing

variable {R : Type*} [CommRing R]

/-- The minor of `diag(1, P) * L` on the first `m` columns and on rows other than the first one,
where `L` is the product of the lower factors for `0, …, n` with parameters `t`, is `t₀ ⋯ tₘ₋₁`
times the corresponding minor of `P`. -/
theorem det_submatrix_cornerBlockSucc_mul_lowerBidiagProd_ofFn
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (t : Fin (n + 1) → R)
    (rows : Fin m → Fin (n + 1)) (hm : m ≤ n + 1) :
    ((cornerBlockSucc 1 P * lowerBidiagProd (List.ofFn fun i ↦ (i, t i))).submatrix
      (Fin.succ ∘ rows) (Fin.castLE (hm.trans (Nat.le_succ _)))).det =
      (∏ j, t (Fin.castLE hm j)) * (P.submatrix rows (Fin.castLE hm)).det := by
  let D : Matrix (Fin m) (Fin m) R := of fun k j ↦
    if k = j then t (Fin.castLE hm j) else if (k : ℕ) + 1 = j then 1 else 0
  have hD : D.IsUpperTriangular := fun k j hjk ↦ by
    have hjk : j < k := hjk
    simp only [D, of_apply]
    rw [ite_eq_right hjk.ne', ite_eq_right (by omega)]
  have h : (cornerBlockSucc 1 P * lowerBidiagProd (List.ofFn fun i ↦ (i, t i))).submatrix
      (Fin.succ ∘ rows) (Fin.castLE (hm.trans (Nat.le_succ _))) =
        P.submatrix rows (Fin.castLE hm) * D := by
    ext a j
    have hcast : Fin.castLE (hm.trans (Nat.le_succ _)) j = (Fin.castLE hm j).castSucc :=
      Fin.ext (by simp)
    rw [submatrix_apply, Function.comp_apply, hcast,
      mul_lowerBidiagProd_ofFn_apply_castSucc, cornerBlockSucc_succ_succ, Matrix.mul_apply]
    rcases j with ⟨j, hj⟩
    cases j with
    | zero =>
      have h0 : (Fin.castLE hm ⟨0, hj⟩).castSucc = 0 := Fin.ext (by simp)
      rw [h0, cornerBlockSucc_succ_zero,
        Finset.sum_eq_single ⟨0, hj⟩ (fun k _ hk ↦ by simp [D, hk]) (by simp)]
      simp [D]
    | succ j =>
      have h0 : (Fin.castLE hm ⟨j + 1, hj⟩).castSucc =
          (Fin.castLE hm ⟨j, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by simp)
      rw [h0, cornerBlockSucc_succ_succ,
        Finset.sum_eq_add (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩ (by simp)
        (fun k _ hk ↦ by
          have h1 : k ≠ ⟨j + 1, hj⟩ := hk.2
          have h2 : (k : ℕ) ≠ j := fun h ↦ hk.1 (Fin.ext h)
          simp [D, h1, h2]) (by simp) (by simp)]
      simp [D]
  rw [h, det_mul, det_of_isUpperTriangular hD, mul_comm]
  simp [D]

/-- The entries of the first row of `diag(1, P) * U`, where `U` is the product of the upper factors
for `0, …, n` with parameters `u`, are the partial products of the parameters. -/
private theorem cornerBlockSucc_mul_upperBidiagProd_ofFn_zero_apply
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (u : Fin (n + 1) → R) (k : ℕ) (hk : k < n + 2) :
    (cornerBlockSucc 1 P * upperBidiagProd (List.ofFn fun i ↦ (i, u i))) 0 ⟨k, hk⟩ =
      ∏ j : Fin k, u (Fin.castLE (by omega) j) := by
  induction k with
  | zero =>
    rw [Fin.mk_zero, mul_upperBidiagProd_apply_zero, cornerBlockSucc_zero_zero, Fin.prod_univ_zero]
  | succ k ih =>
    have h := mul_upperBidiagProd_ofFn_apply_succ (cornerBlockSucc 1 P) u 0 ⟨k, by omega⟩
    have hk' : Fin.castLE (by omega : k + 1 ≤ n + 1) (Fin.last k) = ⟨k, by omega⟩ :=
      Fin.ext (by simp)
    rw [cornerBlockSucc_zero_succ, zero_add, Fin.succ_mk, Fin.castSucc_mk, ih] at h
    rw [h, Fin.prod_univ_castSucc, mul_comm, hk']
    simp only [Fin.castLE_castSucc]

/-- The minor of `diag(1, P) * U` on the first `m + 1` rows and on the consecutive columns
`j₀, …, j₀ + m`, where `U` is the product of the upper factors for `0, …, n` with parameters `u`, is
`u₀ ⋯ u_(j₀ - 1)` times the minor of `P` on the first `m` rows and the columns
`j₀, …, j₀ + m - 1`. -/
theorem det_submatrix_cornerBlockSucc_mul_upperBidiagProd_ofFn
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (u : Fin (n + 1) → R) (hm : m ≤ n + 1) (j₀ : ℕ)
    (hj : j₀ + m ≤ n + 1) :
    ((cornerBlockSucc 1 P * upperBidiagProd (List.ofFn fun i ↦ (i, u i))).submatrix
      (Fin.castLE (Nat.succ_le_succ hm))
      (fun r : Fin (m + 1) ↦ Fin.castLE (Nat.succ_le_succ hj) (Fin.natAdd j₀ r))).det =
      (∏ j : Fin j₀, u (Fin.castLE (by omega) j)) *
        (P.submatrix (Fin.castLE hm) (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det := by
  have hrow := cornerBlockSucc_mul_upperBidiagProd_ofFn_zero_apply P u
  set U := cornerBlockSucc 1 P * upperBidiagProd (List.ofFn fun i ↦ (i, u i))
  have hstep (a : Fin (n + 2)) (j : Fin (n + 1)) :
      U a j.succ = cornerBlockSucc 1 P a j.succ + u j * U a j.castSucc :=
    mul_upperBidiagProd_ofFn_apply_succ _ u a j
  -- The rows and the columns of the minor, compared with those of the minor of `P`.
  set r : Fin (m + 1) → Fin (n + 2) := Fin.castLE (Nat.succ_le_succ hm)
  set c : Fin (m + 1) → Fin (n + 2) := fun k ↦ Fin.castLE (Nat.succ_le_succ hj) (Fin.natAdd j₀ k)
  have hr0 : r 0 = 0 := Fin.ext (by simp [r])
  have hr (i : Fin m) : r i.succ = (Fin.castLE hm i).succ := Fin.ext (by simp [r])
  have hc0 : c 0 = ⟨j₀, by omega⟩ := Fin.ext (by simp [c])
  have hc (j : Fin m) : c j.succ = (Fin.castLE hj (Fin.natAdd j₀ j)).succ :=
    Fin.ext (by simp [c, Nat.add_assoc])
  have hc' (j : Fin m) : c j.castSucc = (Fin.castLE hj (Fin.natAdd j₀ j)).castSucc :=
    Fin.ext (by simp [c])
  -- Subtract from each column a multiple of the previous one.
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := of fun i j ↦
    Fin.cases (U (r i) (c 0)) (fun j ↦ cornerBlockSucc 1 P (r i) (c j.succ)) j
  have hB0 (i : Fin (m + 1)) : B i 0 = U (r i) (c 0) := by simp [B]
  have hBs (i : Fin (m + 1)) (j : Fin m) :
      B i j.succ = cornerBlockSucc 1 P (r i) (c j.succ) := by simp [B]
  have hB : (U.submatrix r c).det = B.det :=
    det_eq_of_forall_col_eq_smul_add_pred (fun j ↦ u (Fin.castLE hj (Fin.natAdd j₀ j)))
      (fun i ↦ by rw [hB0, submatrix_apply])
      (fun i j ↦ by rw [hBs, submatrix_apply, submatrix_apply, hc, hc', hstep])
  rw [hB, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have hP : B.submatrix Fin.succ (Fin.succAbove 0) =
        P.submatrix (Fin.castLE hm) (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r)) := by
      ext i j
      rw [submatrix_apply, submatrix_apply, Fin.succAbove_zero, hBs, hr, hc,
        cornerBlockSucc_succ_succ]
    rw [hB0, hr0, hc0, hrow, hP]
    simp
  · intro j _
    rw [hBs, hr0, hc, cornerBlockSucc_zero_succ]
    simp

/-- The leading principal minors of a product of lower elementary bidiagonal matrices are `1`. -/
theorem det_submatrix_castLE_lowerBidiagProd (w : List (Fin n × R)) (hm : m ≤ n + 1) :
    ((lowerBidiagProd w).submatrix (Fin.castLE hm) (Fin.castLE hm)).det = 1 := by
  have h := (blockUnitriangular_lowerBidiagProd w).submatrix (Fin.castLE_injective hm)
  exact BlockUnitriangular.det_eq_one h

/-- The leading principal minors of a product of upper elementary bidiagonal matrices are `1`. -/
theorem det_submatrix_castLE_upperBidiagProd (w : List (Fin n × R)) (hm : m ≤ n + 1) :
    ((upperBidiagProd w).submatrix (Fin.castLE hm) (Fin.castLE hm)).det = 1 := by
  have h := (blockUnitriangular_upperBidiagProd w).submatrix (Fin.castLE_injective hm)
  exact BlockUnitriangular.det_eq_one h

/-- Nonzero parameters of a lower bidiagonal product along `Matrix.imaxWord` are determined by
it. -/
theorem eq_of_lowerBidiagProd_imaxWord_eq [IsDomain R] {l l' : List R}
    (hl : l.length = (imaxWord n).length) (hl' : l'.length = (imaxWord n).length)
    (h0 : ∀ x ∈ l, x ≠ 0)
    (h : lowerBidiagProd ((imaxWord n).zip l) = lowerBidiagProd ((imaxWord n).zip l')) :
    l = l' := by
  induction n generalizing l l' with
  | zero => simp_all
  | succ n ih =>
    obtain ⟨l₁, t, hl₁, rfl⟩ := exists_eq_append_ofFn hl
    obtain ⟨l₁', t', hl₁', rfl⟩ := exists_eq_append_ofFn hl'
    rw [lowerBidiagProd_imaxWord_succ hl₁, lowerBidiagProd_imaxWord_succ hl₁'] at h
    obtain rfl : t = t' := by
      refine Fin.eq_of_forall_prod_castLE_eq₀ (fun i ↦ h0 _ (by simp [-List.ofFn_succ]))
        fun m hm ↦ ?_
      have hdet := congrArg (fun M ↦ (M.submatrix (Fin.succ ∘ Fin.castLE hm)
        (Fin.castLE (hm.trans (Nat.le_succ _)))).det) h
      simpa only [det_submatrix_cornerBlockSucc_mul_lowerBidiagProd_ofFn _ _ _ hm,
        det_submatrix_castLE_lowerBidiagProd, mul_one] using hdet
    have hunit : IsUnit (lowerBidiagProd (List.ofFn fun i ↦ (i, t i))) :=
      (isUnit_iff_isUnit_det _).2 (blockUnitriangular_lowerBidiagProd _).isUnit_det
    rw [ih hl₁ hl₁' (fun x hx ↦ h0 x (by simp [hx]))
      (cornerBlockSucc_inj.1 (hunit.mul_left_inj.1 h)).2]

/-- Nonzero parameters of an upper bidiagonal product along `Matrix.imaxWord` are determined by
it. -/
theorem eq_of_upperBidiagProd_imaxWord_eq [IsDomain R] {l l' : List R}
    (hl : l.length = (imaxWord n).length) (hl' : l'.length = (imaxWord n).length)
    (h0 : ∀ x ∈ l, x ≠ 0)
    (h : upperBidiagProd ((imaxWord n).zip l) = upperBidiagProd ((imaxWord n).zip l')) :
    l = l' := by
  induction n generalizing l l' with
  | zero => simp_all
  | succ n ih =>
    obtain ⟨l₁, u, hl₁, rfl⟩ := exists_eq_append_ofFn hl
    obtain ⟨l₁', u', hl₁', rfl⟩ := exists_eq_append_ofFn hl'
    rw [upperBidiagProd_imaxWord_succ hl₁, upperBidiagProd_imaxWord_succ hl₁'] at h
    obtain rfl : u = u' := by
      refine Fin.eq_of_forall_prod_castLE_eq₀ (fun i ↦ h0 _ (by simp [-List.ofFn_succ]))
        fun m hm ↦ ?_
      have hdet := congrArg (fun M ↦ (M.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.zero_le _)))
        (fun r : Fin (0 + 1) ↦ Fin.castLE (Nat.succ_le_succ hm) (Fin.natAdd m r))).det) h
      simpa only [det_submatrix_cornerBlockSucc_mul_upperBidiagProd_ofFn _ _
        (Nat.zero_le (n + 1)) m hm, det_fin_zero, mul_one] using hdet
    have hunit : IsUnit (upperBidiagProd (List.ofFn fun i ↦ (i, u i))) :=
      (isUnit_iff_isUnit_det _).2 (blockUnitriangular_upperBidiagProd _).isUnit_det
    rw [ih hl₁ hl₁' (fun x hx ↦ h0 x (by simp [hx]))
      (cornerBlockSucc_inj.1 (hunit.mul_left_inj.1 h)).2]

end CommRing

section OrderedRing

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]

/-- For positive parameters, the minors of the lower bidiagonal product along `Matrix.imaxWord` on
consecutive rows and the first columns are positive. -/
theorem det_submatrix_lowerBidiagProd_imaxWord_pos {l : List R}
    (hl : l.length = (imaxWord n).length) (hpos : ∀ x ∈ l, 0 < x) {i m : ℕ} (h : i + m ≤ n + 1) :
    0 < ((lowerBidiagProd ((imaxWord n).zip l)).submatrix
      (fun r ↦ Fin.castLE h (Fin.natAdd i r)) (Fin.castLE (by omega))).det := by
  induction n generalizing l i m with
  | zero =>
    cases i with
    | zero =>
      rw [Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_castLE_lowerBidiagProd]
      exact one_pos
    | succ i =>
      obtain rfl : m = 0 := by omega
      simp
  | succ n ih =>
    cases i with
    | zero =>
      rw [Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_castLE_lowerBidiagProd]
      exact one_pos
    | succ i =>
      obtain ⟨l, t, hl', rfl⟩ := exists_eq_append_ofFn hl
      rw [lowerBidiagProd_imaxWord_succ hl', Fin.castLE_natAdd_succ_eq_succ_comp,
        det_submatrix_cornerBlockSucc_mul_lowerBidiagProd_ofFn _ _ _ (by omega : m ≤ n + 1)]
      exact mul_pos (Finset.prod_pos fun j _ ↦ hpos _ (by simp [-List.ofFn_succ]))
        (ih hl' (fun x hx ↦ hpos x (by simp [hx])) (by omega))

/-- For positive parameters, the minors of the upper bidiagonal product along `Matrix.imaxWord` on
the first rows and consecutive columns are positive. -/
theorem det_submatrix_upperBidiagProd_imaxWord_pos {l : List R}
    (hl : l.length = (imaxWord n).length) (hpos : ∀ x ∈ l, 0 < x) {j m : ℕ} (h : j + m ≤ n + 1) :
    0 < ((upperBidiagProd ((imaxWord n).zip l)).submatrix (Fin.castLE (by omega))
      (fun r ↦ Fin.castLE h (Fin.natAdd j r))).det := by
  induction n generalizing l j m with
  | zero =>
    cases j with
    | zero =>
      rw [Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_castLE_upperBidiagProd]
      exact one_pos
    | succ j =>
      obtain rfl : m = 0 := by omega
      simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      obtain ⟨l, u, hl', rfl⟩ := exists_eq_append_ofFn hl
      rw [upperBidiagProd_imaxWord_succ hl',
        det_submatrix_cornerBlockSucc_mul_upperBidiagProd_ofFn _ _
          (by omega : m ≤ n + 1) j (by omega)]
      exact mul_pos (Finset.prod_pos fun j _ ↦ hpos _ (by simp [-List.ofFn_succ]))
        (ih hl' (fun x hx ↦ hpos x (by simp [hx])) (by omega))

end OrderedRing

section LinearOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The minors of the lower bidiagonal product along `Matrix.imaxWord` on consecutive rows and the
first columns can be prescribed: any positive values `p i m`, where `i` is the first row and `m` the
order, are attained for positive parameters, as long as the leading principal minors `p 0 m` and
the empty minors `p i 0` are `1`. -/
theorem exists_det_submatrix_lowerBidiagProd_imaxWord_eq {p : ℕ → ℕ → K}
    (hp : ∀ i m, i + m ≤ n + 1 → 0 < p i m) (h0 : ∀ m ≤ n + 1, p 0 m = 1)
    (h1 : ∀ i ≤ n + 1, p i 0 = 1) :
    ∃ l : List K, l.length = (imaxWord n).length ∧ (∀ x ∈ l, 0 < x) ∧
      ∀ i m (h : i + m ≤ n + 1), ((lowerBidiagProd ((imaxWord n).zip l)).submatrix
        (fun r ↦ Fin.castLE h (Fin.natAdd i r)) (Fin.castLE (by omega))).det = p i m := by
  have hlead (n : ℕ) (w : List (Fin n × K)) (m : ℕ) (h : 0 + m ≤ n + 1) :
      ((lowerBidiagProd w).submatrix
        (fun r ↦ Fin.castLE h (Fin.natAdd 0 r)) (Fin.castLE (by omega))).det = 1 := by
    rw [Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_castLE_lowerBidiagProd]
  induction n generalizing p with
  | zero =>
    refine ⟨[], by simp, by simp, fun i m h ↦ ?_⟩
    cases i with
    | zero => rw [hlead, h0 m (by omega)]
    | succ i =>
      obtain rfl : m = 0 := by omega
      rw [det_fin_zero, h1 _ h]
  | succ n ih =>
    have hp1 (m : ℕ) (hm : m ≤ n + 1) : 0 < p 1 m := hp 1 m (by omega)
    obtain ⟨l, hl, hlpos, hdet⟩ := ih (p := fun i m ↦ p (i + 1) m / p 1 m)
      (fun i m h ↦ div_pos (hp _ _ (by omega)) (hp1 m (by omega)))
      (fun m hm ↦ by simpa using div_self (hp1 m hm).ne')
      (fun i hi ↦ by simp [h1 (i + 1) (by omega), h1 1 (by omega)])
    let t : Fin (n + 1) → K := fun j ↦ p 1 (j + 1) / p 1 j
    refine ⟨l ++ List.ofFn t, by simp [hl, imaxWord_succ], ?_, fun i m h ↦ ?_⟩
    · simp only [List.mem_append, List.mem_ofFn]
      rintro x (hx | ⟨j, rfl⟩)
      · exact hlpos x hx
      · exact div_pos (hp1 _ (by omega)) (hp1 _ (by omega))
    · cases i with
      | zero => rw [hlead, h0 m (by omega)]
      | succ i =>
        rw [lowerBidiagProd_imaxWord_succ hl, Fin.castLE_natAdd_succ_eq_succ_comp,
          det_submatrix_cornerBlockSucc_mul_lowerBidiagProd_ofFn _ _ _ (by omega : m ≤ n + 1),
          hdet i m (by omega)]
        have hprod : ∏ j : Fin m, t (Fin.castLE (by omega) j) = p 1 m := by
          have h := Finset.prod_range_div₀ (f := p 1) (n := m) fun k hk ↦ (hp1 k (by omega)).ne'
          rwa [h1 1 (by omega), div_one, ← Fin.prod_univ_eq_prod_range] at h
        rw [hprod, mul_div_cancel₀ _ (hp1 m (by omega)).ne']

/-- The minors of the upper bidiagonal product along `Matrix.imaxWord` on the first rows and
consecutive columns can be prescribed: any positive values `p j m`, where `j` is the first column
and `m` the order, are attained for positive parameters, as long as the leading principal minors
`p 0 m` and the empty minors `p j 0` are `1`. -/
theorem exists_det_submatrix_upperBidiagProd_imaxWord_eq {p : ℕ → ℕ → K}
    (hp : ∀ j m, j + m ≤ n + 1 → 0 < p j m) (h0 : ∀ m ≤ n + 1, p 0 m = 1)
    (h1 : ∀ j ≤ n + 1, p j 0 = 1) :
    ∃ l : List K, l.length = (imaxWord n).length ∧ (∀ x ∈ l, 0 < x) ∧
      ∀ j m (h : j + m ≤ n + 1), ((upperBidiagProd ((imaxWord n).zip l)).submatrix
        (Fin.castLE (by omega)) (fun r ↦ Fin.castLE h (Fin.natAdd j r))).det = p j m := by
  induction n generalizing p with
  | zero =>
    refine ⟨[], by simp, by simp, fun j m h ↦ ?_⟩
    cases j with
    | zero =>
      rw [Fin.castLE_natAdd_zero_eq_castLE, det_submatrix_castLE_upperBidiagProd, h0 m (by omega)]
    | succ j =>
      obtain rfl : m = 0 := by omega
      rw [det_fin_zero, h1 _ h]
  | succ n ih =>
    have hp1 (j : ℕ) (hj : j ≤ n + 1) : 0 < p j 1 := hp j 1 (by omega)
    obtain ⟨l, hl, hlpos, hdet⟩ := ih (p := fun j m ↦ p j (m + 1) / p j 1)
      (fun j m h ↦ div_pos (hp _ _ (by omega)) (hp1 j (by omega)))
      (fun m hm ↦ by simp [h0 (m + 1) (by omega), h0 1 (by omega)])
      (fun j hj ↦ by simpa using div_self (hp1 j hj).ne')
    let u : Fin (n + 1) → K := fun j ↦ p (j + 1) 1 / p j 1
    refine ⟨l ++ List.ofFn u, by simp [hl, imaxWord_succ], ?_, fun j m h ↦ ?_⟩
    · simp only [List.mem_append, List.mem_ofFn]
      rintro x (hx | ⟨j, rfl⟩)
      · exact hlpos x hx
      · exact div_pos (hp1 _ (by omega)) (hp1 _ (by omega))
    · cases m with
      | zero => rw [det_fin_zero, h1 j (by omega)]
      | succ m =>
        rw [upperBidiagProd_imaxWord_succ hl,
          det_submatrix_cornerBlockSucc_mul_upperBidiagProd_ofFn _ _
          (by omega : m ≤ n + 1) j (by omega),
          hdet j m (by omega)]
        have hprod : ∏ k : Fin j, u (Fin.castLE (by omega) k) = p j 1 := by
          have h := Finset.prod_range_div₀ (f := (p · 1)) (n := j) fun k hk ↦ (hp1 k (by omega)).ne'
          rwa [h0 1 (by omega), div_one,
            ← Fin.prod_univ_eq_prod_range (fun k ↦ p (k + 1) 1 / p k 1)] at h
        rw [hprod, mul_div_cancel₀ _ (hp1 j (by omega)).ne']

end LinearOrderedField

end Matrix
