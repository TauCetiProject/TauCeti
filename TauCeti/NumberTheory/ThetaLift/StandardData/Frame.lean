/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IntegralFrame
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Standard row data in integral frames

Let `O` be a subring of a commutative ring `A` and `χ` a multiplicative character of `O`. The
standard row datum of an integral `b × (b + a)` matrix `s` sends `x` to `χ⁻¹ det (s; x)` when `x`
is integral, and to `0` otherwise (`Subring.standardRowDatum`). This file records how it behaves
under integral changes of frame, and evaluates it on block triangular matrices.

* Changing the coordinates of the columns by an integral invertible `P`, and those of the rows of
  `x` by an integral invertible `G`, multiplies the datum by the constant `χ⁻¹ (det (P (1 ⊕ G)))`.
* When the rows of `x` are a line `k`, a core `m` and a line `l`, the columns are `b`, a line `k`,
  the core `m` and a line `l`, and `x` is block upper triangular in the order `k, (b, m), l`, the
  datum of `s = (y_b, 0, y_m, 0)` at `x` is `χ⁻¹ (c₁) χ⁻¹ (c₃)` times the datum of `y` at the core
  block `(Y_b, Y_m)` of `x`, where `c₁`, `c₃` are the diagonal entries of `x` on the two lines,
  provided the other entries of the two lines and of the core rows are integral; otherwise it is
  `0`.
* If `s` is the block `L^∨` of dual rows of an integral frame `(K | I | L)`
  (`TauCeti.IntegralFrame`), the datum is, up to the value of `χ` at a unit, the function
  `x ↦ χ⁻¹ (det (x (K | I)))` on integral `x`, extended by zero.

## Main definitions

* `Subring.invExtend`: the inverse `χ⁻¹` of a character of `O`, extended by zero to `A`.

## Main results

* `Subring.standardRowDatum_mul_mul`: the datum in new frames of the rows and columns.
* `Subring.standardRowDatum_triangular`: the datum at a block triangular matrix.
* `Subring.exists_standardRowDatum_eq_stdDatum`: the datum of a block of an integral frame.

## References

These are the steps `New.Exchange.stdColDatum_one_mul_mul` and
`New.Exchange.mul_stdColDatum_triangularForm` of the computation of the terms along a line on
standard data, `New.Exchange.exists_lineTerm_localDatum`, in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There they are stated for the column datum
`χ⁻¹ det` of square matrices over a semilocal field, with one order of the blocks for each of the
two terms along the line; here they are stated for the row datum over any subring, and one
triangular shape covers both terms.

The datum of a block of an integral frame is adapted from
`New.Exchange.IntegralFrame.exists_stdRowDatum_eq_stdDatum` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of the same repository and commit,
where the constant is only known to have absolute value one; here it is identified.
-/

public section

noncomputable section

open Matrix

namespace Subring

variable {A C : Type*} [CommRing A] [CommGroupWithZero C] (O : Subring A) (χ : MulChar O C)

/-! ### The inverse character extended by zero -/

/-- The inverse `χ⁻¹` of a character of `O`, extended by zero from `O` to `A`. -/
def invExtend : A → C :=
  Function.extend Subtype.val (fun x : O ↦ (χ x)⁻¹) 0

/-- Unfold `invExtend` as extension by zero. -/
theorem invExtend_def : O.invExtend χ = Function.extend Subtype.val (fun x : O ↦ (χ x)⁻¹) 0 :=
  (rfl)

/-- `invExtend` is `χ⁻¹` on `O`. For `simp`, this is `invExtend_of_mem`. -/
theorem invExtend_coe (x : O) : O.invExtend χ x = (χ x)⁻¹ :=
  Subtype.val_injective.extend_apply _ _ x

/-- `invExtend` is `χ⁻¹` at an element of `A` lying in `O`. -/
@[simp]
theorem invExtend_of_mem {x : A} (hx : x ∈ O) : O.invExtend χ x = (χ ⟨x, hx⟩)⁻¹ :=
  invExtend_coe O χ ⟨x, hx⟩

/-- `invExtend` vanishes off `O`. -/
@[simp]
theorem invExtend_of_notMem {x : A} (hx : x ∉ O) : O.invExtend χ x = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, rfl⟩
  exact hx y.property

/-- `invExtend` is nonzero exactly at the units of `O`. -/
theorem invExtend_ne_zero_iff {x : A} : O.invExtend χ x ≠ 0 ↔ ∃ u : O, ↑u = x ∧ IsUnit u := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hx : x ∈ O
    · refine ⟨⟨x, hx⟩, rfl, ?_⟩
      by_contra hu
      exact h (by rw [invExtend_of_mem O χ hx, χ.map_nonunit hu, _root_.inv_zero])
    · exact absurd (invExtend_of_notMem O χ hx) h
  · rintro ⟨u, rfl, hu⟩
    rw [invExtend_coe]
    exact inv_ne_zero (hu.map χ).ne_zero

/-! ### Change of frames -/

variable {b a a' : Type*} [Fintype b] [Fintype a] [Fintype a'] [DecidableEq b] [DecidableEq a]
  [DecidableEq a'] (s : Matrix b (b ⊕ a) O)

/-- **The standard row datum in new frames.** Let `P` be integral with an integral right inverse
`P'`, and `G` integral with an integral inverse `G'`. Changing the frame of the columns by `P` and
that of the rows of `x` by `G` multiplies the datum by the constant `χ⁻¹ (det (P (1 ⊕ G)))`:
`Φ_{s P}(G x P) = χ⁻¹ (det (P (1 ⊕ G))) Φ_s(x)`. -/
theorem standardRowDatum_mul_mul {P : Matrix (b ⊕ a) (b ⊕ a') O}
    {P' : Matrix (b ⊕ a') (b ⊕ a) O} (hPP' : P * P' = 1) {G : Matrix a' a O} {G' : Matrix a a' O}
    (hGG' : G * G' = 1) (hG'G : G' * G = 1) (x : Matrix a (b ⊕ a) A) :
    O.standardRowDatum χ (s * P) (G.map Subtype.val * x * P.map Subtype.val) =
      (χ (P * fromBlocks 1 0 0 G).det)⁻¹ * O.standardRowDatum χ s x := by
  by_cases hx : ∃ x₀ : Matrix a (b ⊕ a) O, x₀.map Subtype.val = x
  · obtain ⟨x₀, rfl⟩ := hx
    have h_map : G.map Subtype.val * x₀.map Subtype.val * P.map Subtype.val =
        (G * x₀ * P).map Subtype.val := by
      rw [map_val_mul, map_val_mul]
    -- `(s P; G x P) = (1 ⊕ G) (s; x) P`, and `1 ⊕ G` has the inverse `1 ⊕ G'`.
    have h_rows : fromRows (s * P) (G * x₀ * P) = fromBlocks 1 0 0 G * fromRows s x₀ * P := by
      simp [fromBlocks_mul_fromRows, fromRows_mul]
    have h_inv :
        fromBlocks (1 : Matrix b b O) 0 0 G * fromBlocks (1 : Matrix b b O) 0 0 G' = 1 := by
      rw [fromBlocks_multiply]
      simp [hGG']
    have h_inv' :
        fromBlocks (1 : Matrix b b O) 0 0 G' * fromBlocks (1 : Matrix b b O) 0 0 G = 1 := by
      rw [fromBlocks_multiply]
      simp [hG'G]
    -- Rotating `1 ⊕ G` past its inverse: `det ((1 ⊕ G) (s; x) P) = det (s; x) det (P (1 ⊕ G))`.
    have h_det : (fromBlocks 1 0 0 G * fromRows s x₀ * P).det =
        (fromRows s x₀).det * (P * fromBlocks 1 0 0 G).det := by
      rw [Matrix.mul_assoc, det_comm' h_inv h_inv', Matrix.mul_assoc, det_mul]
    rw [h_map, standardRowDatum_map, standardRowDatum_map, h_rows, h_det]
    -- Split the character of the product.
    rw [map_mul, mul_inv, mul_comm]
  · rw [O.standardRowDatum_eq_zero_of_not_integral χ s hx, mul_zero]
    refine O.standardRowDatum_eq_zero_of_not_integral χ _ fun h ↦ hx ?_
    exact (exists_map_eq_iff_exists_map_eq_mul_mul hG'G hPP' x).2 h

/-! ### Block triangular matrices -/

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] in
/-- The block triangular matrix of `standardRowDatum_triangular` is integral exactly when its
line entries `c₁`, `c₂`, `c₃`, its rows `r_b`, `r_m`, its column `v` and its core block
`(Y_b, Y_m)` are. -/
private theorem forall_mem_triangular_iff (c₁ c₂ c₃ : A) (r_b : b → A) (r_m : m → A)
    (Y_b : Matrix m b A) (Y_m : Matrix m m A) (v : m → A) :
    (∀ i (j : b ⊕ (Unit ⊕ (m ⊕ Unit))), (fromRows
        (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
        (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
          (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) i j ∈ O) ↔
      ((∀ j, r_b j ∈ O) ∧ (∀ j, r_m j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O) ∧ c₁ ∈ O ∧ c₃ ∈ O ∧
        ∀ i j, fromCols Y_b Y_m i j ∈ O := by
  refine ⟨fun h ↦ ⟨⟨fun j ↦ by simpa using h (.inl ()) (.inl j),
      fun j ↦ by simpa using h (.inl ()) (.inr (.inr (.inl j))),
      by simpa using h (.inl ()) (.inr (.inr (.inr ()))),
      fun i ↦ by simpa using h (.inr (.inl i)) (.inr (.inr (.inr ())))⟩,
    by simpa using h (.inl ()) (.inr (.inl ())),
    by simpa using h (.inr (.inr ())) (.inr (.inr (.inr ()))), ?_⟩, ?_⟩
  · rintro i (j | j)
    · simpa using h (.inr (.inl i)) (.inl j)
    · simpa using h (.inr (.inl i)) (.inr (.inr (.inl j)))
  · rintro ⟨⟨hr_b, hr_m, hc₂, hv⟩, hc₁, hc₃, hY⟩ i j
    have hY_b (i j) : Y_b i j ∈ O := by simpa using hY i (.inl j)
    have hY_m (i j) : Y_m i j ∈ O := by simpa using hY i (.inr j)
    rcases i with _ | i | _ <;> rcases j with j | _ | j | _ <;>
      simp [hr_b, hr_m, hc₂, hv, hc₁, hc₃, hY_b, hY_m]

open scoped Classical in
/-- **The standard row datum at a block triangular matrix.** Order the columns as `b`, a line `k`,
a core `m` and a line `l`, and the rows of `x` as `k`, `m`, `l`. Let `s = (y_b, 0, y_m, 0)` for
an integral `y = (y_b, y_m)`, and let `x` have rows `(r_b, c₁, r_m, c₂)`, `(Y_b, 0, Y_m, v)` and
`(0, 0, 0, c₃)`. Then the datum of `s` at `x` is `χ⁻¹ (c₁) χ⁻¹ (c₃)` times the datum of `y` at
`(Y_b, Y_m)` if `r_b`, `r_m`, `c₂` and `v` are integral, and `0` otherwise; here `χ⁻¹` is extended
by zero off `O`. -/
theorem standardRowDatum_triangular (y : Matrix b (b ⊕ m) O) (c₁ c₂ c₃ : A) (r_b : b → A)
    (r_m : m → A) (Y_b : Matrix m b A) (Y_m : Matrix m m A) (v : m → A) :
    O.standardRowDatum χ (fromCols y.toCols₁ (fromCols 0 (fromCols y.toCols₂ 0)))
        (fromRows (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
          (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
            (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) =
      (if (∀ j, r_b j ∈ O) ∧ (∀ j, r_m j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O then 1 else 0) *
        O.invExtend χ c₁ * O.invExtend χ c₃ * O.standardRowDatum χ y (fromCols Y_b Y_m) := by
  rw [standardRowDatum_eq_dite, standardRowDatum_eq_dite]
  by_cases h : ∀ i (j : b ⊕ (Unit ⊕ (m ⊕ Unit))), (fromRows
      (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
      (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
        (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) i j ∈ O
  · -- All entries are integral: compare the determinants over `O` after mapping them to `A`.
    obtain ⟨hc, hc₁, hc₃, hY⟩ :=
      (forall_mem_triangular_iff O c₁ c₂ c₃ r_b r_m Y_b Y_m v).1 h
    rw [dite_eq_left h, ite_eq_left hc, dite_eq_left hY, invExtend_of_mem O χ hc₁,
      invExtend_of_mem O χ hc₃, one_mul]
    simp only [← mul_inv, ← map_mul]
    congr 2
    -- `Subtype.val` is the coercion of the ring hom `O.subtype`, which commutes with `det`.
    have hval {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι O) :
        ((M.det : O) : A) = (M.map Subtype.val).det :=
      RingHom.map_det O.subtype M
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_mul, hval, hval, Subtype.coe_mk, Subtype.coe_mk]
    convert Matrix.det_fromRows_triangular (y.toCols₁.map Subtype.val)
      (y.toCols₂.map Subtype.val) c₁ c₂ c₃ r_b r_m Y_b Y_m v using 2
    · ext (i | (_ | i | _)) (j | (_ | j | _)) <;> simp
    · congr 1
      ext (i | i) (j | j) <;> simp
  · -- Some entry of `x` is not integral: one of the factors on the right vanishes.
    rw [dite_eq_right h]
    rw [forall_mem_triangular_iff, not_and_or, not_and_or (a := c₁ ∈ O),
      not_and_or (a := c₃ ∈ O)] at h
    rcases h with hc | hc₁ | hc₃ | hY
    · rw [ite_eq_right hc, zero_mul, zero_mul, zero_mul]
    · rw [invExtend_of_notMem O χ hc₁, mul_zero, zero_mul, zero_mul]
    · rw [invExtend_of_notMem O χ hc₃, mul_zero, zero_mul]
    · rw [dite_eq_right hY, mul_zero]

/-! ### The datum of a block of an integral frame -/

section IntegralFrame

variable {p a n : Type*} [Fintype p] [DecidableEq p] [Fintype a] [DecidableEq a] [Fintype n]
  [DecidableEq n]

/-- For an integral frame `(K | I | L)` with dual rows `L^∨`, the determinant of `(L^∨; x)` times
that of `(L | K | I)` is `det (x (K | I))`: the product of the two matrices is block triangular. -/
private theorem det_fromRows_dualL_mul_det (F : TauCeti.IntegralFrame O (p ⊕ a) n p)
    (e : a ≃ p ⊕ n) (x : Matrix a (p ⊕ a) A) :
    (fromRows F.dualL x).det * (fromCols F.L ((fromCols F.K F.I).submatrix id e)).det =
      ((x * fromCols F.K F.I).submatrix id e).det := by
  have h₀ : F.dualL * (fromCols F.K F.I).submatrix id e = 0 := by
    ext i j
    rcases h : e j with k | k
    · simpa [Matrix.mul_apply, h] using congrFun₂ F.dualL_mul_K i k
    · simpa [Matrix.mul_apply, h] using congrFun₂ F.dualL_mul_I i k
  have hx : x * (fromCols F.K F.I).submatrix id e = (x * fromCols F.K F.I).submatrix id e := by
    ext i j
    rcases h : e j with k | k <;> simp [Matrix.mul_apply, h]
  rw [← det_mul, fromRows_mul_fromCols, F.dualL_mul_L, h₀, hx, det_fromBlocks_zero₁₂, det_one,
    one_mul]

/-- **The standard row datum of a block of an integral frame.** Let `(K | I | L)` be an integral
frame of `A^(p + a)`, with dual rows `K^∨, I^∨, L^∨`, and let `e` identify `a` with the columns
`p + n` of `(K | I)`. The determinant `u` of `(L | K | I)` is a unit of `O`, and the standard row
datum of `s = L^∨` is `x ↦ χ (u) χ⁻¹ (det (x (K | I)))` on integral `x`, and `0` elsewhere. -/
theorem exists_standardRowDatum_eq_stdDatum (F : TauCeti.IntegralFrame O (p ⊕ a) n p)
    (e : a ≃ p ⊕ n) {s : Matrix p (p ⊕ a) O} (hs : s.map Subtype.val = F.dualL) :
    ∃ u : Oˣ, (u : A) = (fromCols F.L ((fromCols F.K F.I).submatrix id e)).det ∧
      O.standardRowDatum χ s =
        F.stdDatum fun x : Matrix a (p ⊕ n) A ↦ χ u * O.invExtend χ (x.submatrix id e).det := by
  let P : Matrix (p ⊕ a) (p ⊕ a) A := fromCols F.L ((fromCols F.K F.I).submatrix id e)
  let Q : Matrix (p ⊕ a) (p ⊕ a) A := fromRows F.dualL ((fromRows F.dualK F.dualI).submatrix e id)
  have hP (i j) : P i j ∈ O := by
    rcases j with j | j
    · simp [P]
    · rcases h : e j with k | k <;> simp [P, h]
  have hQ (i j) : Q i j ∈ O := by
    rcases i with i | i
    · simp [Q]
    · rcases h : e i with k | k <;> simp [Q, h]
  have hdet (x : Matrix a (p ⊕ a) A) : (fromRows F.dualL x).det * P.det =
      ((x * fromCols F.K F.I).submatrix id e).det := det_fromRows_dualL_mul_det O F e x
  have hQP : Q.det * P.det = 1 := by
    have h : (fromRows F.dualK F.dualI).submatrix e id * fromCols F.K F.I =
        (1 : Matrix (p ⊕ n) (p ⊕ n) A).submatrix e id := by
      ext i j
      rcases hi : e i with k | k <;> rcases j with j | j
      · simpa [Matrix.mul_apply, hi, Matrix.one_apply] using congrFun₂ F.dualK_mul_K k j
      · simpa [Matrix.mul_apply, hi] using congrFun₂ F.dualK_mul_I k j
      · simpa [Matrix.mul_apply, hi] using congrFun₂ F.dualI_mul_K k j
      · simpa [Matrix.mul_apply, hi, Matrix.one_apply] using congrFun₂ F.dualI_mul_I k j
    rw [hdet, h, submatrix_submatrix, Function.comp_id, Function.id_comp, submatrix_one_equiv,
      det_one]
  let P₀ : Matrix (p ⊕ a) (p ⊕ a) O := of fun i j ↦ ⟨P i j, hP i j⟩
  let Q₀ : Matrix (p ⊕ a) (p ⊕ a) O := of fun i j ↦ ⟨Q i j, hQ i j⟩
  have hval {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι O) :
      ((M.det : O) : A) = (M.map Subtype.val).det := RingHom.map_det O.subtype M
  have hu : Q₀.det * P₀.det = 1 := Subtype.ext <| by
    rw [Subring.coe_mul, hval, hval]
    exact hQP
  let u : Oˣ := ⟨P₀.det, Q₀.det, by rw [mul_comm, hu], hu⟩
  have huP : (u : A) = P.det := hval P₀
  refine ⟨u, huP, funext fun x ↦ ?_⟩
  rw [TauCeti.IntegralFrame.stdDatum_apply]
  split_ifs with hx
  · let x₀ : Matrix a (p ⊕ a) O := of fun i j ↦ ⟨x i j, hx i j⟩
    have hx₀ : x₀.map Subtype.val = x := rfl
    have h : ((x * fromCols F.K F.I).submatrix id e).det = (((fromRows s x₀).det * u : O) : A) := by
      rw [← hdet, Subring.coe_mul, hval, huP, fromRows_map, hs, hx₀]
    have hχu : χ u ≠ 0 := MulChar.apply_ne_zero_iff.mpr u.isUnit
    rw [← hx₀, standardRowDatum_map, hx₀, h, invExtend_coe, map_mul, _root_.mul_inv_rev,
      mul_inv_cancel_left₀ hχu]
  · refine O.standardRowDatum_eq_zero_of_not_integral χ s ?_
    rintro ⟨x₀, rfl⟩
    exact hx fun i j ↦ (x₀ i j).property
end IntegralFrame

end Subring
