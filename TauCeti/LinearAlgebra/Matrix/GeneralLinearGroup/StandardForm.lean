/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.OrientedRel
public import TauCeti.RingTheory.StableRange.Relative
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Standard forms of matrices congruent to the identity

Let `A` be a commutative ring, `I` an ideal of `A` and `n ≥ 1`. Following Bass, Milnor and
Serre, a **standard form** at level `I` of `g ∈ GL (n + 1) A` is a factorization
`g = L(a, y) e_{n,0}(t) R(b, p)` into a left corner matrix `L(a, y) = [[a, y], [0, 1]]`, the lower
left elementary matrix `e_{n,0}(t)` and a right corner matrix `R(b, p) = [[1, p], [0, b]]`, with
`a, b ∈ GL n A` congruent to the identity modulo `I` and the entries of `y`, `t` and `p` in `I`.
The parameter `t` is the lower left entry of `g`; the other data are not determined by `g`.

The value of a standard form under a monoid homomorphism `κ : GL_n(A, I) → C` is `κ(a) κ(b)`,
in this order. Two standard forms of the same matrix have the same value as soon as `κ` takes
equal values at matrices in oriented relation `Rel I t` at the first index with `t ∈ I` and is
invariant under conjugation by elementary matrices. Indeed, comparing two forms gives an identity
`L(α, z) e_{n,0}(t) = e_{n,0}(t) R(β, q)`, which puts `α` in oriented relation with the conjugate
of `β` by an elementary signed cyclic permutation matrix; this conjugation shifts the indices of
`β` cyclically by one.

Every matrix congruent to the identity modulo `I` has a standard form when `A` has stable range
at most `n` and every unimodular column of length `n` congruent to the first standard column is
the first column of a matrix of `GL_n(A, I)`: shorten the first column of the matrix with
coefficients in `I`, then complete the shortened column. For `n = 2` the completion exists over
every commutative ring, so stable range at most two suffices.

Choosing a standard form gives the value function `Ideal.standardFormValue`, defined on all of
`GL (n + 1) A`, with value `1` at the matrices without a standard form.

## Main definitions

* `Ideal.StandardForm I g`: the standard forms of `g` at level `I`.
* `Ideal.StandardForm.value κ s`: the value `κ(a) κ(b)` of a standard form `s`.
* `Ideal.standardFormValue I κ g`: the value of a chosen standard form of `g`.

## Main results

* `Ideal.StandardForm.apply_last_zero`: the parameter `t` is the lower left entry.
* `Ideal.StandardForm.value_eq_value`: any two standard forms of a matrix have the same value.
* `TauCeti.HasStableRangeLE.nonempty_standardForm`: existence of standard forms under the stable
  range and completion hypotheses, and `TauCeti.HasStableRangeLE.nonempty_standardForm_fin_three`:
  existence in `GL 3` over a ring of stable range at most two.
* `Ideal.standardFormValue_eq_value`, `Ideal.standardFormValue_one`,
  `Ideal.standardFormValue_leftCornerGL`, `Ideal.standardFormValue_rightCornerGL`: the value
  function is computed by any standard form, is `1` at the identity and restricts to `κ` on both
  corners.
* `Ideal.standardFormValue_leftCornerGL_mul`, `Ideal.standardFormValue_mul_rightCornerGL`:
  covariance under left corner matrices on the left and right corner matrices on the right.
* `Ideal.standardFormValue_comp`, `Ideal.standardFormValue_ofLE`: naturality under
  postcomposition and under enlarging the ideal.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §8.
-/
public section

open Matrix

variable {A : Type*} [CommRing A]

namespace TauCeti

/-! ## Aligning the two corner blocks -/

section Align

/-- The signs of `alignGL m`: `1` at the last index and `-1` at the others. -/
private def alignSign (m : ℕ) : Fin (m + 1) → Aˣ := fun c ↦ if c = Fin.last m then 1 else -1

/-- The signed cyclic permutation matrix sending the first standard basis vector to the last one
and the `(k + 1)`-st to minus the `k`-th. The conjugate `(alignGL m)⁻¹ g (alignGL m)` has the
upper left `m × m` block of `g` as its lower right block, and `alignGL m` is a product of signed
Weyl words. -/
private def alignGL (m : ℕ) : GL (Fin (m + 1)) A :=
  diagGL (alignSign m) * permutationGL (Fin.last m).cycleRange.symm

private theorem coe_alignGL_apply (m : ℕ) (a c : Fin (m + 1)) :
    (alignGL (A := A) m : Matrix (Fin (m + 1)) (Fin (m + 1)) A) a c =
      if a = (Fin.last m).cycleRange.symm c then (alignSign (A := A) m a : A) else 0 := by
  rw [alignGL, coe_mul_permutationGL_apply, diagGL_apply]

/-- The recursion `alignGL (m + 1) = R(alignGL m, 0) n₀₁⁻¹` for the signed Weyl word `n₀₁`. -/
private theorem alignGL_succ_mul_transvectionWeylElement (m : ℕ) :
    alignGL (m + 1) * transvectionWeylElement (A := A) (Fin.zero_ne_one (n := m)) =
      rightCornerGL (alignGL m) 0 := by
  rw [transvectionWeylElement_eq_diagGL_mul_permutationGL, ← mul_assoc]
  ext a b
  rw [coe_mul_permutationGL_apply, Units.val_mul, diagGL_coe, mul_diagonal, coe_alignGL_apply]
  have hlast : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := (Fin.last_pos' (n := m + 1)).ne
  induction b using Fin.cases with
  | zero =>
    induction a using Fin.cases <;> simp [alignSign, hlast]
  | succ b =>
    induction b using Fin.cases with
    | zero =>
      have hR0 : ((rightCornerGL (alignGL (A := A) m) 0 : GL (Fin (m + 2)) A) :
          Matrix (Fin (m + 2)) (Fin (m + 2)) A) 0 1 = 0 :=
        coe_rightCornerGL_zero_succ _ _ 0
      have hR : ∀ i, ((rightCornerGL (alignGL (A := A) m) 0 : GL (Fin (m + 2)) A) :
          Matrix (Fin (m + 2)) (Fin (m + 2)) A) i.succ 1 =
            (alignGL (A := A) m : Matrix (Fin (m + 1)) (Fin (m + 1)) A) i 0 :=
        fun i ↦ coe_rightCornerGL_succ_succ _ _ i 0
      induction a using Fin.cases <;>
        simp [-Fin.cycleRange_last, hR0, hR, coe_alignGL_apply, alignSign, hlast]
    | succ j =>
      have h0 : (j.succ.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
      have h1 : (j.succ.succ : Fin (m + 2)) ≠ 1 :=
        fun h ↦ Fin.succ_ne_zero j (Fin.succ_injective _ h)
      induction a using Fin.cases <;>
        simp [-Fin.cycleRange_last, Equiv.swap_apply_of_ne_of_ne h0 h1, h1, coe_alignGL_apply,
          alignSign, (Fin.succ_ne_zero _).symm]

private theorem alignGL_mem_elementarySubgroup (m : ℕ) :
    alignGL m ∈ elementarySubgroup (Fin (m + 1)) A := by
  induction m with
  | zero =>
    have h : alignGL 0 = (1 : GL (Fin 1) A) := by
      ext a b
      obtain rfl : a = 0 := Fin.fin_one_eq_zero a
      obtain rfl : b = 0 := Fin.fin_one_eq_zero b
      rw [coe_alignGL_apply, Fin.cycleRange_symm_zero]
      simp [alignSign]
    exact h ▸ one_mem _
  | succ m ih =>
    rw [eq_mul_inv_of_mul_eq (alignGL_succ_mul_transvectionWeylElement m)]
    exact mul_mem (rightCornerGL_mem_elementarySubgroup ih 0)
      (inv_mem (transvectionWeylElement_mem_elementarySubgroup _))

private theorem coe_alignGL_inv_mul_mul_alignGL_apply (m : ℕ) (g : GL (Fin (m + 1)) A)
    (i j : Fin (m + 1)) :
    (((alignGL m)⁻¹ * g * alignGL m : GL (Fin (m + 1)) A) : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
        i j =
      (((alignSign m ((Fin.last m).cycleRange.symm i))⁻¹ : Aˣ) : A) *
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) A) ((Fin.last m).cycleRange.symm i)
          ((Fin.last m).cycleRange.symm j) *
        ((alignSign m ((Fin.last m).cycleRange.symm j) : Aˣ) : A) := by
  have h : (alignGL m)⁻¹ * g * alignGL m = (permutationGL (Fin.last m).cycleRange.symm)⁻¹ *
      ((diagGL (alignSign m))⁻¹ * g * diagGL (alignSign m)) *
        permutationGL (k := A) (Fin.last m).cycleRange.symm := by
    simp only [alignGL, _root_.mul_inv_rev, mul_assoc]
  rw [h, coe_permutationGL_inv_mul_mul_permutationGL_apply, diagGL_inv_mul_mul_apply]

variable {m : ℕ} {α β : GL (Fin (m + 1)) A} {z q : Fin (m + 1) → A} {t : A}

/-- The entries of an identity `L(α, z) e_{m+1,0}(t) = e_{m+1,0}(t) R(β, q)`. -/
private theorem apply_eq_of_leftCornerGL_mul_eq
    (h : leftCornerGL α z * transvectionUnit Fin.last_pos'.ne' t =
      transvectionUnit Fin.last_pos'.ne' t * rightCornerGL β q) (i j : Fin (m + 2)) :
    ((leftCornerGL α z : Matrix (Fin (m + 2)) (Fin (m + 2)) A) *
        transvection (Fin.last (m + 1)) 0 t) i j =
      (transvection (Fin.last (m + 1)) 0 t *
        (rightCornerGL β q : Matrix (Fin (m + 2)) (Fin (m + 2)) A)) i j := by
  have e := congr((($h : GL (Fin (m + 2)) A) : Matrix (Fin (m + 2)) (Fin (m + 2)) A) i j)
  simpa only [Units.val_mul, coe_transvectionUnit] using e

/-- The rows `1, …, m` of `L(α, z) e_{m+1,0}(t) = e_{m+1,0}(t) R(β, q)`. -/
private theorem entries_succ_of_leftCornerGL_mul_eq
    (h : leftCornerGL α z * transvectionUnit Fin.last_pos'.ne' t =
      transvectionUnit Fin.last_pos'.ne' t * rightCornerGL β q) (k : Fin m) :
    α k.succ 0 + t * z k.succ = 0 ∧ z k.succ = β k.castSucc (Fin.last m) ∧
      ∀ l : Fin m, α k.succ l.succ = β k.castSucc l.castSucc := by
  have hM := apply_eq_of_leftCornerGL_mul_eq h k.succ.castSucc
  refine ⟨?_, ?_, fun l ↦ ?_⟩
  · have e := hM 0
    rw [mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ (Fin.castSucc_ne_last _),
      coe_leftCornerGL_castSucc_last] at e
    have hL : (leftCornerGL α z : Matrix (Fin (m + 2)) (Fin (m + 2)) A) k.succ.castSucc 0 =
        α k.succ 0 :=
      coe_leftCornerGL_castSucc_castSucc α z k.succ 0
    rw [hL] at e
    exact e.trans (coe_rightCornerGL_succ_zero β q k.castSucc)
  · have e := hM (Fin.last _)
    rw [mul_transvection_apply_of_ne _ _ _ _ Fin.last_pos'.ne',
      transvection_mul_apply_of_ne _ _ _ _ (Fin.castSucc_ne_last _),
      coe_leftCornerGL_castSucc_last] at e
    exact e.trans (coe_rightCornerGL_succ_succ β q k.castSucc (Fin.last m))
  · have e := hM l.succ.castSucc
    rw [mul_transvection_apply_of_ne _ _ _ _ (Fin.castSucc_ne_zero_iff.2 (Fin.succ_ne_zero l)),
      transvection_mul_apply_of_ne _ _ _ _ (Fin.castSucc_ne_last _),
      coe_leftCornerGL_castSucc_castSucc] at e
    exact e.trans (coe_rightCornerGL_succ_succ β q k.castSucc l.castSucc)

/-- The row `0` of `L(α, z) e_{m+1,0}(t) = e_{m+1,0}(t) R(β, q)`. -/
private theorem entries_zero_of_leftCornerGL_mul_eq
    (h : leftCornerGL α z * transvectionUnit Fin.last_pos'.ne' t =
      transvectionUnit Fin.last_pos'.ne' t * rightCornerGL β q) :
    α 0 0 + t * z 0 = 1 ∧ z 0 = q (Fin.last m) ∧ ∀ l : Fin m, α 0 l.succ = q l.castSucc := by
  have hM := apply_eq_of_leftCornerGL_mul_eq h 0
  have hL0l : (leftCornerGL α z : Matrix (Fin (m + 2)) (Fin (m + 2)) A) 0 (Fin.last _) = z 0 :=
    coe_leftCornerGL_castSucc_last α z 0
  refine ⟨?_, ?_, fun l ↦ ?_⟩
  · have e := hM 0
    have hL00 : (leftCornerGL α z : Matrix (Fin (m + 2)) (Fin (m + 2)) A) 0 0 = α 0 0 :=
      coe_leftCornerGL_castSucc_castSucc α z 0 0
    rw [mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ Fin.last_pos'.ne, hL00,
      hL0l, coe_rightCornerGL_zero_zero] at e
    exact e
  · have e := hM (Fin.last _)
    rw [mul_transvection_apply_of_ne _ _ _ _ Fin.last_pos'.ne',
      transvection_mul_apply_of_ne _ _ _ _ Fin.last_pos'.ne, hL0l] at e
    exact e.trans (coe_rightCornerGL_zero_succ β q (Fin.last m))
  · have e := hM l.succ.castSucc
    have hL : (leftCornerGL α z : Matrix (Fin (m + 2)) (Fin (m + 2)) A) 0 l.succ.castSucc =
        α 0 l.succ :=
      coe_leftCornerGL_castSucc_castSucc α z 0 l.succ
    rw [mul_transvection_apply_of_ne _ _ _ _ (Fin.castSucc_ne_zero_iff.2 (Fin.succ_ne_zero l)),
      transvection_mul_apply_of_ne _ _ _ _ Fin.last_pos'.ne, hL] at e
    exact e.trans (coe_rightCornerGL_zero_succ β q l.castSucc)

/-- The row `m + 1` of `L(α, z) e_{m+1,0}(t) = e_{m+1,0}(t) R(β, q)`. -/
private theorem entries_last_of_leftCornerGL_mul_eq
    (h : leftCornerGL α z * transvectionUnit Fin.last_pos'.ne' t =
      transvectionUnit Fin.last_pos'.ne' t * rightCornerGL β q) :
    1 = β (Fin.last m) (Fin.last m) + t * q (Fin.last m) ∧
      ∀ l : Fin m, 0 = β (Fin.last m) l.castSucc + t * q l.castSucc := by
  have hM := apply_eq_of_leftCornerGL_mul_eq h (Fin.last _)
  refine ⟨?_, fun l ↦ ?_⟩
  · have e := hM (Fin.last _)
    rw [mul_transvection_apply_of_ne _ _ _ _ Fin.last_pos'.ne', transvection_mul_apply_same,
      coe_leftCornerGL_last_last] at e
    exact e.trans (congrArg₂ (· + t * ·)
      (coe_rightCornerGL_succ_succ β q (Fin.last m) (Fin.last m))
      (coe_rightCornerGL_zero_succ β q (Fin.last m)))
  · have e := hM l.succ.castSucc
    rw [mul_transvection_apply_of_ne _ _ _ _ (Fin.castSucc_ne_zero_iff.2 (Fin.succ_ne_zero l)),
      transvection_mul_apply_same, coe_leftCornerGL_last_castSucc] at e
    exact e.trans (congrArg₂ (· + t * ·)
      (coe_rightCornerGL_succ_succ β q (Fin.last m) l.castSucc)
      (coe_rightCornerGL_zero_succ β q l.castSucc))

/-- Comparing two standard forms: if `L(α, z) e_{m+1,0}(t) = e_{m+1,0}(t) R(β, q)` and `z 0 ∈ I`,
then `α` is in oriented relation `Rel I t` at the first index with the conjugate of `β` by
`alignGL m`. -/
private theorem orientedRel_alignGL {I : Ideal A}
    (h : leftCornerGL α z * transvectionUnit Fin.last_pos'.ne' t =
      transvectionUnit Fin.last_pos'.ne' t * rightCornerGL β q) (hz : z 0 ∈ I) :
    I.OrientedRel 0 t (α : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
      (((alignGL m)⁻¹ * β * alignGL m : GL (Fin (m + 1)) A) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) A) := by
  obtain ⟨ef, eh, ed⟩ := entries_zero_of_leftCornerGL_mul_eq h
  obtain ⟨eg, ee⟩ := entries_last_of_leftCornerGL_mul_eq h
  rw [Ideal.orientedRel_iff]
  refine ⟨⟨-z 0, I.neg_mem hz, by linear_combination ef, ?_⟩, fun i hi ↦ ?_, fun j hj ↦ ?_,
    fun i j hi hj ↦ ?_⟩
  · rw [coe_alignGL_inv_mul_mul_alignGL_apply, Fin.cycleRange_symm_zero]
    simp only [alignSign, ↓reduceIte, inv_one, Units.val_one, one_mul, mul_one]
    linear_combination -eg + t * eh
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    obtain ⟨ec, eb, -⟩ := entries_succ_of_leftCornerGL_mul_eq h k
    rw [coe_alignGL_inv_mul_mul_alignGL_apply, Fin.cycleRange_symm_succ, Fin.cycleRange_symm_zero,
      Fin.succAbove_last_apply]
    simp only [alignSign, Fin.castSucc_ne_last, ↓reduceIte, inv_neg, inv_one, Units.val_neg,
      Units.val_one]
    linear_combination ec - t * eb
  · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    rw [coe_alignGL_inv_mul_mul_alignGL_apply, Fin.cycleRange_symm_succ, Fin.cycleRange_symm_zero,
      Fin.succAbove_last_apply]
    simp only [alignSign, Fin.castSucc_ne_last, ↓reduceIte, inv_one, Units.val_neg,
      Units.val_one]
    linear_combination ee l - t * ed l
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    rw [coe_alignGL_inv_mul_mul_alignGL_apply, Fin.cycleRange_symm_succ, Fin.cycleRange_symm_succ,
      Fin.succAbove_last_apply, Fin.succAbove_last_apply]
    simp only [alignSign, Fin.castSucc_ne_last, ↓reduceIte, inv_neg, inv_one, Units.val_neg,
      Units.val_one]
    linear_combination (entries_succ_of_leftCornerGL_mul_eq h k).2.2 l

end Align

/-- The first column of `L(a, y) e_{n,0}(t)` above its last entry is `a e₀ + t y`. -/
private theorem coe_leftCornerGL_mul_transvectionUnit_castSucc_zero {n : ℕ} [NeZero n]
    (a : GL (Fin n) A) (y : Fin n → A) (t : A) (k : Fin n) :
    ((leftCornerGL a y * transvectionUnit Fin.last_pos'.ne' t : GL (Fin (n + 1)) A) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) A) k.castSucc 0 =
        (a : Matrix (Fin n) (Fin n) A) k 0 + t * y k := by
  rw [Units.val_mul, coe_transvectionUnit, mul_transvection_apply_same,
    coe_leftCornerGL_castSucc_last]
  exact congrArg (· + t * y k) (coe_leftCornerGL_castSucc_castSucc a y k 0)

/-- `L(a, y) e_{n,0}(t)` is congruent to the identity modulo `I` when `a` is and the entries of
`y` and `t` lie in `I`. -/
private theorem leftCornerGL_mul_transvectionUnit_mem_ker {n : ℕ} [NeZero n] {I : Ideal A}
    {a : GL (Fin n) A} {y : Fin n → A} {t : A}
    (ha : a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    (hy : ∀ i, y i ∈ I) (ht : t ∈ I) :
    leftCornerGL a y * transvectionUnit Fin.last_pos'.ne' t ∈
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker := by
  refine mul_mem (MonoidHom.mem_ker.2 ((unitsMap_mapMatrix_leftCornerGL_eq_one_iff _ _ _).2
    ⟨MonoidHom.mem_ker.1 ha, fun i ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hy i)⟩)) ?_
  rw [MonoidHom.mem_ker, map_transvectionUnit, Ideal.Quotient.eq_zero_iff_mem.2 ht,
    transvectionUnit_zero]

/-- If `M` and `g` have the same first column, then `M⁻¹ g` is a right corner matrix. -/
private theorem exists_rightCornerGL_eq_inv_mul {n : ℕ} {M g : GL (Fin (n + 1)) A}
    (h : ∀ i, (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i 0 =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i 0) :
    ∃ b p, rightCornerGL b p = M⁻¹ * g := by
  have hmem : M⁻¹ * g ∈
      Set.range (Function.uncurry (rightCornerGL : GL (Fin n) A → (Fin n → A) → _)) := by
    rw [range_uncurry_rightCornerGL, SetLike.mem_coe, mem_columnRowFixingSubgroup_iff]
    refine ⟨fun j hj i ↦ ?_, fun i hi ↦ (Set.notMem_empty i hi).elim⟩
    rw [Set.mem_singleton_iff.1 hj, Units.val_mul, Matrix.mul_apply]
    simp_rw [← h]
    rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨⟨b, p⟩, hbp⟩ := hmem
  exact ⟨b, p, hbp⟩

end TauCeti

/-! ## Standard forms -/

namespace Ideal

open TauCeti

variable {n : ℕ} [NeZero n] (I : Ideal A)

/-- A **standard form** at level `I` of a matrix `g ∈ GL (n + 1) A`: a factorization
`g = L(a, y) e_{n,0}(t) R(b, p)` into the left corner matrix `L(a, y) = [[a, y], [0, 1]]`, the
lower left elementary matrix `e_{n,0}(t)` and the right corner matrix `R(b, p) = [[1, p], [0, b]]`,
where `a, b ∈ GL n A` are congruent to the identity modulo `I` and the entries of `y`, `t` and `p`
lie in `I`. Only `t` is determined by `g`. -/
structure StandardForm (g : GL (Fin (n + 1)) A) where
  /-- The upper left block of the left corner matrix. -/
  a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker
  /-- The last column of the left corner matrix above its last entry. -/
  y : Fin n → A
  /-- The parameter of the lower left elementary matrix. -/
  t : A
  /-- The lower right block of the right corner matrix. -/
  b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker
  /-- The first row of the right corner matrix after its first entry. -/
  p : Fin n → A
  /-- The entries of `y` lie in `I`. -/
  y_mem (i : Fin n) : y i ∈ I
  /-- The parameter `t` lies in `I`. -/
  t_mem : t ∈ I
  /-- The entries of `p` lie in `I`. -/
  p_mem (j : Fin n) : p j ∈ I
  /-- The factorization `g = L(a, y) e_{n,0}(t) R(b, p)`. -/
  mul_eq : leftCornerGL (a : GL (Fin n) A) y * transvectionUnit Fin.last_pos'.ne' t *
    rightCornerGL (b : GL (Fin n) A) p = g

namespace StandardForm

variable {I} {g : GL (Fin (n + 1)) A}

/-- The parameter `t` of a standard form is the lower left entry of the matrix. -/
theorem apply_last_zero (s : I.StandardForm g) :
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) 0 = s.t := by
  have h := coe_leftCornerGL_mul_transvectionUnit_mul_rightCornerGL_last_zero (s.a : GL (Fin n) A)
    s.y Fin.last_pos'.ne' s.t s.b s.p
  rwa [s.mul_eq] at h

/-- A matrix with a standard form at level `I` is congruent to the identity modulo `I`. -/
theorem mem_ker (s : I.StandardForm g) :
    g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker := by
  rw [← s.mul_eq]
  exact mul_mem (leftCornerGL_mul_transvectionUnit_mem_ker s.a.property s.y_mem s.t_mem)
    (MonoidHom.mem_ker.2 ((unitsMap_mapMatrix_rightCornerGL_eq_one_iff _ _ _).2
      ⟨MonoidHom.mem_ker.1 s.b.property, fun j ↦ Ideal.Quotient.eq_zero_iff_mem.2 (s.p_mem j)⟩))

variable (I) in
/-- The standard form `1 = L(1, 0) e_{n,0}(0) R(1, 0)` of the identity matrix. -/
def one : I.StandardForm (1 : GL (Fin (n + 1)) A) where
  a := 1
  y := 0
  t := 0
  b := 1
  p := 0
  y_mem _ := I.zero_mem
  t_mem := I.zero_mem
  p_mem _ := I.zero_mem
  mul_eq := by simp

/-- The standard form `L(a, y) = L(a, y) e_{n,0}(0) R(1, 0)` of a left corner matrix. -/
def leftCorner (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {y : Fin n → A} (hy : ∀ i, y i ∈ I) : I.StandardForm (leftCornerGL (a : GL (Fin n) A) y) where
  a := a
  y := y
  t := 0
  b := 1
  p := 0
  y_mem := hy
  t_mem := I.zero_mem
  p_mem _ := I.zero_mem
  mul_eq := by simp

/-- The standard form `R(b, p) = L(1, 0) e_{n,0}(0) R(b, p)` of a right corner matrix. -/
def rightCorner (b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {p : Fin n → A} (hp : ∀ j, p j ∈ I) : I.StandardForm (rightCornerGL (b : GL (Fin n) A) p) where
  a := 1
  y := 0
  t := 0
  b := b
  p := p
  y_mem _ := I.zero_mem
  t_mem := I.zero_mem
  p_mem := hp
  mul_eq := by simp

/-- Multiplying a standard form on the left by a left corner matrix at level `I`:
`L(a', y') L(a, y) e_{n,0}(t) R(b, p) = L(a' a, a' y + y') e_{n,0}(t) R(b, p)`. -/
def leftCornerGLMul (a' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {y' : Fin n → A} (hy' : ∀ i, y' i ∈ I) (s : I.StandardForm g) :
    I.StandardForm (leftCornerGL (a' : GL (Fin n) A) y' * g) where
  a := a' * s.a
  y := ((a' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ s.y + y'
  t := s.t
  b := s.b
  p := s.p
  y_mem i := I.add_mem (I.map_pi _ s.y_mem (mulVecLin _) i) (hy' i)
  t_mem := s.t_mem
  p_mem := s.p_mem
  mul_eq := by
    conv_rhs => rw [← s.mul_eq]
    simp only [← mul_assoc, leftCornerGL_mul_leftCornerGL, Subgroup.coe_mul]

/-- Multiplying a standard form on the right by a right corner matrix at level `I`:
`L(a, y) e_{n,0}(t) R(b, p) R(b', p') = L(a, y) e_{n,0}(t) R(b b', p' + p b')`. -/
def mulRightCornerGL (s : I.StandardForm g)
    (b' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {p' : Fin n → A} (hp' : ∀ j, p' j ∈ I) :
    I.StandardForm (g * rightCornerGL (b' : GL (Fin n) A) p') where
  a := s.a
  y := s.y
  t := s.t
  b := s.b * b'
  p := p' + s.p ᵥ* ((b' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
  y_mem := s.y_mem
  t_mem := s.t_mem
  p_mem j := I.add_mem (hp' j) (I.map_pi _ s.p_mem (vecMulLinear _) j)
  mul_eq := by
    conv_rhs => rw [← s.mul_eq]
    simp only [mul_assoc, rightCornerGL_mul_rightCornerGL, Subgroup.coe_mul]

/-- A standard form at level `I` is a standard form at every level `J ≥ I`. -/
def ofLE {J : Ideal A} (hIJ : I ≤ J) (s : I.StandardForm g) : J.StandardForm g where
  a := Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ) s.a
  y := s.y
  t := s.t
  b := Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ) s.b
  p := s.p
  y_mem i := hIJ (s.y_mem i)
  t_mem := hIJ s.t_mem
  p_mem j := hIJ (s.p_mem j)
  mul_eq := s.mul_eq

/-! ### Values -/

variable {C : Type*} [MulOneClass C]

/-- The value `κ(a) κ(b)` of a standard form `g = L(a, y) e_{n,0}(t) R(b, p)` under
`κ : GL_n(A, I) → C`. -/
def value (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)
    (s : I.StandardForm g) : C :=
  κ s.a * κ s.b

variable (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)

/-- The value of the standard form `L(1, 0) e_{n,0}(0) R(1, 0)` of the identity is `1`. -/
@[simp]
theorem value_one : (one I).value κ = 1 := by
  simp [value, one]

/-- The value of the standard form `L(a, y) e_{n,0}(0) R(1, 0)` of `L(a, y)` is `κ(a)`. -/
@[simp]
theorem value_leftCorner (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {y : Fin n → A} (hy : ∀ i, y i ∈ I) : (leftCorner a hy).value κ = κ a := by
  simp [value, leftCorner]

/-- The value of the standard form `L(1, 0) e_{n,0}(0) R(b, p)` of `R(b, p)` is `κ(b)`. -/
@[simp]
theorem value_rightCorner (b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker)
    {p : Fin n → A} (hp : ∀ j, p j ∈ I) : (rightCorner b hp).value κ = κ b := by
  simp [value, rightCorner]

/-- Multiplying a standard form on the left by `L(a', y')` multiplies its value on the left by
`κ(a')`. -/
@[simp]
theorem value_leftCornerGLMul
    (a' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y' : Fin n → A}
    (hy' : ∀ i, y' i ∈ I) (s : I.StandardForm g) :
    (s.leftCornerGLMul a' hy').value κ = κ a' * s.value κ := by
  simp only [value, leftCornerGLMul, ← map_mul, mul_assoc]

/-- Multiplying a standard form on the right by `R(b', p')` multiplies its value on the right by
`κ(b')`. -/
@[simp]
theorem value_mulRightCornerGL (s : I.StandardForm g)
    (b' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {p' : Fin n → A}
    (hp' : ∀ j, p' j ∈ I) : (s.mulRightCornerGL b' hp').value κ = s.value κ * κ b' := by
  simp only [value, mulRightCornerGL, ← map_mul, mul_assoc]

/-- Values are natural under postcomposition with a monoid homomorphism. -/
theorem value_comp {D : Type*} [MulOneClass D] (φ : C →* D) (s : I.StandardForm g) :
    s.value (φ.comp κ) = φ (s.value κ) := by
  simp [value]

/-- The value of a standard form does not change when the level is enlarged. -/
@[simp]
theorem value_ofLE {J : Ideal A} (hIJ : I ≤ J)
    (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker →* C)
    (s : I.StandardForm g) :
    (s.ofLE hIJ).value κ =
      s.value (κ.comp (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ))) := by
  simp only [value, ofLE, MonoidHom.coe_comp, Function.comp_apply]

/-- **Independence of the standard form** (Bass–Milnor–Serre, §8): if `κ` takes equal values at
matrices in oriented relation `Rel I t` at the first index with `t ∈ I`, and is invariant under
conjugation by elementary matrices, then any two standard forms of a matrix have the same value. -/
theorem value_eq_value
    (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
    (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
    (s s' : I.StandardForm g) : s.value κ = s'.value κ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have h₁ := s.mul_eq.trans s'.mul_eq.symm
  rw [← s.apply_last_zero.symm.trans s'.apply_last_zero] at h₁
  -- comparing the two forms: `L(a', y')⁻¹ L(a, y) e(t) = e(t) R(b', p') R(b, p)⁻¹`
  have h : (leftCornerGL (s'.a : GL (Fin (m + 1)) A) s'.y)⁻¹ * leftCornerGL s.a s.y *
      transvectionUnit Fin.last_pos'.ne' s.t = transvectionUnit Fin.last_pos'.ne' s.t *
        (rightCornerGL (s'.b : GL (Fin (m + 1)) A) s'.p * (rightCornerGL s.b s.p)⁻¹) := by
    calc _ = (leftCornerGL (s'.a : GL (Fin (m + 1)) A) s'.y)⁻¹ *
          (leftCornerGL s.a s.y * transvectionUnit Fin.last_pos'.ne' s.t * rightCornerGL s.b s.p) *
            (rightCornerGL s.b s.p)⁻¹ := by group
      _ = _ := by rw [h₁]; group
  rw [leftCornerGL_inv, leftCornerGL_mul_leftCornerGL, rightCornerGL_inv,
    rightCornerGL_mul_rightCornerGL] at h
  have hor := orientedRel_alignGL h (I.add_mem (I.map_pi _ s.y_mem (mulVecLin _) 0)
    (I.neg_mem (I.map_pi _ s'.y_mem (mulVecLin _) 0)))
  have hβ : (alignGL m)⁻¹ * ((s'.b * s.b⁻¹ : _) : GL (Fin (m + 1)) A) * alignGL m ∈
      (GeneralLinearGroup.map (n := Fin (m + 1)) (Ideal.Quotient.mk I)).ker :=
    (MonoidHom.normal_ker _).conj_mem' _ (s'.b * s.b⁻¹).property _
  have hκ : κ (s'.a⁻¹ * s.a) = κ (s'.b * s.b⁻¹) :=
    (hrel s.t s.t_mem _ ⟨_, hβ⟩ hor).trans
      (hconj _ (inv_mem (alignGL_mem_elementarySubgroup m)) _ _ (by rw [inv_inv]))
  calc κ s.a * κ s.b = κ s'.a * (κ (s'.a⁻¹ * s.a) * κ s.b) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
    _ = κ s'.a * κ s'.b := by rw [hκ, ← map_mul, inv_mul_cancel_right]

end StandardForm

/-! ## The value function -/

section ValueFunction

variable {C : Type*} [MulOneClass C]
  (κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C)

open Classical in
/-- The value under `κ : GL_n(A, I) → C` of a chosen standard form of `g` at level `I`, and `1`
when `g` has no standard form. -/
noncomputable def standardFormValue (g : GL (Fin (n + 1)) A) : C :=
  if h : Nonempty (I.StandardForm g) then h.some.value κ else 1

variable {I} {g : GL (Fin (n + 1)) A}

/-- The value function is `1` at the matrices without a standard form. -/
theorem standardFormValue_of_isEmpty (h : IsEmpty (I.StandardForm g)) :
    I.standardFormValue κ g = 1 :=
  dite_eq_right (not_nonempty_iff.2 h)

/-- The value function is natural under postcomposition with a monoid homomorphism. -/
theorem standardFormValue_comp {D : Type*} [MulOneClass D] (φ : C →* D) (g : GL (Fin (n + 1)) A) :
    I.standardFormValue (φ.comp κ) g = φ (I.standardFormValue κ g) := by
  unfold standardFormValue
  split_ifs
  exacts [StandardForm.value_comp κ φ _, (map_one φ).symm]

/-- The value function at a larger level `J ≥ I` agrees with the value function at level `I`
for the restriction of `κ`, at the matrices with a standard form at level `I`. -/
theorem standardFormValue_ofLE {J : Ideal A} (hIJ : I ≤ J)
    {κ : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker →* C}
    (hrel : ∀ t ∈ J, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker,
      J.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
    (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk J)).ker,
        (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
    (hg : Nonempty (I.StandardForm g)) :
    J.standardFormValue κ g = I.standardFormValue
      (κ.comp (Subgroup.inclusion (GeneralLinearGroup.ker_map_quotientMk_mono hIJ))) g := by
  rw [standardFormValue, dite_eq_left ⟨hg.some.ofLE hIJ⟩, standardFormValue, dite_eq_left hg,
    ← StandardForm.value_ofLE hIJ]
  exact StandardForm.value_eq_value κ hrel hconj _ _

variable
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
      ((x' : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin n) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin n) A) = e * x * e⁻¹ → κ x' = κ x)
include hrel hconj

/-- Under the hypotheses of `Ideal.StandardForm.value_eq_value`, the value function is computed by
any standard form. -/
theorem standardFormValue_eq_value (s : I.StandardForm g) :
    I.standardFormValue κ g = s.value κ := by
  rw [standardFormValue, dite_eq_left ⟨s⟩]
  exact StandardForm.value_eq_value κ hrel hconj _ _

/-- The value function is `1` at the identity matrix. -/
theorem standardFormValue_one : I.standardFormValue κ (1 : GL (Fin (n + 1)) A) = 1 := by
  rw [standardFormValue_eq_value κ hrel hconj (StandardForm.one I), StandardForm.value_one]

/-- The value function restricts to `κ` on the left corner matrices at level `I`. -/
theorem standardFormValue_leftCornerGL
    (a : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y : Fin n → A}
    (hy : ∀ i, y i ∈ I) : I.standardFormValue κ (leftCornerGL (a : GL (Fin n) A) y) = κ a := by
  rw [standardFormValue_eq_value κ hrel hconj (StandardForm.leftCorner a hy),
    StandardForm.value_leftCorner]

/-- The value function restricts to `κ` on the right corner matrices at level `I`. -/
theorem standardFormValue_rightCornerGL
    (b : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {p : Fin n → A}
    (hp : ∀ j, p j ∈ I) : I.standardFormValue κ (rightCornerGL (b : GL (Fin n) A) p) = κ b := by
  rw [standardFormValue_eq_value κ hrel hconj (StandardForm.rightCorner b hp),
    StandardForm.value_rightCorner]

/-- **Left covariance**: at a matrix `g` with a standard form, multiplying on the left by a left
corner matrix `L(a', y')` at level `I` multiplies the value on the left by `κ(a')`. -/
theorem standardFormValue_leftCornerGL_mul
    (a' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {y' : Fin n → A}
    (hy' : ∀ i, y' i ∈ I) (hg : Nonempty (I.StandardForm g)) :
    I.standardFormValue κ (leftCornerGL (a' : GL (Fin n) A) y' * g) =
      κ a' * I.standardFormValue κ g := by
  obtain ⟨s⟩ := hg
  rw [standardFormValue_eq_value κ hrel hconj (s.leftCornerGLMul a' hy'),
    StandardForm.value_leftCornerGLMul, standardFormValue_eq_value κ hrel hconj s]

/-- **Right covariance**: at a matrix `g` with a standard form, multiplying on the right by a right
corner matrix `R(b', p')` at level `I` multiplies the value on the right by `κ(b')`. -/
theorem standardFormValue_mul_rightCornerGL
    (b' : (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) {p' : Fin n → A}
    (hp' : ∀ j, p' j ∈ I) (hg : Nonempty (I.StandardForm g)) :
    I.standardFormValue κ (g * rightCornerGL (b' : GL (Fin n) A) p') =
      I.standardFormValue κ g * κ b' := by
  obtain ⟨s⟩ := hg
  rw [standardFormValue_eq_value κ hrel hconj (s.mulRightCornerGL b' hp'),
    StandardForm.value_mulRightCornerGL, standardFormValue_eq_value κ hrel hconj s]

end ValueFunction

end Ideal

/-! ## Existence of standard forms -/

namespace TauCeti

variable {n : ℕ} [NeZero n] {I : Ideal A}

/-- **Existence of standard forms** (Bass–Milnor–Serre Lemma 8.9): if `A` has stable range at most
`n` and every vector of `Um(A, I)` of length `n` is the first column of a matrix of `GL_n(A, I)`,
then every matrix of `GL_{n+1}(A, I)` has a standard form at level `I`. -/
theorem HasStableRangeLE.nonempty_standardForm (hA : HasStableRangeLE A n)
    (htrans : ∀ v ∈ I.relUnimodular (0 : Fin n),
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker,
        (a : Matrix (Fin n) (Fin n) A) *ᵥ Pi.single 0 1 = v)
    {g : GL (Fin (n + 1)) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker) :
    Nonempty (I.StandardForm g) := by
  -- shorten the first column `v` of `g` to `w`, then carry `e₀` to `w` by `a`
  have hv : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) *ᵥ Pi.single 0 1 ∈ I.relUnimodular 0 := by
    simpa only [Units.smul_def, smul_eq_mulVec] using Ideal.smul_mem_relUnimodular
      (MonoidHom.mem_ker.1 hg) (Ideal.single_mem_relUnimodular (i₀ := (0 : Fin (n + 1))))
  obtain ⟨c, hcI, hc⟩ := hA.exists_add_mul_mem_relUnimodular le_rfl hv
  obtain ⟨a, ha, hac⟩ := htrans _ hc
  obtain ⟨t, ht⟩ : ∃ t, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Fin.last n) 0 = t := ⟨_, rfl⟩
  have htI : t ∈ I := by
    simpa [ht, Pi.single_eq_of_ne (Fin.last_pos'.ne' : Fin.last n ≠ 0)] using
      (Ideal.mem_relUnimodular_iff.1 hv).2 (Fin.last n)
  -- `M = L(a, -c) e_{n,0}(t)` has the same first column as `g`
  have hcol (i : Fin (n + 1)) :
      ((leftCornerGL (a : GL (Fin n) A) (-c) * transvectionUnit Fin.last_pos'.ne' t :
        GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i 0 =
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i 0 := by
    induction i using Fin.lastCases with
    | last =>
      rw [ht, Units.val_mul, coe_leftCornerGL_mul_apply_last]
      simp
    | cast k =>
      have hk : (a : Matrix (Fin n) (Fin n) A) k 0 =
          (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) k.castSucc 0 + t * c k := by
        simpa [ht] using congrFun hac k
      rw [coe_leftCornerGL_mul_transvectionUnit_castSucc_zero, hk, Pi.neg_apply]
      ring
  -- so `M⁻¹ g = R(b, p)`, and `R(b, p)` is congruent to the identity
  obtain ⟨b, p, hbp⟩ := exists_rightCornerGL_eq_inv_mul hcol
  have hR : rightCornerGL b p ∈
      (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker := by
    rw [hbp]
    exact mul_mem (inv_mem (leftCornerGL_mul_transvectionUnit_mem_ker ha
      (fun i ↦ I.neg_mem (hcI i)) htI)) hg
  obtain ⟨hb, hp⟩ := (unitsMap_mapMatrix_rightCornerGL_eq_one_iff (Ideal.Quotient.mk I) b p).1
    (MonoidHom.mem_ker.1 hR)
  exact ⟨⟨⟨a, ha⟩, -c, t, ⟨b, MonoidHom.mem_ker.2 hb⟩, p, fun i ↦ I.neg_mem (hcI i), htI,
    fun j ↦ Ideal.Quotient.eq_zero_iff_mem.1 (hp j), by
      change leftCornerGL (a : GL (Fin n) A) (-c) * transvectionUnit _ t * rightCornerGL b p = g
      rw [hbp, mul_inv_cancel_left]⟩⟩

/-- **Existence of standard forms in rank three**: over a commutative ring of stable range at most
two, every matrix of `GL_3(A, I)` has a standard form at level `I`. The transitivity hypothesis of
`TauCeti.HasStableRangeLE.nonempty_standardForm` holds in rank two by Bézout completion. -/
theorem HasStableRangeLE.nonempty_standardForm_fin_three (hA : HasStableRangeLE A 2)
    {g : GL (Fin 3) A} (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker) :
    Nonempty (I.StandardForm g) := by
  refine hA.nonempty_standardForm (fun v hv ↦ ?_) hg
  obtain ⟨γ, hγ, hγv⟩ := Ideal.exists_specialLinearGroup_mulVec_single_eq hv
  exact ⟨γ, (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).2
    (SpecialLinearGroup.mem_ker_map_quotientMk_iff.1 (MonoidHom.mem_ker.2 hγ)), hγv⟩

end TauCeti
