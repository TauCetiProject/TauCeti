/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
public import TauCeti.RingTheory.MvPolynomial.Quotient.Truncated
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.RingTheory.MvPolynomial.FrobeniusTopCoefficient
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The determinant transfer in positive characteristic

Let `R` be a commutative ring and let `q` be a natural number. This file constructs a linear map
from the polynomials in the entries of an `n × n` matrix to square matrices over `R`. If `R` has
prime characteristic `p` and `q = p ^ r`, it turns the weight `det ^ (q - 1)` of a polynomial under
left multiplication into a similarity of matrices.

The matrix of a polynomial `F` describes the following operator on the polynomials modulo the `q`-th
powers of the matrix entries: multiply by `F`, move each column one step to the right, and take the
coefficient of the top monomial in the last column. The last step supplies the determinant weight,
by `MvPolynomial.coeff_linearSubst_eq_det_pow_mul`. For `0 < q` the operator of `det ^ (q - 1)`
fixes the monomial whose exponents are `q - 1` strictly above the diagonal and `0` elsewhere.

These properties are the linear-algebra input for the geometric reductivity of the general linear
group in characteristic `p`.

## Main definitions

* `TauCeti.MvPolynomial.detTransfer`: the linear map.

## Main results

* `TauCeti.MvPolynomial.detTransfer_apply`: the entries as coefficients.
* `TauCeti.MvPolynomial.detTransfer_det_pow_mulVec_single`: for `0 < q` the value at
  `det ^ (q - 1)` fixes the standard basis vector at `TauCeti.MvPolynomial.staircaseExponent`.
* `TauCeti.MvPolynomial.det_one_sub_detTransfer_det_pow`: for `0 < q`, the determinant of `1 - M`
  is zero, where `M` is the value at `det ^ (q - 1)`.
* `Matrix.mvPolynomialMulLeft_mem_ideal_span_range_X_pow`: in exponential characteristic `p`, the
  substitution of `g * X` for a rectangular matrix `g` maps the ideal of the `p ^ r`-th powers of
  the matrix entries into the corresponding ideal.
* `Matrix.GeneralLinearGroup.exists_detTransfer_mul_eq`: equivariance under left multiplication in
  prime characteristic `p`, for `q = p ^ r`.
* `TauCeti.MvPolynomial.detTransfer_map`: compatibility with homomorphisms of semirings.

## References

* E. Formanek and C. Procesi, *Mumford's conjecture for the general linear group*, Advances in
  Mathematics 19 (1976).
-/

public section

open Matrix Kronecker

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

section Transfer

variable {n : ℕ} {R : Type*}

section Semiring

variable [CommSemiring R] (q : ℕ)

/-- Move each column of the generic matrix one step to the right. The last column becomes a column
of new variables. -/
private noncomputable def shift :
    MvPolynomial (Fin n × Fin n) R →ₐ[R] MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  aeval fun a ↦ if h : a.2.val + 1 < n then C (X (a.1, ⟨a.2.val + 1, h⟩)) else X a.1

/-- The value of `shift` on a variable. -/
private theorem shift_X (a : Fin n × Fin n) :
    shift (X a : MvPolynomial (Fin n × Fin n) R) =
      if h : a.2.val + 1 < n then C (X (a.1, ⟨a.2.val + 1, h⟩)) else X a.1 :=
  aeval_X _ _

private theorem shift_C (x : R) : shift (C x : MvPolynomial (Fin n × Fin n) R) = C (C x) :=
  algHom_C _ _

private theorem shift_map {S : Type*} [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial (Fin n × Fin n) R) : shift (map f P) = map (map f) (shift P) := by
  have hf : (algebraMap S (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) S))).comp f =
      (map (map f)).comp
        (algebraMap R (MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R))) :=
    RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, MvPolynomial.algebraMap_apply, algebraMap_eq, map_C]
  rw [shift, shift, map_aeval_eq_aeval_map f (map (map f)) hf]
  congr 2
  refine _root_.funext fun a ↦ ?_
  split_ifs <;> simp

/-- Multiply by `F`, shift the columns, and take the top coefficient in the last column. -/
private noncomputable def transfer :
    MvPolynomial (Fin n × Fin n) R →ₗ[R]
      MvPolynomial (Fin n × Fin n) R →ₗ[R] MvPolynomial (Fin n × Fin n) R :=
  (LinearMap.mul R _).compr₂
    ((lcoeff (MvPolynomial (Fin n × Fin n) R)
      (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1)).restrictScalars R ∘ₗ shift.toLinearMap)

/-- The value of `transfer` on two polynomials. -/
private theorem transfer_apply (F P : MvPolynomial (Fin n × Fin n) R) :
    transfer q F P = (shift (F * P)).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1) :=
  (rfl)

/-- **The determinant transfer**: a linear map from the polynomials in the entries of an `n × n`
matrix to the square matrices on the monomials with all exponents less than `q`. For `0 < q` and its
value `M` at the determinant power `det ^ (q - 1)`, the determinant of `1 - M` is zero. In prime
characteristic `p` and for `q = p ^ r` it is equivariant up to the weight `det ^ (q - 1)`. -/
noncomputable def detTransfer :
    MvPolynomial (Fin n × Fin n) R →ₗ[R]
      Matrix (Fin n × Fin n → Fin q) (Fin n × Fin n → Fin q) R :=
  truncatedMatrix ∘ₗ transfer q

/-- `detTransfer q F` is the matrix of `transfer q F`. -/
private theorem detTransfer_eq (F : MvPolynomial (Fin n × Fin n) R) :
    detTransfer q F = truncatedMatrix (transfer q F) :=
  (rfl)

/-- The entry of `detTransfer q F` at `a` and `b`: multiply `F` by the monomial with exponents `b`,
replace the variables of each column by those of the next column, and those of the last column
by new variables, and take the coefficient of the monomial in the new variables with all exponents
`q - 1`. The entry is the coefficient of this polynomial at the exponents `a`. -/
theorem detTransfer_apply (F : MvPolynomial (Fin n × Fin n) R) (a b : Fin n × Fin n → Fin q) :
    detTransfer q F a b =
      ((aeval (fun c : Fin n × Fin n ↦
          if h : c.2.val + 1 < n then C (X (c.1, ⟨c.2.val + 1, h⟩)) else X c.1)
        (F * monomial (truncatedExponent _ q b) 1) :
          MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1)).coeff (truncatedExponent _ q a) := by
  rw [detTransfer_eq, truncatedMatrix_apply, transfer_apply, shift]

/-- The determinant transfer commutes with homomorphisms of semirings. -/
theorem detTransfer_map {S : Type*} [CommSemiring S] (F : MvPolynomial (Fin n × Fin n) R)
    (f : R →+* S) : detTransfer q (map f F) = (detTransfer q F).map f := by
  ext a b
  simp only [Matrix.map_apply, detTransfer_eq, truncatedMatrix_apply, transfer_apply]
  have h : map f F * monomial (truncatedExponent _ q b) 1 =
      map f (F * monomial (truncatedExponent _ q b) 1) := by simp
  rw [h, shift_map, coeff_map, coeff_map]

end Semiring

variable [CommRing R] {q : ℕ}

private theorem transfer_mem (hq : 0 < q) (F : MvPolynomial (Fin n × Fin n) R) :
    ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ q),
      transfer q F P ∈
        Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ q) := by
  intro P hP
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hP
  rw [map_sum]
  refine Ideal.sum_mem _ fun a _ ↦ ?_
  rw [transfer_apply, ← mul_assoc, mul_comm, map_mul, map_pow, shift_X]
  split_ifs with h
  · rw [← map_pow, coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)
  · rw [(mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mp
      (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a.1, rfl⟩)) _
      fun _ ↦ Nat.sub_lt hq one_pos]
    exact zero_mem _

private theorem shift_mulLeft (g : Matrix (Fin n) (Fin n) R)
    (P : MvPolynomial (Fin n × Fin n) R) :
    shift (mvPolynomialMulLeft g P) =
      linearSubst (g.map C) (map (mvPolynomialMulLeft g).toRingHom (shift P)) := by
  have key : (shift.toRingHom.comp (mvPolynomialMulLeft g).toRingHom :
        MvPolynomial (Fin n × Fin n) R →+* _) =
      (linearSubst (g.map C)).toRingHom.comp
        ((map (mvPolynomialMulLeft g).toRingHom).comp shift.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun ⟨i, j⟩ ↦ ?_
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe]
      rw [algHom_C (mvPolynomialMulLeft g), algebraMap_eq, shift_C, map_C, algHom_C]
      exact congrArg C (algHom_C (mvPolynomialMulLeft g) a).symm
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe]
      rw [mvPolynomialMulLeft_X, map_sum, shift_X]
      by_cases hj : j.val + 1 < n
      · simp only [dite_eq_left hj, map_C, algHom_C, MvPolynomial.algebraMap_apply,
          RingHom.coe_coe, mvPolynomialMulLeft_X, map_sum, map_mul, shift_X,
          Algebra.algebraMap_self_apply]
      · simp only [dite_eq_right hj, map_X, linearSubst_X, map_mul, shift_X, shift_C,
          Matrix.map_apply]
  exact DFunLike.congr_fun key P

private theorem transfer_mulLeft (p r : ℕ) [Fact p.Prime] [CharP R p]
    (g : Matrix (Fin n) (Fin n) R) (F P : MvPolynomial (Fin n × Fin n) R) :
    transfer (p ^ r) (mvPolynomialMulLeft g F) (mvPolynomialMulLeft g P) =
      C (g.det ^ (p ^ r - 1)) * mvPolynomialMulLeft g (transfer (p ^ r) F P) := by
  have hdet : (g.map C).det = (C g.det : MvPolynomial (Fin n × Fin n) R) :=
    (RingHom.map_det C g).symm
  simp only [transfer_apply]
  rw [← map_mul, shift_mulLeft, coeff_linearSubst_eq_det_pow_mul, coeff_map, hdet, map_pow,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

end Transfer

section Fixed

variable {n : ℕ} {R : Type*} [CommRing R] {q : ℕ}

/-- The staircase exponents: `q - 1` strictly above the diagonal and `0` elsewhere. They index the
basis vector that the transfer of `det ^ (q - 1)` fixes
(`TauCeti.MvPolynomial.detTransfer_det_pow_mulVec_single`). -/
def staircaseExponent (n : ℕ) (hq : 0 < q) (a : Fin n × Fin n) : Fin q :=
  if a.1 < a.2 then ⟨q - 1, Nat.sub_lt hq one_pos⟩ else ⟨0, hq⟩

/-- The value of the staircase exponents at a matrix entry. -/
@[simp]
theorem staircaseExponent_apply (hq : 0 < q) (a : Fin n × Fin n) :
    staircaseExponent n hq a = if a.1 < a.2 then ⟨q - 1, Nat.sub_lt hq one_pos⟩ else ⟨0, hq⟩ :=
  (rfl)

private theorem monomial_stair (hq : 0 < q) :
    (monomial (truncatedExponent _ _ (staircaseExponent n hq)) 1 : MvPolynomial (Fin n × Fin n) R) =
      ∏ j, ∏ i : Fin n, if i < j then X (i, j) ^ (q - 1) else 1 := by
  rw [← prod_X_pow_eq_monomial_truncatedExponent, Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i < j <;> simp [h]

private theorem diagonal_mul_stair (hq : 0 < q) :
    ((∏ i : Fin n, X (i, i)) ^ (q - 1) *
        monomial (truncatedExponent _ _ (staircaseExponent n hq)) 1 :
      MvPolynomial (Fin n × Fin n) R) =
      ∏ j, ∏ i : Fin n, if i ≤ j then X (i, j) ^ (q - 1) else 1 := by
  rw [monomial_stair, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_filter, ← Finset.prod_filter, Finset.filter_gt_eq_Iio, Finset.filter_ge_eq_Iic]
  exact Finset.mul_prod_Iio_eq_prod_Iic (f := fun i ↦ X (i, j) ^ (q - 1)) j

/-- The shift moves the staircase with its diagonal to the staircase, times the top monomial in the
new variables. -/
private theorem shift_diagonal_mul_stair (hq : 0 < q) :
    shift ((∏ i : Fin n, X (i, i)) ^ (q - 1) *
        monomial (truncatedExponent _ _ (staircaseExponent n hq)) 1 :
      MvPolynomial (Fin n × Fin n) R) =
      C (monomial (truncatedExponent _ _ (staircaseExponent n hq)) 1) *
        monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1) 1 := by
  have htop : (monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ q - 1) 1 :
      MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) =
      ∏ i, X i ^ (q - 1) :=
    (TauCeti.prod_X_pow_eq_monomial_equivFunOnFinite_symm _).symm.trans
      (Finset.prod_pow _ _ _).symm
  rw [diagonal_mul_stair, monomial_stair, htop]
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.prod_univ_castSucc, map_mul, Fin.prod_univ_succ (fun j : Fin (m + 1) ↦
      ∏ i, if i < j then (X (i, j) : MvPolynomial _ R) ^ (q - 1) else 1)]
    simp only [Fin.not_lt_zero, ite_false, Finset.prod_const_one, one_mul]
    congr 1
    · rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Fin.le_castSucc_iff]
      split
      · rw [map_pow, shift_X, C_pow]
        exact congrArg (· ^ (q - 1)) <| (dite_eq_left (Nat.succ_lt_succ j.isLt)).trans <|
          congrArg (fun a ↦ C (X (i, a))) (Fin.ext (Fin.val_succ j).symm)
      · simp
    · rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left (Fin.le_last _), map_pow, shift_X, dite_eq_right (by simp)]

/-- The determinant power and the power of the diagonal product agree on the staircase, modulo the
`q`-th powers of the entries. -/
private theorem det_sub_diagonal_mul_stair_mem (hq : 0 < q) :
    ((mvPolynomialX (Fin n) (Fin n) R).det ^ (q - 1) - (∏ i : Fin n, X (i, i)) ^ (q - 1)) *
      monomial (truncatedExponent _ _ (staircaseExponent n hq)) 1 ∈
        Ideal.span (Set.range fun i ↦ (X i : MvPolynomial (Fin n × Fin n) R) ^ q) := by
  obtain ⟨Q, hQ⟩ := sub_dvd_pow_sub_pow (mvPolynomialX (Fin n) (Fin n) R).det
    (∏ i : Fin n, X (i, i)) (q - 1)
  have hsum : (mvPolynomialX (Fin n) (Fin n) R).det - ∏ i : Fin n, X (i, i) =
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ((↑(π.sign : ℤ) : MvPolynomial (Fin n × Fin n) R) * ∏ j, X (π j, j)) := by
    rw [sub_eq_iff_eq_add, Matrix.det_apply', ← Finset.sum_erase_add _ _ (Finset.mem_univ 1)]
    simp
  rw [hQ, hsum, Finset.sum_mul, Finset.sum_mul]
  refine Ideal.sum_mem _ fun π hπ ↦ ?_
  obtain ⟨j, hj⟩ :=
    Equiv.Perm.exists_apply_lt_of_ne_one (Finset.ne_of_mem_erase hπ)
  refine Ideal.mem_of_dvd _ ?_ (Ideal.subset_span ⟨(π j, j), rfl⟩)
  beta_reduce
  rw [← mul_pow_sub_one hq.ne' (X (π j, j) : MvPolynomial (Fin n × Fin n) R)]
  refine mul_dvd_mul (Dvd.dvd.mul_right (Dvd.dvd.mul_left
    (Finset.dvd_prod_of_mem (fun j ↦ X (π j, j)) (Finset.mem_univ j)) _) _) ?_
  rw [X_pow_eq_monomial, monomial_dvd_monomial]
  refine ⟨Or.inr (Finsupp.single_le_iff.mpr ?_), dvd_rfl⟩
  simp [hj]

/-- The transfer of the determinant power fixes the staircase modulo `q`-th powers. -/
private theorem transfer_det_staircase (hq : 0 < q) (a : Fin n × Fin n → Fin q) :
    (transfer q ((mvPolynomialX (Fin n) (Fin n) R).det ^ (q - 1))
      (monomial (truncatedExponent _ _ (staircaseExponent n hq)) 1)).coeff
        (truncatedExponent _ _ a) =
      (monomial (truncatedExponent _ _ (staircaseExponent n hq)) (1 : R)).coeff
        (truncatedExponent _ _ a) := by
  have h := (mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mp
    (transfer_mem hq 1 _ (det_sub_diagonal_mul_stair_mem (n := n) (R := R) hq))
    (truncatedExponent _ _ a) fun i ↦ (truncatedExponent_apply _ a i).trans_lt (a i).isLt
  have he (F P : MvPolynomial (Fin n × Fin n) R) : transfer q 1 (F * P) = transfer q F P := by
    simp only [transfer_apply, one_mul]
  simp only [sub_mul, map_sub, AddMonoidAlgebra.coeff_sub, sub_apply, he] at h
  rw [sub_eq_zero.mp h, transfer_apply, shift_diagonal_mul_stair]
  simp only [coeff_C_mul, coeff_monomial, ↓reduceIte, mul_one]

/-- For `0 < q` the determinant transfer of the determinant power `det ^ (q - 1)` fixes the standard
basis vector at the staircase exponents. The high priority puts this rule before the general rule
`Matrix.mulVec_single`. -/
@[simp high]
theorem detTransfer_det_pow_mulVec_single (hq : 0 < q) :
    detTransfer q ((mvPolynomialX (Fin n) (Fin n) R).det ^ (q - 1)) *ᵥ
      Pi.single (staircaseExponent n hq) 1 = Pi.single (staircaseExponent n hq) 1 := by
  refine _root_.funext fun a ↦ ?_
  rw [mulVec_single_one, col_apply, detTransfer_eq, truncatedMatrix_apply,
    transfer_det_staircase hq a, coeff_monomial, Pi.single_apply]
  exact if_congr ⟨fun h ↦ (truncatedExponent _ _).injective h, fun h ↦ h ▸ rfl⟩ rfl rfl

/-- For `0 < q` let `M` be the determinant transfer of the determinant power `det ^ (q - 1)`. Then
the determinant of `1 - M` is zero, because `M` fixes a standard basis vector. -/
@[simp]
theorem det_one_sub_detTransfer_det_pow (hq : 0 < q) :
    (1 - detTransfer q ((mvPolynomialX (Fin n) (Fin n) R).det ^ (q - 1))).det = 0 := by
  refine det_eq_zero_of_column_eq_zero (staircaseExponent n hq) fun a ↦ ?_
  have h := congrFun (detTransfer_det_pow_mulVec_single (n := n) (R := R) hq) a
  rw [mulVec_single_one, col_apply, Pi.single_apply] at h
  rw [Matrix.sub_apply, h, Matrix.one_apply, sub_self]

end Fixed

section Equivariant

/-- In exponential characteristic `p`, the substitution of `g * X` for a rectangular matrix `g` maps
the ideal generated by the powers `X_a ^ p ^ r` of the entries of the generic `m' × n` matrix into
the corresponding ideal for the generic `m × n` matrix. -/
theorem _root_.Matrix.mvPolynomialMulLeft_mem_ideal_span_range_X_pow {R m m' n : Type*}
    [CommSemiring R] (p r : ℕ) [ExpChar R p] [Fintype m] (g : Matrix m' m R)
    {P : MvPolynomial (m' × n) R}
    (hP : P ∈ Ideal.span (Set.range fun a ↦ (X a : MvPolynomial (m' × n) R) ^ p ^ r)) :
    g.mvPolynomialMulLeft P ∈
      Ideal.span (Set.range fun a ↦ (X a : MvPolynomial (m × n) R) ^ p ^ r) :=
  algHom_mem_ideal_span_range_X_pow_of_forall_mem_span_range_X p r (fun a ↦ by
    rw [mvPolynomialMulLeft_X]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(i, a.2), rfl⟩)) hP

variable {n : ℕ} {R : Type*} [CommRing R] (p r : ℕ) [Fact p.Prime] [CharP R p]

private theorem truncatedMatrix_mulLeft_mul {g h : Matrix (Fin n) (Fin n) R} (hgh : g * h = 1) :
    truncatedMatrix (q := p ^ r) (mvPolynomialMulLeft (n := Fin n) h).toLinearMap *
      truncatedMatrix (mvPolynomialMulLeft (n := Fin n) g).toLinearMap = 1 := by
  have e : (mvPolynomialMulLeft (n := Fin n) h).toLinearMap ∘ₗ
      (mvPolynomialMulLeft (n := Fin n) g).toLinearMap = LinearMap.id := by
    rw [← AlgHom.comp_toLinearMap, ← mvPolynomialMulLeft_mul, hgh, mvPolynomialMulLeft_one,
      AlgHom.toLinearMap_id]
  rw [← truncatedMatrix_comp (L := (mvPolynomialMulLeft (n := Fin n) h).toLinearMap) fun _ hP ↦
    mvPolynomialMulLeft_mem_ideal_span_range_X_pow p r h hP, e, truncatedMatrix_id]

/-- **The determinant transfer is equivariant.** If left multiplication by an invertible matrix `g`
takes `F` to `det g ^ (p ^ r - 1)` times `H`, then the transfers of `F` and `H` are similar, by a
matrix that depends only on `g`. -/
theorem _root_.Matrix.GeneralLinearGroup.exists_detTransfer_mul_eq (g : GL (Fin n) R) :
    ∃ U : (Matrix (Fin n × Fin n → Fin (p ^ r)) (Fin n × Fin n → Fin (p ^ r)) R)ˣ,
      ∀ F H : MvPolynomial (Fin n × Fin n) R,
        g.val.mvPolynomialMulLeft F = C (g.val.det ^ (p ^ r - 1)) * H →
        detTransfer (p ^ r) H * U.val = U.val * detTransfer (p ^ r) F := by
  refine ⟨⟨truncatedMatrix (mvPolynomialMulLeft (n := Fin n) g.val).toLinearMap,
    truncatedMatrix (mvPolynomialMulLeft (n := Fin n) g.inv).toLinearMap,
    truncatedMatrix_mulLeft_mul p r g.inv_val, truncatedMatrix_mulLeft_mul p r g.val_inv⟩,
    fun F H he ↦ ?_⟩
  have hu : IsUnit (C (g.val.det ^ (p ^ r - 1)) : MvPolynomial (Fin n × Fin n) R) :=
    (((isUnit_iff_isUnit_det _).mp g.isUnit).pow _).map C
  simp only [detTransfer_eq]
  rw [← truncatedMatrix_comp (transfer_mem (pow_pos (Fact.out : p.Prime).pos r) H),
    ← truncatedMatrix_comp (L := (mvPolynomialMulLeft (n := Fin n) g.val).toLinearMap) fun _ hP ↦
      mvPolynomialMulLeft_mem_ideal_span_range_X_pow p r g.val hP]
  congr 1
  refine LinearMap.ext fun P ↦ hu.mul_left_cancel ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← transfer_mulLeft, he]
  simp only [← smul_eq_C_mul, map_smul, LinearMap.smul_apply]

end Equivariant

end TauCeti.MvPolynomial
