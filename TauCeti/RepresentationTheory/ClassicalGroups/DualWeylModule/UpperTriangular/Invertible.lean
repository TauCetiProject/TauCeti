/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Dual Weyl modules and invertible upper triangular matrices

A polynomial `f` in an `N × n` matrix of variables lies in the dual Weyl module of column degrees
`d` exactly when `f(Y * B) = (∏ i, B i i ^ d i) * f(Y)` for all matrices `Y` and all upper
triangular matrices `B` over all commutative algebras
(`TauCeti.DualWeylModule.mem_dualWeylModule_iff_forall_aeval_mul_of_isUpperTriangular`). This
file shows that far fewer tests suffice: one matrix `Y` over one commutative algebra `S`, provided
that evaluation at `Y` is injective on polynomials, and the *invertible* upper triangular matrices
`B` over the Laurent polynomials `S[T;T⁻¹]`
(`TauCeti.DualWeylModule.mem_dualWeylModule_of_forall_isUnit_det_aeval_mul`).

This is the form of the criterion met for functions on a group: there `Y` is the generic matrix
of `GLₙ` over its coordinate algebra, and only points of the group of invertible upper triangular
matrices are available.

The two families of tests used are the diagonal matrices `diag(1, …, T, …, 1)`, which read off the
column degrees through `MvPolynomial.coeff_aeval_single`, and the transvections `1 + T·e_{st}`
with `s < t`, which are the column operations of the definition.
-/

public section

open MvPolynomial Matrix
open scoped LaurentPolynomial

namespace TauCeti.DualWeylModule

variable {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S] {N n : ℕ} {d : Fin n → ℕ}
  {f : MvPolynomial (Fin N × Fin n) R}

/-- **Column degrees from scaling a column by `T`.** Let `Y` be an `N × n` matrix over a
commutative `R`-algebra `S` at which the evaluation of polynomials is injective. If multiplying
the column `t` of `Y` by the Laurent variable `T` multiplies the value of `f` by `T ^ k`, then
every monomial of `f` has degree `k` in the column `t`. -/
theorem sum_apply_eq_of_aeval_mul_diagonal_eq (Y : Matrix (Fin N) (Fin n) S)
    (hY : Function.Injective (aeval (R := R) fun p : Fin N × Fin n ↦ Y p.1 p.2)) {t : Fin n}
    {k : ℕ}
    (hf : aeval (fun p : Fin N × Fin n ↦ (Y.map LaurentPolynomial.C *
        diagonal fun i ↦ if i = t then (LaurentPolynomial.T 1 : S[T;T⁻¹]) else 1) p.1 p.2) f =
      LaurentPolynomial.T k * LaurentPolynomial.C (aeval (fun p : Fin N × Fin n ↦ Y p.1 p.2) f))
    {m : Fin N × Fin n →₀ ℕ} (hm : m ∈ f.support) : ∑ a, m (a, t) = k := by
  classical
  -- The coefficient of `T ^ j` of the left-hand side is the value at `Y` of the part of `f` of
  -- degree `j` in the column `t`.
  let w : Fin N × Fin n → ℤ := fun p ↦ if p.2 = t then 1 else 0
  have hleft : (fun p : Fin N × Fin n ↦ (Y.map LaurentPolynomial.C *
      diagonal fun i ↦ if i = t then (LaurentPolynomial.T 1 : S[T;T⁻¹]) else 1) p.1 p.2) =
      fun p ↦ AddMonoidAlgebra.single (w p) (Y p.1 p.2) := by
    funext p
    by_cases hp : p.2 = t <;> simp [w, hp, LaurentPolynomial.single_eq_C_mul_T]
  rw [hleft, mul_comm] at hf
  have hk := congrArg (fun P : S[T;T⁻¹] ↦ P.coeff (Finsupp.weight w m)) hf
  simp only [coeff_aeval_single, LaurentPolynomial.coeff_C_mul_T] at hk
  have hwm : Finsupp.weight w m = ((∑ a, m (a, t) : ℕ) : ℤ) := by
    simp [w, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type]
  by_contra hne
  rw [ite_eq_right (by rw [hwm]; exact_mod_cast fun h' : k = ∑ a, m (a, t) ↦ hne h'.symm),
    ← map_zero (aeval (R := R) fun p : Fin N × Fin n ↦ Y p.1 p.2)] at hk
  have hcoeff := congr($(hY hk).coeff m)
  rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hcoeff
  exact mem_support_iff.mp hm (hcoeff.trans (by simp))

/-- **Column operations from transvections over Laurent polynomials.** Let `Y` be an `N × n`
matrix over a commutative `R`-algebra `S` at which the evaluation of polynomials is injective. If
the value of `f` at `Y` does not change when `Y` is multiplied by the transvection `1 + T·e_{st}`
over the Laurent polynomials `S[T;T⁻¹]`, then the column operation `x ↦ x·(1 + T·e_{st})` fixes
`f`. -/
theorem columnOperation_eq_C_of_aeval_mul_transvection_eq (Y : Matrix (Fin N) (Fin n) S)
    (hY : Function.Injective (aeval (R := R) fun p : Fin N × Fin n ↦ Y p.1 p.2)) {s t : Fin n}
    (hf : aeval (fun p : Fin N × Fin n ↦ (Y.map LaurentPolynomial.C *
        transvection s t (LaurentPolynomial.T 1 : S[T;T⁻¹])) p.1 p.2) f =
      LaurentPolynomial.C (aeval (fun p : Fin N × Fin n ↦ Y p.1 p.2) f)) :
    columnOperation R s t f = Polynomial.C f := by
  classical
  -- Compare the two sides in `S[T;T⁻¹]`, where `R[x][T]` embeds by evaluating `x` at `Y`.
  let Ψ : Polynomial (MvPolynomial (Fin N × Fin n) R) →+* S[T;T⁻¹] :=
    (Polynomial.toLaurent (R := S)).comp
      (Polynomial.mapRingHom (aeval (R := R) fun p : Fin N × Fin n ↦ Y p.1 p.2).toRingHom)
  have hΨ : Function.Injective Ψ :=
    Polynomial.toLaurent_injective.comp (Polynomial.map_injective _ hY)
  have hcomp : Ψ.comp (columnOperation (N := N) R s t).toRingHom =
      (aeval (R := R) fun p : Fin N × Fin n ↦ (Y.map LaurentPolynomial.C *
        transvection s t (LaurentPolynomial.T 1 : S[T;T⁻¹])) p.1 p.2).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun p ↦ ?_
    · simp [Ψ, Polynomial.algebraMap_apply]
    · have hX : Ψ (columnOperation R s t (X p)) = LaurentPolynomial.C (Y p.1 p.2) +
          if p.2 = t then LaurentPolynomial.T 1 * LaurentPolynomial.C (Y p.1 s) else 0 := by
        by_cases hp : p.2 = t <;> simp [Ψ, hp, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have hB : (Y.map LaurentPolynomial.C *
          transvection s t (LaurentPolynomial.T 1 : S[T;T⁻¹])) p.1 p.2 =
          LaurentPolynomial.C (Y p.1 p.2) +
            if p.2 = t then LaurentPolynomial.T 1 * LaurentPolynomial.C (Y p.1 s) else 0 := by
        by_cases hp : p.2 = t
        · subst hp
          rw [ite_eq_left rfl, mul_comm (LaurentPolynomial.T 1)]
          simp [transvection, Matrix.mul_add, Matrix.mul_single_apply_same]
        · simp [transvection, Matrix.mul_add, Matrix.mul_single_apply_of_ne (hbj := hp), hp]
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hB]
        using hX
  refine hΨ ?_
  have hC : Ψ (Polynomial.C f) =
      LaurentPolynomial.C (aeval (fun p : Fin N × Fin n ↦ Y p.1 p.2) f) := by
    simp only [Ψ, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C, Polynomial.toLaurent_C]
    rfl
  rw [hC, ← hf]
  exact congr($hcomp f)

/-- **Invertible upper triangular matrices over Laurent polynomials detect dual Weyl modules.**
Let `Y` be an `N × n` matrix over a commutative `R`-algebra `S` at which the evaluation of
polynomials is injective. If `f(Y * B) = (∏ i, B i i ^ d i) * f(Y)` for every invertible upper
triangular matrix `B` over the Laurent polynomials `S[T;T⁻¹]`, then `f` lies in the dual Weyl
module of column degrees `d`. -/
theorem mem_dualWeylModule_of_forall_isUnit_det_aeval_mul (Y : Matrix (Fin N) (Fin n) S)
    (hY : Function.Injective (aeval (R := R) fun p : Fin N × Fin n ↦ Y p.1 p.2))
    (hf : ∀ B : Matrix (Fin n) (Fin n) S[T;T⁻¹], B.IsUpperTriangular → IsUnit B.det →
      aeval (fun p : Fin N × Fin n ↦ (Y.map LaurentPolynomial.C * B) p.1 p.2) f =
        (∏ i, B i i ^ d i) *
          LaurentPolynomial.C (aeval (fun p : Fin N × Fin n ↦ Y p.1 p.2) f)) :
    f ∈ dualWeylModule R N d := by
  classical
  rw [mem_dualWeylModule]
  refine ⟨fun m hm t ↦ ?_, fun s t hst ↦ ?_⟩
  · -- The diagonal matrix `diag(1, …, T, …, 1)` scales the column `t` by `T`.
    refine sum_apply_eq_of_aeval_mul_diagonal_eq Y hY ?_ hm
    rw [hf _ (blockTriangular_diagonal _) (by
      rw [det_diagonal, Finset.prod_ite_eq' Finset.univ t, ite_eq_left (Finset.mem_univ t)]
      exact LaurentPolynomial.isUnit_T 1)]
    simp [diagonal_apply_eq, ite_pow, LaurentPolynomial.T_pow]
  · -- The transvection `1 + T·e_{st}` has diagonal `1`.
    refine columnOperation_eq_C_of_aeval_mul_transvection_eq Y hY ?_
    rw [hf _ (blockTriangular_transvection hst.le _)
      (by rw [det_transvection_of_ne s t hst.ne]; exact isUnit_one),
      Finset.prod_eq_one fun i _ ↦ ?_, one_mul]
    have hi : ¬(s = i ∧ t = i) := fun hi ↦ hst.ne (hi.1.trans hi.2.symm)
    simp [transvection, hi]

end TauCeti.DualWeylModule
