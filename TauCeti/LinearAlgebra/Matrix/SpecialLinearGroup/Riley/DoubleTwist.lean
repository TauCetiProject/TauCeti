/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.SpecificGroups.DoubleTwist
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.DoubleTwist
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Riley.Basic
import TauCeti.GroupTheory.PresentedGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Riley.NormalForm

/-!
# Riley's polynomial of the double twist knots

Let `DoubleTwistGroup k n = ⟨a, b | a w_k ^ n = w_k ^ n b⟩` be the group of the double twist knot
`J(k, 2n)`. For a unit `l` and an element `u` of a commutative ring `R`, the assignment
`a ↦ !![l, 1; 0, l⁻¹]`, `b ↦ !![l, 0; -u, l⁻¹]` extends to a homomorphism from this group to
`SL(2, R)` exactly when the Riley value of the word `w_k ^ (-n)` vanishes. That value is a
polynomial in `u` and `y = l ^ 2 + l⁻¹ ^ 2` with integer coefficients which do not depend on `R`.
We give it explicitly: with `S` the rescaled Chebyshev polynomials of the second kind, it is

`S_{n - 1}(z_k) q_k - S_{n - 2}(z_k)`,

where `z_k` is the trace of the image of `w_k` and `q_k` is the Riley value of `w_k⁻¹`, both of
them integral polynomials in `u` and `y`. Over an algebraically closed field, the zeros of this
polynomial account, up to conjugation, for all representations in `SL₂` in which `a` and `b` do not
commute.

## Main definitions

* `TauCeti.doubleTwistRileyTrace`, `TauCeti.doubleTwistRileyScalar`: the polynomials `z_k`, `q_k`.
* `TauCeti.doubleTwistRileyPolynomial`: Riley's polynomial of `J(k, 2n)`, in `ℤ[u, y]`.

## Main results

* `TauCeti.exists_lift_doubleTwist_iff`: Riley's criterion for `J(k, 2n)`.
* `TauCeti.rileyValue_doubleTwistWord_zpow_neg`: the Riley value of `w_k ^ (-n)` is the value of
  `TauCeti.doubleTwistRileyPolynomial k n` at `u` and `y`.
* `TauCeti.doubleTwistRileyPolynomial_add_one`: the three-term recursion in `n`.
* `TauCeti.exists_conj_rileyRep_of_doubleTwistGroup_hom`: over an algebraically closed field,
  every representation of `DoubleTwistGroup k n` in `SL₂` with `ρ(a)` and `ρ(b)` not commuting is
  conjugate to the one given by a zero of Riley's polynomial.

## References

* R. Riley, *Nonabelian representations of 2-bridge knot groups*, Quart. J. Math. Oxford Ser. (2)
  35 (1984), Theorem 1.
* M. L. Macasieb, K. L. Petersen, R. M. van Luijk, *On character varieties of two-bridge knot
  groups*, Proc. Lond. Math. Soc. (3) 103 (2011), Propositions 2.1, 2.2 and 3.7.
-/

public section

open Matrix Matrix.SpecialLinearGroup Polynomial
open scoped MatrixGroups

namespace TauCeti

open FreeGroup (of)

/-! ### Riley's polynomial -/

/-- The trace `z_k = 2 + Φ_{-k}(t) (Φ_{k + 1}(t) - Φ_{k - 1}(t)) (y - 2 - u)`, `t = 2 + u`, of the
image of the word `w_k` under Riley's pair, as a polynomial in `u = X 0` and
`y = l ^ 2 + l⁻¹ ^ 2 = X 1`. -/
noncomputable def doubleTwistRileyTrace (k : ℤ) : MvPolynomial (Fin 2) ℤ :=
  2 + aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (-k)) *
    (aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (k + 1)) -
      aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (k - 1))) *
        (MvPolynomial.X 1 - 2 - MvPolynomial.X 0)

/-- The Riley value `q_k = 1 - Φ_{-k}(t) Φ_{k - 1}(t) (y - 2 - u)`, `t = 2 + u`, of the word
`w_k⁻¹`, as a polynomial in `u = X 0` and `y = l ^ 2 + l⁻¹ ^ 2 = X 1`. -/
noncomputable def doubleTwistRileyScalar (k : ℤ) : MvPolynomial (Fin 2) ℤ :=
  1 - aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (-k)) *
    aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (k - 1)) *
      (MvPolynomial.X 1 - 2 - MvPolynomial.X 0)

/-- **Riley's polynomial** `S_{n - 1}(z_k) q_k - S_{n - 2}(z_k)` of the double twist knot
`J(k, 2n)`, as a polynomial in `u = X 0` and `y = l ^ 2 + l⁻¹ ^ 2 = X 1`. -/
noncomputable def doubleTwistRileyPolynomial (k n : ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (doubleTwistRileyTrace k) (Chebyshev.S ℤ (n - 1)) * doubleTwistRileyScalar k -
    aeval (doubleTwistRileyTrace k) (Chebyshev.S ℤ (n - 2))

/-- The defining formula of `TauCeti.doubleTwistRileyTrace`. -/
theorem doubleTwistRileyTrace_def (k : ℤ) :
    doubleTwistRileyTrace k =
      2 + aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (-k)) *
        (aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (k + 1)) -
          aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (k - 1))) *
            (MvPolynomial.X 1 - 2 - MvPolynomial.X 0) :=
  (rfl)

/-- The defining formula of `TauCeti.doubleTwistRileyScalar`. -/
theorem doubleTwistRileyScalar_def (k : ℤ) :
    doubleTwistRileyScalar k =
      1 - aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (-k)) *
        aeval (2 + MvPolynomial.X 0) (doubleTwistPhi ℤ (k - 1)) *
          (MvPolynomial.X 1 - 2 - MvPolynomial.X 0) :=
  (rfl)

/-- The defining formula of `TauCeti.doubleTwistRileyPolynomial`. -/
theorem doubleTwistRileyPolynomial_def (k n : ℤ) :
    doubleTwistRileyPolynomial k n =
      aeval (doubleTwistRileyTrace k) (Chebyshev.S ℤ (n - 1)) * doubleTwistRileyScalar k -
        aeval (doubleTwistRileyTrace k) (Chebyshev.S ℤ (n - 2)) :=
  (rfl)

/-- Riley's polynomial for `n = 0` is `1`. -/
@[simp]
theorem doubleTwistRileyPolynomial_zero (k : ℤ) : doubleTwistRileyPolynomial k 0 = 1 := by
  simp [doubleTwistRileyPolynomial]

/-- Riley's polynomial for `n = 1` is `q_k`. -/
@[simp]
theorem doubleTwistRileyPolynomial_one (k : ℤ) :
    doubleTwistRileyPolynomial k 1 = doubleTwistRileyScalar k := by
  simp [doubleTwistRileyPolynomial]

/-- The three-term recursion in `n` of Riley's polynomials of the knots `J(k, 2n)`. -/
theorem doubleTwistRileyPolynomial_add_one (k n : ℤ) :
    doubleTwistRileyPolynomial k (n + 1) =
      doubleTwistRileyTrace k * doubleTwistRileyPolynomial k n -
        doubleTwistRileyPolynomial k (n - 1) := by
  have h₁ := congrArg (aeval (doubleTwistRileyTrace k)) (Chebyshev.S_eq ℤ n)
  have h₂ := congrArg (aeval (doubleTwistRileyTrace k)) (Chebyshev.S_eq ℤ (n - 1))
  rw [show n - 1 - 1 = n - 2 by ring, show n - 1 - 2 = n - 3 by ring] at h₂
  simp only [map_sub, map_mul, aeval_X] at h₁ h₂
  simp only [doubleTwistRileyPolynomial, show n + 1 - 1 = n by ring,
    show n + 1 - 2 = n - 1 by ring, show n - 1 - 1 = n - 2 by ring, show n - 1 - 2 = n - 3 by ring]
  linear_combination doubleTwistRileyScalar k * h₁ - h₂

section

variable {A : Type*} [CommRing A] (x : Fin 2 → A)

/-- The value of `z_k` at `u = x 0` and `y = x 1` in a commutative ring. -/
theorem aeval_doubleTwistRileyTrace (k : ℤ) :
    MvPolynomial.aeval x (doubleTwistRileyTrace k) =
      2 + (doubleTwistPhi A (-k)).eval (2 + x 0) *
        ((doubleTwistPhi A (k + 1)).eval (2 + x 0) - (doubleTwistPhi A (k - 1)).eval (2 + x 0)) *
          (x 1 - 2 - x 0) := by
  simp only [doubleTwistRileyTrace, map_add, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X,
    ← aeval_algHom_apply]
  simp only [aeval_doubleTwistPhi]

/-- The value of `q_k` at `u = x 0` and `y = x 1` in a commutative ring. -/
theorem aeval_doubleTwistRileyScalar (k : ℤ) :
    MvPolynomial.aeval x (doubleTwistRileyScalar k) =
      1 - (doubleTwistPhi A (-k)).eval (2 + x 0) * (doubleTwistPhi A (k - 1)).eval (2 + x 0) *
        (x 1 - 2 - x 0) := by
  simp only [doubleTwistRileyScalar, map_add, map_sub, map_mul, map_one, map_ofNat,
    MvPolynomial.aeval_X, ← aeval_algHom_apply]
  simp only [aeval_doubleTwistPhi]

/-- The value of Riley's polynomial at `u = x 0` and `y = x 1` in a commutative ring, in terms of
the values of `z_k` and `q_k`. -/
theorem aeval_doubleTwistRileyPolynomial (k n : ℤ) :
    MvPolynomial.aeval x (doubleTwistRileyPolynomial k n) =
      (Chebyshev.S A (n - 1)).eval (MvPolynomial.aeval x (doubleTwistRileyTrace k)) *
          MvPolynomial.aeval x (doubleTwistRileyScalar k) -
        (Chebyshev.S A (n - 2)).eval (MvPolynomial.aeval x (doubleTwistRileyTrace k)) := by
  simp only [doubleTwistRileyPolynomial, map_sub, map_mul, ← aeval_algHom_apply]
  simp only [Chebyshev.aeval_S]

end

/-! ### Riley's criterion -/

section

variable {R : Type*} [CommRing R] (l : Rˣ) (u : R)

/-- Riley's pair sends the word `w_k` to the double-twist element of its two matrices. -/
theorem rileyRep_doubleTwistWord (k : ℤ) :
    rileyRep l u (doubleTwistWord k) = doubleTwistElem (rileyB l u) (rileyA l) k := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k <;>
    simp only [doubleTwistWord_two_mul, doubleTwistWord_two_mul_add_one, doubleTwistElem_two_mul,
      doubleTwistElem_two_mul_add_one, _root_.map_mul, _root_.map_inv, map_zpow, rileyRep_of_zero,
      rileyRep_of_one]

/-- With `c = l + l⁻¹`, `c ^ 2 - 2 - (2 + u) = l ^ 2 + l⁻¹ ^ 2 - 2 - u`. -/
private theorem add_inv_sq_sub_two_sub :
    ((l : R) + ((l⁻¹ : Rˣ) : R)) ^ 2 - 2 - (2 + u) =
      ((l ^ 2 : Rˣ) : R) + ((l⁻¹ ^ 2 : Rˣ) : R) - 2 - u := by
  push_cast
  linear_combination 2 * l.mul_inv

/-- The trace of the image of `w_k` under Riley's pair is `TauCeti.doubleTwistRileyTrace k` at `u`
and `y = l ^ 2 + l⁻¹ ^ 2`. -/
theorem trace_rileyRep_doubleTwistWord (k : ℤ) :
    (rileyRep l u (doubleTwistWord k) : Matrix (Fin 2) (Fin 2) R).trace =
      MvPolynomial.aeval ![u, ((l ^ 2 : Rˣ) : R) + ((l⁻¹ ^ 2 : Rˣ) : R)]
        (doubleTwistRileyTrace k) := by
  rw [rileyRep_doubleTwistWord, trace_doubleTwistElem _ _ (trace_rileyB l u) (trace_rileyA l)
    (trace_rileyB_mul_inv_rileyA l u), add_inv_sq_sub_two_sub, aeval_doubleTwistRileyTrace]
  simp only [cons_val_zero, cons_val_one]

/-- **Riley's polynomial computes the Riley value**: the Riley value of `w_k ^ (-n)` is
`TauCeti.doubleTwistRileyPolynomial k n` at `u` and `y = l ^ 2 + l⁻¹ ^ 2`
(Macasieb–Petersen–van Luijk, Proposition 3.7). -/
theorem rileyValue_doubleTwistWord_zpow_neg (k n : ℤ) :
    rileyValue (doubleTwistWord k ^ (-n)) l u =
      MvPolynomial.aeval ![u, ((l ^ 2 : Rˣ) : R) + ((l⁻¹ ^ 2 : Rˣ) : R)]
        (doubleTwistRileyPolynomial k n) := by
  have h₁ := rileyA_mul_coe_rileyRep_inv_sub_coe_rileyRep_inv_mul_rileyB
    (revSwap_doubleTwistWord_zpow k (-n)) l u
  have h₂ := doubleTwistElem_zpow_mul_sub_mul _ _ (trace_rileyB l u) (trace_rileyA l)
    (trace_rileyB_mul_inv_rileyA l u) k n
  rw [← zpow_neg, neg_neg, map_zpow] at h₁
  rw [← rileyRep_doubleTwistWord, trace_rileyRep_doubleTwistWord, add_inv_sq_sub_two_sub] at h₂
  -- Compare the `(0, 1)` entries, where `A - B` is `1`.
  have h := congrFun (congrFun (h₁.symm.trans ((neg_sub _ _).symm.trans (congrArg Neg.neg h₂))) 0) 1
  rw [aeval_doubleTwistRileyPolynomial, aeval_doubleTwistRileyScalar]
  simpa using h

/-- The Riley value of `w_k ^ (-n)` is invariant under exchanging `l` and `l⁻¹`. -/
theorem rileyValue_doubleTwistWord_zpow_neg_units_inv (k n : ℤ) :
    rileyValue (doubleTwistWord k ^ (-n)) l⁻¹ u = rileyValue (doubleTwistWord k ^ (-n)) l u := by
  rw [rileyValue_doubleTwistWord_zpow_neg, rileyValue_doubleTwistWord_zpow_neg, inv_inv, add_comm]

/-- The Riley value of `w_k ^ (-n)` is invariant under `l ↦ -l`. -/
theorem rileyValue_doubleTwistWord_zpow_neg_units_neg (k n : ℤ) :
    rileyValue (doubleTwistWord k ^ (-n)) (-l) u = rileyValue (doubleTwistWord k ^ (-n)) l u := by
  rw [rileyValue_doubleTwistWord_zpow_neg, rileyValue_doubleTwistWord_zpow_neg, inv_neg, neg_sq,
    neg_sq]

/-- **Riley's criterion for `J(k, 2n)`**: over every commutative ring, Riley's assignment extends
to the group `⟨a, b | a w_k ^ n = w_k ^ n b⟩` exactly when the Riley value of `w_k ^ (-n)`
vanishes. By `TauCeti.rileyValue_doubleTwistWord_zpow_neg` this is one polynomial equation in `u`
and `l ^ 2 + l⁻¹ ^ 2`. -/
theorem exists_lift_doubleTwist_iff (k n : ℤ) :
    (∃ ρ : DoubleTwistGroup k n →* SL(2, R), ρ.comp (PresentedGroup.mk _) = rileyRep l u) ↔
      rileyValue (doubleTwistWord k ^ (-n)) l u = 0 := by
  rw [exists_doubleTwistGroup_hom_iff, ← rileyRep_mul_of_zero_eq_iff_rileyValue_eq_zero
    (revSwap_doubleTwistWord_zpow k (-n)), _root_.map_mul, _root_.map_mul, map_zpow, zpow_neg,
    inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]

end

/-- **Integrality of Riley's polynomial**: the Riley value of `w_k ^ (-n)` is a polynomial in `u`
and `l ^ 2 + l⁻¹ ^ 2` with integer coefficients, the same over every commutative ring. -/
theorem exists_mvPolynomial_rileyValue_doubleTwist (k n : ℤ) :
    ∃ P : MvPolynomial (Fin 2) ℤ, ∀ (R : Type*) [CommRing R] (l : Rˣ) (u : R),
      rileyValue (doubleTwistWord k ^ (-n)) l u =
        MvPolynomial.aeval ![u, ((l ^ 2 : Rˣ) : R) + ((l⁻¹ ^ 2 : Rˣ) : R)] P :=
  ⟨doubleTwistRileyPolynomial k n, fun _ _ l u => rileyValue_doubleTwistWord_zpow_neg l u k n⟩

/-- **Nonabelian representations of the group of `J(k, 2n)`.** Over an algebraically closed field,
a homomorphism `ρ` from `⟨a, b | a w_k ^ n = w_k ^ n b⟩` to `SL₂` for which `ρ(a)` and `ρ(b)` do
not commute is conjugate to the one given by Riley's pair at a zero of Riley's polynomial. -/
theorem exists_conj_rileyRep_of_doubleTwistGroup_hom {K : Type*} [Field K] [IsAlgClosed K]
    {k n : ℤ} (ρ : DoubleTwistGroup k n →* SL(2, K))
    (hρ : ¬Commute (ρ (PresentedGroup.of 0)) (ρ (PresentedGroup.of 1))) :
    ∃ (l : Kˣ) (u : K) (g : SL(2, K)),
      MvPolynomial.aeval ![u, ((l ^ 2 : Kˣ) : K) + ((l⁻¹ ^ 2 : Kˣ) : K)]
          (doubleTwistRileyPolynomial k n) = 0 ∧
        (MulAut.conj g).toMonoidHom.comp (rileyRep l u) = ρ.comp (PresentedGroup.mk _) := by
  obtain ⟨l, u, g, ha, hb⟩ :=
    exists_conj_rileyA_rileyB (isConj_of_zero_of_one_doubleTwistGroup k n) ρ hρ
  have h : (MulAut.conj g).toMonoidHom.comp (rileyRep l u) = ρ.comp (PresentedGroup.mk _) :=
    FreeGroup.ext_hom _ _ (Fin.forall_fin_two.2
      ⟨by simpa [PresentedGroup.of_eq_mk_of] using ha,
        by simpa [PresentedGroup.of_eq_mk_of] using hb⟩)
  refine ⟨l, u, g, ?_, h⟩
  rw [← rileyValue_doubleTwistWord_zpow_neg, ← exists_lift_doubleTwist_iff]
  refine ⟨(MulAut.conj g⁻¹).toMonoidHom.comp ρ, ?_⟩
  rw [MonoidHom.comp_assoc, ← h]
  ext1 i
  simp [mul_assoc]

end TauCeti
