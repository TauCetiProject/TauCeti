/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Residue field traces at inseparable finite places

For the finite place of an inseparable irreducible polynomial, the residue
extension is inseparable and its ordinary field trace vanishes.

## References

* J. Tate, *Residues of differentials on curves*, Ann. Sci. École Norm. Sup. (4) 1
  (1968), §3, Theorem 3 and its corollary.
-/

public section

open Polynomial

namespace TauCeti.Place

variable {k : Type*} [Field k]

/-- The residue field trace at the place of an inseparable irreducible polynomial is zero. -/
theorem trace_residueField_adicOfIrreducible_eq_zero
    {q : k[X]} (hq : Irreducible q) (hs : ¬ q.Separable) :
    Algebra.trace k (adicOfIrreducible hq).ResidueField = 0 := by
  let : Fact (Irreducible q) := ⟨hq⟩
  let e : AdjoinRoot q ≃ₐ[k] (adicOfIrreducible hq).ResidueField :=
    (Polynomial.quotientSpanAlgEquivAdjoinRoot q).symm.trans
      (adicOfIrreducibleResidueFieldEquiv hq)
  apply Algebra.trace_eq_zero_of_not_isSeparable
  intro h
  let := (AlgEquiv.Algebra.isSeparable_iff e).2 h
  have hr := Algebra.IsSeparable.isSeparable k (AdjoinRoot.root q)
  rw [IsSeparable, AdjoinRoot.minpoly_root hq.ne_zero] at hr
  exact hs (hr.of_dvd (dvd_mul_right _ _))

/-- At the place of an irreducible `X ^ p - C a` in characteristic `p`,
the residue field trace is zero. -/
theorem trace_residueField_adicOfIrreducible_X_pow_sub_C_eq_zero
    {p : ℕ} [CharP k p] {a : k}
    (hq : Irreducible (X ^ p - C a : k[X])) :
    Algebra.trace k (adicOfIrreducible hq).ResidueField = 0 := by
  refine trace_residueField_adicOfIrreducible_eq_zero hq ?_
  rw [separable_iff_derivative_ne_zero hq]
  simp [derivative_X_pow]

end TauCeti.Place
