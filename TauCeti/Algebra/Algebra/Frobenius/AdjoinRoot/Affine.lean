/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.Basic
public import TauCeti.RingTheory.AdjoinRoot.Affine
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Trace under affine substitution

For a monic polynomial of degree `d`, the trace `AdjoinRoot.lastCoeff` pulls back along
`Polynomial.adjoinRootAffineChangeEquiv` to the original trace multiplied by `u^(d-1)`.
In particular, translations preserve this trace.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

/-- After affine substitution of slope `u` in a monic equation of degree `d`, the
last-coefficient trace of the image is `u^(d-1)` times the original trace. -/
@[simp] theorem lastCoeff_adjoinRootAffineChangeEquiv {p : R[X]} (u : Rˣ) (b : R)
    (hmon : (p.affineChange u b).Monic) (x : AdjoinRoot p) :
    lastCoeff hmon (p.adjoinRootAffineChangeEquiv u b x) =
      (u : R) ^ (p.natDegree - 1) * lastCoeff ((monic_affineChange_iff p u b).mp hmon) x := by
  have hp : p.Monic := (monic_affineChange_iff p u b).mp hmon
  nontriviality R
  obtain ⟨q, hq, rfl⟩ := exists_degree_lt_mk_eq hp x
  by_cases h0 : q = 0
  · simp [h0]
  have hlt := natDegree_lt_natDegree h0 hq
  have hdeg : q.natDegree ≤ p.natDegree - 1 := by omega
  have hlinear : (C (u : R) * X + C b).natDegree ≤ 1 := natDegree_linear_le
  have hcompdeg : (q.comp (C (u : R) * X + C b)).degree < (p.affineChange u b).degree := by
    rw [degree_affineChange]
    exact degree_lt_degree ((natDegree_comp_le_of_natDegree_le_one hlinear).trans_lt hlt)
  simp only [adjoinRootAffineChangeEquiv_mk, lastCoeff_mk,
    (modByMonic_eq_self_iff hp).mpr hq, (modByMonic_eq_self_iff hmon).mpr hcompdeg,
    natDegree_affineChange]
  simpa only [← taylor_coeff, taylor_zero, mul_zero, zero_add,
    coeff_taylor_eq_coeff_of_natDegree_le hdeg] using
    eval_hasseDeriv_comp_C_mul_X_add_C q (u : R) b 0 (p.natDegree - 1)

end AdjoinRoot
