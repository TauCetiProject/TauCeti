/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.Basic
public import TauCeti.Algebra.Polynomial.Comp.Affine

/-!
# Affine substitution in polynomial quotient algebras

An affine coordinate change with unit slope identifies the quotients by the original and the
normalized transformed equations. For a monic equation of degree `d`, the last-coefficient
trace on the transformed quotient pulls back to the original trace multiplied by `u^(d-1)`.
In particular, translations preserve this trace.
-/

public section

noncomputable section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

/-- Substitute `u X + b` in the quotient by `p`. The two defining equations differ after
substitution by a constant unit, so they define the same ideal in the new coordinates. -/
def affineChangeEquiv (p : R[X]) (u : Rˣ) (b : R) :
    AdjoinRoot p ≃ₐ[R] AdjoinRoot (p.affineChange u b) := by
  letI := u.isUnit.invertible
  let e := algEquivCMulXAddC (u : R) b
  refine Ideal.quotientEquivAlg _ _ e ?_
  rw [Ideal.map_span, Set.image_singleton, affineChange_eq_C_mul_comp,
    Ideal.span_singleton_mul_left_unit
      (((u⁻¹).isUnit.pow p.natDegree).map C)]
  simp [e, ← comp_eq_aeval]

/-- Affine substitution acts on a polynomial representative by composition. -/
@[simp] theorem affineChangeEquiv_mk (p : R[X]) (u : Rˣ) (b : R) (q : R[X]) :
    affineChangeEquiv p u b (mk p q) =
      mk (p.affineChange u b) (q.comp (C (u : R) * X + C b)) := by
  unfold affineChangeEquiv mk
  -- The quotient lemma is stated using the quotient coercion.
  erw [Ideal.quotientEquivAlg_mk]

/-- The quotient coordinate maps to the affine expression in the new coordinate. -/
@[simp] theorem affineChangeEquiv_root (p : R[X]) (u : Rˣ) (b : R) :
    affineChangeEquiv p u b (root p) =
      (u : R) • root (p.affineChange u b) + algebraMap R _ b := by
  rw [← mk_X, affineChangeEquiv_mk, X_comp, map_add, ← smul_eq_C_mul, ← smul_mk, mk_X]
  rfl

/-- After affine substitution of slope `u` in a monic equation of degree `d`, the
last-coefficient trace of the image is `u^(d-1)` times the original trace. -/
theorem lastCoeff_affineChangeEquiv {p : R[X]} (hp : p.Monic) (u : Rˣ) (b : R)
    (x : AdjoinRoot p) :
    lastCoeff ((monic_affineChange_iff p u b).mpr hp) (affineChangeEquiv p u b x) =
      (u : R) ^ (p.natDegree - 1) * lastCoeff hp x := by
  nontriviality R
  let q := modByMonicHom hp x
  have hq : degree q < degree p := by
    induction x using AdjoinRoot.induction_on with
    | ih f => exact degree_modByMonic_lt f hp
  have hmk : mk p q = x := mk_leftInverse hp x
  have hmon : (p.affineChange u b).Monic := (monic_affineChange_iff p u b).mpr hp
  have hlinear : (C (u : R) * X + C b).natDegree = 1 := natDegree_linear u.ne_zero
  have hbound : (q.comp (C (u : R) * X + C b)).natDegree ≤ q.natDegree :=
    natDegree_comp_le.trans_eq (by rw [hlinear, mul_one])
  by_cases h0 : q = 0
  · rw [← hmk, h0]
    simp
  have hlt : q.natDegree < p.natDegree := by
    simpa only [degree_eq_natDegree h0, degree_eq_natDegree hp.ne_zero, Nat.cast_lt] using hq
  have hdeg : q.natDegree ≤ p.natDegree - 1 := by omega
  have hcompdeg : (q.comp (C (u : R) * X + C b)).degree <
      (p.affineChange u b).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_affineChange]
    exact degree_le_natDegree.trans_lt (by
      rw [Nat.cast_lt]
      omega)
  rw [← hmk, affineChangeEquiv_mk, lastCoeff_mk, lastCoeff_mk,
    (modByMonic_eq_self_iff hp).mpr hq, (modByMonic_eq_self_iff hmon).mpr hcompdeg,
    natDegree_affineChange]
  rcases hdeg.eq_or_lt with he | hl
  · have h := coeff_comp_degree_mul_degree (p := q) (q := C (u : R) * X + C b)
      (by simp [hlinear])
    rw [hlinear, mul_one, leadingCoeff_linear u.ne_zero] at h
    rw [← he, h, coeff_natDegree, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (hbound.trans_lt hl), coeff_eq_zero_of_natDegree_lt hl,
      mul_zero]

end AdjoinRoot
