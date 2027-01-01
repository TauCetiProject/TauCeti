/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic

/-!
# The complex roots of an irreducible real polynomial

The irreducible real polynomials have degree one or two, see
`Polynomial.irreducible_iff_natDegree_eq_one_or_natDegree_eq_two_and_forall_eval_ne_zero`. In terms
of complex roots, the monic ones are the polynomials `X - r` with a single real root, and the
quadratics `X² - 2 Re z · X + ‖z‖²` whose roots are the two conjugate nonreal numbers `z` and
`conj z`. This file states the resulting description of the root multisets.

## Main result

* `Polynomial.exists_monic_irreducible_aroots_eq_iff`: a multiset of complex numbers is the root
  multiset of a monic irreducible real polynomial exactly when it is a single real number or a
  pair of conjugate nonreal numbers.
-/

public section

open ComplexConjugate

namespace Polynomial

/-- The complex roots of a monic irreducible real polynomial are a single real number or a pair of
conjugate nonreal numbers, and every such multiset occurs. -/
theorem exists_monic_irreducible_aroots_eq_iff {s : Multiset ℂ} :
    (∃ p : ℝ[X], p.Monic ∧ Irreducible p ∧ p.aroots ℂ = s) ↔
      (∃ r : ℝ, s = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s = {z, conj z} := by
  constructor
  · rintro ⟨p, hpm, hp, rfl⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (degree_pos_of_irreducible hp).ne'
    by_cases him : z.im = 0
    · lift z to ℝ using him
      have hroot : IsRoot p z := by
        rwa [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
          FaithfulSMul.algebraMap_eq_zero_iff] at hz
      have h := (hp.dvd_iff.1 (dvd_iff_isRoot.2 hroot)).resolve_left (not_isUnit_X_sub_C z)
      rw [eq_of_monic_of_associated hpm (monic_X_sub_C z) h]
      exact .inl ⟨z, by simp [aroots_X_sub_C]⟩
    · have hdvd := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
      have hm : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).Monic := by monicity!
      have hu : ¬IsUnit (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) := fun hu ↦ by
        have h := aroots_quadratic_eq_conj_pair z
        rw [hm.eq_one_of_isUnit hu, aroots_one] at h
        exact Multiset.cons_ne_zero h.symm
      rw [eq_of_monic_of_associated hpm hm ((hp.dvd_iff.1 hdvd).resolve_left hu),
        aroots_quadratic_eq_conj_pair, Multiset.pair_comm]
      exact .inr ⟨z, him, rfl⟩
  · rintro (⟨r, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨X - C r, monic_X_sub_C r, irreducible_X_sub_C r, by simp [aroots_X_sub_C]⟩
    · have hm : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).Monic := by monicity!
      refine ⟨_, hm, ?_, (aroots_quadratic_eq_conj_pair z).trans (Multiset.pair_comm _ _)⟩
      have hQ : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) =
          C 1 * X ^ 2 + C (-(2 * z.re)) * X + C (‖z‖ ^ 2) := by
        simp [sub_eq_add_neg]
      rw [hQ, TauCeti.irreducible_quadratic_iff_discrim_neg one_ne_zero, discrim,
        Complex.sq_norm, Complex.normSq_apply]
      nlinarith [mul_self_pos.2 hz]

end Polynomial
