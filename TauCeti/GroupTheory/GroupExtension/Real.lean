/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cyclic
public import TauCeti.FieldTheory.Galois.Complex
import TauCeti.GroupTheory.GroupExtension.LiftSquare
import TauCeti.Analysis.RCLike.Sqrt

/-!
# The square of a lift of complex conjugation

In a nonsplit extension by the complex units with the conjugation action,
every lift of complex conjugation squares to a negative real scalar.
A positive square would give an involutive lift after division by its real square root.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §10.5, p. 47.
-/

public section

open scoped ComplexConjugate
open TauCeti

namespace GroupExtension

variable {N E : Type*} [Group N] [Group E]

/-- For an extension with kernel identified with the complex units, suppose that a lift
of complex conjugation acts on the kernel by conjugating coefficients. In a nonsplit
extension the square of this lift corresponds to a negative real number. -/
theorem exists_neg_real_sq_of_isEmpty_splitting
    (S : GroupExtension N E (ℂ ≃ₐ[ℝ] ℂ)) (χ : N ≃* ℂˣ)
    {e : E} (he : S.rightHom e = Complex.conjAe)
    (hχ : ∀ a, (χ (S.conjAct e a) : ℂ) = conj (χ a : ℂ))
    (hns : IsEmpty S.Splitting) :
    ∃ d : N, S.inl d = e ^ 2 ∧ ∃ r : ℝ, r < 0 ∧ (χ d : ℂ) = r := by
  have ho := Algebra.IsQuadraticExtension.orderOf_algEquiv_eq_two ℝ ℂ conjAe_ne_one
  obtain ⟨d, hd⟩ := S.sq_mem_range_inl (X := e) (by rw [he, ← ho, pow_orderOf_eq_one])
  have hfix : S.conjAct e d = d := by
    apply S.inl_injective
    rw [S.inl_conjAct_comm, hd, (Commute.self_pow e 2).mul_inv_cancel]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp ((hχ d).symm.trans (by rw [hfix]))
  refine ⟨d, hd, r, ?_, hr⟩
  by_contra! h
  have h0 : r ≠ 0 := fun hz ↦ (χ d).ne_zero (by rw [hr, hz, Complex.ofReal_zero])
  have hp := lt_of_le_of_ne h h0.symm
  obtain ⟨a, ha⟩ := χ.surjective (RCLike.ofRealSqrtUnit ℂ hp)
  have hc : S.conjAct e a = a := by
    apply χ.injective
    apply Units.ext
    rw [hχ, ha, ← Complex.star_def, ← Units.coe_star, RCLike.star_ofRealSqrtUnit]
  have hsquare : a ^ 2 = d := by
    apply χ.injective
    apply Units.ext
    rw [map_pow, Units.val_pow_eq_pow_val, ha, pow_two, RCLike.ofRealSqrtUnit_mul_self,
      RCLike.ofReal_eq_complex_ofReal, hr]
  have heq : S.inl a ^ 2 = e ^ 2 := by rw [← map_pow, hsquare, hd]
  have hec : Commute e (S.inl a) := by
    rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← S.inl_conjAct_comm, hc]
  obtain ⟨s⟩ := (S.nonempty_splitting_iff_exists_lift_pow_eq_one zpowers_conjAe_eq_top).mpr
    ⟨e * (S.inl a)⁻¹, by simp [he],
      by rw [ho, hec.inv_right.mul_pow, inv_pow, heq, mul_inv_cancel]⟩
  exact hns.false s

end GroupExtension

