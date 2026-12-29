/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cyclic
public import TauCeti.FieldTheory.Galois.Complex
import Mathlib.Analysis.Real.Sqrt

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
  have ho : orderOf Complex.conjAe = 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers
      ((Subgroup.eq_top_iff' _).mp zpowers_conjAe_eq_top),
      IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]
  have hm : e ^ 2 ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, he, ← ho,
      pow_orderOf_eq_one]
  obtain ⟨d, hd⟩ := hm
  have hfix : S.conjAct e d = d := by
    apply S.inl_injective
    rw [S.inl_conjAct_comm, hd, ((Commute.refl e).pow_right 2).eq, mul_inv_cancel_right]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp ((hχ d).symm.trans (by rw [hfix]))
  refine ⟨d, hd, r, ?_, hr⟩
  by_contra! h
  have h0 : r ≠ 0 := fun hz ↦ (χ d).ne_zero (by rw [hr, hz, Complex.ofReal_zero])
  have hs : (↑(Real.sqrt r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne h h0.symm))
  obtain ⟨a, ha⟩ := χ.surjective (Units.mk0 _ hs)
  have hc : S.conjAct e a = a := by
    apply χ.injective
    apply Units.ext
    rw [hχ, ha, Units.val_mk0, Complex.conj_ofReal]
  have hsquare : a ^ 2 = d := by
    apply χ.injective
    apply Units.ext
    rw [map_pow, Units.val_pow_eq_pow_val, ha, Units.val_mk0, hr, ← Complex.ofReal_pow,
      Real.sq_sqrt h]
  have hec : Commute e (S.inl a) := by
    rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← S.inl_conjAct_comm, hc]
  obtain ⟨s⟩ := (S.nonempty_splitting_iff_exists_lift_pow_eq_one zpowers_conjAe_eq_top).mpr
    ⟨e * (S.inl a)⁻¹, by rw [map_mul, he, map_inv, S.rightHom_inl, inv_one, mul_one],
      by rw [ho, hec.inv_right.mul_pow, inv_pow, ← map_pow, hsquare, hd, mul_inv_cancel]⟩
  exact hns.false s

end GroupExtension
