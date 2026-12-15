/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Division
public import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Isomorphisms of cyclic modules over skew Laurent operators

Let `D` be the ring of skew Laurent operators over a division ring. For operators `P` and `Q`,
where `Q` has positive support width, an isomorphism of cyclic left modules `D ⧸ D P ≃ D ⧸ D Q`
yields a unit `u`, nonzero operators `A` and `B` with `A.supportWidth < Q.supportWidth`, a
relation `P * A = B * (u * Q)` and an isomorphism `D ⧸ D B ≃ D ⧸ D A`
(`SkewMonoidAlgebra.exists_mul_eq_and_supportWidth_lt`). Invariants that are additive on
products and unchanged by units can therefore be compared on isomorphic cyclic modules by
induction on the support width.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

variable {L : Type*} [DivisionRing L] [MulSemiringAction (Multiplicative ℤ) L]

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

-- Let `Q₁` be supported in `[0, n]` with leading coefficient one, nonzero constant coefficient
-- and positive support width. An isomorphism `D ⧸ D P₁ ≃ D ⧸ D Q₁` sends the class of `1` to the
-- class of a nonzero operator supported in `[0, n)`.
private theorem exists_window_rep_of_equiv_monic {n : ℕ} {P₁ Q₁ : D}
    (hQ₁_monic : Q₁.coeff (ofAdd (n : ℤ)) = 1)
    (hQ₁_win : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → Q₁.coeff (ofAdd i) = 0)
    (hQ₁₀ : Q₁.coeff (ofAdd 0) ≠ 0) (hQw_pos : 0 < Q₁.supportWidth)
    (e₁ : (D ⧸ Ideal.span {P₁}) ≃ₗ[D] (D ⧸ Ideal.span {Q₁})) :
    ∃ A : D, A ≠ 0 ∧ (∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → A.coeff (ofAdd i) = 0) ∧
      e₁ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
  obtain ⟨a₀, ha₀⟩ := Submodule.Quotient.mk_surjective _ (e₁ (Submodule.Quotient.mk 1))
  obtain ⟨q, A, hqA, hA⟩ :=
    exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hQ₁_monic hQ₁_win hQ₁₀.isUnit a₀
  have he1 : e₁ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
    rw [← ha₀, Submodule.Quotient.eq, hqA, add_sub_cancel_right]
    exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_singleton Q₁))
  refine ⟨A, fun hAz ↦ ?_, hA, he1⟩
  rw [hAz, Submodule.Quotient.mk_zero] at he1
  have hsub : Subsingleton (D ⧸ Ideal.span {P₁}) :=
    Submodule.Quotient.subsingleton_iff.mpr <| (Ideal.eq_top_iff_one _).mpr <|
      (Submodule.Quotient.mk_eq_zero _).mp (e₁.map_eq_zero_iff.mp he1)
  have hQw := (isUnit_iff_ne_zero_and_supportWidth_eq_zero.mp
    (Submodule.subsingleton_quotient_span_singleton_iff.mp e₁.symm.toEquiv.subsingleton)).2
  omega

/-- Let `P` and `Q` be skew Laurent operators with `Q` of positive support width. An isomorphism
`D ⧸ D P ≃ D ⧸ D Q` yields a unit `u` and nonzero operators `A` and `B` with
`A.supportWidth < Q.supportWidth`, `P * A = B * (u * Q)` and `D ⧸ D B ≃ D ⧸ D A`. -/
theorem exists_mul_eq_and_supportWidth_lt {P Q : D} (hQpos : 0 < Q.supportWidth)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    ∃ (u : Dˣ) (A B : D), A ≠ 0 ∧ B ≠ 0 ∧ A.supportWidth < Q.supportWidth ∧
      P * A = B * ((u : D) * Q) ∧
      Nonempty ((D ⧸ Ideal.span {B}) ≃ₗ[D] (D ⧸ Ideal.span {A})) := by
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp at hQpos
  have hP : P ≠ 0 := fun hP0 ↦ hQ (Submodule.eq_zero_of_quotient_span_zero_equiv (hP0 ▸ e))
  obtain ⟨u, hmonic, hwin, h₀⟩ := exists_unit_mul_monic hQ
  have hQw_pos : 0 < ((u : D) * Q).supportWidth := by
    rw [supportWidth_mul u.ne_zero hQ, supportWidth_eq_zero_of_isUnit u.isUnit, zero_add]
    exact hQpos
  let e₁ : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {(u : D) * Q}) :=
    e.trans (Submodule.quotEquivOfEq _ _ (Ideal.span_singleton_mul_left_unit u.isUnit Q).symm)
  obtain ⟨A, hA0, hA, he1⟩ := exists_window_rep_of_equiv_monic hmonic hwin h₀ hQw_pos e₁
  have hPA_mem : P * A ∈ Ideal.span {(u : D) * Q} := by
    have hmk := e₁.toLinearMap.apply_quotient_mk_eq_smul_apply_one P
    simp only [LinearEquiv.coe_toLinearMap] at hmk
    rw [← Submodule.Quotient.mk_eq_zero, ← smul_eq_mul P A, Submodule.Quotient.mk_smul, ← he1,
      ← hmk, (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton P)),
      map_zero]
  obtain ⟨B, hPQ⟩ := Ideal.mem_span_singleton'.mp hPA_mem
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hP hA0 (by rw [← hPQ, zero_mul])
  exact ⟨u, A, B, hA0, hB0, supportWidth_lt_of_window_zero hQpos hA, hPQ.symm,
    ⟨Submodule.quotientSpanEquivOfMulEq
      (IsRightCancelMulZero.mul_right_cancel_of_ne_zero (mul_ne_zero u.ne_zero hQ))
      hPQ.symm e₁ he1⟩⟩

end SkewMonoidAlgebra
