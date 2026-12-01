/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.IntegralDomain
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Dirichlet character sums on fibers of reduction

Summing a character over the reduced classes above a fixed class annihilates it unless it
factors through the smaller modulus. In the latter case the sum is the size of the fiber times
the character value at any lift of the fixed class.

Consequently, summing a model `A - B * χ` against a character `ψ` that does not factor through
the smaller modulus cancels the constant term `A`, and the term in `B` survives only when
`ψ * χ` factors through it.
-/

public section

open Finset

namespace DirichletCharacter

open scoped Classical in
/-- A character sum over the reduced classes modulo `n` lying above one class modulo `m ∣ n`
vanishes unless the character factors through `m`. When it does, every summand is its value at
the given lift `u`. -/
theorem sum_filter_unitsMap_eq_ite {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} [NeZero n] (χ : DirichletCharacter R n) (h : m ∣ n) (u : (ZMod n)ˣ) :
    ∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u, χ (b : ZMod n) =
      if χ.FactorsThrough m then
        (#{b | ZMod.unitsMap h b = ZMod.unitsMap h u} : R) * χ (u : ZMod n) else 0 := by
  classical
  by_cases hχ : χ.FactorsThrough m
  · rw [ite_eq_left hχ]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [hχ.eq_changeLevel, changeLevel_apply_unitsMap, changeLevel_apply_unitsMap,
      (Finset.mem_filter.mp hb).2]
  · rw [ite_eq_right hχ]
    let ρ := (Units.coeHom R).comp (χ.toUnitHom.comp (ZMod.unitsMap h).ker.subtype)
    have hρ : ρ ≠ 1 := by
      intro he
      apply hχ
      refine (factorsThrough_iff_ker_unitsMap h).2 fun b hb ↦ ?_
      exact MonoidHom.mem_ker.mpr <| Units.ext (by
        simpa [ρ] using DFunLike.congr_fun he (⟨b, hb⟩ : (ZMod.unitsMap h).ker))
    let e := (ZMod.unitsMap h).subtypeFiberEquivKer (a := u) rfl
    rw [Finset.sum_subtype (p := fun b ↦ ZMod.unitsMap h b = ZMod.unitsMap h u) _ (by simp)]
    calc
      _ = ∑ k : (ZMod.unitsMap h).ker, χ (u : ZMod n) * ρ k := by
        symm
        refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
        simp [e, ρ, Units.val_mul, map_mul]
      _ = 0 := by rw [← Finset.mul_sum, sum_hom_units_eq_zero ρ hρ, mul_zero]

open scoped Classical in
/-- Sum the model `A - B * χ` against a character `ψ` that does not factor through `m` over the
reduced classes modulo `n` lying above one class modulo `m ∣ n`. The constant term cancels, and
the coefficient of `-B` is zero unless `ψ * χ` factors through `m`. -/
theorem sum_filter_unitsMap_mul_sub_mul_eq_ite {R : Type*} [CommRing R] [IsDomain R]
    {m n : ℕ} [NeZero n] (h : m ∣ n) {ψ : DirichletCharacter R n} (hψ : ¬ ψ.FactorsThrough m)
    (χ : DirichletCharacter R n) (u : (ZMod n)ˣ) (A B : R) :
    ∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u, ψ (b : ZMod n) * (A - B * χ b) =
      if (ψ * χ).FactorsThrough m then
        -B * ((#{b | ZMod.unitsMap h b = ZMod.unitsMap h u} : R) * (ψ * χ) u) else 0 := by
  classical
  have hzero := ψ.sum_filter_unitsMap_eq_ite h u
  rw [ite_eq_right hψ] at hzero
  have hsum := (ψ * χ).sum_filter_unitsMap_eq_ite h u
  calc
    _ = A * (∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u, ψ b) -
        B * (∑ b with ZMod.unitsMap h b = ZMod.unitsMap h u, (ψ * χ) b) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ ↦ by rw [MulChar.mul_apply]; ring
    _ = _ := by rw [hzero, mul_zero, zero_sub, hsum, mul_ite, mul_zero, neg_ite, neg_mul, neg_zero]

end DirichletCharacter
