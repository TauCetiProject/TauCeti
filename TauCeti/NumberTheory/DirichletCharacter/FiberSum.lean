/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.IntegralDomain
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Dirichlet character sums on fibers of reduction

Summing a character over the reduced classes above a fixed class annihilates it unless it
factors through the smaller modulus. In the latter case the sum is the size of the fiber times
the character value at any lift of the fixed class.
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
    rw [hχ.eq_changeLevel, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd,
      ← ZMod.unitsMap_val h b, ← ZMod.unitsMap_val h u, (Finset.mem_filter.mp hb).2]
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

end DirichletCharacter
