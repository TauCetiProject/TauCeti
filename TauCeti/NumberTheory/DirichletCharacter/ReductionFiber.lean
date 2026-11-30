/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Data.Nat.Totient
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.FiniteAbelian.SubgroupAverage
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Dirichlet character sums over reduction fibers

Averaging over the unit lifts of a residue class projects a Dirichlet character onto the
characters that descend to the smaller modulus (`sum_unitsMap_fiber_div_totient`). Division by
the *fine* totient then leaves exactly division by the *coarse* totient in the surviving term.

For a character `η` of square one, the product `η * χ` descends to the smaller modulus exactly
when `χ` agrees with `η` on the kernel of `ZMod.unitsMap`
(`mul_factorsThrough_iff_eqOn_unitsMap_ker`). A sum of character values over the members of a
finite set of naturals in a unit class modulo `m` regroups over the unit classes modulo `N` above
that class, each weighted by how many members it contains; members that are nonunits modulo `N`
contribute zero (`sum_filter_natCast_eq_sum_unitsMap_fiber`).
-/

public section

namespace DirichletCharacter

/-- The product with a character of square one descends to the smaller modulus exactly when
both characters agree on the kernel of unit reduction. -/
theorem mul_factorsThrough_iff_eqOn_unitsMap_ker {R : Type*} [CommMonoidWithZero R]
    {m N : ℕ} [NeZero N] (χ : DirichletCharacter R N) {η : DirichletCharacter R N}
    (hη : η ^ 2 = 1) (hd : m ∣ N) :
    (η * χ).FactorsThrough m ↔
      Set.EqOn (fun u : (ZMod N)ˣ ↦ χ u) (fun u : (ZMod N)ˣ ↦ η u) (ZMod.unitsMap hd).ker := by
  rw [factorsThrough_iff_ker_unitsMap hd]
  have hsq (u : (ZMod N)ˣ) : η u * η u = 1 := by
    simpa only [pow_two, MulChar.mul_apply, MulChar.one_apply_coe] using
      congrArg (fun ψ : DirichletCharacter R N ↦ ψ u) hη
  constructor
  · intro h u hu
    have hu' := congrArg Units.val (h hu : (η * χ).toUnitHom u = 1)
    rw [MulChar.coe_toUnitHom, Units.val_one, MulChar.mul_apply] at hu'
    calc
      χ u = η u * (η u * χ u) := by rw [← mul_assoc, hsq, one_mul]
      _ = η u := by rw [hu', mul_one]
  · intro h u hu
    apply MonoidHom.mem_ker.mpr
    apply Units.val_eq_one.mp
    have he : χ u = η u := h hu
    rw [MulChar.coe_toUnitHom, MulChar.mul_apply, he, hsq]

open scoped Classical BigOperators in
/-- A Dirichlet character summed over the unit lifts of `a` vanishes unless it factors through
`m`. In the latter case every summand equals the descended value at `a`, and normalization by
the totient of `N` leaves the descended value divided by the totient of `m`. This is
`MonoidHom.expect_apply_mul_eq_ite` for the kernel of unit reduction. -/
theorem sum_unitsMap_fiber_div_totient {R : Type*} [Field R] [CharZero R]
    {m N : ℕ} [NeZero N] (χ : DirichletCharacter R N) (hd : m ∣ N) (a : (ZMod m)ˣ) :
    (∑ b ∈ Finset.univ.filter (fun b ↦ ZMod.unitsMap hd b = a), χ b) / (N.totient : R) =
      if h : χ.FactorsThrough m then h.χ₀ a / (m.totient : R) else 0 := by
  classical
  obtain ⟨b, hb⟩ := ZMod.unitsMap_surjective hd a
  let K := (ZMod.unitsMap hd).ker
  let ρ : (ZMod N)ˣ →* R := (Units.coeHom R).comp χ.toUnitHom
  have hcard : (Fintype.card K : R) * m.totient = N.totient := by
    exact_mod_cast Nat.card_eq_fintype_card (α := K) ▸ ZMod.card_ker_unitsMap_mul_totient hd
  have hK : (Fintype.card K : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- The fiber over `a` is the coset `b * K`.
  have hsum : (∑ u ∈ Finset.univ.filter (fun u ↦ ZMod.unitsMap hd u = a), χ u) =
      Fintype.card K * 𝔼 u : K, ρ (b * u) := by
    rw [Fintype.card_mul_expect, Finset.sum_subtype (p := fun u ↦ ZMod.unitsMap hd u = a) _
      (by simp)]
    exact Fintype.sum_equiv ((ZMod.unitsMap hd).subtypeFiberEquivKer hb) _ _ fun u ↦ by simp [ρ]
  have hiff : ρ.comp K.subtype = 1 ↔ χ.FactorsThrough m := by
    rw [factorsThrough_iff_ker_unitsMap hd]
    refine ⟨fun h u hu ↦ ?_, fun h ↦ MonoidHom.ext fun u ↦ ?_⟩
    · exact Units.val_eq_one.mp (by simpa [ρ] using DFunLike.congr_fun h ⟨u, hu⟩)
    · simpa [ρ] using congrArg Units.val (MonoidHom.mem_ker.mp (h u.property))
  rw [hsum, MonoidHom.expect_apply_mul_eq_ite, ← hcard]
  simp only [hiff]
  split_ifs with h
  · have hbval : ρ b = h.χ₀ a := by
      calc
        ρ b = (h.χ₀.changeLevel h.dvd) b := congrArg (fun η : DirichletCharacter R N ↦ η b)
          h.eq_changeLevel
        _ = h.χ₀ a := by rw [changeLevel_apply_unitsMap, hb]
    rw [hbval, mul_div_mul_left _ _ hK]
  · rw [mul_zero, zero_div]

open scoped Classical in
/-- Regroup a finite sum of Dirichlet character values in a reduced class modulo `m` by the
unit classes modulo `N`. Terms at nonunits of the fine modulus are zero. -/
theorem sum_filter_natCast_eq_sum_unitsMap_fiber {R : Type*} [CommSemiring R]
    {m N : ℕ} [NeZero N] (χ : DirichletCharacter R N) (hd : m ∣ N) (a : (ZMod m)ˣ)
    (T : Finset ℕ) :
    ∑ p ∈ T.filter (fun p : ℕ ↦ (p : ZMod m) = a), χ p =
      ∑ b ∈ Finset.univ.filter (fun b ↦ ZMod.unitsMap hd b = a),
        ((T.filter (fun p : ℕ ↦ (p : ZMod N) = b)).card : R) * χ b := by
  classical
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul, one_mul]
  simp_rw [Finset.sum_filter (s := T)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : IsUnit (p : ZMod N)
  · obtain ⟨b, hb⟩ := hp
    have hba : ZMod.unitsMap hd b = a ↔ (p : ZMod m) = a := by
      rw [Units.ext_iff, ZMod.unitsMap_val, hb, ZMod.cast_natCast hd]
    by_cases ha : (p : ZMod m) = a
    · rw [Finset.sum_eq_single_of_mem b (by simpa only [Finset.mem_filter, Finset.mem_univ,
        true_and, hba] using ha)]
      · simp [hb, ha]
      · intro c _ hc
        have hne : (p : ZMod N) ≠ c := fun h ↦ hc (Units.ext (h.symm.trans hb.symm))
        exact ite_eq_right hne
    · rw [ite_eq_right ha]
      symm
      refine Finset.sum_eq_zero fun c hc ↦ ite_eq_right fun h ↦ ?_
      have hcb : c = b := Units.ext (h.symm.trans hb.symm)
      exact ha (hba.mp (hcb ▸ (Finset.mem_filter.mp hc).2))
  · simp only [χ.map_nonunit hp, ite_self]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ ?_
    exact hp (h.symm ▸ b.isUnit)

end DirichletCharacter
