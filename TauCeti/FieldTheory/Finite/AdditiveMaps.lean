/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Module.ZMod
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.PowNeOne

/-!
# Additive maps from a finite field

The Frobenius powers form a basis for additive maps into any extension field.
Consequently a scaling law on such a map cuts out exactly the coefficients on which
the two scalings agree. This detects the weights occurring in homomorphisms from
the unipotent radical of a rank-two Borel subgroup.
-/

public section

namespace AddMonoidHom

open TauCeti TauCeti.FiniteField

variable {F E : Type*} [Field F] [Field E] {p r : ℕ} [hp : Fact p.Prime]

/-- Unique linearized polynomial of degree less than the field order representing an
additive map, in coordinates given by an embedding into the coefficient field. -/
theorem existsUnique_sum_frobenius (f : F →+ E) (φ : F →+* E) (hF : Nat.card F = p ^ r) :
    ∃! c : Fin r → E, ∀ x, f x = ∑ s, c s * φ x ^ p ^ s.val := by
  have := finite_of_natCard_eq_pow hp.out.ne_zero hF
  have := charP_of_natCard_eq_prime_pow hF
  have := charP_of_injective_ringHom φ.injective p
  let := ZMod.algebra F p
  let := ZMod.algebra E p
  let g (s : Fin r) := (iterateFrobenius E p s.val).comp φ
  have hinj : Function.Injective (fun s ↦ (g s).toMonoidHom) := by
    suffices h : ∀ i j : Fin r, i < j → (g i).toMonoidHom ≠ (g j).toMonoidHom by
      exact fun i j e ↦ le_antisymm (not_lt.mp fun lt ↦ h j i lt e.symm)
        (not_lt.mp fun lt ↦ h i j lt e)
    intro i j hij he
    have hlt := Nat.pow_lt_pow_right hp.out.one_lt j.isLt
    have hpos := pow_pos hp.out.pos i.val
    have hij' := Nat.pow_lt_pow_right hp.out.one_lt (Fin.lt_def.mp hij)
    obtain ⟨x, _, hx⟩ := exists_ne_zero_pow_ne_pow
      hij' (F := F) (by omega)
    apply hx
    apply φ.injective
    simpa [g, iterateFrobenius_def] using DFunLike.congr_fun he x
  let v (s : Fin r) := (g s).toAddMonoidHom.toZModLinearMap p
  have hli : LinearIndependent E v := by
    apply LinearIndependent.of_comp (LinearMap.ltoFun (ZMod p) F E E)
    exact (linearIndependent_monoidHom F E).comp _ hinj
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli (by
    rw [Fintype.card_fin, Module.finrank_linearMap_self]
    exact Nat.pow_right_injective hp.out.one_lt
      (hF.symm.trans (FiniteField.pow_finrank_eq_natCard p F).symm))
  have he (c : Fin r → E) (x : F) :
      b.equivFun.symm c x = ∑ s, c s * φ x ^ p ^ s.val := by
    simp [Module.Basis.equivFun_symm_apply, b, coe_basisOfLinearIndependentOfCardEqFinrank',
      LinearMap.sum_apply, v, g, iterateFrobenius_def]
  refine ⟨b.equivFun (f.toZModLinearMap p), fun x ↦ by simp [← he], fun c hc ↦ ?_⟩
  apply b.equivFun.symm.injective
  ext x
  rw [he, LinearEquiv.symm_apply_apply, coe_toZModLinearMap, hc]

/-- Scaling the input by each `a t` scales the output by `χ t` precisely when each
Frobenius power occurring in the expansion has weight `χ`. -/
theorem map_mul_eq_mul_iff_frobenius (f : F →+ E) (φ : F →+* E) (hF : Nat.card F = p ^ r)
    {c : Fin r → E} (hc : ∀ x, f x = ∑ s, c s * φ x ^ p ^ s.val)
    {T : Type*} (a : T → F) (χ : T → E) :
    (∀ t x, f (a t * x) = χ t * f x) ↔ ∀ s, c s ≠ 0 → ∀ t, φ (a t) ^ p ^ s.val = χ t := by
  constructor
  · intro h s hs t
    have hu := (χ t • f).existsUnique_sum_frobenius φ hF
    have he : (fun i ↦ c i * φ (a t) ^ p ^ i.val) = fun i ↦ c i * χ t := by
      apply hu.unique
      · intro x
        rw [smul_apply, smul_eq_mul, ← h, hc, map_mul]
        simp only [mul_pow, mul_assoc]
      · intro x
        rw [smul_apply, smul_eq_mul, hc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl
    exact mul_left_cancel₀ hs (congrFun he s)
  · intro h t x
    rw [hc, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : c i = 0
    · simp [hi]
    rw [map_mul, mul_pow, h i hi t, mul_left_comm]

/-- When only the identity Frobenius can have the required weight, every equivariant
additive map is a scalar multiple of the chosen embedding. -/
theorem apply_eq_mul_of_frobenius_index_eq_zero (f : F →+ E) (φ : F →+* E)
    (hF : Nat.card F = p ^ r) {T : Type*} {a : T → F} {χ : T → E}
    (h : ∀ t x, f (a t * x) = χ t * f x)
    (hχ : ∀ s : Fin r, (∀ t, φ (a t) ^ p ^ s.val = χ t) → s.val = 0) (x : F) :
    f x = f 1 * φ x := by
  obtain ⟨c, hc, -⟩ := f.existsUnique_sum_frobenius φ hF
  have hw := (f.map_mul_eq_mul_iff_frobenius φ hF hc a χ).mp h
  rw [hc, hc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : c s = 0
  · simp [hs]
  simp [hχ s (hw s hs)]

end AddMonoidHom

namespace TauCeti.FiniteField

/-- A nonzero additive intertwiner exists exactly when one Frobenius power
intertwines the two families of scalars. -/
theorem exists_addMonoidHom_ne_zero_iff {F E T : Type*} [Field F] [Field E]
    {p r : ℕ} [Fact p.Prime] (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (a : T → F) (χ : T → E) :
    (∃ f : F →+ E, f ≠ 0 ∧ ∀ t x, f (a t * x) = χ t * f x) ↔
      ∃ s : Fin r, ∀ t, φ (a t) ^ p ^ s.val = χ t := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, hc, -⟩ := f.existsUnique_sum_frobenius φ hF
    obtain ⟨s, hs⟩ : ∃ s, c s ≠ 0 := by
      by_contra! hz
      exact hf (AddMonoidHom.ext fun x ↦ by simp [hc, hz])
    exact ⟨s, (f.map_mul_eq_mul_iff_frobenius φ hF hc a χ).mp h s hs⟩
  · rintro ⟨s, hs⟩
    have := charP_of_natCard_eq_prime_pow hF
    have := charP_of_injective_ringHom φ.injective p
    refine ⟨((iterateFrobenius E p s.val).comp φ).toAddMonoidHom, fun he ↦ ?_, fun t x ↦ ?_⟩
    · simpa using DFunLike.congr_fun he 1
    · simp [iterateFrobenius_def, mul_pow, hs]

end TauCeti.FiniteField
