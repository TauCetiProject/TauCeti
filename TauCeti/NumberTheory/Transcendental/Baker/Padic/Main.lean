/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm

import TauCeti.NumberTheory.Transcendental.Baker.Padic.Core
import TauCeti.NumberTheory.Transcendental.Baker.Padic.Parameters

/-!
# Baker's theorem over complete normed `ℚ_[p]`-algebra fields

This file proves Baker's theorem on linear forms in `p`-adic logarithms over any complete normed
`ℚ_[p]`-algebra field `L₀` (and in particular `ℂ_[p]` and `ℚ_[p]`) in the inhomogeneous form of
Baker (Chapter 2) and Brumer (1967):

* `TauCeti.PadicBaker.eq_zero_of_add_sum_mul_eq_zero`: if `ℓ i ∈ L₀` lie in the open
  disc of convergence `‖ℓ i‖ < p ^ (-1 / (p - 1))` of the `p`-adic exponential, have algebraic
  exponentials `NormedSpace.exp (ℓ i)`, and are linearly independent over `ℚ`, then any
  `ℚ`-algebraic relation `β₀ + ∑ i, β i * ℓ i = 0` forces `β₀ = 0` and `β i = 0` for all `i`.
* `TauCeti.PadicBaker.transcendental_add_sum_mul`: any linear combination `β₀ + ∑ i, β i * ℓ i`
  with algebraic coefficients, not all `β i` zero, is transcendental over `ℚ`.
* `TauCeti.PadicBaker.transcendental_exp_prime`: for every odd prime `p` and complete normed
  `ℚ_[p]`-algebra field `L₀` (including `ℂ_[p]` and `ℚ_[p]`), `NormedSpace.exp (p : L₀)` is
  transcendental over `ℚ`.

The norm condition `‖ℓ i‖ < p ^ (-1 / (p - 1))` is necessary because `NormedSpace.exp` vanishes
at non-disc points such as `1` (where `-1 + 1 * 1 = 0`), and for `p = 2` the point `2` lies on the
boundary of the convergence disc.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2.
* A. Brumer, *On the units of algebraic number fields*, Mathematika 14 (1967), 121–124.
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/Main.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit `65cdef5722`).
-/

public section

open Finset Module NumberField
open scoped Nat

namespace TauCeti.PadicBaker

private theorem rel_of_add_sum_mul_eq_zero {L₀ : Type*} [Field L₀] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ℓ β : ι → L₀} {β₀ : L₀} (hrel : β₀ + ∑ i, β i * ℓ i = 0) {i₀ : ι}
    (hi₀ : β i₀ ≠ 0) :
    ℓ i₀ = -β₀ / β i₀ + ∑ i : {i : ι // i ≠ i₀}, (-β i.val / β i₀) * ℓ i.val := by
  have hsplit : ∑ i : ι, β i * ℓ i =
      β i₀ * ℓ i₀ + ∑ i : {i : ι // i ≠ i₀}, β i.val * ℓ i.val := by
    rw [← (Equiv.optionSubtypeNe i₀).sum_comp (fun i ↦ β i * ℓ i), Fintype.sum_option]
    simp
  rw [hsplit] at hrel
  have hmul : β i₀ * ℓ i₀ = -β₀ + ∑ i : {i : ι // i ≠ i₀}, (-β i.val) * ℓ i.val := by
    simp only [neg_mul, sum_neg_distrib]
    linear_combination hrel
  apply mul_left_cancel₀ hi₀
  rw [hmul, mul_add, mul_div_cancel₀ _ hi₀, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hi₀]

private theorem false_of_add_sum_mul_eq_zero_of_ne {p : ℕ} [Fact p.Prime] {L₀ : Type*}
    [NormedField L₀] [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {ι : Type*}
    [Fintype ι] {ℓ : ι → L₀} (hnorm : ∀ i, ‖ℓ i‖ < TauCeti.amiceRadius p 0)
    (hℓ : ∀ i, IsAlgebraic ℚ (NormedSpace.exp (ℓ i))) (hli : LinearIndependent ℚ ℓ)
    {β₀ : L₀} (hβ₀ : IsAlgebraic ℚ β₀) {β : ι → L₀} (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hrel : β₀ + ∑ i, β i * ℓ i = 0) {i₀ : ι} (hi₀ : β i₀ ≠ 0) : False := by
  classical
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L₀).injective
  have heq : ‹Algebra ℚ L₀› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [heq] at hℓ hli hβ₀ hβ
  let : Algebra ℚ L₀ := DivisionRing.toRatAlgebra
  let ι' := {i : ι // i ≠ i₀}
  let ℓ' : Option ι' → L₀ := ℓ ∘ Equiv.optionSubtypeNe i₀
  let β₀' : L₀ := -β₀ / β i₀
  let β' : ι' → L₀ := fun i ↦ -β i.val / β i₀
  have hli' : LinearIndependent ℚ ℓ' := hli.comp _ (Equiv.optionSubtypeNe i₀).injective
  have hrel' : ℓ' none = β₀' + ∑ i : ι', β' i * ℓ' (some i) := rel_of_add_sum_mul_eq_zero hrel hi₀
  let data : Option ι' ⊕ Option ι' → L₀ :=
    Sum.elim (fun o ↦ NormedSpace.exp (ℓ' o)) (fun o ↦ o.elim β₀' β')
  have hdata : ∀ s, IsAlgebraic ℚ (data s) := by
    rintro (o | (_ | i))
    · exact hℓ (Equiv.optionSubtypeNe i₀ o)
    · simpa [data, β₀', div_eq_mul_inv] using hβ₀.neg.mul (hβ i₀).inv
    · simpa [data, β', div_eq_mul_inv] using (hβ i.val).neg.mul (hβ i₀).inv
  obtain ⟨K, _, x', hx', δ, hδ1, G, hδG, hxint⟩ := exists_numberField_denominator data hdata
  let lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun o : Option ι' ↦ ‖ℓ' o‖
  let lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun o : Option ι' ↦ ‖ℓ' o‖
  have hlmin : 0 < lmin := (Finset.lt_inf'_iff _).mpr fun o _ ↦ norm_pos_iff.mpr (hli'.ne_zero o)
  have hlmax : lmax < TauCeti.amiceRadius p 0 :=
    (Finset.sup'_lt_iff _).mpr fun o _ ↦ hnorm (Equiv.optionSubtypeNe i₀ o)
  have hlmax_pos : 0 < lmax := hlmin.trans_le
    ((Finset.inf'_le _ (mem_univ none)).trans (Finset.le_sup' (fun o ↦ ‖ℓ' o‖) (mem_univ none)))
  let r₀ : ℝ := TauCeti.amiceRadius p 0 / lmax
  have hℓr₀ (o : Option ι') : ‖ℓ' o‖ * r₀ ≤ TauCeti.amiceRadius p 0 :=
    (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun o ↦ ‖ℓ' o‖) (mem_univ o))
      (div_pos (TauCeti.amiceRadius_pos 0) hlmax_pos).le).trans_eq (mul_div_cancel₀ _ hlmax_pos.ne')
  let B : ℝ := 1 + ‖β₀'‖ + ∑ i : ι', ‖β' i‖
  have hsum : 0 ≤ ∑ i : ι', ‖β' i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB : 1 ≤ B := by linarith [norm_nonneg β₀']
  have hβ₀B : ‖β₀'‖ ≤ B := by linarith
  have hβB (i : ι') : ‖β' i‖ ≤ B :=
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (β' j)) (mem_univ i)).trans
      (by linarith [norm_nonneg β₀'])
  obtain ⟨C, _, hCore⟩ := Baker.exists_siegelConstant_ne_add_sum_mul K
  obtain ⟨L, h, Kmax, S, R, hh, h1, h2, h3, h4⟩ := Baker.exists_extrapolation_parameters
    (Fintype.card ι') (Module.finrank ℚ K) p ((one_lt_div hlmax_pos).mpr hlmax) hlmin
  exact hCore K.val hli' (fun o ↦ hx' (Sum.inl o)) (fun i ↦ hx' (Sum.inr (some i)))
    (hx' (Sum.inr none)) (by omega) hδG (fun o ↦ hxint (Sum.inl o))
    (fun i ↦ hxint (Sum.inr (some i))) (hxint (Sum.inr none)) ((one_lt_div hlmax_pos).mpr hlmax)
    hB hℓr₀ hβ₀B hβB hlmin.le (fun o ↦ Finset.inf'_le _ (mem_univ o)) hh h1 h2 h3 h4 hrel'

/-- **Baker's theorem over complete normed `ℚ_[p]`-algebra fields** (Baker–Brumer): if
`ℓ i ∈ L₀` lie in the open exponential disc `‖ℓ i‖ < p ^ (-1 / (p - 1))`, have algebraic
exponentials `NormedSpace.exp (ℓ i)`, and are linearly independent over `ℚ`, then every linear
relation `β₀ + ∑ i, β i * ℓ i = 0` with algebraic coefficients `β₀, β i ∈ L₀` is trivial
(`β₀ = 0` and `β i = 0` for all `i`). -/
theorem eq_zero_of_add_sum_mul_eq_zero {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {ι : Type*} [Fintype ι]
    {ℓ : ι → L₀} (hnorm : ∀ i, ‖ℓ i‖ < TauCeti.amiceRadius p 0)
    (hℓ : ∀ i, IsAlgebraic ℚ (NormedSpace.exp (ℓ i))) (hli : LinearIndependent ℚ ℓ)
    {β₀ : L₀} (hβ₀ : IsAlgebraic ℚ β₀) {β : ι → L₀} (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hrel : β₀ + ∑ i, β i * ℓ i = 0) : β₀ = 0 ∧ ∀ i, β i = 0 := by
  classical
  by_cases hne : ∃ i₀ : ι, β i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hne
    exact False.elim (false_of_add_sum_mul_eq_zero_of_ne hnorm hℓ hli hβ₀ hβ hrel hi₀)
  · push Not at hne
    exact ⟨by simpa [hne] using hrel, hne⟩

/-- **Transcendence of linear forms in `p`-adic logarithms:** under the hypotheses on `ℓ` of
`TauCeti.PadicBaker.eq_zero_of_add_sum_mul_eq_zero`, if `β₀, β i ∈ L₀` are algebraic and at
least one `β i` is nonzero, then `β₀ + ∑ i, β i * ℓ i` is transcendental over `ℚ`. -/
theorem transcendental_add_sum_mul {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {ι : Type*} [Fintype ι]
    {ℓ : ι → L₀} (hnorm : ∀ i, ‖ℓ i‖ < TauCeti.amiceRadius p 0)
    (hℓ : ∀ i, IsAlgebraic ℚ (NormedSpace.exp (ℓ i))) (hli : LinearIndependent ℚ ℓ)
    {β₀ : L₀} (hβ₀ : IsAlgebraic ℚ β₀) {β : ι → L₀} (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hne : ∃ i, β i ≠ 0) :
    Transcendental ℚ (β₀ + ∑ i, β i * ℓ i) := by
  intro halg
  have hrel : (β₀ - (β₀ + ∑ i, β i * ℓ i)) + ∑ i, β i * ℓ i = 0 := by ring
  have h0 := (eq_zero_of_add_sum_mul_eq_zero hnorm hℓ hli (hβ₀.sub halg) hβ hrel).2
  obtain ⟨i, hi⟩ := hne
  exact hi (h0 i)

/-- **Transcendence of `exp p` in complete normed `ℚ_[p]`-algebra fields for odd primes:**
for every prime `p ≠ 2` and complete normed `ℚ_[p]`-algebra field `L₀` (and in particular
`ℂ_[p]` and `ℚ_[p]`), `NormedSpace.exp (p : L₀)` is transcendental over `ℚ`. -/
theorem transcendental_exp_prime {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] (hp : p ≠ 2) :
    Transcendental ℚ (NormedSpace.exp (p : L₀)) := by
  intro halg
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L₀).injective
  have hp0 : (p : L₀) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnorm : ‖(p : L₀)‖ < TauCeti.amiceRadius p 0 := by
    rw [TauCeti.norm_natCast_p]
    exact TauCeti.inv_lt_amiceRadius_zero_iff.mpr hp
  have htrans := transcendental_add_sum_mul (ι := Unit) (ℓ := fun _ ↦ (p : L₀))
    (fun _ ↦ hnorm) (fun _ ↦ halg) (linearIndependent_unique_iff.mpr hp0)
    (isAlgebraic_zero (R := ℚ)) (fun _ ↦ isAlgebraic_one) ⟨(), one_ne_zero⟩
  simp only [zero_add, Fintype.sum_unique, one_mul] at htrans
  exact htrans (isAlgebraic_natCast (p : ℕ))

end TauCeti.PadicBaker
