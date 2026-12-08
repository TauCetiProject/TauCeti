/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm

import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.NumberTheory.Transcendental.Baker.Padic.Core
import TauCeti.NumberTheory.Transcendental.Baker.Padic.Parameters

/-!
# Baker's theorem over complete normed `ℚ_[p]`-algebra fields

This file proves Baker's theorem on linear forms in `p`-adic logarithms over any complete normed
`ℚ_[p]`-algebra field `L₀` (and in particular `ℂ_[p]` and `ℚ_[p]`) in the inhomogeneous form of
Baker (Chapter 2), transposed to the `p`-adic setting of Brumer (1967):

* `TauCeti.PadicBaker.eq_zero_of_add_sum_mul_eq_zero`: if finitely many `ℓ i ∈ L₀` lie in the
  open disc of convergence `‖ℓ i‖ < p ^ (-1 / (p - 1))` of the `p`-adic exponential, have
  `ℚ`-algebraic exponentials `NormedSpace.exp (ℓ i)`, and are linearly independent over `ℚ`, then
  any linear relation `β₀ + ∑ i, β i * ℓ i = 0` with `ℚ`-algebraic coefficients forces `β₀ = 0`
  and `β i = 0` for all `i`.
* `TauCeti.PadicBaker.transcendental_add_sum_mul`: if finitely many `ℓ i ∈ L₀` (`[Fintype ι]`)
  satisfy the hypotheses on `ℓ` of `TauCeti.PadicBaker.eq_zero_of_add_sum_mul_eq_zero`, then any
  linear combination `β₀ + ∑ i, β i * ℓ i` with `ℚ`-algebraic coefficients, not all `β i` zero, is
  transcendental over `ℚ`.
* `TauCeti.PadicBaker.transcendental_exp_prime`: for every odd prime `p` and nontrivial Hausdorff
  topological `ℚ_[p]`-algebra ring `A` with continuous `ℚ_[p]`-scalar multiplication (without
  requiring a norm or completeness on `A`, and in particular `ℂ_[p]` and `ℚ_[p]`),
  `NormedSpace.exp (p : A)` is transcendental over `ℚ`.

The norm condition `‖ℓ i‖ < p ^ (-1 / (p - 1))` is necessary because `NormedSpace.exp` vanishes
at non-disc points such as `1` (where `-1 + 1 * 1 = 0`), and for `p = 2` the point `2` lies on the
boundary of the convergence disc.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2.
* A. Brumer, *On the units of algebraic number fields*, Mathematika 14 (1967), 121–124.
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/Main.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit
  `65cdef5722194f07709ab40ff46eede531f52f5d`, Apache 2.0), whose statements for
  `eq_zero_of_add_sum_mul_eq_zero` and `transcendental_add_sum_mul` this independent formalization
  follows (generalized to arbitrary complete normed `ℚ_[p]`-algebra fields;
  `TauCeti.PadicBaker.transcendental_exp_prime` is a direct specialization not present in that
  file).
-/

public section

open Finset Module NumberField
open scoped Nat

namespace TauCeti.PadicBaker

private theorem false_of_add_sum_mul_eq_zero_of_ne {p : ℕ} [Fact p.Prime] {L₀ : Type*}
    [NormedField L₀] [instQ : Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {ι : Type*}
    [Fintype ι] {ℓ : ι → L₀} (hnorm : ∀ i, ‖ℓ i‖ < TauCeti.amiceRadius p 0)
    (hℓ : ∀ i, IsAlgebraic ℚ (NormedSpace.exp (ℓ i))) (hli : LinearIndependent ℚ ℓ)
    {β₀ : L₀} (hβ₀ : IsAlgebraic ℚ β₀) {β : ι → L₀} (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hrel : β₀ + ∑ i, β i * ℓ i = 0) {i₀ : ι} (hi₀ : β i₀ ≠ 0) : False := by
  classical
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L₀).injective
  -- Align `Algebra ℚ L₀` with `DivisionRing.toRatAlgebra` for `exists_numberField_denominator`.
  obtain rfl := Subsingleton.elim instQ DivisionRing.toRatAlgebra
  let ι' := {i : ι // i ≠ i₀}
  let ℓ' : Option ι' → L₀ := ℓ ∘ Equiv.optionSubtypeNe i₀
  let β₀' : L₀ := -β₀ / β i₀
  let β' : ι' → L₀ := fun i ↦ -β i.val / β i₀
  have hli' : LinearIndependent ℚ ℓ' := hli.comp _ (Equiv.optionSubtypeNe i₀).injective
  have hrel' : ℓ' none = β₀' + ∑ i : ι', β' i * ℓ' (some i) := by
    simpa only [ι', ℓ', β₀', β', Function.comp_apply, Equiv.optionSubtypeNe_none,
      Equiv.optionSubtypeNe_some] using
      (Finset.eq_neg_div_add_sum_erase_of_add_sum_mul_eq_zero univ hrel (mem_univ i₀) hi₀).trans
        (congrArg _ (sum_subtype (univ.erase i₀) (fun _ ↦ by simp) fun i ↦ -β i / β i₀ * ℓ i))
  let data : Option ι' ⊕ Option ι' → L₀ :=
    Sum.elim (fun o ↦ NormedSpace.exp (ℓ' o)) (fun o ↦ o.elim β₀' β')
  have hdata : ∀ s, IsAlgebraic ℚ (data s)
    | Sum.inl o => hℓ (Equiv.optionSubtypeNe i₀ o)
    | Sum.inr none => by simpa [data, β₀', div_eq_mul_inv] using hβ₀.neg.mul (hβ i₀).inv
    | Sum.inr (some i) => by simpa [data, β', div_eq_mul_inv] using (hβ i.val).neg.mul (hβ i₀).inv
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
  have hβB (i : ι') : ‖β' i‖ ≤ B :=
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (β' j)) (mem_univ i)).trans
      (by linarith [norm_nonneg β₀'])
  obtain ⟨C, -, hCore⟩ := Baker.exists_one_le_forall_ne_add_sum_mul K
  have hr₀ : 1 < r₀ := (one_lt_div hlmax_pos).mpr hlmax
  obtain ⟨L, h, Kmax, S, R, hparams⟩ := Baker.exists_extrapolation_parameters
    (Fintype.card ι') (Module.finrank ℚ K) p B G C hr₀ hlmin
  exact hCore K.val (hli'.restrict_scalars' ℕ) (fun o ↦ hx' (Sum.inl o))
    (fun i ↦ hx' (Sum.inr (some i))) (hx' (Sum.inr none)) (by omega) hδG
    (fun o ↦ hxint (Sum.inl o)) (fun i ↦ hxint (Sum.inr (some i))) (hxint (Sum.inr none)) hr₀ hB
    hℓr₀ (by linarith) hβB hlmin.le (fun o ↦ Finset.inf'_le _ (mem_univ o)) hparams hrel'

/-- **Baker's theorem over complete normed `ℚ_[p]`-algebra fields** (Baker–Brumer): if finitely
many `ℓ i ∈ L₀` lie in the open exponential disc `‖ℓ i‖ < p ^ (-1 / (p - 1))`, have `ℚ`-algebraic
exponentials `NormedSpace.exp (ℓ i)`, and are linearly independent over `ℚ`, then every linear
relation `β₀ + ∑ i, β i * ℓ i = 0` with `ℚ`-algebraic coefficients `β₀, β i ∈ L₀` is trivial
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
`TauCeti.PadicBaker.eq_zero_of_add_sum_mul_eq_zero`, if `β₀, β i ∈ L₀` are `ℚ`-algebraic and at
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

/-- **Transcendence of `exp p` in nontrivial Hausdorff topological `ℚ_[p]`-algebra rings for odd
primes:** for every prime `p ≠ 2` and nontrivial Hausdorff topological `ℚ_[p]`-algebra ring `A`
with continuous `ℚ_[p]`-scalar multiplication (without requiring a norm or completeness on `A`,
and in particular `ℂ_[p]` and `ℚ_[p]`), `NormedSpace.exp (p : A)` is transcendental over `ℚ`. -/
theorem transcendental_exp_prime {p : ℕ} [Fact p.Prime] {A : Type*} [Ring A] [Nontrivial A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [Algebra ℚ A] [Algebra ℚ_[p] A]
    [ContinuousSMul ℚ_[p] A] (hp : p ≠ 2) :
    Transcendental ℚ (NormedSpace.exp (p : A)) := by
  have hnorm : ‖(p : ℚ_[p])‖ < TauCeti.amiceRadius p 0 := by
    rw [TauCeti.norm_natCast_p]
    exact TauCeti.inv_lt_amiceRadius_zero_iff.mpr hp
  have htrans_qp : Transcendental ℚ (NormedSpace.exp (p : ℚ_[p])) := by
    intro halg
    have htrans := transcendental_add_sum_mul (ι := Unit) (ℓ := fun _ ↦ (p : ℚ_[p]))
      (fun _ ↦ hnorm) (fun _ ↦ halg) (linearIndependent_unique_iff.mpr TauCeti.natCast_p_ne_zero)
      (isAlgebraic_zero (R := ℚ)) (fun _ ↦ isAlgebraic_one) ⟨(), one_ne_zero⟩
    simp only [zero_add, Fintype.sum_unique, one_mul] at htrans
    exact htrans (isAlgebraic_natCast (p : ℕ))
  have hexp : NormedSpace.exp (p : A) = algebraMap ℚ_[p] A (NormedSpace.exp (p : ℚ_[p])) := by
    simpa only [map_natCast] using (NormedSpace.map_exp_of_hasSum (algebraMap ℚ_[p] A)
      (continuous_algebraMap ℚ_[p] A) (TauCeti.expSeries_hasSum_exp_of_norm_lt hnorm)).symm
  -- `Algebra ℚ ℚ_[p]` and `Algebra ℚ A` both factor canonically through `RingHom`s out of `ℚ`.
  have : IsScalarTower ℚ ℚ_[p] A := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [hexp]
  exact (transcendental_algebraMap_iff (algebraMap ℚ_[p] A).injective).mpr htrans_qp

end TauCeti.PadicBaker
