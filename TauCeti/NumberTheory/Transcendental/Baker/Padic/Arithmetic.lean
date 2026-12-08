/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.House
public import TauCeti.NumberTheory.Padics.Exp.Disc
public import TauCeti.NumberTheory.Transcendental.Baker.Padic.AuxiliarySeries
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.NumberTheory.NumberField.SiegelsLemma
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Arithmetic of Baker's p-adic auxiliary function

In the p-adic proof of Baker's theorem for `k + 1` logarithms indexed by `Option ι`, where
`k = Fintype.card ι`, an auxiliary function
`∑_{(d, e)} P (d, e) z₀^d exp (e_none β₀ z₀) ∏_i exp ((e_i + e_none β_i) ℓ_i z_i)`
is restricted to the diagonal and studied through its derivative series
`TauCeti.Baker.diagonalAuxiliarySeries`. When the algebraic numbers `exp (ℓ o)`, `β i`, and
`β₀` come from elements `αK o`, `βK i`, and `βK₀` of a number field `K` under an embedding
`ι₀ : K →+* L₀`, the value at a natural number `l` of `diagonalAuxiliarySeries` as defined
(with no linear relation assumed between the logarithms) is
`(∏ i, ℓ (some i) ^ m i) * ι₀ (A_m(l))`, where `A_m(l) ∈ K` is `TauCeti.Baker.auxiliaryValue`.
Only when the linear relation `ℓ none = β₀ + ∑ i, β i * ℓ (some i)` holds does
`diagonalAuxiliarySeries` represent the mixed partial derivatives of the auxiliary function, via
`TauCeti.Baker.sum_nsmul_eq_mul_add_sum_mul`.

This file supplies the arithmetic of `A_m(l)` (Baker's Lemmas 2 and 3):

* `TauCeti.Baker.auxiliaryValue`: the `K`-linear map sending `P` to `A_m(l)`.
* `TauCeti.Baker.diagonalAuxiliarySeriesOfLinearForm`,
  `TauCeti.Baker.diagonalAuxiliarySeriesOfLinearForm_eq`,
  `TauCeti.Baker.diagonalAuxiliarySeriesOfLinearForm_zero`,
  `TauCeti.Baker.diagonalAuxiliarySeriesOfLinearForm_add`,
  `TauCeti.Baker.diagonalAuxiliarySeriesOfLinearForm_smul`,
  `TauCeti.Baker.diagonalAuxiliarySeriesOfLinearForm_zero_orders`,
  `TauCeti.Baker.diagonalAuxiliarySeriesOfLinearForm_zero_orders_eq_sum`, and
  `TauCeti.Baker.exists_iterate_derivative_diagonalAuxiliarySeriesOfLinearForm_eq_sum`: the
  specialized Baker diagonal auxiliary power series for a linear form `(ι₀, ℓ, β, β₀, m₀, m, P)`,
  its unfolding equation, linearity in `P`, reduction and grouped frequency-sum expansion at zero
  derivative orders, and iterated-derivative expansion under `ℓ none = β₀ + ∑ i, β i * ℓ (some i)`.
* `TauCeti.Baker.hasSum_coeff_diagonalAuxiliarySeriesOfLinearForm_of_ringHom` and
  `TauCeti.Baker.ofScalarsSum_diagonalAuxiliarySeriesOfLinearForm_natCast`: identification of the
  diagonal series evaluation at `l : ℕ` with `(∏ i, ℓ (some i) ^ m i) * ι₀ (A_m(l))`.
* `TauCeti.Baker.ofScalarsSum_iterate_derivative_diagonalAuxiliarySeriesOfLinearForm_eq_zero`:
  assuming `∀ o, ‖ℓ o‖ < amiceRadius p 0`, `ℓ none = β₀ + ∑ i, β i * ℓ (some i)`, and vanishing of
  `A_{m'}(l)` for all orders `(m₀', m')` with `m₀ ≤ m₀'`, `∀ i, m i ≤ m' i`, and
  `m₀' + ∑ i, m' i = m₀ + ∑ i, m i + j`, the `FormalMultilinearSeries.ofScalarsSum` evaluation of
  the `j`-th formal derivative of `diagonalAuxiliarySeriesOfLinearForm` at `(m₀, m)` vanishes at
  `l : ℕ`.
* `TauCeti.Baker.isIntegral_pow_mul_auxiliaryValue`,
  `TauCeti.Baker.house_pow_mul_auxiliaryValue_le`, and
  `TauCeti.Baker.house_pow_mul_auxiliaryValue_le_of_le` (Baker's Lemma 3): explicit denominator
  exponent `m₀ + ∑ i, m i + (k + 1) * L * l`, integrality when `P` is integral, and house bounds
  when `house (P t) ≤ H_P` and `1 ≤ l` (including the monotonic form for `1 ≤ L`,
  `m₀ + ∑ i, m i ≤ S'`, and `l ∈ Finset.Icc 1 R'`).
* `TauCeti.Baker.exists_auxiliaryCoefficients` (Baker's Lemma 2): Siegel's lemma over `𝓞 K`
  produces a nonzero integral coefficient family `P` of bounded house for which `A_m(l) = 0` on
  the initial grid `m o ≤ h ^ 2`, `1 ≤ l ≤ h`.
* `TauCeti.Baker.siegelEntryBound_abs`: sign invariance of `siegelEntryBound`.
* `TauCeti.Baker.IsExtrapolationParameters` and `TauCeti.Baker.IsExtrapolationParameters.one_le_L`:
  shared parameter predicate bundling the counting, initial, halving, extrapolation, and final
  inequalities between the parameter existence theorem and the core extrapolation contradiction,
  together with the derived lower bound `1 ≤ L`.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2,
  Lemmas 2 and 3.
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/Arithmetic.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit `65cdef5722`), which formalizes
  these results as `algSize_Aval`, `exists_aux_vanishing`, and `exists_siegel`.
-/

public section

open Finset Module NumberField Polynomial
open scoped Nat

namespace TauCeti.Baker

section Definition

variable {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι]

/-- The coefficient of `P (d, e)` in the algebraic value `A_m(l)` of Baker's p-adic auxiliary
series at coordinate derivative orders `(m₀, m)` and evaluation point `l`. -/
noncomputable def auxiliaryCoeff (αK : Option ι → K) (βK : ι → K) (βK₀ : K) {L : ℕ}
    (m₀ : ℕ) (m : ι → ℕ) (l : ℕ) (t : Fin (L + 1) × (Option ι → Fin (L + 1))) : K :=
  (∏ i : ι, ((t.2 (some i) : K) + (t.2 none : K) * βK i) ^ m i) *
    (expDerivFactor ((t.2 none : K) * βK₀) m₀ (X ^ (t.1 : ℕ))).eval (l : K) *
    ∏ o : Option ι, αK o ^ ((t.2 o : ℕ) * l)

/-- Unfolding `auxiliaryCoeff` into its product formula. -/
theorem auxiliaryCoeff_def (αK : Option ι → K) (βK : ι → K) (βK₀ : K) {L : ℕ}
    (m₀ : ℕ) (m : ι → ℕ) (l : ℕ) (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
    auxiliaryCoeff αK βK βK₀ m₀ m l t =
      (∏ i : ι, ((t.2 (some i) : K) + (t.2 none : K) * βK i) ^ m i) *
        (expDerivFactor ((t.2 none : K) * βK₀) m₀ (X ^ (t.1 : ℕ))).eval (l : K) *
        ∏ o : Option ι, αK o ^ ((t.2 o : ℕ) * l) :=
  (rfl)

/-- The algebraic value `A_m(l)` of Baker's p-adic auxiliary series, as a `K`-linear map in the
coefficient family `P`. -/
noncomputable def auxiliaryValue (αK : Option ι → K) (βK : ι → K) (βK₀ : K)
    (L : ℕ) (m₀ : ℕ) (m : ι → ℕ) (l : ℕ) :
    (Fin (L + 1) × (Option ι → Fin (L + 1)) → K) →ₗ[K] K := by
  classical
  exact Fintype.linearCombination K (auxiliaryCoeff αK βK βK₀ m₀ m l)

/-- Expanding `auxiliaryValue` as a sum over the grid `Fin (L + 1) × (Option ι → Fin (L + 1))`. -/
theorem auxiliaryValue_apply [DecidableEq ι] (αK : Option ι → K) (βK : ι → K) (βK₀ : K)
    (L : ℕ) (m₀ : ℕ) (m : ι → ℕ) (l : ℕ)
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) :
    auxiliaryValue αK βK βK₀ L m₀ m l P =
      ∑ t, P t * auxiliaryCoeff αK βK βK₀ m₀ m l t := by
  simp only [auxiliaryValue, Fintype.linearCombination_apply, smul_eq_mul]
  congr
  exact Subsingleton.elim _ _

end Definition

section Bridge

/-- When `ℓ none = β₀ + ∑ i, β i * ℓ (some i)`, the linear combination `∑ o, e o • ℓ o` splits
as `e none * β₀ + ∑ i, (e (some i) + e none * β i) * ℓ (some i)`. -/
theorem sum_nsmul_eq_mul_add_sum_mul {L₀ : Type*} [CommSemiring L₀] {ι : Type*} [Fintype ι]
    {ℓ : Option ι → L₀} {β₀ : L₀} {β : ι → L₀}
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) (e : Option ι → ℕ) :
    (∑ o : Option ι, e o • ℓ o) =
      (e none : L₀) * β₀ +
        ∑ i : ι, ((e (some i) : L₀) + (e none : L₀) * β i) * ℓ (some i) := by
  rw [Fintype.sum_option, hrel]
  simp only [nsmul_eq_mul, mul_add, mul_sum, add_mul, sum_add_distrib, ← mul_assoc]
  abel

private theorem exp_sum_nsmul_mul_natCast {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀]
    [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {K : Type*} [CommSemiring K] {ι : Type*}
    [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0)
    {αK : Option ι → K} (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {L : ℕ}
    (e : Option ι → Fin (L + 1)) (l : ℕ) :
    NormedSpace.exp ((∑ o : Option ι, (e o : ℕ) • ℓ o) * (l : L₀)) =
      ι₀ (∏ o : Option ι, αK o ^ ((e o : ℕ) * l)) := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have hterm (o : Option ι) : ‖((e o : ℕ) * l) • ℓ o‖ < amiceRadius p 0 :=
    (IsUltrametricDist.norm_nsmul_le _ _).trans_lt (hℓ o)
  have hmul : (∑ o : Option ι, (e o : ℕ) • ℓ o) * (l : L₀) =
      ∑ o : Option ι, ((e o : ℕ) * l) • ℓ o := by
    rw [sum_mul]
    refine sum_congr rfl fun o _ ↦ ?_
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hmul, exp_sum_of_norm_lt univ fun o _ ↦ hterm o, map_prod]
  refine prod_congr rfl fun o _ ↦ ?_
  rw [map_pow, hα o, exp_nsmul_of_norm_lt _ (hℓ o)]

/-- The specialized `diagonalAuxiliarySeries` associated to a linear form with ring homomorphism
`ι₀ : K →+* L₀`, logarithms `ℓ`, linear-form coefficients `β`, `β₀`, derivative orders `(m₀, m)`,
and polynomial coefficients `P`. -/
noncomputable def diagonalAuxiliarySeriesOfLinearForm {L₀ K ι : Type*} [CommRing L₀]
    [Algebra ℚ L₀] [Semiring K] [Fintype ι] (ι₀ : K →+* L₀) (ℓ : Option ι → L₀) (β : ι → L₀)
    (β₀ : L₀) {L : ℕ} (m₀ : ℕ) (m : ι → ℕ)
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) : PowerSeries L₀ := by
  classical
  exact diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
    (fun t ↦ (t.2 none : L₀) * β₀)
    (fun t i ↦ ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)) m₀ m
    fun t ↦ C (ι₀ (P t)) * X ^ (t.1 : ℕ)

/-- Unfolding equation for `diagonalAuxiliarySeriesOfLinearForm` for any `[DecidableEq ι]`
instance. -/
theorem diagonalAuxiliarySeriesOfLinearForm_eq {L₀ K ι : Type*} [CommRing L₀] [Algebra ℚ L₀]
    [Semiring K] [Fintype ι] [DecidableEq ι] (ι₀ : K →+* L₀) (ℓ : Option ι → L₀) (β : ι → L₀)
    (β₀ : L₀) {L : ℕ} (m₀ : ℕ) (m : ι → ℕ)
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) :
    diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P =
      diagonalAuxiliarySeries (fun t ↦ ∑ o : Option ι, (t.2 o : ℕ) • ℓ o)
        (fun t ↦ (t.2 none : L₀) * β₀)
        (fun t i ↦ ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)) m₀ m
        fun t ↦ C (ι₀ (P t)) * X ^ (t.1 : ℕ) := by
  rw [diagonalAuxiliarySeriesOfLinearForm]
  congr
  -- Reconcile the caller's `DecidableEq ι` with `Classical.decEq ι` from the definition.
  exact Subsingleton.elim _ _

/-- `diagonalAuxiliarySeriesOfLinearForm` vanishes on the zero coefficient family. -/
@[simp]
theorem diagonalAuxiliarySeriesOfLinearForm_zero {L₀ K ι : Type*} [CommRing L₀] [Algebra ℚ L₀]
    [Semiring K] [Fintype ι] (ι₀ : K →+* L₀) (ℓ : Option ι → L₀) (β : ι → L₀) (β₀ : L₀)
    {L : ℕ} (m₀ : ℕ) (m : ι → ℕ) :
    diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ (L := L) m₀ m 0 = 0 := by
  classical
  have hzero : (fun t : Fin (L + 1) × (Option ι → Fin (L + 1)) ↦
      C (ι₀ ((0 : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) t)) *
        (X : L₀[X]) ^ (t.1 : ℕ)) = 0 := funext fun _ ↦ by simp
  rw [diagonalAuxiliarySeriesOfLinearForm_eq, hzero, map_zero]

/-- `diagonalAuxiliarySeriesOfLinearForm` is additive in the coefficient family `P`. -/
@[simp]
theorem diagonalAuxiliarySeriesOfLinearForm_add {L₀ K ι : Type*} [CommRing L₀] [Algebra ℚ L₀]
    [Semiring K] [Fintype ι] (ι₀ : K →+* L₀) (ℓ : Option ι → L₀) (β : ι → L₀) (β₀ : L₀)
    {L : ℕ} (m₀ : ℕ) (m : ι → ℕ)
    (P Q : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) :
    diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m (P + Q) =
      diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P +
        diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m Q := by
  classical
  simp only [diagonalAuxiliarySeriesOfLinearForm_eq, ← map_add]
  congr 1
  ext t
  simp [add_mul]

/-- `diagonalAuxiliarySeriesOfLinearForm` commutes with scalar multiplication of the coefficient
family `P` by `c : K`. -/
@[simp]
theorem diagonalAuxiliarySeriesOfLinearForm_smul {L₀ K ι : Type*} [CommRing L₀] [Algebra ℚ L₀]
    [Semiring K] [Fintype ι] (ι₀ : K →+* L₀) (ℓ : Option ι → L₀) (β : ι → L₀) (β₀ : L₀)
    {L : ℕ} (m₀ : ℕ) (m : ι → ℕ) (c : K)
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) :
    diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m (c • P) =
      ι₀ c • diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P := by
  classical
  simp only [diagonalAuxiliarySeriesOfLinearForm_eq, ← map_smul]
  congr 1
  ext t
  simp [smul_eq_C_mul, mul_assoc]

/-- At zero derivative orders `(0, 0)`, `diagonalAuxiliarySeriesOfLinearForm` reduces to the
zero-coefficient series `(β, β₀) = (0, 0)`. -/
theorem diagonalAuxiliarySeriesOfLinearForm_zero_orders {L₀ K ι : Type*} [CommRing L₀]
    [Algebra ℚ L₀] [Semiring K] [Fintype ι] (ι₀ : K →+* L₀) (ℓ : Option ι → L₀) (β : ι → L₀)
    (β₀ : L₀) {L : ℕ} (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) :
    diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ 0 0 P =
      diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ 0 0 0 0 P := by
  classical
  simp only [diagonalAuxiliarySeriesOfLinearForm_eq, diagonalAuxiliarySeries_zero_orders]

/-- At zero derivative orders `(0, 0)`, `diagonalAuxiliarySeriesOfLinearForm` groups by frequency
tuple `e : Option ι → Fin (L + 1)` as a sum of polynomial factors times rescaled exponentials. -/
theorem diagonalAuxiliarySeriesOfLinearForm_zero_orders_eq_sum {L₀ K ι : Type*} [CommRing L₀]
    [Algebra ℚ L₀] [Semiring K] [Fintype ι] [DecidableEq ι] (ι₀ : K →+* L₀) (ℓ : Option ι → L₀)
    (β : ι → L₀) (β₀ : L₀) {L : ℕ} (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) :
    diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ 0 0 P =
      ∑ e : Option ι → Fin (L + 1),
        ((∑ d : Fin (L + 1), C (ι₀ (P (d, e))) * X ^ (d : ℕ) : L₀[X]) : PowerSeries L₀) *
          PowerSeries.rescale (∑ o, (e o : ℕ) • ℓ o) (PowerSeries.exp L₀) := by
  rw [diagonalAuxiliarySeriesOfLinearForm_eq, diagonalAuxiliarySeries_zero_orders,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul, Polynomial.coe_sum]

/-- Under the linear relation `ℓ none = β₀ + ∑ i, β i * ℓ (some i)`, the `j`-th formal derivative
of `diagonalAuxiliarySeriesOfLinearForm` at orders `(m₀, m)` is a finite sum of
`diagonalAuxiliarySeriesOfLinearForm` at monotonic orders `(m₀', m')` of total order
`m₀ + ∑ i, m i + j`. -/
theorem exists_iterate_derivative_diagonalAuxiliarySeriesOfLinearForm_eq_sum {L₀ K ι : Type*}
    [CommRing L₀] [Algebra ℚ L₀] [Semiring K] [Fintype ι] (ι₀ : K →+* L₀) {ℓ : Option ι → L₀}
    {β : ι → L₀} {β₀ : L₀} (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {L : ℕ} (m₀ : ℕ)
    (m : ι → ℕ) (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) (j : ℕ) :
    ∃ s : List (ℕ × (ι → ℕ)),
      (∀ q ∈ s, m₀ ≤ q.1 ∧ (∀ i, m i ≤ q.2 i) ∧ q.1 + ∑ i, q.2 i = m₀ + ∑ i, m i + j) ∧
      (PowerSeries.derivative (R := L₀))^[j]
          (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P) =
        (s.map fun q ↦ diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ q.1 q.2 P).sum := by
  classical
  rw [diagonalAuxiliarySeriesOfLinearForm_eq]
  obtain ⟨s, hsdeg, hssum⟩ := exists_iterate_derivative_diagonalAuxiliarySeries_eq_sum
    (fun t : Fin (L + 1) × (Option ι → Fin (L + 1)) ↦
      sum_nsmul_eq_mul_add_sum_mul hrel fun o ↦ (t.2 o : ℕ))
    m₀ m (fun t ↦ C (ι₀ (P t)) * X ^ (t.1 : ℕ)) j
  exact ⟨s, hsdeg, hssum.trans (congrArg List.sum (List.map_congr_left fun q _ ↦
    (diagonalAuxiliarySeriesOfLinearForm_eq ι₀ ℓ β β₀ q.1 q.2 P).symm))⟩

/-- Evaluating `diagonalAuxiliarySeriesOfLinearForm` at a natural number `l` recovers
`(∏ i, ℓ (some i) ^ m i) * ι₀ (A_m(l))`. -/
theorem hasSum_coeff_diagonalAuxiliarySeriesOfLinearForm_of_ringHom {p : ℕ} [Fact p.Prime]
    {L₀ : Type*} [NormedField L₀] [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀]
    {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀)
    {ℓ : Option ι → L₀} (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) (m₀ : ℕ) (m : ι → ℕ) (l : ℕ) :
    HasSum
      (fun n ↦
        PowerSeries.coeff n (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P) * (l : L₀) ^ n)
      ((∏ i : ι, ℓ (some i) ^ m i) * ι₀ (auxiliaryValue αK βK βK₀ L m₀ m l P)) := by
  classical
  rw [diagonalAuxiliarySeriesOfLinearForm_eq]
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := L₀)
  have hx (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
      ‖(∑ o : Option ι, (t.2 o : ℕ) • ℓ o) * (l : L₀)‖ < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
    rw [mul_comm, ← nsmul_eq_mul]
    have hlt : ‖l • ∑ o : Option ι, (t.2 o : ℕ) • ℓ o‖ < amiceRadius p 0 :=
      (IsUltrametricDist.norm_nsmul_le _ _).trans_lt <| mem_ball_zero_iff.mp <|
        (IsUltrametricDist.ball_openAddSubgroup L₀ (amiceRadius_pos 0)).sum_mem fun o _ ↦
          (IsUltrametricDist.ball_openAddSubgroup L₀ (amiceRadius_pos 0)).nsmul_mem
            (mem_ball_zero_iff.mpr (hℓ o)) _
    simpa only [amiceRadius_def, Nat.cast_zero, pow_zero, mul_one, one_div] using hlt
  have hs := hasSum_coeff_diagonalAuxiliarySeries (T := Fin (L + 1) × (Option ι → Fin (L + 1)))
    (fun t ↦ (t.2 none : L₀) * β₀)
    (fun t i ↦ ((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i))
    m₀ m (fun t ↦ C (ι₀ (P t)) * X ^ (t.1 : ℕ)) hx
  convert hs using 1
  rw [auxiliaryValue_apply, map_sum, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  have hpow : (∏ i : ι, (((t.2 (some i) : L₀) + (t.2 none : L₀) * β i) * ℓ (some i)) ^ m i) =
      (∏ i : ι, ℓ (some i) ^ m i) *
        ι₀ (∏ i : ι, ((t.2 (some i) : K) + (t.2 none : K) * βK i) ^ m i) := by
    simp only [mul_pow, prod_mul_distrib, map_prod, map_pow, map_add, map_mul, map_natCast, hβ]
    ring
  have hpoly : (expDerivFactor ((t.2 none : L₀) * β₀) m₀
        (C (ι₀ (P t)) * X ^ (t.1 : ℕ))).eval (l : L₀) =
      ι₀ (P t) * ι₀ ((expDerivFactor ((t.2 none : K) * βK₀) m₀ (X ^ (t.1 : ℕ))).eval (l : K)) := by
    rw [← smul_eq_C_mul, LinearMap.map_smul, eval_smul, smul_eq_mul]
    congr 1
    simpa [hβ₀] using eval_expDerivFactor_map ι₀ ((t.2 none : K) * βK₀) (l : K) m₀
      (X ^ (t.1 : ℕ))
  rw [hpow, hpoly, exp_sum_nsmul_mul_natCast ι₀ hℓ hα t.2 l, auxiliaryCoeff_def]
  simp only [map_mul]
  ring

/-- The `FormalMultilinearSeries.ofScalarsSum` evaluation of `diagonalAuxiliarySeriesOfLinearForm`
at `l : ℕ` is `(∏ i, ℓ (some i) ^ m i) * ι₀ (A_m(l))`. -/
theorem ofScalarsSum_diagonalAuxiliarySeriesOfLinearForm_natCast {p : ℕ} [Fact p.Prime] {L₀ : Type*}
    [NormedField L₀] [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀] [CompleteSpace L₀] {K : Type*}
    [CommSemiring K] {ι : Type*} [Fintype ι] (ι₀ : K →+* L₀)
    {ℓ : Option ι → L₀} (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀) {L : ℕ}
    (P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K) (m₀ : ℕ) (m : ι → ℕ) (l : ℕ) :
    FormalMultilinearSeries.ofScalarsSum (E := L₀)
      (fun n ↦ PowerSeries.coeff n (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P))
      (l : L₀) =
      (∏ i : ι, ℓ (some i) ^ m i) * ι₀ (auxiliaryValue αK βK βK₀ L m₀ m l P) := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simpa only [smul_eq_mul] using
    (hasSum_coeff_diagonalAuxiliarySeriesOfLinearForm_of_ringHom
      ι₀ hℓ hα hβ hβ₀ P m₀ m l).tsum_eq

/-- Vanishing of `A_m(l)` forces `diagonalAuxiliarySeriesOfLinearForm` to vanish at `l : ℕ`. -/
theorem ofScalarsSum_diagonalAuxiliarySeriesOfLinearForm_eq_zero_of_auxiliaryValue_eq_zero {p : ℕ}
    [Fact p.Prime] {L₀ : Type*} [NormedField L₀] [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀]
    [CompleteSpace L₀] {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι]
    (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0)
    {αK : Option ι → K} (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K}
    {β : ι → L₀} (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀) {L : ℕ}
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K} {m₀ : ℕ} {m : ι → ℕ} {l : ℕ}
    (hzero : auxiliaryValue αK βK βK₀ L m₀ m l P = 0) :
    FormalMultilinearSeries.ofScalarsSum (E := L₀)
      (fun n ↦ PowerSeries.coeff n (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P))
      (l : L₀) = 0 := by
  rw [ofScalarsSum_diagonalAuxiliarySeriesOfLinearForm_natCast ι₀ hℓ hα hβ hβ₀ P m₀ m l, hzero,
    map_zero, mul_zero]

/-- For `ℓ` satisfying `∀ o, ‖ℓ o‖ < amiceRadius p 0` and `ℓ none = β₀ + ∑ i, β i * ℓ (some i)`,
if `A_{m'}(l) = 0` for all multi-index orders `(m₀', m')` with `m₀ ≤ m₀'`, `∀ i, m i ≤ m' i`, and
`m₀' + ∑ i, m' i = m₀ + ∑ i, m i + j`, then the `FormalMultilinearSeries.ofScalarsSum` evaluation
of the `j`-th formal derivative of `diagonalAuxiliarySeriesOfLinearForm` at orders `(m₀, m)`
vanishes at `l : ℕ`. -/
theorem ofScalarsSum_iterate_derivative_diagonalAuxiliarySeriesOfLinearForm_eq_zero
    {p : ℕ} [Fact p.Prime] {L₀ : Type*} [NormedField L₀] [Algebra ℚ L₀] [NormedAlgebra ℚ_[p] L₀]
    [CompleteSpace L₀] {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι]
    (ι₀ : K →+* L₀) {ℓ : Option ι → L₀} (hℓ : ∀ o, ‖ℓ o‖ < amiceRadius p 0) {αK : Option ι → K}
    (hα : ∀ o, ι₀ (αK o) = NormedSpace.exp (ℓ o)) {βK : ι → K} {β : ι → L₀}
    (hβ : ∀ i, ι₀ (βK i) = β i) {βK₀ : K} {β₀ : L₀} (hβ₀ : ι₀ βK₀ = β₀)
    (hrel : ℓ none = β₀ + ∑ i, β i * ℓ (some i)) {L : ℕ}
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K} {m₀ : ℕ} {m : ι → ℕ} {j l : ℕ}
    (hvan : ∀ m₀' : ℕ, ∀ m' : ι → ℕ, m₀ ≤ m₀' → (∀ i, m i ≤ m' i) →
      m₀' + ∑ i, m' i = m₀ + ∑ i, m i + j → auxiliaryValue αK βK βK₀ L m₀' m' l P = 0) :
    FormalMultilinearSeries.ofScalarsSum (E := L₀)
      (fun n ↦ PowerSeries.coeff n ((PowerSeries.derivative (R := L₀))^[j]
        (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ m₀ m P))) (l : L₀) = 0 := by
  obtain ⟨s, hsdeg, hssum⟩ := exists_iterate_derivative_diagonalAuxiliarySeriesOfLinearForm_eq_sum
    ι₀ hrel m₀ m P j
  rw [hssum, ← Fin.sum_univ_fun_getElem, FormalMultilinearSeries.ofScalars_sum_eq]
  have hterm : ∀ i : Fin s.length, i ∈ univ →
      HasSum (fun n ↦ PowerSeries.coeff n
        (diagonalAuxiliarySeriesOfLinearForm ι₀ ℓ β β₀ s[i.val].1 s[i.val].2 P) * (l : L₀) ^ n)
        0 :=
    fun i _ ↦ by
      obtain ⟨hm₀', hm', hdeg'⟩ := hsdeg s[i.val] (List.getElem_mem i.isLt)
      have hzero := hvan s[i.val].1 s[i.val].2 hm₀' hm' hdeg'
      have hs := hasSum_coeff_diagonalAuxiliarySeriesOfLinearForm_of_ringHom ι₀ hℓ hα hβ hβ₀ P
        s[i.val].1 s[i.val].2 l
      rwa [hzero, map_zero, mul_zero] at hs
  simpa [map_sum, Finset.sum_mul] using (hasSum_sum hterm).tsum_eq

end Bridge

section Size

private theorem natCast_mul_add_mul {K : Type*} [CommSemiring K] (δ a b : ℕ) (β : K) :
    (δ : K) * ((a : K) + (b : K) * β) = (δ : K) * (a : K) + (b : K) * ((δ : K) * β) := by
  ring

private lemma sum_val_mul_le_card_mul {ι : Type*} [Fintype ι] {L : ℕ}
    (e : Option ι → Fin (L + 1)) (l : ℕ) :
    ∑ o : Option ι, (e o : ℕ) * l ≤ (Fintype.card ι + 1) * L * l := by
  simpa [mul_assoc] using univ.sum_le_card_nsmul (fun o ↦ (e o : ℕ) * l) (L * l) fun o _ ↦
    Nat.mul_le_mul_right l (Nat.le_of_lt_succ (e o).isLt)

private theorem isIntegral_pow_mul_prod_gamma {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    {βK : ι → K} {δ L : ℕ} (hβ : ∀ i, IsIntegral ℤ ((δ : K) * βK i))
    (e : Option ι → Fin (L + 1)) (m : ι → ℕ) :
    IsIntegral ℤ
      ((δ : K) ^ (∑ i : ι, m i) * ∏ i : ι, ((e (some i) : K) + (e none : K) * βK i) ^ m i) := by
  refine IsIntegral.pow_sum_mul_prod fun i _ ↦ ?_
  simpa only [pow_one, one_mul] using
    IsIntegral.pow_mul_mul_pow (a := 1) (by
      rw [pow_one, natCast_mul_add_mul]
      exact ((isIntegral_natCast _).mul (isIntegral_natCast _)).add
        ((isIntegral_natCast _).mul (hβ i))) (Commute.all _ _) (m i)

private theorem isIntegral_pow_mul_eval_expDerivFactor {K : Type*} [CommRing K] {βK₀ : K}
    {δ : ℕ} (hβ₀ : IsIntegral ℤ ((δ : K) * βK₀)) (eNone d m₀ l : ℕ) :
    IsIntegral ℤ
      ((δ : K) ^ m₀ * (expDerivFactor ((eNone : K) * βK₀) m₀ (X ^ d)).eval (l : K)) := by
  rw [eval_expDerivFactor_X_pow, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj ↦ ?_
  have hj' : j ≤ m₀ := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [← pow_mul_pow_sub (δ : K) hj']
  have h1 : IsIntegral ℤ ((δ : K) ^ j * ((m₀.choose j : K) * (d.descFactorial j : K) *
      (l : K) ^ (d - j))) :=
    ((isIntegral_natCast _).pow _).mul
      (((isIntegral_natCast _).mul (isIntegral_natCast _)).mul ((isIntegral_natCast _).pow _))
  have h2 : IsIntegral ℤ ((δ : K) ^ (m₀ - j) * ((eNone : K) * βK₀) ^ (m₀ - j)) := by
    rw [← mul_pow, ← mul_assoc, mul_comm (δ : K) (eNone : K), mul_assoc]
    exact ((isIntegral_natCast _).mul hβ₀).pow _
  convert h1.mul h2 using 1
  ring

private theorem isIntegral_pow_mul_prod_alpha {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    {αK : Option ι → K} {δ L : ℕ} (hα : ∀ o, IsIntegral ℤ ((δ : K) * αK o))
    (e : Option ι → Fin (L + 1)) (l : ℕ) :
    IsIntegral ℤ
      ((δ : K) ^ ((Fintype.card ι + 1) * L * l) * ∏ o : Option ι, αK o ^ ((e o : ℕ) * l)) := by
  refine IsIntegral.pow_mul_of_le ?_ (isIntegral_natCast δ) (sum_val_mul_le_card_mul e l)
  refine IsIntegral.pow_sum_mul_prod fun o _ ↦ ?_
  simpa only [one_mul] using
    IsIntegral.pow_mul_mul_pow (a := 1) (by simpa using hα o) (Commute.all _ _) ((e o : ℕ) * l)

private theorem pow_mul_auxiliaryCoeff_eq {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι]
    (αK : Option ι → K) (βK : ι → K) (βK₀ : K) (δ L m₀ : ℕ) (m : ι → ℕ) (l : ℕ)
    (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
    (δ : K) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) *
        auxiliaryCoeff αK βK βK₀ m₀ m l t =
      ((δ : K) ^ (∑ i : ι, m i) *
          ∏ i : ι, ((t.2 (some i) : K) + (t.2 none : K) * βK i) ^ m i) *
        ((δ : K) ^ m₀ *
          (expDerivFactor ((t.2 none : K) * βK₀) m₀ (X ^ (t.1 : ℕ))).eval (l : K)) *
        ((δ : K) ^ ((Fintype.card ι + 1) * L * l) *
          ∏ o : Option ι, αK o ^ ((t.2 o : ℕ) * l)) := by
  rw [auxiliaryCoeff_def]
  simp only [pow_add]
  ring

/-- **Integrality of a single term of `A_m(l)`** (Baker's Lemma 3, integrality part):
`δ ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l)` clears the denominators of
`auxiliaryCoeff`. -/
theorem isIntegral_pow_mul_auxiliaryCoeff {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    {αK : Option ι → K} {βK : ι → K} {βK₀ : K} {δ L : ℕ}
    (hα : ∀ o, IsIntegral ℤ ((δ : K) * αK o)) (hβ : ∀ i, IsIntegral ℤ ((δ : K) * βK i))
    (hβ₀ : IsIntegral ℤ ((δ : K) * βK₀)) (m₀ : ℕ) (m : ι → ℕ) (l : ℕ)
    (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
    IsIntegral ℤ
      ((δ : K) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) *
        auxiliaryCoeff αK βK βK₀ m₀ m l t) := by
  rw [pow_mul_auxiliaryCoeff_eq]
  exact ((isIntegral_pow_mul_prod_gamma hβ t.2 m).mul
    (isIntegral_pow_mul_eval_expDerivFactor hβ₀ (t.2 none : ℕ) (t.1 : ℕ) m₀ l)).mul
    (isIntegral_pow_mul_prod_alpha hα t.2 l)

/-- **Integrality of `A_m(l)`** (Baker's Lemma 3, integrality part): when `P` has integral
coefficients, `δ ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) * A_m(l)` is an algebraic
integer. -/
theorem isIntegral_pow_mul_auxiliaryValue {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    {αK : Option ι → K} {βK : ι → K} {βK₀ : K} {δ L : ℕ}
    (hα : ∀ o, IsIntegral ℤ ((δ : K) * αK o)) (hβ : ∀ i, IsIntegral ℤ ((δ : K) * βK i))
    (hβ₀ : IsIntegral ℤ ((δ : K) * βK₀)) {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K}
    (hP : ∀ t, IsIntegral ℤ (P t)) (m₀ : ℕ) (m : ι → ℕ) (l : ℕ) :
    IsIntegral ℤ
      ((δ : K) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) *
        auxiliaryValue αK βK βK₀ L m₀ m l P) := by
  classical
  rw [auxiliaryValue_apply]
  refine IsIntegral.pow_mul_sum fun t _ ↦ ?_
  rw [mul_left_comm]
  exact (hP t).mul (isIntegral_pow_mul_auxiliaryCoeff hα hβ hβ₀ m₀ m l t)

private theorem house_pow_mul_prod_gamma_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] {βK : ι → K} {δ L : ℕ} {G : ℝ} (hδ : (δ : ℝ) ≤ G)
    (hβ : ∀ i, house ((δ : K) * βK i) ≤ G) (e : Option ι → Fin (L + 1)) (m : ι → ℕ) :
    house ((δ : K) ^ (∑ i : ι, m i) * ∏ i : ι, ((e (some i) : K) + (e none : K) * βK i) ^ m i) ≤
      (2 * L * G) ^ (∑ i : ι, m i) := by
  have h := house_pow_sum_mul_prod_le (K := K) (δ := (δ : K)) (s := (univ : Finset ι))
    (a := m) (H := fun i ↦ (2 * (L : ℝ) * G) ^ (m i)) fun i _ ↦ by
    have hbase : house ((δ : K) ^ 1 * ((e (some i) : K) + (e none : K) * βK i)) ≤
        2 * (L : ℝ) * G := by
      rw [pow_one, natCast_mul_add_mul]
      refine (house_add_le _ _).trans ?_
      rw [house_nat_mul, house_natCast, house_nat_mul]
      have h1 : (e (some i) : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (e (some i)).isLt
      have h2 : (e none : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (e none).isLt
      nlinarith [house_nonneg ((δ : K) * βK i), hβ i]
    simpa only [one_mul] using house_pow_mul_mul_pow_le hbase (m i)
  exact h.trans_eq (prod_pow_eq_pow_sum _ _ _)

private theorem house_pow_mul_eval_expDerivFactor_term_le {K : Type*} [Field K] [NumberField K]
    {βK₀ : K} {δ L : ℕ} {G : ℝ} (hδ : (δ : ℝ) ≤ G) (hβ₀ : house ((δ : K) * βK₀) ≤ G)
    {eNone d m₀ l j : ℕ} (hd : d ≤ L) (he : eNone ≤ L) (hl : 1 ≤ l) (hj : j ≤ m₀) :
    house ((δ : K) ^ m₀ * ((m₀.choose j : K) * (d.descFactorial j : K) *
        ((eNone : K) * βK₀) ^ (m₀ - j) * (l : K) ^ (d - j))) ≤
      (l : ℝ) ^ L * ((m₀.choose j : ℝ) * ((L : ℝ) * G) ^ j * ((L : ℝ) * G) ^ (m₀ - j)) := by
  have hG : 0 ≤ G := (Nat.cast_nonneg δ).trans hδ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hrew : (δ : K) ^ m₀ * ((m₀.choose j : K) * (d.descFactorial j : K) *
      ((eNone : K) * βK₀) ^ (m₀ - j) * (l : K) ^ (d - j)) =
      ((δ ^ j * m₀.choose j * d.descFactorial j * l ^ (d - j) : ℕ) : K) *
        (((eNone : K) * ((δ : K) * βK₀)) ^ (m₀ - j)) := by
    rw [← pow_mul_pow_sub (δ : K) hj]
    push_cast
    ring
  rw [hrew]
  refine (house_mul_le _ _).trans ?_
  rw [house_natCast, house_pow, house_nat_mul]
  push_cast
  have hdesc : (d.descFactorial j : ℝ) ≤ (L : ℝ) ^ j := by
    exact_mod_cast (d.descFactorial_le_pow j).trans (Nat.pow_le_pow_left hd j)
  have hlpow : (l : ℝ) ^ (d - j) ≤ (l : ℝ) ^ L :=
    pow_le_pow_right₀ hl1 ((Nat.sub_le d j).trans hd)
  have he' : (eNone : ℝ) ≤ L := by exact_mod_cast he
  have hδj : (δ : ℝ) ^ j ≤ G ^ j := pow_le_pow_left₀ (Nat.cast_nonneg δ) hδ j
  have hfac : (δ : ℝ) ^ j * (d.descFactorial j : ℝ) ≤ ((L : ℝ) * G) ^ j := by
    rw [mul_pow]
    exact (mul_le_mul hδj hdesc (Nat.cast_nonneg _) (pow_nonneg hG j)).trans_eq (mul_comm _ _)
  have hbase : (eNone : ℝ) * house ((δ : K) * βK₀) ≤ (L : ℝ) * G :=
    mul_le_mul he' hβ₀ (house_nonneg _) (Nat.cast_nonneg L)
  have hpow2 : ((eNone : ℝ) * house ((δ : K) * βK₀)) ^ (m₀ - j) ≤ ((L : ℝ) * G) ^ (m₀ - j) :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg eNone) (house_nonneg _)) hbase _
  have hhn : 0 ≤ house ((δ : K) * βK₀) := house_nonneg _
  calc (δ : ℝ) ^ j * (m₀.choose j : ℝ) * (d.descFactorial j : ℝ) * (l : ℝ) ^ (d - j) *
        ((eNone : ℝ) * house ((δ : K) * βK₀)) ^ (m₀ - j)
      = (l : ℝ) ^ (d - j) * ((m₀.choose j : ℝ) * ((δ : ℝ) ^ j * (d.descFactorial j : ℝ)) *
          ((eNone : ℝ) * house ((δ : K) * βK₀)) ^ (m₀ - j)) := by ring
    _ ≤ (l : ℝ) ^ L * ((m₀.choose j : ℝ) * ((L : ℝ) * G) ^ j * ((L : ℝ) * G) ^ (m₀ - j)) := by
        gcongr

private theorem house_pow_mul_eval_expDerivFactor_le {K : Type*} [Field K] [NumberField K]
    {βK₀ : K} {δ L : ℕ} {G : ℝ} (hδ : (δ : ℝ) ≤ G) (hβ₀ : house ((δ : K) * βK₀) ≤ G)
    {eNone d m₀ l : ℕ} (hd : d ≤ L) (he : eNone ≤ L) (hl : 1 ≤ l) :
    house ((δ : K) ^ m₀ * (expDerivFactor ((eNone : K) * βK₀) m₀ (X ^ d)).eval (l : K)) ≤
      (l : ℝ) ^ L * (2 * L * G) ^ m₀ := by
  rw [eval_expDerivFactor_X_pow, Finset.mul_sum]
  have hsum : ∑ j ∈ range (m₀ + 1), house ((δ : K) ^ m₀ * ((m₀.choose j : K) *
        (d.descFactorial j : K) * ((eNone : K) * βK₀) ^ (m₀ - j) * (l : K) ^ (d - j))) ≤
      ∑ j ∈ range (m₀ + 1),
        (l : ℝ) ^ L * ((m₀.choose j : ℝ) * ((L : ℝ) * G) ^ j * ((L : ℝ) * G) ^ (m₀ - j)) :=
    sum_le_sum fun j hj ↦ house_pow_mul_eval_expDerivFactor_term_le hδ hβ₀ (eNone := eNone)
      (d := d) (m₀ := m₀) (l := l) (j := j) hd he hl (Nat.lt_succ_iff.1 (mem_range.1 hj))
  refine (house_sum_le_sum_house _ _).trans (hsum.trans_eq ?_)
  have h2LG_eq : (2 : ℝ) * L * G = L * G + L * G := by ring
  rw [← mul_sum, h2LG_eq, add_pow]
  congr 1
  refine sum_congr rfl fun j _ ↦ by ring

private theorem house_pow_mul_prod_alpha_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] {αK : Option ι → K} {δ L : ℕ} {G : ℝ} (hδ : (δ : ℝ) ≤ G)
    (hα : ∀ o, house ((δ : K) * αK o) ≤ G) (e : Option ι → Fin (L + 1)) (l : ℕ) :
    house ((δ : K) ^ ((Fintype.card ι + 1) * L * l) * ∏ o : Option ι, αK o ^ ((e o : ℕ) * l)) ≤
      G ^ ((Fintype.card ι + 1) * L * l) := by
  have hle := sum_val_mul_le_card_mul e l
  have hprod : house ((δ : K) ^ (∑ o : Option ι, (e o : ℕ) * l) *
      ∏ o : Option ι, αK o ^ ((e o : ℕ) * l)) ≤ G ^ (∑ o : Option ι, (e o : ℕ) * l) := by
    have h := house_pow_sum_mul_prod_le (s := (univ : Finset (Option ι)))
      fun o _ ↦ house_pow_mul_mul_pow_le (a := 1) (by simpa using hα o) ((e o : ℕ) * l)
    simp only [one_mul] at h
    exact h.trans_eq (prod_pow_eq_pow_sum _ _ _)
  exact (house_natCast_pow_mul_le_of_le hle hδ hprod).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel hle])

/-- **House bound for a single term of `A_m(l)`** (Baker's Lemma 3, size part):
`house (δ ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) * auxiliaryCoeff)` is at most
`l ^ L * (2 * L * G) ^ (m₀ + ∑ i, m i) * G ^ ((Fintype.card ι + 1) * L * l)`. -/
theorem house_pow_mul_auxiliaryCoeff_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] {αK : Option ι → K} {βK : ι → K} {βK₀ : K} {δ L : ℕ} {G : ℝ} (hδ : (δ : ℝ) ≤ G)
    (hα : ∀ o, house ((δ : K) * αK o) ≤ G) (hβ : ∀ i, house ((δ : K) * βK i) ≤ G)
    (hβ₀ : house ((δ : K) * βK₀) ≤ G) (m₀ : ℕ) (m : ι → ℕ) {l : ℕ} (hl : 1 ≤ l)
    (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
    house ((δ : K) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) *
        auxiliaryCoeff αK βK βK₀ m₀ m l t) ≤
      (l : ℝ) ^ L * (2 * L * G) ^ (m₀ + ∑ i, m i) * G ^ ((Fintype.card ι + 1) * L * l) := by
  have h1 := house_pow_mul_prod_gamma_le hδ hβ t.2 m
  have h2 := house_pow_mul_eval_expDerivFactor_le hδ hβ₀ (m₀ := m₀)
    (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ (t.2 none).isLt) hl
  have h3 := house_pow_mul_prod_alpha_le hδ hα t.2 l
  rw [pow_mul_auxiliaryCoeff_eq]
  refine (house_mul_le_of_le (house_mul_le_of_le h1 h2) h3).trans_eq ?_
  rw [pow_add]
  ring

/-- **House bound for `A_m(l)`** (Baker's Lemma 3, size part): if `house (P t) ≤ H_P`, then
`δ ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) * A_m(l)` has house at most
`(L + 1) ^ (Fintype.card ι + 2) * H_P * l ^ L * (2 * L * G) ^ (m₀ + ∑ i, m i) *
G ^ ((Fintype.card ι + 1) * L * l)`. -/
theorem house_pow_mul_auxiliaryValue_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] {αK : Option ι → K} {βK : ι → K} {βK₀ : K} {δ L : ℕ} {G H_P : ℝ}
    (hδ : (δ : ℝ) ≤ G) (hα : ∀ o, house ((δ : K) * αK o) ≤ G)
    (hβ : ∀ i, house ((δ : K) * βK i) ≤ G) (hβ₀ : house ((δ : K) * βK₀) ≤ G)
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K} (hP : ∀ t, house (P t) ≤ H_P)
    (m₀ : ℕ) (m : ι → ℕ) {l : ℕ} (hl : 1 ≤ l) :
    house ((δ : K) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) *
        auxiliaryValue αK βK βK₀ L m₀ m l P) ≤
      ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (l : ℝ) ^ L *
        (2 * L * G) ^ (m₀ + ∑ i, m i) * G ^ ((Fintype.card ι + 1) * L * l) := by
  classical
  rw [auxiliaryValue_apply]
  refine (house_pow_mul_sum_le
    (H := fun _ ↦ H_P * ((l : ℝ) ^ L * (2 * L * G) ^ (m₀ + ∑ i, m i) *
      G ^ ((Fintype.card ι + 1) * L * l))) fun t _ ↦ ?_).trans_eq ?_
  · rw [mul_left_comm]
    exact house_mul_le_of_le (hP t) (house_pow_mul_auxiliaryCoeff_le hδ hα hβ hβ₀ m₀ m hl t)
  · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, nsmul_eq_mul]
    push_cast
    have hpowL : ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ (Fintype.card ι + 1) =
        ((L : ℝ) + 1) ^ (Fintype.card ι + 2) := by
      ring
    rw [hpowL]
    ring

/-- Monotonicity form of `TauCeti.Baker.house_pow_mul_auxiliaryValue_le` for `1 ≤ L`, total
derivative order `m₀ + ∑ i, m i ≤ S'`, and evaluation point `l ∈ Icc 1 R'`. -/
theorem house_pow_mul_auxiliaryValue_le_of_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] {αK : Option ι → K} {βK : ι → K} {βK₀ : K} {δ L : ℕ} {G H_P : ℝ}
    (hL : 1 ≤ L) (hδG : (δ : ℝ) ≤ G) (hα : ∀ o, house ((δ : K) * αK o) ≤ G)
    (hβ : ∀ i, house ((δ : K) * βK i) ≤ G) (hβ₀ : house ((δ : K) * βK₀) ≤ G)
    {P : Fin (L + 1) × (Option ι → Fin (L + 1)) → K} (hP : ∀ t, house (P t) ≤ H_P)
    {m₀ : ℕ} {m : ι → ℕ} {S' l R' : ℕ} (hm : m₀ + ∑ i, m i ≤ S') (hl : l ∈ Icc 1 R') :
    house ((δ : K) ^ (m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l) *
        auxiliaryValue αK βK βK₀ L m₀ m l P) ≤
      ((L : ℝ) + 1) ^ (Fintype.card ι + 2) * H_P * (R' : ℝ) ^ L * (2 * L * G) ^ S' *
        G ^ ((Fintype.card ι + 1) * L * R') := by
  obtain ⟨hl1, hlR'⟩ := mem_Icc.mp hl
  have hH_P : 0 ≤ H_P := (house_nonneg _).trans (hP ⟨0, fun _ ↦ 0⟩)
  rcases eq_or_ne δ 0 with rfl | hδ
  · have hpos : 0 < m₀ + ∑ i, m i + (Fintype.card ι + 1) * L * l := by positivity
    have h0 : (0 : K) = (0 : ℕ) := Nat.cast_zero.symm
    rw [Nat.cast_zero, zero_pow hpos.ne', zero_mul, h0, house_natCast]
    rw [Nat.cast_zero] at hδG ⊢
    positivity
  · have hG1 : 1 ≤ G := (Nat.one_le_cast_iff_ne_zero.mpr hδ).trans hδG
    have h2LG : (1 : ℝ) ≤ 2 * (L : ℝ) * G :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le one_le_two (Nat.one_le_cast.mpr hL)) hG1
    refine (house_pow_mul_auxiliaryValue_le hδG hα hβ hβ₀ hP m₀ m hl1).trans ?_
    gcongr

end Size

section Siegel

/-- Upper bound used in this file for the house of the Siegel matrix entries
`δ ^ ((k + 1) * h ^ 2 + (k + 1) * L * h) * auxiliaryCoeff αK βK βK₀ m₀ m l t` over
`m o ≤ h ^ 2` and `1 ≤ l ≤ h`, where `k = Fintype.card ι`, with house parameter `G`, degree bound
`L`, and evaluation bound `h`. -/
noncomputable def siegelEntryBound (k : ℕ) (G : ℝ) (L h : ℕ) : ℝ :=
  G ^ ((k + 1) * h ^ 2 + (k + 1) * L * h) * (L + 1) * (h : ℝ) ^ L *
    (2 * L * G) ^ ((k + 1) * h ^ 2) * G ^ ((k + 1) * L * h)

/-- Unfolding `siegelEntryBound` into its explicit formula. -/
theorem siegelEntryBound_def (k : ℕ) (G : ℝ) (L h : ℕ) :
    siegelEntryBound k G L h =
      G ^ ((k + 1) * h ^ 2 + (k + 1) * L * h) * (L + 1) * (h : ℝ) ^ L *
        (2 * L * G) ^ ((k + 1) * h ^ 2) * G ^ ((k + 1) * L * h) :=
  (rfl)

private theorem one_le_of_natCast_le {δ : ℕ} {G : ℝ} (hδ : δ ≠ 0) (hδG : (δ : ℝ) ≤ G) :
    1 ≤ G :=
  (by exact_mod_cast Nat.pos_of_ne_zero hδ : (1 : ℝ) ≤ δ).trans hδG

private theorem one_le_two_mul_natCast_mul {L : ℕ} {G : ℝ} (hL : 1 ≤ L) (hG : 1 ≤ G) :
    1 ≤ 2 * (L : ℝ) * G := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith

/-- Replacing `G` by `|G|` leaves `siegelEntryBound` unchanged. -/
@[simp]
theorem siegelEntryBound_abs (k : ℕ) (G : ℝ) (L h : ℕ) :
    siegelEntryBound k |G| L h = siegelEntryBound k G L h := by
  have hsq (x : ℝ) : x ^ ((k + 1) * h ^ 2 + (k + 1) * L * h) * (L + 1) * (h : ℝ) ^ L *
      (2 * L * x) ^ ((k + 1) * h ^ 2) * x ^ ((k + 1) * L * h) =
      ((L : ℝ) + 1) * (h : ℝ) ^ L * (2 * L) ^ ((k + 1) * h ^ 2) *
        (x ^ 2) ^ ((k + 1) * h ^ 2 + (k + 1) * L * h) := by
    rw [mul_pow, ← pow_mul, pow_add]; ring
  simp only [siegelEntryBound_def, hsq, sq_abs]

/-- `siegelEntryBound` is nonnegative. -/
theorem siegelEntryBound_nonneg (k : ℕ) (G : ℝ) (L h : ℕ) :
    0 ≤ siegelEntryBound k G L h := by
  rw [← siegelEntryBound_abs, siegelEntryBound_def]
  positivity

/-- For `G ≥ 1`, `L ≥ 1`, and `h ≥ 1`, `siegelEntryBound` is at least `1`. -/
theorem one_le_siegelEntryBound {k : ℕ} {G : ℝ} (hG : 1 ≤ G) {L h : ℕ} (hL : 1 ≤ L)
    (hh : 1 ≤ h) : 1 ≤ siegelEntryBound k G L h := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2LG := one_le_two_mul_natCast_mul hL hG
  rw [siegelEntryBound_def]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG) (by linarith))
        (one_le_pow₀ hh'))
      (one_le_pow₀ h2LG))
    (one_le_pow₀ hG)

/-- `siegelEntryBound` is nondecreasing in `G ≥ 0`. -/
theorem siegelEntryBound_mono_G {k : ℕ} {G₁ G₂ : ℝ} (hG₁ : 0 ≤ G₁) (hG : G₁ ≤ G₂) (L h : ℕ) :
    siegelEntryBound k G₁ L h ≤ siegelEntryBound k G₂ L h := by
  have hG₂ : 0 ≤ G₂ := hG₁.trans hG
  rw [siegelEntryBound_def, siegelEntryBound_def]
  gcongr

/-- `siegelEntryBound` is nondecreasing in `L` for `G ≥ 1` and `h ≥ 1`. -/
theorem siegelEntryBound_mono_L {k : ℕ} {G : ℝ} (hG : 1 ≤ G) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {h : ℕ} (hh : 1 ≤ h) : siegelEntryBound k G L₁ h ≤ siegelEntryBound k G L₂ h := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL' : (L₁ : ℝ) ≤ L₂ := by exact_mod_cast hL
  have hexp : (k + 1) * h ^ 2 + (k + 1) * L₁ * h ≤ (k + 1) * h ^ 2 + (k + 1) * L₂ * h := by gcongr
  have hexp2 : (k + 1) * L₁ * h ≤ (k + 1) * L₂ * h := by gcongr
  rw [siegelEntryBound_def, siegelEntryBound_def]
  gcongr

/-- `siegelEntryBound` is nondecreasing in `h` for `G ≥ 1` and `L ≥ 1`. -/
theorem siegelEntryBound_mono_h {k : ℕ} {G : ℝ} (hG : 1 ≤ G) {L : ℕ} (hL : 1 ≤ L)
    {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) : siegelEntryBound k G L h₁ ≤ siegelEntryBound k G L h₂ := by
  have h2LG := one_le_two_mul_natCast_mul hL hG
  have hh' : (h₁ : ℝ) ≤ h₂ := by exact_mod_cast hh
  have hexp1 : (k + 1) * h₁ ^ 2 + (k + 1) * L * h₁ ≤ (k + 1) * h₂ ^ 2 + (k + 1) * L * h₂ := by
    gcongr
  have hexp2 : (k + 1) * h₁ ^ 2 ≤ (k + 1) * h₂ ^ 2 := by gcongr
  have hexp3 : (k + 1) * L * h₁ ≤ (k + 1) * L * h₂ := by gcongr
  rw [siegelEntryBound_def, siegelEntryBound_def]
  gcongr

private theorem one_le_of_two_mul_le {k L h : ℕ} (hh : 1 ≤ h)
    (hcard : 2 * ((h ^ 2 + 1) ^ (k + 1) * h) ≤ (L + 1) ^ (k + 2)) : 1 ≤ L := by
  by_contra! hL
  have hL0 : L = 0 := by omega
  have h1 : 2 ≤ h ^ 2 + 1 := by nlinarith
  have h2 : 2 ≤ (h ^ 2 + 1) ^ (k + 1) * h :=
    calc 2 = 2 * 1 := by norm_num
      _ ≤ (h ^ 2 + 1) ^ (k + 1) * h :=
        Nat.mul_le_mul (h1.trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)) hh
  rw [hL0, zero_add, one_pow] at hcard
  linarith

private theorem siegel_entry_spec {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    {αK : Option ι → K} {βK : ι → K} {βK₀ : K} {δ : ℕ} (hδ0 : δ ≠ 0) {G : ℝ}
    (hδG : (δ : ℝ) ≤ G)
    (hα : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G)
    (hβ : ∀ i, IsIntegral ℤ ((δ : K) * βK i) ∧ house ((δ : K) * βK i) ≤ G)
    (hβ₀ : IsIntegral ℤ ((δ : K) * βK₀) ∧ house ((δ : K) * βK₀) ≤ G)
    {L h : ℕ} (hL : 1 ≤ L)
    (r : (Option ι → Fin (h ^ 2 + 1)) × Fin h)
    (t : Fin (L + 1) × (Option ι → Fin (L + 1))) :
    IsIntegral ℤ ((δ : K) ^ ((Fintype.card ι + 1) * h ^ 2 + (Fintype.card ι + 1) * L * h) *
        auxiliaryCoeff αK βK βK₀ (r.1 none : ℕ) (fun i ↦ (r.1 (some i) : ℕ))
          ((r.2 : ℕ) + 1) t) ∧
      house ((δ : K) ^ ((Fintype.card ι + 1) * h ^ 2 + (Fintype.card ι + 1) * L * h) *
          auxiliaryCoeff αK βK βK₀ (r.1 none : ℕ) (fun i ↦ (r.1 (some i) : ℕ))
            ((r.2 : ℕ) + 1) t) ≤
        siegelEntryBound (Fintype.card ι) G L h := by
  set k := Fintype.card ι
  set m₀ : ℕ := (r.1 none).val
  set m : ι → ℕ := fun i ↦ (r.1 (some i)).val
  set l : ℕ := (r.2 : ℕ) + 1
  set aTerm : ℕ := m₀ + ∑ i, m i + (k + 1) * L * l
  set a : ℕ := (k + 1) * h ^ 2 + (k + 1) * L * h
  have hm : m₀ + ∑ i, m i ≤ (k + 1) * h ^ 2 := by
    have hsum : ∑ o : Option ι, (r.1 o : ℕ) ≤ (k + 1) * h ^ 2 := by
      simpa [k] using univ.sum_le_card_nsmul (fun o ↦ (r.1 o : ℕ)) (h ^ 2)
        fun o _ ↦ Nat.le_of_lt_succ (r.1 o).isLt
    rwa [Fintype.sum_option] at hsum
  have hl1 : 1 ≤ l := Nat.succ_le_succ (Nat.zero_le _)
  have hlh : l ≤ h := r.2.isLt
  have haTerm : aTerm ≤ a := by
    have hmul : (k + 1) * L * l ≤ (k + 1) * L * h := Nat.mul_le_mul_left _ hlh
    omega
  refine ⟨IsIntegral.pow_mul_of_le (isIntegral_pow_mul_auxiliaryCoeff (fun o ↦ (hα o).1)
      (fun i ↦ (hβ i).1) hβ₀.1 m₀ m l t) (isIntegral_natCast δ) haTerm, ?_⟩
  have hterm := house_natCast_pow_mul_le_of_le haTerm hδG
    (house_pow_mul_auxiliaryCoeff_le hδG (fun o ↦ (hα o).2) (fun i ↦ (hβ i).2) hβ₀.2 m₀ m hl1 t)
  have hG := one_le_of_natCast_le hδ0 hδG
  have h2LG := one_le_two_mul_natCast_mul hL hG
  have hL1 : (1 : ℝ) ≤ L + 1 := by linarith
  have hGa : G ^ (a - aTerm) ≤ G ^ a := pow_le_pow_right₀ hG (Nat.sub_le a aTerm)
  refine hterm.trans ?_
  rw [siegelEntryBound_def]
  have hhl : (l : ℝ) ^ L ≤ (h : ℝ) ^ L := by gcongr
  calc G ^ (a - aTerm) * ((l : ℝ) ^ L * (2 * L * G) ^ (m₀ + ∑ i, m i) * G ^ ((k + 1) * L * l))
      ≤ G ^ a * ((h : ℝ) ^ L * (2 * L * G) ^ ((k + 1) * h ^ 2) * G ^ ((k + 1) * L * h)) := by
        gcongr
    _ ≤ G ^ a * ((L + 1) * (h : ℝ) ^ L * (2 * L * G) ^ ((k + 1) * h ^ 2) *
          G ^ ((k + 1) * L * h)) := by
        have h1 : (h : ℝ) ^ L ≤ (L + 1) * (h : ℝ) ^ L := le_mul_of_one_le_left (by positivity) hL1
        gcongr
    _ = _ := by ring

universe u

/-- **Existence of nonzero integral auxiliary coefficients** (Baker's Lemma 2): there is a
constant `C ≥ 1` depending only on `K` such that for all `ι`, all number field data
`(αK, βK, βK₀)` with denominator `δ ≠ 0` and house bound `G ≥ δ`, and all parameters `h ≥ 1` and
`L` satisfying `2 * (h ^ 2 + 1) ^ (Fintype.card ι + 1) * h ≤ (L + 1) ^ (Fintype.card ι + 2)`,
there exist algebraic integers `P (d, e) ∈ 𝓞 K`, not all zero, of house at most
`C * (L + 1) ^ (Fintype.card ι + 2) * siegelEntryBound (Fintype.card ι) G L h`, such that
`A_m(l) = 0` for all `m o ≤ h ^ 2` and `1 ≤ l ≤ h`. -/
theorem exists_auxiliaryCoefficients (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι : Type u} [Fintype ι] (αK : Option ι → K) (βK : ι → K) (βK₀ : K) {δ : ℕ}
        (hδ : δ ≠ 0) {G : ℝ} (hδG : (δ : ℝ) ≤ G)
        (hα : ∀ o, IsIntegral ℤ ((δ : K) * αK o) ∧ house ((δ : K) * αK o) ≤ G)
        (hβ : ∀ i, IsIntegral ℤ ((δ : K) * βK i) ∧ house ((δ : K) * βK i) ≤ G)
        (hβ₀ : IsIntegral ℤ ((δ : K) * βK₀) ∧ house ((δ : K) * βK₀) ≤ G)
        {L h : ℕ} (hh : 1 ≤ h)
        (hcard : 2 * ((h ^ 2 + 1) ^ (Fintype.card ι + 1) * h) ≤ (L + 1) ^ (Fintype.card ι + 2)),
        ∃ P : Fin (L + 1) × (Option ι → Fin (L + 1)) → 𝓞 K, P ≠ 0 ∧
          (∀ t, house (P t : K) ≤ C * ((L : ℝ) + 1) ^ (Fintype.card ι + 2) *
            siegelEntryBound (Fintype.card ι) G L h) ∧
          ∀ m₀ ≤ h ^ 2, ∀ m : ι → ℕ, (∀ i, m i ≤ h ^ 2) → ∀ l ∈ Icc 1 h,
            auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0 := by
  classical
  obtain ⟨C, hC₁, hC⟩ := exists_siegelConstant_linear.{u, u} K
  refine ⟨C, hC₁, fun {ι} _ αK βK βK₀ {δ} hδ {G} hδG hα hβ hβ₀ {L h} hh hcard ↦ ?_⟩
  have hL : 1 ≤ L := one_le_of_two_mul_le hh hcard
  have hG := one_le_of_natCast_le hδ hδG
  set a : ℕ := (Fintype.card ι + 1) * h ^ 2 + (Fintype.card ι + 1) * L * h
  let M : Matrix ((Option ι → Fin (h ^ 2 + 1)) × Fin h)
      (Fin (L + 1) × (Option ι → Fin (L + 1))) (𝓞 K) := fun r t ↦
    ⟨(δ : K) ^ a * auxiliaryCoeff αK βK βK₀ (r.1 none : ℕ) (fun i ↦ (r.1 (some i) : ℕ))
        ((r.2 : ℕ) + 1) t,
      (siegel_entry_spec hδ hδG hα hβ hβ₀ hL r t).1⟩
  have hM_coe (r' t) : (M r' t : K) = (δ : K) ^ a *
      auxiliaryCoeff αK βK βK₀ (r'.1 none : ℕ) (fun i ↦ (r'.1 (some i) : ℕ))
        ((r'.2 : ℕ) + 1) t :=
    RingOfIntegers.coe_mk (siegel_entry_spec hδ hδG hα hβ hβ₀ hL r' t).1
  have hM : ∀ r t, house (M r t : K) ≤ siegelEntryBound (Fintype.card ι) G L h := fun r t ↦
    (siegel_entry_spec hδ hδG hα hβ hβ₀ hL r t).2
  have hcardUnknowns : Fintype.card (Fin (L + 1) × (Option ι → Fin (L + 1))) =
      (L + 1) ^ (Fintype.card ι + 2) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option, ← pow_succ']
  have hcardEqs : Fintype.card ((Option ι → Fin (h ^ 2 + 1)) × Fin h) =
      (h ^ 2 + 1) ^ (Fintype.card ι + 1) * h := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  obtain ⟨P, hP0, hPM, hPhouse⟩ := hC M (one_le_siegelEntryBound hG hL hh)
    (by rw [hcardUnknowns]; exact Nat.one_le_pow _ _ (Nat.succ_pos L))
    (by rw [hcardEqs, hcardUnknowns]; exact hcard) hM
  refine ⟨P, hP0, fun t ↦ (hPhouse t).trans_eq ?_, fun m₀ hm₀ m hm l hl ↦ ?_⟩
  · rw [hcardUnknowns]
    push_cast
    ring
  · obtain ⟨hl1, hlh⟩ := mem_Icc.1 hl
    let r : (Option ι → Fin (h ^ 2 + 1)) × Fin h :=
      (fun o ↦ o.elim ⟨m₀, Nat.lt_succ_of_le hm₀⟩ fun i ↦ ⟨m i, Nat.lt_succ_of_le (hm i)⟩,
        ⟨l - 1, by omega⟩)
    have hrow : ∑ t, (M r t : K) * (P t : K) = 0 := by
      have hPMr := congrArg (algebraMap (𝓞 K) K) (congrFun hPM r)
      rw [Pi.zero_apply, map_zero, Matrix.mulVec, dotProduct, map_sum] at hPMr
      rwa [← Finset.sum_congr rfl fun t _ ↦ map_mul (algebraMap (𝓞 K) K) (M r t) (P t)]
    have hr_coe (t) : (M r t : K) = (δ : K) ^ a * auxiliaryCoeff αK βK βK₀ m₀ m l t := by
      rw [hM_coe r t, Nat.sub_add_cancel hl1]
      simp only [r, Option.elim_none, Option.elim_some]
    have hzero : (δ : K) ^ a * auxiliaryValue αK βK βK₀ L m₀ m l (fun t ↦ (P t : K)) = 0 := by
      rw [auxiliaryValue_apply, mul_sum, ← hrow]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [hr_coe t]
      ring
    exact (mul_eq_zero.1 hzero).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hδ))

end Siegel

/-- Extrapolation parameters for Baker's `p`-adic theorem: bundles the positivity of `h`, the
Siegel counting inequality, the initial and halving bounds on the sequences `S` and `R`, the
inductive extrapolation inequalities for `J < Kmax`, and the final Hermite-interpolation bound. -/
structure IsExtrapolationParameters (k D p : ℕ) (r₀ B G C lmin : ℝ) (L h Kmax : ℕ)
    (S R : ℕ → ℕ) : Prop where
  /-- The initial evaluation bound `h` is at least `1`. -/
  one_le_h : 1 ≤ h
  /-- Siegel's lemma counting inequality ensuring more unknowns than equations. -/
  counting : 2 * ((h ^ 2 + 1) ^ (k + 1) * h) ≤ (L + 1) ^ (k + 2)
  /-- Initial derivative order bound `S 0 ≤ h ^ 2`. -/
  initial_S : S 0 ≤ h ^ 2
  /-- Initial evaluation point bound `R 0 ≤ h`. -/
  initial_R : R 0 ≤ h
  /-- Halving bound `2 * S (J + 1) ≤ S J` along the induction `J < Kmax`. -/
  halving : ∀ J < Kmax, 2 * S (J + 1) ≤ S J
  /-- Inductive extrapolation bound comparing the Schwarz upper bound with Liouville's lower bound
  at each step `J < Kmax`. -/
  extrap : ∀ J < Kmax,
    B ^ S (J + 1) * r₀ ^ L * (((L : ℝ) + 1) ^ (k + 2) *
      (C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h) *
      (R (J + 1) : ℝ) ^ L * (2 * L * G) ^ S (J + 1) *
      G ^ ((k + 1) * L * R (J + 1))) ^ D <
    lmin ^ S (J + 1) * r₀ ^ (R J * S (J + 1))
  /-- Final Hermite-interpolation bound at `J = Kmax`. -/
  final :
    (C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h) ^ D * (p : ℝ) ^ L *
      (2 * G ^ ((k + 1) * L)) ^ (D * (L + 1) ^ (k + 2)) * r₀ ^ L <
    r₀ ^ (R Kmax * S Kmax)

/-- The degree bound `L` in `IsExtrapolationParameters` is at least `1`. -/
theorem IsExtrapolationParameters.one_le_L {k D p : ℕ} {r₀ B G C lmin : ℝ} {L h Kmax : ℕ}
    {S R : ℕ → ℕ} (hp : IsExtrapolationParameters k D p r₀ B G C lmin L h Kmax S R) :
    1 ≤ L :=
  one_le_of_two_mul_le hp.one_le_h hp.counting

end TauCeti.Baker
