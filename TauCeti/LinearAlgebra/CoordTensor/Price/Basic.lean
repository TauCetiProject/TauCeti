/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.CoordTensor.Basic
import Mathlib.Tactic.Linarith

/-!
# Prices of tensors on a finite set of parties

Let `ι` be a finite type of parties. A *price* on `ι` over `K` is a real function `H` on the
coordinate tensors on `ι` that, on nonzero tensors (some coordinate nonzero), is

* monotone under restriction: `U ≤ T` gives `H U ≤ H T`;
* additive under the Kronecker product: `H (T * U) = H T + H U`;
* bounded on ordinary sums by a *sum constant* `c ≥ 0`:
  `H (T + U) ≤ max (H T) (H U) + c` whenever `T`, `U` and their ordinary (coordinatewise) sum are
  nonzero tensors of one format.

The ordinary sum is the sum of coordinates in a fixed format, not the direct sum `+` of
`TauCeti.CoordTensor`; so the sum constant is stated on coordinate functions
(`TauCeti.HasSumConst`). The values at zero tensors are not constrained: the logarithm of a rank
is `-∞` there, which is no real number.

Over a field, with at least two parties, prices are the logarithms of the spectral points of
tensors, up to a nonnegative factor. That every price has this form is
`TauCeti.IsPrice.exists_mem_asymptoticSpectrum`, for a price that is positive at the diagonal tensor
`Δ(2)`, and `TauCeti.IsPrice.apply_eq_zero_of_apply_diagonal_eq_zero`, for a price that vanishes
there. The converse, that `c · log₂ F` is a price for every spectral point `F` and `c ≥ 0`, is not
proved in either file.

Local prices of tensors over a valued field, for the trivial absolute value, give prices on every
finite set of sites.

Proved here, from the definition: `H 1 = 0` by additivity; with at least one party, `H T ≥ 0` at a
tensor `T` with a unit coordinate, hence at every nonzero tensor over a field, because the unit
tensor `1` is then a restriction of `T`; and `H` takes one value on nonzero tensors that are
restrictions of each other. The sum constant also bounds direct sums, because the direct sum `T + U`
is the ordinary sum, in its format, of `T` and `U` each padded by a block of zeros, and these padded
tensors are equivalent to `T` and `U`.

## Main definitions

* `TauCeti.HasSumConst`: `c` is a sum constant of `H`.
* `TauCeti.IsPrice`: prices on a finite set of parties.

## Main results

* `TauCeti.IsPrice.apply_one`: a price vanishes at the unit tensor.
* `TauCeti.IsPrice.nonneg_of_isUnit_coeff`, `TauCeti.IsPrice.nonneg`: with at least one party, a
  price is nonnegative at a tensor with a unit coordinate, so on nonzero tensors over a field.
* `TauCeti.IsPrice.apply_eq_of_antisymmRel`: a price takes one value on nonzero tensors that are
  restrictions of each other.
* `TauCeti.IsPrice.apply_add_le`: with at least one party, the sum constant also bounds direct
  sums of nonzero tensors.
* `TauCeti.isPrice_zero`: the zero function is a price.

## References

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed. Prices
  as logarithms of spectral points are in Section 2.1, p. 7.
-/

public section

namespace TauCeti

open CoordTensor

variable {K ι : Type*}

section SumConst

variable [Zero K] [Add K]

/-- `c` is a *sum constant* of `H`: for nonzero tensors `T`, `U` of one format `d` whose ordinary
(coordinatewise) sum is nonzero, `H (T + U) ≤ max (H T) (H U) + c`. -/
def HasSumConst (H : CoordTensor K ι → ℝ) (c : ℝ) : Prop :=
  ∀ (d : ι → ℕ) (f g : (∀ i, Fin (d i)) → K), f ≠ 0 → g ≠ 0 → f + g ≠ 0 →
    H ⟨d, f + g⟩ ≤ max (H ⟨d, f⟩) (H ⟨d, g⟩) + c

/-- The defining property of a sum constant. -/
theorem hasSumConst_iff {H : CoordTensor K ι → ℝ} {c : ℝ} :
    HasSumConst H c ↔ ∀ (d : ι → ℕ) (f g : (∀ i, Fin (d i)) → K), f ≠ 0 → g ≠ 0 → f + g ≠ 0 →
      H ⟨d, f + g⟩ ≤ max (H ⟨d, f⟩) (H ⟨d, g⟩) + c :=
  Iff.rfl

/-- A larger number is again a sum constant. -/
theorem HasSumConst.mono {H : CoordTensor K ι → ℝ} {c c' : ℝ} (h : HasSumConst H c)
    (hc : c ≤ c') : HasSumConst H c' :=
  hasSumConst_iff.2 fun d f g hf hg hfg =>
    (hasSumConst_iff.1 h d f g hf hg hfg).trans (by linarith)

end SumConst

variable [CommSemiring K] [Fintype ι] [DecidableEq ι]

/-- A *price* on the parties `ι`: a real function on tensors that, on nonzero tensors, is monotone
under restriction, additive under the Kronecker product, and has a sum constant `c ≥ 0` for
ordinary sums of tensors of one format. -/
structure IsPrice (H : CoordTensor K ι → ℝ) : Prop where
  /-- Monotonicity under restriction on nonzero tensors. -/
  mono : ∀ {U T : CoordTensor K ι}, U.coeff ≠ 0 → T.coeff ≠ 0 → U.restrictLE T → H U ≤ H T
  /-- Additivity under the Kronecker product on nonzero tensors. -/
  map_mul : ∀ {T U : CoordTensor K ι}, T.coeff ≠ 0 → U.coeff ≠ 0 → H (T * U) = H T + H U
  /-- A sum constant for ordinary sums of nonzero tensors of one format. -/
  exists_hasSumConst : ∃ c : ℝ, 0 ≤ c ∧ HasSumConst H c

/-- The zero function is a price. -/
theorem isPrice_zero : IsPrice (0 : CoordTensor K ι → ℝ) where
  mono _ _ _ := le_rfl
  map_mul _ _ := (add_zero 0).symm
  exists_hasSumConst := ⟨0, le_rfl, hasSumConst_iff.2 fun _ _ _ _ _ _ => by simp⟩

namespace IsPrice

variable {H : CoordTensor K ι → ℝ}

/-- A price vanishes at the unit tensor `1`, since `1 * 1 = 1`. -/
theorem apply_one [Nontrivial K] (hH : IsPrice H) : H 1 = 0 := by
  have := hH.map_mul coeff_one_ne_zero coeff_one_ne_zero
  rw [mul_one] at this
  linarith

/-- A price takes one value on nonzero tensors that are restrictions of each other. -/
theorem apply_eq_of_antisymmRel (hH : IsPrice H) {U T : CoordTensor K ι}
    (h : AntisymmRel restrictLE U T) (hT : T.coeff ≠ 0) : H U = H T :=
  have hU : U.coeff ≠ 0 := h.2.coeff_ne_zero hT
  le_antisymm (hH.mono hU hT h.1) (hH.mono hT hU h.2)

/-- **The sum constant bounds direct sums.** With at least one party, a price with sum constant `c`
gives the direct sum `T + U` of two nonzero tensors at most the larger of their values plus `c`. -/
theorem apply_add_le [Nonempty ι] (hH : IsPrice H) {c : ℝ} (hc : HasSumConst H c)
    {T U : CoordTensor K ι} (hT : T.coeff ≠ 0) (hU : U.coeff ≠ 0) :
    H (T + U) ≤ max (H T) (H U) + c := by
  -- `T` and `U` padded to the format of `T + U` by the zero tensors of the formats of `U`, `T`.
  have h₁ : AntisymmRel restrictLE (T + ⟨U.dim, 0⟩) T :=
    antisymmRel_restrictLE_add_of_coeff_eq_zero T rfl
  have h₂ : AntisymmRel restrictLE (⟨T.dim, 0⟩ + U) U :=
    (antisymmRel_restrictLE_add_comm _ _).trans (antisymmRel_restrictLE_add_of_coeff_eq_zero U rfl)
  have hsum : (T + ⟨U.dim, 0⟩).coeff + (⟨T.dim, 0⟩ + U).coeff = (T + U).coeff := by
    funext x
    simp only [coeff_add, Pi.add_apply, Pi.zero_apply, dite_eq_ite, ite_self, add_zero, zero_add]
  have key := hasSumConst_iff.1 hc (T + U).dim _ _ (h₁.2.coeff_ne_zero hT)
    (h₂.2.coeff_ne_zero hU) (hsum ▸ (restrictLE_self_add T U).coeff_ne_zero hT)
  -- The tensors `⟨(T + U).dim, _⟩` of `key` are the padded tensors, whose formats agree with that
  -- of `T + U` by the definition of the direct sum.
  rw [hsum] at key
  rw [← hH.apply_eq_of_antisymmRel h₁ hT, ← hH.apply_eq_of_antisymmRel h₂ hU]
  exact key

/-- With at least one party, a price is nonnegative at a tensor with a unit coordinate: the unit
tensor `1` is a restriction of such a tensor, and `H 1 = 0`. -/
theorem nonneg_of_isUnit_coeff [Nontrivial K] [Nonempty ι] (hH : IsPrice H)
    {T : CoordTensor K ι} {x : ∀ p, Fin (T.dim p)} (hx : IsUnit (T.coeff x)) : 0 ≤ H T := by
  have hT : T.coeff ≠ 0 := fun h => hx.ne_zero (congrFun h x)
  exact hH.apply_one.symm.trans_le
    (hH.mono coeff_one_ne_zero hT (one_restrictLE_of_isUnit_coeff hx))

/-- With at least one party, a price over a field is nonnegative on nonzero tensors: every nonzero
coordinate is a unit. -/
theorem nonneg {K : Type*} [Semifield K] [Nonempty ι] {H : CoordTensor K ι → ℝ} (hH : IsPrice H)
    {T : CoordTensor K ι} (hT : T.coeff ≠ 0) : 0 ≤ H T := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact hH.nonneg_of_isUnit_coeff (IsUnit.mk0 _ hx)

end IsPrice

end TauCeti
