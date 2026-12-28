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
(`TauCeti.HasSumConst`). The values at zero tensors are not constrained, as the ranks of tensors
have junk values there. Prices are the logarithms of the spectral points of tensors, up to a
nonnegative factor; that correspondence is not proved here. Local prices of tensors over a valued
field, for the trivial absolute value, give prices on every finite set of sites.

Proved here, from the definition: `H 1 = 0` by additivity; `H T ≥ 0` at a tensor `T` with a unit
coordinate, hence at every nonzero tensor over a field, because the unit tensor `1` is then a
restriction of `T`; and `H` takes one value on tensors that are restrictions of each other.

## Main definitions

* `TauCeti.HasSumConst`: `c` is a sum constant of `H`.
* `TauCeti.IsPrice`: prices on a finite set of parties.

## Main results

* `TauCeti.IsPrice.apply_one`: a price vanishes at the unit tensor.
* `TauCeti.IsPrice.nonneg_of_isUnit_coeff`: a price is nonnegative at a tensor with a unit
  coordinate, so on nonzero tensors over a field.
* `TauCeti.IsPrice.apply_eq_of_restrictLE`: a price takes one value on tensors that are
  restrictions of each other.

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

namespace IsPrice

variable {H : CoordTensor K ι → ℝ}

/-- A price vanishes at the unit tensor `1`, since `1 * 1 = 1`. -/
theorem apply_one [Nontrivial K] (hH : IsPrice H) : H 1 = 0 := by
  have h11 : (1 * 1 : CoordTensor K ι) = 1 :=
    CoordTensor.ext (funext fun _ => by simp) fun x => by simp [coeff_mul]
  have h1 : (1 : CoordTensor K ι).coeff ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => ⟨0, by simp⟩, by simp⟩
  have := hH.map_mul h1 h1
  rw [h11] at this
  linarith

/-- A price takes one value on nonzero tensors that are restrictions of each other. -/
theorem apply_eq_of_restrictLE (hH : IsPrice H) {U T : CoordTensor K ι} (hUT : U.restrictLE T)
    (hTU : T.restrictLE U) (hT : T.coeff ≠ 0) : H U = H T := by
  have hU : U.coeff ≠ 0 := by
    intro hU
    obtain ⟨A, hA⟩ := restrictLE_iff.1 hTU
    exact hT (by rw [hA, hU, Matrix.mulVec_zero])
  exact le_antisymm (hH.mono hU hT hUT) (hH.mono hT hU hTU)

/-- With at least one party, a price is nonnegative at a tensor with a unit coordinate: the unit
tensor `1` is a restriction of such a tensor, and `H 1 = 0`. Over a field every nonzero coordinate
is a unit, so a price is nonnegative on nonzero tensors. -/
theorem nonneg_of_isUnit_coeff [Nontrivial K] [Nonempty ι] (hH : IsPrice H)
    {T : CoordTensor K ι} {x : ∀ p, Fin (T.dim p)} (hx : IsUnit (T.coeff x)) : 0 ≤ H T := by
  have hT : T.coeff ≠ 0 := fun h => hx.ne_zero (congrFun h x)
  have h1 : (1 : CoordTensor K ι).coeff ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => ⟨0, by simp⟩, by simp⟩
  have := hH.mono h1 hT (one_restrictLE_of_isUnit_coeff hx)
  rwa [hH.apply_one] at this

end IsPrice

end TauCeti
