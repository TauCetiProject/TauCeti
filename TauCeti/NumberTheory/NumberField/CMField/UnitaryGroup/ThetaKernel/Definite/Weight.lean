/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Edge
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.DefiniteBlockRule

/-!
# Weights of theta lifts to larger definite unitary groups

The theta lift along a character of `U(1)` of weight `c` takes forms of weight `(κ, e)` on a
definite unitary group of rank `n` to forms on a definite unitary group of larger rank `n'`. Here
`κ v h` is the number of columns of height `h` at the infinite place `v`, and `e v` the power of the
determinant. If `c ≤ e`, the weight of the lift is `(κ', a)`, where `κ'` agrees with `κ` below
height `n`, is `e - c` at height `n`, and `0` above: in terms of highest weights, `(λ₁, …, λ_n)`
goes to `(λ₁ - c + a, …, λ_n - c + a, a, …, a)`.
For `a = 0` this is `(λ₁ - c, …, λ_n - c, 0, …, 0)`.

## Main results

* `TauCeti.paramsCorrespond_one_one_iff_of_le`: a doubled Harish-Chandra parameter of `(κ, e)` in
  rank `n` corresponds, in the sense of `TauCeti.ParamsCorrespond`, exactly to the doubled
  parameters of `(κ', a)` in rank `n'`.

## References

* Adapted from `New.paramsCorrespond_of_isHCParam` in `src/Lib/GaloisRep/Main/ThetaLift.lean` of
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6` (Apache 2.0),
  which descends from lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField

namespace TauCeti

variable {E : Type*} [Field E] {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- **Weights of theta lifts to larger definite unitary groups.** Let `c ≤ e` and
`card ι < card ι'`. The doubled Harish-Chandra parameters `l` of the weights `(κ, e)` in rank
`card ι` correspond, for the signs `1` and the character shifts `a`, `c`, exactly to the doubled
parameters `l'` of the weights `(κ', a)` in rank `card ι'`, where `κ'` agrees with `κ` below height
`card ι`, is `e - c` at height `card ι` and `0` above. -/
theorem paramsCorrespond_one_one_iff_of_le {κ : InfinitePlace E → ℕ → ℕ}
    {e c a : InfinitePlace E → ℤ} (hc : c ≤ e) (hlt : Fintype.card ι < Fintype.card ι')
    {l : InfinitePlace E → ι → ℤ} {l' : InfinitePlace E → ι' → ℤ}
    (hl : ∀ v, IsDoubledHCParameter (κ v) (e v) (l v)) :
    ParamsCorrespond a c l l' 1 1 ↔ ∀ v, IsDoubledHCParameter
      (fun h ↦ if h < Fintype.card ι then κ v h
        else if h = Fintype.card ι then (e v - c v).toNat else 0) (a v) (l' v) := by
  rw [paramsCorrespond_iff]
  refine forall_congr' fun v ↦ ?_
  set κ' : ℕ → ℕ := fun h ↦ if h < Fintype.card ι then κ v h
    else if h = Fintype.card ι then (e v - c v).toNat else 0 with hκ'
  -- In rank `card ι` the weight `(κ, e)` is also `(κ', c + κ' (card ι))`.
  have h_top : c v + (κ' (Fintype.card ι) : ℤ) = e v := by
    have : c v ≤ e v := hc v
    simp only [hκ', lt_irrefl, ite_false, ite_true]
    omega
  have hl' : IsDoubledHCParameter κ' (c v + κ' (Fintype.card ι)) (l v) := by
    rw [h_top]
    exact (hl v).congr fun h _ hh ↦ by simp [hκ', hh]
  exact hl'.isBlockRule_one_one_iff hlt (fun h h₁ _ ↦ by
    simp [hκ', h₁.not_gt, h₁.ne']) _

end TauCeti
