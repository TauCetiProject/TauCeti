/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SignedAlternant
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
import Mathlib.Data.Int.Order.Units

/-!
# Signed alternants of dominant weights

Let `ε` label a finite set `ι`, and let `l` be a map from `ι` to a linear order that is injective
on each label. Call `κ : ι → ℤ` strictly dominant if it is strictly increasing in `l` on each label.
The strictly dominant exponents represent the regular orbits of the group `fiberSubgroup ε` of the
permutations that preserve the labels:

* the signed alternant of a strictly dominant `κ` has coefficient `1` at `κ` and `0` at every other
  strictly dominant exponent (`TauCeti.coeff_signedAlternant_of_forall_lt_imp_lt`);
* every exponent is, up to a permutation preserving the labels, increasing in `l` on each label
  (`TauCeti.exists_mem_fiberSubgroup_le`);
* a Weyl antisymmetric function vanishes at the exponents that take a value twice on a label
  (`TauCeti.IsWeylAntisymm.apply_eq_zero`).

Let `δ = TauCeti.lowerCount ε l`, the half sum of the positive roots up to a constant on each label.
Then `ν` is dominant, that is `TauCeti.IsKDominant` for the order opposite to `l`, if and only if
`ν + δ` is strictly dominant (`TauCeti.isKDominant_toDual_iff_add_lowerCount`). Hence an
antisymmetric function is determined by its values at the `ν + δ` with `ν` dominant. This is how the
multiplicity of an irreducible character is read off from one coefficient in Weyl's character
formula.

## Main results

* `TauCeti.IsKDominant.coeff_signedAlternant_add_lowerCount`: the coefficient of the alternant of
  `ν + δ` at `ν' + δ`, for dominant `ν` and `ν'`.
* `TauCeti.exists_isKDominant_forall_isWeylAntisymm`: the value of an antisymmetric function at any
  exponent is `0` or up to sign its value at some `ν + δ` with `ν` dominant.

## Provenance

Adapted from `New.Orbital.alternant_coeff_of_isKDominant` and
`New.Orbital.exists_sign_isKDominant` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the labels
are signs, `l` is integral and injective, and the coefficients are complex.
-/

public section

open Finset

namespace TauCeti

open AddMonoidAlgebra Equiv Function

variable {ι S α R : Type*} [LinearOrder α] {ε : ι → S} {l : ι → α}

variable [Fintype ι] [DecidableEq ι] [DecidableEq S] [Ring R]

/-- **Coefficients at dominant weights.** Let `l` be injective on each label and
`δ = TauCeti.lowerCount ε l`. For dominant `ν` and `ν'` the coefficient of the signed alternant of
`ν + δ` at `ν' + δ` is `1` if `ν' = ν`, and `0` otherwise. -/
theorem IsKDominant.coeff_signedAlternant_add_lowerCount (hl : Injective fun a ↦ (ε a, l a))
    {ν ν' : ι → ℤ} (hν : IsKDominant ε (OrderDual.toDual ∘ l) ν)
    (hν' : IsKDominant ε (OrderDual.toDual ∘ l) ν') :
    (signedAlternant R ε (ν + lowerCount ε l)).coeff (ν' + lowerCount ε l) =
      if ν' = ν then 1 else 0 := by
  rw [coeff_signedAlternant_of_forall_lt_imp_lt hl ((isKDominant_toDual_iff_add_lowerCount hl).1 hν)
    ((isKDominant_toDual_iff_add_lowerCount hl).1 hν')]
  simp only [add_left_inj]

/-- **Reduction to dominant weights.** Let `l` be injective on each label and
`δ = TauCeti.lowerCount ε l`. For every exponent `γ` there are `s` in `{-1, 0, 1}` and a dominant
weight `ν` such that `t γ = s * t (ν + δ)` for all Weyl antisymmetric functions `t`. -/
theorem exists_isKDominant_forall_isWeylAntisymm (R : Type*) [Ring R] [HasUniqueDiv R]
    (hl : Injective fun a ↦ (ε a, l a)) (γ : ι → ℤ) :
    ∃ (s : ℤ) (ν : ι → ℤ), |s| ≤ 1 ∧ IsKDominant ε (OrderDual.toDual ∘ l) ν ∧
      ∀ t : (ι → ℤ) → R, IsWeylAntisymm ε t → t γ = (s : R) * t (ν + lowerCount ε l) := by
  by_cases! hγ : ∃ i j, ε i = ε j ∧ γ i = γ j ∧ i ≠ j
  · obtain ⟨i, j, hε, hγ, hij⟩ := hγ
    exact ⟨0, 0, by simp, isKDominant_iff.2 fun _ _ _ _ ↦ le_rfl,
      fun t ht ↦ by simp [ht.apply_eq_zero hij hε hγ]⟩
  -- Otherwise sorting makes `γ` strictly increasing on each label.
  obtain ⟨w, hw, hle⟩ := exists_mem_fiberSubgroup_le hl γ
  have hεw := mem_fiberSubgroup.1 hw
  have hν : γ ∘ w - lowerCount ε l + lowerCount ε l = γ ∘ w := sub_add_cancel _ _
  refine ⟨Perm.sign w, γ ∘ w - lowerCount ε l, (Int.isUnit_iff_abs_eq.1 (Units.isUnit _)).le,
    (isKDominant_toDual_iff_add_lowerCount hl).2 fun a b hε hab ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hν]
    exact (hle a b hε hab.le).lt_of_ne fun h ↦ hab.ne (congrArg l (w.injective
      (hγ _ _ ((hεw a).trans (hε.trans (hεw b).symm)) h)))
  · rw [hν, ht.apply hw, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

end TauCeti
