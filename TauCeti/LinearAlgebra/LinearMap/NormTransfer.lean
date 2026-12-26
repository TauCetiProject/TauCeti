/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import TauCeti.Algebra.BigOperators.Finset.Average
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# The linear algebra of the transfer

Let `c : A → B` be a linear map of modules over a semiring `R` that factors as `m ∘ l` through
a surjective `l : A → Q`, with a *norm* `ν : B → Q` such that `m ∘ ν = ∑ i, g i` for a finite
family `g`, and let `|ι|` be a unit in `R`. Then every vector fixed by all the `g i` lies in the
range of `c` (`LinearMap.mem_range_of_transfer`).

This is the algebraic step of the transfer for Galois coverings in `ℓ`-adic cohomology, where `c`,
`l`, `m`, `ν` and `g i` are the pull-backs along the maps of the transfer quotient
(`CategoryTheory.transferProj_comp_transferDescent`,
`CategoryTheory.transferProj_comp_transferNorm`, `CategoryTheory.transferNorm_comp_free`) and `ι`
is the group of the covering. The injectivity of `c` in that argument, from `ν ∘ c = |ι| • l`,
is `Function.Injective.of_comp_eq_nsmul`.

## Main statements

* `LinearMap.mem_range_of_transfer`.

## References

Adapted from the last steps of `New.Variety.ellAdicCohom.transfer` in
`src/Lib/Cohomology/Etale/ProperFunctors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

namespace LinearMap

variable {R A B Q : Type*} [Semiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] [AddCommMonoid Q] [Module R Q] {ι : Type*} [Fintype ι]

/-- **Transfer, range.** Let `c : A → B`, `l : A → Q`, `m : Q → B`, `ν : B → Q` and `g i : B → B`
be linear maps with `m ∘ l = c` and `m ∘ ν = ∑ i, g i`, where `l` is surjective and `|ι|` is a unit
in `R`. Then every `y : B` fixed by all `g i` lies in the range of `c`. -/
theorem mem_range_of_transfer {c : A →ₗ[R] B} {l : A →ₗ[R] Q} {m : Q →ₗ[R] B} {ν : B →ₗ[R] Q}
    {g : ι → B →ₗ[R] B} (hml : m ∘ₗ l = c) (hmν : m ∘ₗ ν = ∑ i, g i) (hl : Function.Surjective l)
    (hcard : IsUnit (Fintype.card ι : R)) {y : B} (hy : ∀ i, g i y = y) : y ∈ range c := by
  -- `x = l⁻¹ (|ι|⁻¹ • ν y)` has `c x = m (|ι|⁻¹ • ν y) = |ι|⁻¹ • ∑ i, g i y = y`, the last
  -- step by averaging the constant `y` (`Fintype.invOf_card_smul_sum_const`)
  let := hcard.invertible
  obtain ⟨x, hx⟩ := hl (⅟(Fintype.card ι : R) • ν y)
  refine mem_range.2 ⟨x, ?_⟩
  rw [← hml, comp_apply, hx, map_smul, ← comp_apply, hmν, LinearMap.sum_apply,
    Finset.sum_congr rfl fun i _ ↦ hy i, Fintype.invOf_card_smul_sum_const]

end LinearMap
