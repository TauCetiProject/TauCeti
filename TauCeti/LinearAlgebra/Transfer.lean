/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# The linear algebra of the transfer

Let `c : A → B` be a linear map of vector spaces over a field `K` that factors as `m ∘ l` through a
bijection `l : A → Q`, with a *norm* `ν : B → Q` such that `ν ∘ c = |ι| • l` and
`m ∘ ν = ∑ i, g i` for a finite family `g`. If `|ι|` is invertible in `K`, then `c` is injective
and every vector fixed by all the `g i` lies in the image of `c`.

This is the algebraic step of the transfer for Galois coverings in `ℓ`-adic cohomology
(ShortGRH, CohomologyOfFunctorsOnTestRings §3.5 (b)), where `c`, `l`, `m`, `ν` and `g i` are the
pull-backs along the maps of the transfer quotient
(`CategoryTheory.transferProj_comp_transferDescent`,
`CategoryTheory.transferProj_comp_transferNorm`, `CategoryTheory.transferNorm_comp_free`) and `ι`
is the group of the covering.

## Main statements

* `LinearMap.injective_and_mem_range_of_transfer`.

## References

Adapted from the last steps of `New.Variety.ellAdicCohom.transfer` in
`src/Lib/Cohomology/Etale/ProperFunctors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

namespace LinearMap

variable {K A B Q : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup Q] [Module K Q] {ι : Type*} [Fintype ι]

/-- **Transfer.** Let `c : A → B`, `l : A → Q`, `m : Q → B`, `ν : B → Q` and `g i : B → B` be linear
maps with `m ∘ l = c`, `m ∘ ν = ∑ i, g i` and `ν ∘ c = |ι| • l`, where `l` is bijective and `|ι|` is
nonzero in `K`. Then `c` is injective, and every `y : B` fixed by all `g i` lies in the range of
`c`. -/
theorem injective_and_mem_range_of_transfer (c : A →ₗ[K] B) (l : A →ₗ[K] Q) (m : Q →ₗ[K] B)
    (ν : B →ₗ[K] Q) (g : ι → B →ₗ[K] B) (hml : m ∘ₗ l = c) (hmν : m ∘ₗ ν = ∑ i, g i)
    (hνc : ν ∘ₗ c = Fintype.card ι • l) (hl : Function.Bijective l)
    (hcard : (Fintype.card ι : K) ≠ 0) :
    Function.Injective c ∧ ∀ y : B, (∀ i, g i y = y) → y ∈ Set.range c := by
  have hνc' (x : A) : ν (c x) = (Fintype.card ι : K) • l x := by
    simpa [Nat.cast_smul_eq_nsmul] using congrArg (· x) hνc
  refine ⟨fun x x' hx ↦ hl.injective ?_, fun y hy ↦ ?_⟩
  · -- `|ι| • l x = ν (c x) = ν (c x') = |ι| • l x'`
    have h := hνc' x
    rw [hx, hνc' x'] at h
    have h' := congrArg ((Fintype.card ι : K)⁻¹ • ·) h
    simpa only [smul_smul, inv_mul_cancel₀ hcard, one_smul] using h'.symm
  · -- `x = l⁻¹ (|ι|⁻¹ • ν y)` has `c x = m (|ι|⁻¹ • ν y) = |ι|⁻¹ • ∑ i, g i y = y`
    obtain ⟨x, hx⟩ := hl.surjective ((Fintype.card ι : K)⁻¹ • ν y)
    refine ⟨x, ?_⟩
    rw [← hml, comp_apply, hx, map_smul, ← comp_apply, hmν]
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun i _ ↦ hy i, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hcard, one_smul]

end LinearMap
