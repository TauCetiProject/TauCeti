/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Algebra.Algebra.PeriodicSequences

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Splitting and tensor exactness for periodic sequences

For a commutative semiring `R` and an `R`-algebra `S`, evaluating a periodic sequence at `0`
(`TauCeti.periodicSequences.evalZero`) is an `R`-linear retraction of `const R S`. When `S` has
torsion underlying additive monoid (`IsAddTorsion S`) — in particular whenever `(p : S) = 0` for a
positive integer `p` — the partial-sum operator `f ↦ (k ↦ ∑ i ∈ Finset.range k, f i)` preserves
periodicity and defines an `R`-linear endomorphism `TauCeti.periodicSequences.partialSums` of
`periodicSequences R S`.

When `R` is a commutative ring and `S` is a ring with `IsAddTorsion S`, `evalZero` and
`partialSums` split the short exact sequence
`0 → S → periodicSequences R S →^{σ - 1} periodicSequences R S → 0` over `R`, where `σ = shift R S`.
Because it is split `R`-linearly, it remains short exact after tensoring on the right with any
`R`-module `M` (with no flatness assumption on `M`), giving the Koszul exactness of `const ⊗ M` and
`shift ⊗ M`.

## Main definitions

* `TauCeti.periodicSequences.evalZero`: `R`-linear evaluation at `0` on `periodicSequences R S`.
* `TauCeti.periodicSequences.partialSums`: for `IsAddTorsion S`, the `R`-linear partial-sum
  operator `f ↦ (k ↦ ∑ i ∈ Finset.range k, f i)` on `periodicSequences R S`.

## Main results

* `TauCeti.periodicSequences.evalZero_apply`, `TauCeti.periodicSequences.evalZero_comp_const`:
  evaluation at `0` and `evalZero ∘ const = id`.
* `TauCeti.periodicSequences.partialSums_apply_val`,
  `TauCeti.periodicSequences.shift_sub_id_comp_const`,
  `TauCeti.periodicSequences.shift_sub_id_comp_partialSums`,
  `TauCeti.periodicSequences.const_comp_evalZero_add_partialSums_comp_shift_sub_id`:
  the `R`-linear splitting identities for `const` and `σ - 1`.
* `TauCeti.periodicSequences.rTensor_const_injective`,
  `TauCeti.periodicSequences.rTensor_shift_sub_id_surjective`,
  `TauCeti.periodicSequences.rTensor_exact_const_shift_sub_id`,
  `TauCeti.periodicSequences.rTensor_shift_eq_self_iff`:
  short exactness of `const ⊗ M` and `(σ - 1) ⊗ M`, and characterization of the fixed points of
  `σ ⊗ M` as the range of `const ⊗ M`, for every `R`-module `M`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq.koszulExact_shift`).
  Generalized from `O♭`-algebras (characteristic `p`) to arbitrary `R`-algebras `S` with
  `IsAddTorsion S` and arbitrary universes.
-/

public section

open Finset

namespace TauCeti.periodicSequences

section Semiring

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]

/-- Evaluation at `0` on `periodicSequences R S`, as an `R`-linear map. -/
def evalZero : periodicSequences R S →ₗ[R] S where
  toFun f := f.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalZero_apply (f : periodicSequences R S) : evalZero R S f = f.val 0 := by rfl

/-- Evaluating a constant sequence at `0` recovers the constant (`evalZero ∘ const = id`). -/
@[simp]
theorem evalZero_comp_const :
    (evalZero R S).comp (const R S).toLinearMap = LinearMap.id := by
  ext c
  simp

/-- Tensoring the constant-sequence inclusion with any `R`-module `M` on the right is injective,
since `evalZero` provides an `R`-linear retraction. -/
theorem rTensor_const_injective (M : Type*) [AddCommMonoid M] [Module R M] :
    Function.Injective ((const R S).toLinearMap.rTensor M) := by
  refine Function.LeftInverse.injective (g := (evalZero R S).rTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, evalZero_comp_const, LinearMap.rTensor_id,
    LinearMap.id_apply]

/-- For an `R`-algebra `S` with torsion underlying additive monoid, the partial-sum operator
`f ↦ (k ↦ ∑ i ∈ range k, f i)` preserves periodicity and defines an `R`-linear endomorphism of
`periodicSequences R S`. -/
def partialSums (hS : IsAddTorsion S) : periodicSequences R S →ₗ[R] periodicSequences R S where
  toFun f := ⟨fun k ↦ ∑ i ∈ range k, f.val i,
    mem_periodicSequences_iff.mpr <| mem_periodicSequencesAddSubmonoid_iff.mp <|
      periodicSequencesAddSubmonoid.partialSum_mem hS <|
        mem_periodicSequencesAddSubmonoid_iff.mpr <| mem_periodicSequences_iff.mp f.property⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by
    simp only [Subalgebra.coe_add, Pi.add_apply, sum_add_distrib]
  map_smul' r _ := Subtype.ext <| funext fun _ ↦ by
    simp only [RingHom.id_apply, Subalgebra.coe_smul, Pi.smul_apply, smul_sum]

@[simp]
theorem partialSums_apply_val (hS : IsAddTorsion S) (f : periodicSequences R S) (k : ℕ) :
    (partialSums R S hS f).val k = ∑ i ∈ range k, f.val i := by rfl

end Semiring

section Torsion

variable (R S : Type*) [CommRing R] [Ring S] [Algebra R S]

/-- Constant sequences lie in the kernel of `σ - 1`, i.e. `(σ - 1) ∘ const = 0`. -/
@[simp]
theorem shift_sub_id_comp_const :
    ((shift R S).toLinearMap - LinearMap.id).comp (const R S).toLinearMap = 0 := by
  ext c k
  simp

/-- The partial-sum operator is a right inverse of `σ - 1`, i.e. `(σ - 1) ∘ partialSums = id`. -/
@[simp]
theorem shift_sub_id_comp_partialSums (hS : IsAddTorsion S) :
    ((shift R S).toLinearMap - LinearMap.id).comp (partialSums R S hS) = LinearMap.id := by
  ext f k
  simp [sum_range_succ]

/-- The `R`-linear splitting identity `const ∘ evalZero + partialSums ∘ (σ - 1) = id`. -/
theorem const_comp_evalZero_add_partialSums_comp_shift_sub_id (hS : IsAddTorsion S) :
    (const R S).toLinearMap.comp (evalZero R S) +
      (partialSums R S hS).comp ((shift R S).toLinearMap - LinearMap.id) = LinearMap.id := by
  ext f k
  simp [← sum_sub_distrib, sum_range_sub]

end Torsion

section Tensor

variable (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
variable (M : Type*) [AddCommMonoid M] [Module R M]

/-- When `IsAddTorsion S`, `(σ - 1) ⊗ M` is surjective on `periodicSequences R S ⊗[R] M` for every
`R`-module `M`, with section `partialSums ⊗ M`. -/
theorem rTensor_shift_sub_id_surjective (hS : IsAddTorsion S) :
    Function.Surjective (((shift R S).toLinearMap - LinearMap.id).rTensor M) := by
  refine Function.RightInverse.surjective (g := (partialSums R S hS).rTensor M) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, shift_sub_id_comp_partialSums,
    LinearMap.rTensor_id, LinearMap.id_apply]

/-- When `IsAddTorsion S`, the sequence
`S ⊗[R] M → periodicSequences R S ⊗[R] M → periodicSequences R S ⊗[R] M` induced by `const` and
`σ - 1` is exact for every `R`-module `M`. -/
theorem rTensor_exact_const_shift_sub_id (hS : IsAddTorsion S) :
    Function.Exact ((const R S).toLinearMap.rTensor M)
      (((shift R S).toLinearMap - LinearMap.id).rTensor M) := by
  intro x
  constructor
  · intro hx
    refine ⟨(evalZero R S).rTensor M x, ?_⟩
    simpa [LinearMap.rTensor_comp, -LinearMap.rTensor_sub, hx] using
      LinearMap.congr_fun
        (congrArg (LinearMap.rTensor M)
          (const_comp_evalZero_add_partialSums_comp_shift_sub_id R S hS)) x
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, shift_sub_id_comp_const,
      LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- When `IsAddTorsion S`, the fixed points of `σ ⊗ M` on `periodicSequences R S ⊗[R] M` are
precisely the range of `const ⊗ M`, for every `R`-module `M`. -/
theorem rTensor_shift_eq_self_iff (hS : IsAddTorsion S)
    (x : TensorProduct R (periodicSequences R S) M) :
    (shift R S).toLinearMap.rTensor M x = x ↔
      x ∈ LinearMap.range ((const R S).toLinearMap.rTensor M) := by
  have hsub : (((shift R S).toLinearMap - LinearMap.id).rTensor M) x =
      (shift R S).toLinearMap.rTensor M x - x := by
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_id]
    simpa [LinearMap.id_apply] using
      LinearMap.sub_apply ((shift R S).toLinearMap.rTensor M) LinearMap.id x
  rw [← sub_eq_zero, ← hsub]
  exact rTensor_exact_const_shift_sub_id R S M hS x

end Tensor

end TauCeti.periodicSequences
