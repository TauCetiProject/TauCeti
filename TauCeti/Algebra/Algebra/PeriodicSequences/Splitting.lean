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
import Mathlib.Data.Nat.Periodic

/-!
# Splitting and tensor exactness for periodic sequences

For a commutative semiring `R` and an `R`-algebra `S`, evaluating a periodic sequence at `0`
(`TauCeti.periodicSequences.evalZero`) is an `R`-linear retraction of `const R S`. When `S` has
torsion underlying additive monoid (`IsAddTorsion S`) — in particular whenever `(p : S) = 0` for a
positive integer `p` — the partial-sum operator `f ↦ (k ↦ ∑ i ∈ Finset.range k, f i)` preserves
periodicity and defines an `R`-linear endomorphism `TauCeti.periodicSequences.partialSums` of
`periodicSequences R S`.

When `R` is a commutative ring and `S` is a ring, `const ⊗ M` and `(σ - 1) ⊗ M` are exact at
`periodicSequences R S ⊗[R] M` for every `R`-module `M` (with no torsion assumption on `S` and no
flatness assumption on `M`), characterizing the fixed points of `σ ⊗ M` as the range of
`const ⊗ M`. When in addition `IsAddTorsion S`, `evalZero` and `partialSums` split the short exact
sequence `0 → S → periodicSequences R S →^{σ - 1} periodicSequences R S → 0` over `R`, making
`(σ - 1) ⊗ M` surjective as well.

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
  injectivity of `const ⊗ M`, surjectivity of `(σ - 1) ⊗ M` (under `IsAddTorsion S`), exactness of
  `const ⊗ M` and `(σ - 1) ⊗ M`, and characterization of the fixed points of `σ ⊗ M` as the range
  of `const ⊗ M`, for every `R`-module `M`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq.koszulExact_shift`).
  Generalized from `O♭`-algebras (characteristic `p`) to arbitrary `R`-algebras `S` (with
  `IsAddTorsion S` required only for `partialSums` and surjectivity of `(σ - 1) ⊗ M`) and
  arbitrary universes.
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

/-- The sequence `S ⊗[R] M → periodicSequences R S ⊗[R] M → periodicSequences R S ⊗[R] M` induced
by `const` and `σ - 1` is exact for every `R`-module `M`. -/
theorem rTensor_exact_const_shift_sub_id :
    Function.Exact ((const R S).toLinearMap.rTensor M)
      (((shift R S).toLinearMap - LinearMap.id).rTensor M) := by
  let q (N : ℕ) (hN : 0 < N) : periodicSequences R S →ₗ[R] periodicSequences R S :=
    { toFun f := ⟨fun k ↦ ∑ i ∈ range (k % N), f.val i,
        mem_periodicSequences_iff.mpr ⟨N, hN, fun k ↦ by simp [Nat.add_mod_right]⟩⟩
      map_add' _ _ := Subtype.ext <| funext fun _ ↦ by
        simp only [Subalgebra.coe_add, Pi.add_apply, sum_add_distrib]
      map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by
        simp only [RingHom.id_apply, Subalgebra.coe_smul, Pi.smul_apply, smul_sum] }
  let T (N : ℕ) (hN : 0 < N) : periodicSequences R S →ₗ[R] periodicSequences R S :=
    (const R S).toLinearMap.comp (evalZero R S) +
      (q N hN).comp ((shift R S).toLinearMap - LinearMap.id)
  have hT_fix : ∀ x : TensorProduct R (periodicSequences R S) M,
      ∃ N > 0, ∀ (N' : ℕ) (hN' : 0 < N'), N ∣ N' → (T N' hN').rTensor M x = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul f m =>
      obtain ⟨N, hN, hf⟩ := mem_periodicSequences_iff.mp f.property
      refine ⟨N, hN, fun N' hN' ⟨d, hd⟩ ↦ ?_⟩
      have hf' : Function.Periodic f.val N' := (hd.trans (mul_comm N d)) ▸ hf.nat_mul d
      have hTf : T N' hN' f = f := by
        ext k
        simp [T, q, -sum_sub_distrib, sum_range_sub, hf'.map_mod_nat]
      simp [LinearMap.rTensor_tmul, hTf]
    | add x y hx hy =>
      obtain ⟨N₁, hN₁, hx⟩ := hx
      obtain ⟨N₂, hN₂, hy⟩ := hy
      refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun N' hN' hdiv ↦ ?_⟩
      rw [map_add, hx N' hN' (dvd_of_mul_right_dvd hdiv), hy N' hN' (dvd_of_mul_left_dvd hdiv)]
  intro x
  constructor
  · intro hx
    obtain ⟨N, hN, hfix⟩ := hT_fix x
    refine ⟨(evalZero R S).rTensor M x, ?_⟩
    simpa [T, LinearMap.rTensor_comp, -LinearMap.rTensor_sub, hx] using hfix N hN dvd_rfl
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, shift_sub_id_comp_const,
      LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- The fixed points of `σ ⊗ M` on `periodicSequences R S ⊗[R] M` are precisely the range of
`const ⊗ M`, for every `R`-module `M`. -/
theorem rTensor_shift_eq_self_iff (x : TensorProduct R (periodicSequences R S) M) :
    (shift R S).toLinearMap.rTensor M x = x ↔
      x ∈ LinearMap.range ((const R S).toLinearMap.rTensor M) := by
  have hsub : (((shift R S).toLinearMap - LinearMap.id).rTensor M) x =
      (shift R S).toLinearMap.rTensor M x - x := by
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_id]
    simpa [LinearMap.id_apply] using
      LinearMap.sub_apply ((shift R S).toLinearMap.rTensor M) LinearMap.id x
  rw [← sub_eq_zero, ← hsub]
  exact rTensor_exact_const_shift_sub_id R S M x

end Tensor

end TauCeti.periodicSequences
