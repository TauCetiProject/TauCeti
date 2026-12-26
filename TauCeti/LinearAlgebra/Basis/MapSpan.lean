/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Linear maps and multiples of spans over a smaller ring

Let `M` and `N` be modules over a ring `K` and over a ring `O` with compatible actions, for instance
vector spaces over the fraction field of `O`, and let `I` be an ideal of `O`. A `K`-linear map that
sends an `O`-submodule `L` of `M` into an `O`-submodule `L'` of `N` sends `I • L` into `I • L'`.
This file states this for submodules and for the `O`-spans of families, and constructs a retraction
of a linear map that sends a basis to different members of another basis.

## Main results

* `Submodule.map_mem_smul`: the statement for submodules.
* `Submodule.map_mem_smul_span_range`: the statement for the `O`-spans of two families.
* `Submodule.map_mem_smul_span_range_of_eq_zero`: the case of a map that sends some members of the
  first family to the members of the second and the others to `0`.
* `Module.Basis.exists_leftInverse_of_apply_eq`: the retraction.
-/

public section

namespace Submodule

variable {O K M N ν ν' : Type*} [Semiring O] [Semiring K] [AddCommMonoid M] [AddCommMonoid N]
  [Module O M] [Module K M] [Module O N] [Module K N] [LinearMap.CompatibleSMul M N O K]

/-- A `K`-linear map that sends an `O`-submodule `L` into an `O`-submodule `L'` sends `I • L` into
`I • L'`, for every ideal `I` of `O`. -/
theorem map_mem_smul {L : Submodule O M} {L' : Submodule O N} {g : M →ₗ[K] N}
    (hg : ∀ x ∈ L, g x ∈ L') {I : Ideal O} {x : M} (hx : x ∈ I • L) : g x ∈ I • L' := by
  have hle : L ≤ L'.comap (g.restrictScalars O) := fun y hy => by simpa using hg y hy
  simpa using smul_comap_le_comap_smul (g.restrictScalars O) L' I (smul_mono_right I hle hx)

/-- A `K`-linear map that sends the members of a family `v` into the `O`-span of a family `w` sends
`I` times the `O`-span of `v` into `I` times the `O`-span of `w`, for every ideal `I` of `O`. -/
theorem map_mem_smul_span_range {v : ν → M} {w : ν' → N} {g : M →ₗ[K] N}
    (hg : ∀ n, g (v n) ∈ span O (Set.range w)) {I : Ideal O} {x : M}
    (hx : x ∈ I • span O (Set.range v)) : g x ∈ I • span O (Set.range w) := by
  have hle : span O (Set.range v) ≤ (span O (Set.range w)).comap (g.restrictScalars O) :=
    span_le.mpr (Set.range_subset_iff.mpr fun n => by simpa using hg n)
  exact map_mem_smul (fun y hy => by simpa using hle hy) hx

/-- A `K`-linear map that sends the members `v (e j)` of a family `v` to `w j`, and the members with
index outside the range of `e` to `0`, sends `I` times the `O`-span of `v` into `I` times the
`O`-span of `w`, for every ideal `I` of `O`. -/
theorem map_mem_smul_span_range_of_eq_zero {v : ν → M} {w : ν' → N} {e : ν' → ν} {g : M →ₗ[K] N}
    (hg : ∀ j, g (v (e j)) = w j) (hg0 : ∀ n ∉ Set.range e, g (v n) = 0) {I : Ideal O} {x : M}
    (hx : x ∈ I • span O (Set.range v)) : g x ∈ I • span O (Set.range w) := by
  refine map_mem_smul_span_range (fun n => ?_) hx
  by_cases hn : n ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hn
    exact hg j ▸ subset_span ⟨j, rfl⟩
  · exact hg0 n hn ▸ zero_mem _

end Submodule

namespace Module.Basis

variable {K M N ν ν' : Type*} [Semiring K] [AddCommMonoid M] [AddCommMonoid N] [Module K M]
  [Module K N]

/-- Let `g` be a linear map that sends the members `b' j` of a basis to different members `b (e j)`
of a basis `b`. Then `g` has a left inverse that sends `b (e j)` to `b' j` and the other members of
`b` to `0`. -/
theorem exists_leftInverse_of_apply_eq (b : Basis ν K M) (b' : Basis ν' K N) {e : ν' → ν}
    (he : Function.Injective e) {g : N →ₗ[K] M} (hg : ∀ j, g (b' j) = b (e j)) :
    ∃ r : M →ₗ[K] N, r ∘ₗ g = LinearMap.id ∧ (∀ j, r (b (e j)) = b' j) ∧
      ∀ n ∉ Set.range e, r (b n) = 0 := by
  let r : M →ₗ[K] N := b.constr ℕ (Function.extend e b' 0)
  have hr (j : ν') : r (b (e j)) = b' j := by simp [r, he.extend_apply]
  exact ⟨r, b'.ext fun j => by simp [hg, hr], hr, fun n hn => by
    simp [r, Function.extend_apply' _ _ _ hn]⟩

end Module.Basis
