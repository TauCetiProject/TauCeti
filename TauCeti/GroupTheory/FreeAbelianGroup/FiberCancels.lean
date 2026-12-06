/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.Module.BigOperators

/-!
# Fiberwise cancellation in free abelian groups

Given integer weights `m : I → ℤ` on a finite index type `I` and a map `v : I → V`, the predicate
`TauCeti.FiberCancels m v` expresses that the formal sum
`∑ i, m i • FreeAddCommGroup.of (v i)` vanishes in `FreeAddCommGroup V`
(`TauCeti.fiberCancels_def`),
equivalently that the weights sum to zero on every fiber `v⁻¹(x)`
(`TauCeti.fiberCancels_iff_sum_fiber_eq_zero`). Cancellation descends along any map factoring
through `v` (`TauCeti.FiberCancels.mono`) and in particular under postcomposition
(`TauCeti.FiberCancels.comp`).

## Main definitions and results

* `TauCeti.FiberCancels`, `TauCeti.fiberCancels_def`: fiberwise cancellation
  `∑ i, m i • FreeAddCommGroup.of (v i) = 0` and its defining characterization.
* `TauCeti.FiberCancels.mono`: cancellation descends along `Function.FactorsThrough v' v`.
* `TauCeti.FiberCancels.comp`: postcomposing `v` preserves fiberwise cancellation.
* `TauCeti.FiberCancels.sum_zsmul_eq_zero`: evaluating a cancelling formal sum in any additive
  commutative group yields zero.
* `TauCeti.fiberCancels_iff_sum_fiber_eq_zero`: equivalence with vanishing of the sum of
  weights on each fiber.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.Cancels`, `New.Variety.Cancels.mono`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Generalized here to arbitrary finite index types and
  target types.
-/

public section

namespace TauCeti

variable {I V V' : Type*} [Fintype I]

/-- The integer weights `m : I → ℤ` cancel on every fiber of `v : I → V`, i.e.,
`∑ i, m i • FreeAddCommGroup.of (v i) = 0` in `FreeAddCommGroup V`. -/
def FiberCancels (m : I → ℤ) (v : I → V) : Prop :=
  ∑ i : I, m i • FreeAddCommGroup.of (v i) = 0

/-- Defining characterization of `FiberCancels` as vanishing of the formal sum in
`FreeAddCommGroup V`. -/
theorem fiberCancels_def {m : I → ℤ} {v : I → V} :
    FiberCancels m v ↔ ∑ i : I, m i • FreeAddCommGroup.of (v i) = 0 :=
  Iff.rfl

/-- If `m` cancels on the fibers of `v` and `v'` factors through `v`, then `m` cancels on `v'`. -/
theorem FiberCancels.mono {m : I → ℤ} {v : I → V} {v' : I → V'} (h : FiberCancels m v)
    (hv : Function.FactorsThrough v' v) : FiberCancels m v' := by
  let g : V → FreeAddCommGroup V' := Function.extend v (FreeAddCommGroup.of ∘ v') 0
  have hg (i : I) : g (v i) = FreeAddCommGroup.of (v' i) :=
    (hv.comp_left FreeAddCommGroup.of).extend_apply 0 i
  rw [fiberCancels_def] at h ⊢
  calc ∑ i : I, m i • FreeAddCommGroup.of (v' i)
      = FreeAddCommGroup.lift g (∑ i : I, m i • FreeAddCommGroup.of (v i)) := by
        simp [map_sum, map_zsmul, FreeAddCommGroup.lift_apply_of, hg]
    _ = 0 := by rw [h, map_zero]

/-- Postcomposing `v` with any function preserves fiberwise cancellation. -/
theorem FiberCancels.comp {m : I → ℤ} {v : I → V} (h : FiberCancels m v) (g : V → V') :
    FiberCancels m (g ∘ v) :=
  h.mono fun _ _ hij ↦ congrArg g hij

/-- Evaluating a cancelling formal sum in any additive commutative group `A` along `f : V → A`
gives `∑ i, m i • f (v i) = 0`. -/
theorem FiberCancels.sum_zsmul_eq_zero {A : Type*} [AddCommGroup A] {m : I → ℤ} {v : I → V}
    (h : FiberCancels m v) (f : V → A) : ∑ i : I, m i • f (v i) = 0 := by
  simpa [map_sum, map_zsmul, FreeAddCommGroup.lift_apply_of] using
    congrArg (FreeAddCommGroup.lift f) (fiberCancels_def.mp h)

/-- Weights `m` cancel on `v` iff the sum of `m i` over each fiber `v⁻¹(x)` is zero. -/
theorem fiberCancels_iff_sum_fiber_eq_zero [DecidableEq V] {m : I → ℤ} {v : I → V} :
    FiberCancels m v ↔ ∀ x : V, ∑ i ∈ Finset.univ.filter (fun i ↦ v i = x), m i = 0 := by
  refine ⟨fun h x ↦ by
    simpa [Finset.sum_filter] using h.sum_zsmul_eq_zero (fun y : V ↦ if y = x then (1 : ℤ) else 0),
    fun hx ↦ ?_⟩
  classical
  rw [fiberCancels_def, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image v) (g := v)
    (fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).right],
    ← Finset.sum_smul, hx x, zero_zsmul]

end TauCeti
