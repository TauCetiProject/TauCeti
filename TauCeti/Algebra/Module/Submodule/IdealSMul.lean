/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Localization.Submodule
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Lattices and ideal multiples

Let `A` be a ring and `K` an `A`-algebra, for example a local ring and its fraction field, let `L`
be an `A`-submodule of a `K`-module, and let `I` be an ideal of `A`. This file relates the submodule
`I • L` to `K`-linear maps, to the action of the elements of `K` that come from `I`, and, when `L`
is cyclic and `I` is in the Jacobson radical, to units of `A`.

## Main results

* `Submodule.map_mem_smul_of_forall_mem`: a `K`-linear map that carries `L` into `L'` carries
  `I • L` into `I • L'`.
* `Submodule.smul_mem_smul_of_mem_coeSubmodule`: the image of `I` in `K` carries `L` into `I • L`.
* `Submodule.exists_units_smul_eq_of_sub_mem_smul_span_singleton`: if `I` is in the Jacobson
  radical, a vector congruent to `x` modulo `I • span {x}` is a unit multiple of `x`.
-/

public section

namespace Submodule

/-- A linear map that carries `L` into `L'` carries `I • L` into `I • L'`. The map may be linear
over another semiring `K`, for example an algebra over `A`, as long as it is also `A`-linear. -/
theorem map_mem_smul_of_forall_mem {A K M N : Type*} [Semiring A] [Semiring K]
    [AddCommMonoid M] [Module K M] [Module A M] [AddCommMonoid N] [Module K N] [Module A N]
    [LinearMap.CompatibleSMul M N A K] {I : Ideal A} {L : Submodule A M} {L' : Submodule A N}
    (G : M →ₗ[K] N) (h : ∀ x ∈ L, G x ∈ L') {x : M} (hx : x ∈ I • L) : G x ∈ I • L' :=
  smul_comap_le_comap_smul (G.restrictScalars A) L' I
    (smul_mono_right I (show L ≤ L'.comap (G.restrictScalars A) from h) hx)

/-- If `a` is the image in the algebra `K` of an element of `I`, then `a • x ∈ I • L` for
`x ∈ L`. -/
theorem smul_mem_smul_of_mem_coeSubmodule {A K M : Type*} [CommSemiring A] [CommSemiring K]
    [Algebra A K] [AddCommMonoid M] [Module K M] [Module A M] [IsScalarTower A K M]
    {I : Ideal A} {L : Submodule A M} {a : K} (ha : a ∈ IsLocalization.coeSubmodule K I)
    {x : M} (hx : x ∈ L) : a • x ∈ I • L := by
  obtain ⟨b, hb, rfl⟩ := (IsLocalization.mem_coeSubmodule K I).1 ha
  rw [algebraMap_smul]
  exact smul_mem_smul hb hx

/-- If the left ideal `I` is contained in the Jacobson radical, then a vector congruent to `x`
modulo `I • span {x}` is a unit multiple of `x`. -/
theorem exists_units_smul_eq_of_sub_mem_smul_span_singleton {A M : Type*} [Ring A]
    [AddCommGroup M] [Module A M] {I : Ideal A} (hI : I ≤ Ring.jacobson A) {x y : M}
    (h : y - x ∈ I • span A {x}) : ∃ u : Aˣ, y = u • x := by
  obtain ⟨a, ha, h⟩ := mem_smul_span_singleton.1 (smul_mono_left hI h)
  have hu : IsUnit (a + 1) := by
    simpa [add_comm] using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (neg_mem ha)
  refine ⟨hu.unit, ?_⟩
  rw [Units.smul_def, IsUnit.unit_spec, add_smul, one_smul, h, sub_add_cancel]

end Submodule
