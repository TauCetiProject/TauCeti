/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Generator

/-!
# Relative Hopf module structures on a graded ring with connected spectrum

Let `(A, 𝒜)` be a `ℤ`-graded commutative ring, made a comodule algebra over `R[ℤ] = R[T;T⁻¹]` by
`TauCeti.GradedAlgebra.comoduleAlgebra`. By `TauCeti.GradedAlgebra.relativeHopfModuleEquiv`, a
relative Hopf module structure on the `A`-module `A` is a grading of `A` compatible with `𝒜`.
When the prime spectrum of `A` is connected, such a grading has a homogeneous unit
(`TauCeti.GradedAlgebra.exists_isUnit_mem_of_connected`), so the coaction has a unit `u` of some
weight `d`.

## Main results

* `TauCeti.GradedAlgebra.exists_isUnit_coact_eq_of_connected`: over a `ℤ`-graded commutative ring
  with connected spectrum, every relative Hopf module structure on `A` itself has a unit of
  some weight.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Chapter 1, §3
  (linearisations of line bundles).
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedAlgebra

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  [GradedAlgebra 𝒜] [PreconnectedSpace (PrimeSpectrum A)]

/-- **On a connected spectrum, a relative Hopf module structure on `A` has a homogeneous unit.**
Over a `ℤ`-graded commutative ring `(A, 𝒜)` with connected prime spectrum, every relative Hopf
module structure on the `A`-module `A`, over the comodule algebra of `𝒜`, has a unit `u` of some
weight `d`; multiplication by `u` then identifies it with the shift of `𝒜` by `-d`
(`TauCeti.eq_map_mulLeft_of_isUnit_mem`). -/
theorem exists_isUnit_coact_eq_of_connected (c : Comodule R (AddMonoidAlgebra R ℤ) A)
    (hc : letI := comoduleAlgebra 𝒜; letI := c;
      IsRelativeHopfModule R (AddMonoidAlgebra R ℤ) A A) :
    ∃ d : ℤ, ∃ u : A, IsUnit u ∧ c.coact u = u ⊗ₜ[R] AddMonoidAlgebra.single d 1 := by
  have hℳ := (relativeHopfModuleEquiv 𝒜 A ⟨c, hc⟩).property
  rw [coe_relativeHopfModuleEquiv_apply] at hℳ
  obtain ⟨hint, hsmul⟩ := hℳ
  let := c
  let := hint.chooseDecomposition
  obtain ⟨d, u, hu, hmem⟩ := exists_isUnit_mem_of_connected 𝒜 (Comodule.addWeightSpace R ℤ A)
  exact ⟨d, u, hu, Comodule.mem_addWeightSpace.mp hmem⟩

end TauCeti.GradedAlgebra
