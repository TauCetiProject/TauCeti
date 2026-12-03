/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Submersion
public import TauCeti.Geometry.Manifold.Submersion.Fiber

/-!
# Regular holomorphic zero sets

`exists_local_holomorphic_fiber_parametrization` uses the holomorphic submersion
normal form to identify a local fiber with an open subset of the kernel of the complex
manifold derivative.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners ℂ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {f : M → N} {U : Set M} {x : M}

local notation "kerD" => LinearMap.ker
  (ContinuousLinearMap.toLinearMap (id (α := E →L[ℂ] F) (mfderiv I J f x)))

/-- A holomorphic map with surjective derivative at `x` has a local holomorphic parametrization
of the fiber over `f x`. The parametrization sends zero to `x`, its derivative there is the
inclusion of the kernel of `mfderiv`, and its inverse extends holomorphically to the ambient
neighborhood. -/
theorem exists_local_holomorphic_fiber_parametrization
    (hf : MDifferentiableOn I J f U) (hU : IsOpen U) (hx : x ∈ U)
    (hs : Surjective (mfderiv I J f x)) :
    ∃ (S : Set kerD) (V : Set M) (ψ : kerD → M) (ρ : M → kerD),
      IsOpen S ∧ 0 ∈ S ∧ IsOpen V ∧ x ∈ V ∧ ψ 0 = x ∧
      ContMDiffOn 𝓘(ℂ, kerD) I ω ψ S ∧ ContMDiffOn I 𝓘(ℂ, kerD) ω ρ V ∧
      LeftInvOn ρ ψ S ∧ ψ '' S = V ∩ f ⁻¹' {f x} ∧
      HasMFDerivAt 𝓘(ℂ, kerD) I ψ 0 (Submodule.subtypeL kerD) := by
  have h := hf.isSubmersionAtOfComplement_of_surjective_mfderiv hU hx (n := ω) (by simp) hs
  exact h.exists_local_fiber_parametrization (by simp)

end TauCeti
