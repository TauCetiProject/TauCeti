/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Bounded sets of a weak topology

Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a pairing and let `E` carry the weak topology `σ(E, F)` of `B`, in
the sense of Mathlib's class `LinearMap.IsWeak`. Mathlib shows that the topology is given by the
seminorms `x ↦ ‖B x y‖` for `y : F` (`LinearMap.IsWeak.withSeminorms`), and that its continuous
linear functionals are exactly the `x ↦ B x y` (the instance `LinearMap.IsWeak.isCompatibleDual`,
used through `LinearMap.IsCompatibleDual.toStrongDual_surjective`). By the seminorm description,
a set is bounded for `σ(E, F)` exactly when each `x ↦ ‖B x y‖` is bounded above on it
(`LinearMap.IsWeak.isVonNBounded_iff`).

The boundedness criterion has no Mathlib counterpart. Stating it under `LinearMap.IsWeak` makes
it apply to every space whose topology is a weak topology, such as `WeakBilin B` with
`WeakBilin.pairing B`, `WeakSpace 𝕜 E` and `WeakDual 𝕜 E`, without passing through the
definitional equality between such a synonym and its underlying type.
-/

public section

namespace LinearMap.IsWeak

section NontriviallyNormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [hB : B.IsWeak]

include hB in
/-- A set is bounded for a weak topology `σ(E, F)` if and only if each functional `x ↦ B x y`
is bounded on it. -/
theorem isVonNBounded_iff {s : Set E} :
    Bornology.IsVonNBounded 𝕜 s ↔ ∀ y : F, BddAbove ((fun x ↦ ‖B x y‖) '' s) :=
  (withSeminorms B).isVonNBounded_iff_seminorm_bddAbove

end NontriviallyNormedField

end LinearMap.IsWeak
