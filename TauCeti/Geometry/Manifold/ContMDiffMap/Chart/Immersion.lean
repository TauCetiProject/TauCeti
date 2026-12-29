/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Injective

/-!
# Injective differentials are open in the weak Whitney topology

For `C^n` maps `f : M → N` with `1 ≤ n` and finite-dimensional source model, injectivity of the
differential `df x` is an open condition on the pair `(f, x)`
(`TauCeti.isOpen_setOf_injective_mfderiv`): in fixed charts the derivative depends continuously on
the map and the point (`TauCeti.isOpen_setOf_of_forall_fderivWithin_mem_iff`), and the injective
linear maps from a finite-dimensional space are open. Hence the maps with injective differential at
every point of a compact set form an open set (`TauCeti.isOpen_setOf_forall_injective_mfderiv`), and
on a compact manifold the immersions do.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, Theorem 1.1.
-/

public section

open Filter Function Set
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- For `C^n` maps with `1 ≤ n` and locally compact source model space, injectivity of the
differential is an open condition on the map and the point, for the weak Whitney topology. -/
theorem isOpen_setOf_injective_mfderiv (hn : 1 ≤ n) :
    IsOpen {p : C^n⟮I, M; J, N⟯ × M | Injective (mfderiv I J p.1 p.2)} := by
  have := FiniteDimensional.of_locallyCompactSpace 𝕜 (E := E)
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold J 1 N := IsManifold.of_le hn
  exact isOpen_setOf_of_forall_fderivWithin_mem_iff hn ContinuousLinearMap.isOpen_injective
    fun g _ _ _ hy hgy ↦ ContinuousAt.injective_fderivWithin_extChartAt_comp_extChartAt_symm_iff
      g.contMDiff.continuous.continuousAt hy hgy

/-- For `C^n` maps with `1 ≤ n` and locally compact source model space, the maps with injective
differential at every point of a compact set form an open set for the weak Whitney topology. -/
theorem isOpen_setOf_forall_injective_mfderiv (hn : 1 ≤ n) {K : Set M} (hK : IsCompact K) :
    IsOpen {f : C^n⟮I, M; J, N⟯ | ∀ x ∈ K, Injective (mfderiv I J f x)} :=
  isOpen_iff_mem_nhds.mpr fun _ hf ↦ hK.eventually_forall_of_forall_eventually
    fun x hx ↦ (isOpen_setOf_injective_mfderiv hn).mem_nhds (hf x hx)

end TauCeti
