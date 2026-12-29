/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Injective

/-!
# Injective differentials are open in the weak Whitney topology

For `C^n` maps `f : M → N` with `1 ≤ n` and finite-dimensional source model, injectivity of the
differential `df x` is an open condition on the pair `(f, x)`
(`TauCeti.isOpen_setOf_injective_mfderiv`): in fixed charts the derivative depends continuously on
the map and the point (`TauCeti.tendsto_fderivWithin_extChartAt`), and the injective linear maps
from a finite-dimensional space are open. Hence the maps with injective differential at every point
of a compact set form an open set (`TauCeti.isOpen_setOf_forall_injective_mfderiv`), and on a
compact manifold the immersions do.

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
  refine isOpen_iff_mem_nhds.mpr fun ⟨f, x⟩ h ↦ ?_
  -- Use the same two charts for all nearby maps and points.
  have hφ : Tendsto (extChartAt I x) (𝓝 x) (𝓝[(extChartAt I x).target] (extChartAt I x x)) := by
    rw [Tendsto, map_extChartAt_nhds, nhdsWithin_extChartAt_target_eq]
  have hψ : f ((extChartAt I x).symm (extChartAt I x x)) ∈ (extChartAt J (f x)).source := by
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source _
  have hd := tendsto_fderivWithin_extChartAt (f₀ := f) hn (mem_extChartAt_target x) hψ
  have hiff (g : C^n⟮I, M; J, N⟯) {y : M} (hy : y ∈ (extChartAt I x).source)
      (hgy : g y ∈ (extChartAt J (f x)).source) :
      Injective (fderivWithin 𝕜 (extChartAt J (f x) ∘ g ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x y)) ↔ Injective (mfderiv I J g y) := by
    rw [fderivWithin_congr_set (extChartAt_target_eventuallyEqSet' hy)]
    exact g.contMDiff.continuous.continuousAt.injective_fderivWithin_extChartAt_comp_iff hy hgy
  have hinj := hd.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
    ((hiff f (mem_extChartAt_source x) (mem_extChartAt_source (f x))).mpr h))
  have heval : Continuous (fun p : C^n⟮I, M; J, N⟯ × M ↦ p.1 p.2) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney
  have ht := (continuousAt_fst (p := (f, x))).tendsto.prodMk (hφ.comp continuousAt_snd.tendsto)
  filter_upwards [ht.eventually hinj,
    continuousAt_snd (extChartAt_source_mem_nhds (I := I) x),
    heval.continuousAt (extChartAt_source_mem_nhds (I := J) (f x))] with ⟨g, y⟩ hg hy hgy
  exact (hiff g hy hgy).mp hg

/-- For `C^n` maps with `1 ≤ n` and locally compact source model space, the maps with injective
differential at every point of a compact set form an open set for the weak Whitney topology. -/
theorem isOpen_setOf_forall_injective_mfderiv (hn : 1 ≤ n) {K : Set M} (hK : IsCompact K) :
    IsOpen {f : C^n⟮I, M; J, N⟯ | ∀ x ∈ K, Injective (mfderiv I J f x)} :=
  isOpen_iff_mem_nhds.mpr fun _ hf ↦ hK.eventually_forall_of_forall_eventually
    fun x hx ↦ (isOpen_setOf_injective_mfderiv hn).mem_nhds (hf x hx)

end TauCeti
