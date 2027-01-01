/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Vanishing of the differential in the weak Whitney topology

Let the source model space `E` be locally compact and `n ≥ 1`. For `C^n` maps, the pairs
`(f, x)` at which `df x = 0` form a closed set.
This uses joint continuity in fixed charts (`TauCeti.isOpen_setOf_of_forall_fderivWithin_mem_iff`),
including at boundary points, where one must differentiate within the chart target.

Consequently one can impose open conditions on `(x, f x)` at all zeros of the differential
in a compact set (`TauCeti.isOpen_setOf_forall_mfderiv_eq_zero_imp`); on a compact manifold, in
particular, confining the zeros of the differential to an open set is an open condition
(`TauCeti.isOpen_setOf_forall_mfderiv_eq_zero_imp_mem`). For real functions this controls both
the location and the values of critical points under perturbations, without assuming
nondegeneracy.
-/

public section

open Filter Set
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- For `C^n` maps with `n ≥ 1` and locally compact source model space `E`, the zero locus
of the differential is closed jointly in the map and the point in the weak Whitney topology. -/
theorem isClosed_setOf_mfderiv_eq_zero (hn : 1 ≤ n) :
    IsClosed {p : C^n⟮I, M; J, N⟯ × M | mfderiv I J p.1 p.2 = 0} := by
  have : IsManifold I 1 M := IsManifold.of_le hn
  have : IsManifold J 1 N := IsManifold.of_le hn
  exact isOpen_compl_iff.mp <| isOpen_setOf_of_forall_fderivWithin_mem_iff hn isOpen_ne
    fun g _ _ _ hy hgy ↦ (ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
      g.contMDiff.continuous.continuousAt hy hgy).not

/-- For `C^n` maps with `n ≥ 1` and locally compact source model space `E`, requiring
`(x, f x) ∈ U` wherever `df x = 0` in a compact set is weak Whitney open for open `U`. -/
theorem isOpen_setOf_forall_mfderiv_eq_zero_imp (hn : 1 ≤ n) {K : Set M} (hK : IsCompact K)
    {U : Set (M × N)} (hU : IsOpen U) :
    IsOpen {f : C^n⟮I, M; J, N⟯ | ∀ x ∈ K, mfderiv I J f x = 0 → (x, f x) ∈ U} := by
  have hopen : IsOpen {p : C^n⟮I, M; J, N⟯ × M | mfderiv I J p.1 p.2 = 0 → (p.2, p.1 p.2) ∈ U} := by
    simp only [imp_iff_not_or, ofPred_or]
    exact (isClosed_setOf_mfderiv_eq_zero hn).isOpen_compl.union
      (hU.preimage (continuous_snd.prodMk ContMDiffMap.continuous_eval_manifoldWeakWhitney))
  exact isOpen_iff_mem_nhds.mpr fun f hf ↦ hK.eventually_forall_of_forall_eventually
    fun x hx ↦ hopen.mem_nhds (hf x hx)

/-- On a compact manifold and for `n ≥ 1`, the `C^n` maps whose differential vanishes only in a
given open set `O` form an open set in the weak Whitney topology. For real functions these are
the functions all of whose critical points lie in `O`. -/
theorem isOpen_setOf_forall_mfderiv_eq_zero_imp_mem [CompactSpace M] (hn : 1 ≤ n) {O : Set M}
    (hO : IsOpen O) : IsOpen {f : C^n⟮I, M; J, N⟯ | ∀ x, mfderiv I J f x = 0 → x ∈ O} := by
  have h := isOpen_setOf_forall_mfderiv_eq_zero_imp (I := I) (J := J) hn hO.isClosed_compl.isCompact
    (U := (∅ : Set (M × N))) isOpen_empty
  simp only [mem_compl_iff, mem_empty_iff_false, imp_false] at h
  simpa only [not_imp_not] using h

end TauCeti
