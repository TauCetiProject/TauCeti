/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# Relative approximation of continuous map families

On compact parameter and source manifolds, a continuous family of continuous maps is
homotopic to the underlying family of a jointly differentiable map. The new family is
continuous in the weak Whitney topology and the homotopy fixes any closed parameter set
near which the original family is already jointly differentiable.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* The loop-family formalizations in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContinuousMap

variable {E H M F G N V B P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace B]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {K : ModelWithCorners ℝ V B}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]
  [TopologicalSpace P] [ChartedSpace B P] [IsManifold K ∞ P] [T2Space P] [CompactSpace P]

/-- A family of continuous maps on a compact source manifold has a weak Whitney-continuous
family of `C^n` representatives, given by a jointly `C^n` map. The approximation is through a
compact-open homotopy relative to a closed set of parameters near which the initial family is
jointly `C^n`. The homotopy stays within the indicated neighbourhood of the target diagonal. -/
theorem exists_manifoldWeakWhitneyCurry_homotopyRel (n : ℕ∞) (f : C(P, C(M, N)))
    {S U : Set P} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hf : ContMDiffOn (K.prod I) J n (fun p : P × M ↦ f p.1 p.2) (U ×ˢ univ))
    {D : Set (N × N)} (hD : D ∈ 𝓝ˢ (diagonal N)) :
    ∃ g : C^n⟮K.prod I, P × M; J, N⟯,
      ∃ H : f.HomotopyRel
        (ContMDiffMap.forgetManifoldWeakWhitney.comp
          (ContMDiffMap.manifoldWeakWhitneyCurry g)) S,
        ∀ t p x, (H (t, p) x, f p x) ∈ D := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let F := f.uncurry
  have hcompact : IsCompact (closure (range F)) := (isCompact_range F.continuous).closure
  have hUn : U ×ˢ (univ : Set M) ∈ 𝓝ˢ (S ×ˢ (univ : Set M)) := by
    obtain ⟨W, hW, hSW, hWU⟩ := mem_nhdsSet_iff_exists.mp hU
    exact mem_nhdsSet_iff_exists.mpr
      ⟨W ×ˢ univ, hW.prod isOpen_univ,
        prod_mono hSW Subset.rfl, prod_mono hWU Subset.rfl⟩
  obtain ⟨G, hG, H, hH⟩ := exists_contMDiff_homotopyRel_of_isCompact_closure_range n F
    hcompact (hS.prod isClosed_univ) hUn hf hD
  let g : C^n⟮K.prod I, P × M; J, N⟯ := ⟨G, hG⟩
  let K' : C((unitInterval × P) × M, N) :=
    H.toContinuousMap.comp
      ⟨fun p ↦ (p.1.1, p.1.2, p.2),
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨g, ⟨⟨K'.curry, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p
    ext x
    exact H.apply_zero (p, x)
  · intro p
    ext x
    simp only [ContinuousMap.comp_apply, ContMDiffMap.forgetManifoldWeakWhitney_apply,
      ContMDiffMap.manifoldWeakWhitneyCurry_apply]
    exact H.apply_one (p, x)
  · intro t p hp
    ext x
    have hpx : (p, x) ∈ S ×ˢ (univ : Set M) := ⟨hp, mem_univ x⟩
    exact H.eq_fst t hpx
  · intro t p x
    exact hH t (p, x)

end ContinuousMap

end
