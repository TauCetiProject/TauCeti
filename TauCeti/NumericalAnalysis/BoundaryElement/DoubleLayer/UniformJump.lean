/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.Jump
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.ClusterSet
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Continuous extensions and uniform jumps of the double-layer potential

For a continuous density `φ` on the boundary of a bounded `C²` domain, the double-layer potential
`D φ` has two continuous extensions to the boundary, one from each side. Their boundary values
are `D φ - φ / 2` from the interior and `D φ + φ / 2` from the exterior. In particular the
interior Dirichlet data of a double layer are given by the boundary operator minus half the
identity.

The pointwise jump relation (`Set.IsC2Domain.tendsto_doubleLayerPotential`, Kress, Theorem 6.18)
gives the extensions. A common step size works for the normal segments at all boundary points
by Kress's normal estimates. Uniform continuity of each extension on a compact neighbourhood
of the boundary relative to its side then gives uniform convergence along the normals, even
on the unbounded exterior.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Lemma 6.16 and Theorem 6.18.
-/

public section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}
  {φ : WithLp 2 (ℝ × E) → ℝ}

/-- The double-layer potential of a density continuous on the boundary extends continuously
from the domain and from the exterior to their respective closures. The two extensions take
the boundary values of the potential minus and plus half the density, respectively. -/
theorem exists_continuousOn_doubleLayerPotential (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω)
    (hφ : ContinuousOn φ (frontier Ω)) :
    (∃ G, ContinuousOn G (closure Ω) ∧
      EqOn G (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ) Ω ∧
      EqOn G (fun x ↦ doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x - φ x / 2)
        (frontier Ω)) ∧
    (∃ G, ContinuousOn G (closure (closure Ω)ᶜ) ∧
      EqOn G (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ) (closure Ω)ᶜ ∧
      EqOn G (fun x ↦ doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x + φ x / 2)
        (frontier Ω)) := by
  let D := doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ
  have hc := hb.isCompact_frontier
  have hmem : MemLp φ ∞ (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact hφ.memLp_top_restrict_of_subset_isCompact hc isClosed_frontier.measurableSet subset_rfl
  have extend (U : Set (WithLp 2 (ℝ × E))) (hU : IsOpen U) (hfront : frontier U = frontier Ω)
      (g : WithLp 2 (ℝ × E) → ℝ) (hg : ∀ x ∈ frontier Ω, Tendsto D (𝓝[U] x) (𝓝 (g x))) :
      ∃ G, ContinuousOn G (closure U) ∧ EqOn G D U ∧ EqOn G g (frontier Ω) := by
    have hD : ContinuousOn D U := by
      intro x hx
      refine (hΩ.continuousAt_doubleLayerPotential hc hmem ?_).continuousWithinAt
      have hx' : x ∉ closure (frontier Ω) := by
        rw [isClosed_frontier.closure_eq, ← hfront, hU.frontier_eq]
        exact fun h ↦ h.2 hx
      rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hx']
      exact tendsto_bot
    rw [← hfront] at hg ⊢
    exact ⟨extendFrom U D, hD.continuousOn_extendFrom_closure fun x hx ↦ ⟨_, hg x hx⟩,
      fun _ hx ↦ extendFrom_extends hD _ hx, fun x hx ↦ extendFrom_eq hx.1 (hg x hx)⟩
  have hfront : frontier (closure Ω)ᶜ = frontier Ω := by
    rw [frontier_compl, (hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain.frontier_closure]
  exact ⟨extend Ω hΩ.isOpen rfl _ fun _ hx ↦ (hΩ.tendsto_doubleLayerPotential hb hφ hx).1,
    extend _ isClosed_closure.isOpen_compl hfront _ fun _ hx ↦
      (hΩ.tendsto_doubleLayerPotential hb hφ hx).2⟩

/-- **Uniform jump relation for the double layer.** As the positive step tends to zero,
the potential at the inward and outward normal translates tends uniformly on the boundary to
its boundary value minus and plus half the density, respectively. -/
theorem tendstoUniformlyOn_doubleLayerPotential (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω)
    (hφ : ContinuousOn φ (frontier Ω)) :
    TendstoUniformlyOn (fun (t : ℝ) x ↦ doubleLayerPotential (boundaryMeasure Ω)
        Ω.outerUnitNormal φ (x - t • Ω.outerUnitNormal x))
      (fun x ↦ doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x - φ x / 2)
      (𝓝[>] 0) (frontier Ω) ∧
    TendstoUniformlyOn (fun (t : ℝ) x ↦ doubleLayerPotential (boundaryMeasure Ω)
        Ω.outerUnitNormal φ (x + t • Ω.outerUnitNormal x))
      (fun x ↦ doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x + φ x / 2)
      (𝓝[>] 0) (frontier Ω) := by
  let D := doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ
  have hc := hb.isCompact_frontier
  have jump {U : Set (WithLp 2 (ℝ × E))} {g : WithLp 2 (ℝ × E) → ℝ}
      (hext : ∃ G, ContinuousOn G (closure U) ∧ EqOn G D U ∧ EqOn G g (frontier Ω))
      (hcl : frontier Ω ⊆ closure U) (F : ℝ → WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (F t) (frontier Ω) U)
      (hd : ∀ t > 0, ∀ x ∈ frontier Ω, dist x (F t x) = t) :
      TendstoUniformlyOn (fun t x ↦ D (F t x)) g (𝓝[>] 0) (frontier Ω) := by
    obtain ⟨G, hG, hD, hg⟩ := hext
    -- Only the part of the closure within distance one of the boundary is needed.
    have hK : IsCompact (cthickening 1 (frontier Ω) ∩ closure U) :=
      hc.cthickening.inter_right isClosed_closure
    have hu := hK.uniformContinuousOn_of_continuous (hG.mono inter_subset_right)
    have hdist : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ frontier Ω, dist (F t x) x ≤ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht x hx
      exact (dist_comm _ _).trans_le (hd t ht x hx).le
    have hlim : TendstoUniformlyOn F id (𝓝[>] 0) (frontier Ω) :=
      tendstoUniformlyOn_of_dist_le (tendsto_id.mono_left nhdsWithin_le_nhds) hdist
    refine ((hu.comp_tendstoUniformlyOn_eventually ?_ ?_ hlim).congr ?_).congr_right hg
    · filter_upwards [hF, hdist, Ioc_mem_nhdsGT one_pos] with t ht hd' ht₁ x hx
      exact ⟨mem_cthickening_of_dist_le _ x 1 _ hx ((hd' x hx).trans ht₁.2),
        subset_closure (ht hx)⟩
    · exact fun x hx ↦ ⟨self_subset_cthickening _ hx, hcl hx⟩
    · exact hF.mono fun _ ht _ hx ↦ hD (ht hx)
  obtain ⟨hi, ho⟩ := hΩ.exists_continuousOn_doubleLayerPotential hb hφ
  have hs := hΩ.eventually_mapsTo_sub_and_add_smul_outerUnitNormal hc
  refine ⟨jump hi frontier_subset_closure _ (hs.mono fun _ h ↦ h.1) ?_,
    jump ho ?_ _ (hs.mono fun _ h ↦ h.2) ?_⟩
  · intro t ht x hx
    simp [norm_smul, hΩ.norm_outerUnitNormal hx, abs_of_pos ht]
  · rw [(hΩ.isLipschitzDomainWith one_pos).isLipschitzDomain.closure_compl_closure,
      hΩ.isOpen.frontier_eq]
    exact sdiff_subset_compl _ _
  · intro t ht x hx
    simp [dist_eq_norm, norm_smul, hΩ.norm_outerUnitNormal hx, abs_of_pos ht]

end Set.IsC2Domain
