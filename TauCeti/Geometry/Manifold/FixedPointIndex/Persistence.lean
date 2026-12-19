/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint.Persistence
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.CompactOpen

/-!
# Persistence of the fixed-point index under perturbations in a chart

Let `g` be a continuous self-map of a manifold `M`, perturbed to `g ∘ Φ`, where `Φ` is the identity
outside a closed subset `L` of the source of a partial diffeomorphism `κ : M → V` and is read
through `κ` as a map `ψ` of `V` with `‖ψ z - z‖ ≤ ε`: the perturbations of Robinson's argument
making the periodic points of an area-preserving surface map nondegenerate, one chart ball at a
time (`TauCeti.IsStableUnderChartPerturbation`). This file shows that these perturbations keep the
fixed-point index of every compact isolated part of the fixed set of an iterate `g^[k]`.

* **Convergence.** As `ε → 0`, the iterates `(g ∘ Φ)^[k]` tend to `g^[k]` in the compact-open
  topology of `C(M, M)`, uniformly in the perturbations of size `ε`
  (`TauCeti.eventually_forall_mk_iterate_comp_mem`): every neighbourhood of `g^[k]` contains all
  of them once `ε` is small. This is the condition that `(g ∘ Φ)^[k]` map a compact set into an
  open set whenever `g^[k]` does (`IsCompact.eventually_forall_mapsTo_iterate_comp`), which
  generates the compact-open topology.
* **The index.** Let `M` be a Euclidean neighbourhood retract, such as a compact
  manifold, and `U ⊆ M` an open set with compact closure. That `g^[k]` has no fixed point on the
  frontier of `U` and has fixed-point index `m` on `U` is a property of `g` stable under
  perturbations in charts
  (`TauCeti.isStableUnderChartPerturbation_retractFixedPointIndex_iterate`): the index is locally
  constant in the compact-open topology
  (`ContinuousMap.eventually_retractFixedPointIndex_comp_subtypeVal_eq`), and so is the absence of
  fixed points on the compact frontier (`ContinuousMap.eventually_forall_apply_ne`).

So the perturbations making the periodic points of a map nondegenerate can be chosen to keep any
finitely many such indices, which then become signed counts of nondegenerate fixed points. This is
how the index of a degenerate compact fixed set is computed by a nondegenerate perturbation.

## Main results

* `TauCeti.eventually_forall_mk_iterate_comp_mem`: small perturbations in a chart move the iterates
  of `g` only slightly in the compact-open topology.
* `TauCeti.isStableUnderChartPerturbation_retractFixedPointIndex_iterate`: isolation and the
  fixed-point index of the fixed points of `g^[k]` in `U` are stable under perturbations in charts.

## References

* R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970),
  562–603.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

section Chart

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Perturbations in a chart converge in the compact-open topology.** Let `g` be a continuous
self-map of `M`, `k` a period, `κ` a partial diffeomorphism from `M` to a normed space `V` and `L`
a closed subset of its source. Every neighbourhood of `g^[k]` in the compact-open topology contains,
for all small enough `ε > 0`, the iterate `(g ∘ Φ)^[k]` of every perturbation by a continuous
`Φ : M → M` equal to the identity outside `L` and read through `κ` as a map `ψ` of `V` with
`‖ψ z - z‖ ≤ ε` for all `z`. -/
theorem eventually_forall_mk_iterate_comp_mem {g : M → M} (hg : Continuous g) (k : ℕ)
    {N : Set C(M, M)} (hN : N ∈ 𝓝 (⟨g^[k], hg.iterate k⟩ : C(M, M)))
    (κ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) {L : Set M} (hL : IsClosed L)
    (hLκ : L ⊆ κ.source) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Φ : M → M) (ψ : V → V) (hΦ : Continuous Φ), (∀ x ∉ L, Φ x = x) →
      (∀ x ∈ κ.source, Φ x = κ.symm (ψ (κ x))) → (∀ z, ‖ψ z - z‖ ≤ ε) →
      (⟨(g ∘ Φ)^[k], (hg.comp hΦ).iterate k⟩ : C(M, M)) ∈ N := by
  -- The perturbations of size `ε`, recorded with `ε`, along the filter `ε → 0⁺`.
  let α := {p : ℝ × (M → M) × (V → V) // Continuous p.2.1 ∧ (∀ x ∉ L, p.2.1 x = x) ∧
    (∀ x ∈ κ.source, p.2.1 x = κ.symm (p.2.2 (κ x))) ∧ ∀ z, ‖p.2.2 z - z‖ ≤ p.1}
  let f : α → C(M, M) := fun p ↦ ⟨(g ∘ p.val.2.1)^[k], (hg.comp p.property.1).iterate k⟩
  have hf : Tendsto f (comap (fun p : α ↦ p.val.1) (𝓝[>] 0)) (𝓝 ⟨g^[k], hg.iterate k⟩) := by
    -- In the compact-open topology this is the persistence of `MapsTo g^[k] K O`.
    refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO ↦ ?_
    refine ((hK.eventually_forall_mapsTo_iterate_comp hg hO hKO κ hL hLκ).comap
      (fun p : α ↦ p.val.1)).mono fun p h ↦ ?_
    obtain ⟨hΦ, hΦL, hΦκ, h₀⟩ := p.property
    exact h _ _ hΦ hΦL hΦκ h₀
  have hev := eventually_comap.1 (hf hN)
  filter_upwards [hev] with ε hε Φ ψ hΦ hΦL hΦκ h₀
  exact hε ⟨(ε, Φ, ψ), hΦ, hΦL, hΦκ, h₀⟩ rfl

end Chart

section Stable

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The fixed-point index of an isolated part of the fixed set is stable under perturbations in
charts.** Let `M` be a Euclidean neighbourhood retract, such as a compact manifold, `U`
an open subset of `M` with compact closure, `k` a period and `m` an integer. That the iterate
`g^[k]` of a continuous map `g` has no fixed point on the frontier of `U` and has fixed-point index
`m` on `U` is a property of `g` stable under perturbations in charts. -/
theorem isStableUnderChartPerturbation_retractFixedPointIndex_iterate
    [IsEuclideanNeighborhoodRetract M] {U : Opens M} (hU : IsCompact (closure (U : Set M)))
    (k : ℕ) (m : ℤ) :
    IsStableUnderChartPerturbation I V fun g ↦ ∃ hg : Continuous g,
      (∀ x ∈ frontier (U : Set M), ¬IsFixedPt g^[k] x) ∧
        ((⟨g^[k], hg.iterate k⟩ : C(M, M)).comp U.subtypeVal).retractFixedPointIndex = m := by
  refine isStableUnderChartPerturbation_iff.2 ?_
  rintro g - ⟨hg, hfr, hm⟩ κ L hL hLκ
  have hN := (ContinuousMap.eventually_forall_apply_ne (F₀ := ⟨g^[k], hg.iterate k⟩)
    (hU.of_isClosed_subset isClosed_frontier frontier_subset_closure) hfr).and
      (ContinuousMap.eventually_retractFixedPointIndex_comp_subtypeVal_eq hU hfr)
  filter_upwards [eventually_forall_mk_iterate_comp_mem hg k hN κ hL hLκ] with ε h Φ ψ hΦ hΦL
    hΦκ h₀ _
  obtain ⟨hfr', hm'⟩ := h Φ ψ hΦ hΦL hΦκ h₀
  exact ⟨hg.comp hΦ, hfr', hm'.trans hm⟩

end Stable

end TauCeti
