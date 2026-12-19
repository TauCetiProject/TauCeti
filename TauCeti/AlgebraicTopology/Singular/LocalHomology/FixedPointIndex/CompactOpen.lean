/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Perturbation

/-!
# The fixed-point index is locally constant in the compact-open topology

Let `X` be a Euclidean neighbourhood retract, `U ⊆ X` an open set with compact closure and `F₀` a
continuous self-map of `X` with no fixed point on the frontier of `U`. The fixed points of `F₀` in
`U` then form a compact set, the fixed points of `F₀` in the closure of `U`, and the restriction of
`F₀` to `U` has a fixed-point index (`ContinuousMap.retractFixedPointIndex`). This file shows that
both the isolation and the index survive every perturbation of `F₀` that is small in the
compact-open topology of `C(X, X)`:

* on a Hausdorff space, a self-map without fixed points on a compact set `K` has none on `K` after
  any small enough perturbation (`ContinuousMap.eventually_forall_apply_ne`), so in particular none
  on the frontier of `U`;
* every self-map close enough to `F₀` has the same index on `U` as `F₀`
  (`ContinuousMap.eventually_retractFixedPointIndex_comp_subtypeVal_eq`).

So the index of a compact isolated part of the fixed set is computed by any small perturbation, for
instance one whose fixed points are nondegenerate, where it becomes a signed count of fixed points.
The perturbations are measured on the compact closure of `U` only, so they may be large elsewhere;
for maps of a compact space this is uniform closeness.

**The proof.** Read the maps in `ℝⁿ` through a neighbourhood retraction `(i, r)` of `X`
(`TauCeti.NeighborhoodRetraction.transfer`). The stability theorem for the Euclidean index
(`ContinuousMap.exists_pos_forall_fixedPointIndex_eq`) gives an open set `V ⊆ r⁻¹(U)` containing the
images of the fixed points of `F₀` and a tolerance `δ > 0` such that every map `δ`-close to the
reading of `F₀` on `V` has its index. Postcomposition with `i` is continuous for the compact-open
topology, which is that of uniform convergence on compact sets, so every `F` close to `F₀` has
`‖i (F x) - i (F₀ x)‖` as small as we like on the closure of `U`. On the compact set of the points
of the closure of `U` that `i` does not send into `V`, the displacement `‖i (F₀ x) - i x‖` is
bounded below, so such an `F` has no fixed point there; its fixed points in `U` are thus read in
`V`, where excision (`ContinuousMap.fixedPointIndex_comp_inclusion`) and the stability theorem
compute its index.

## Main results

* `ContinuousMap.eventually_forall_apply_ne`: on a Hausdorff space, having no fixed point on a
  compact set is an open condition in the compact-open topology.
* `ContinuousMap.isCompact_setOf_comp_subtypeVal_apply_eq`: the fixed points of a self-map in an
  open set with compact closure and no fixed point on its frontier form a compact set.
* `ContinuousMap.eventually_retractFixedPointIndex_comp_subtypeVal_eq`: the index of a self-map of
  a Euclidean neighbourhood retract on an open set with compact closure and no fixed point on its
  frontier is locally constant in the compact-open topology.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5 (the fixed-point
  index of maps of Euclidean neighbourhood retracts).
-/

public section

open Filter Set Topology TopologicalSpace TauCeti

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- **Having no fixed point on a compact set is an open condition.** If a continuous self-map `F₀`
of a Hausdorff space has no fixed point on a compact set `K`, then neither has any self-map close
enough to `F₀` in the compact-open topology. -/
theorem eventually_forall_apply_ne [T2Space X] {F₀ : C(X, X)} {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, F₀ x ≠ x) : ∀ᶠ F in 𝓝 F₀, ∀ x ∈ K, F x ≠ x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- Evaluation at the points of `K` is continuous on `C(X, X) × K`, through the restriction to the
  -- compact Hausdorff space `K`, so the points `(F, y)` with `F y ≠ y` form an open set.
  have hev : Continuous fun p : C(X, X) × K ↦ (p.1 p.2, (p.2 : X)) :=
    (continuous_eval.comp ((continuous_restrict K).prodMap continuous_id)).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  have hopen : IsOpen {p : C(X, X) × K | p.1 p.2 ≠ p.2} :=
    (isClosed_diagonal.preimage hev).isOpen_compl
  exact (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := F₀)
    (P := fun F (y : K) ↦ F y ≠ y) fun y _ ↦ hopen.mem_nhds (h y y.property)).mono
      fun F hF x hx ↦ hF ⟨x, hx⟩ (mem_univ _)

/-- **Fixed points on an isolating open set form a compact set.** If a continuous self-map `F` of a
Hausdorff space has no fixed point on the frontier of an open set `U` with compact closure, then its
fixed points in `U` are those in the closure of `U`, and they form a compact set. -/
theorem isCompact_setOf_comp_subtypeVal_apply_eq [T2Space X] {F : C(X, X)} {U : Opens X}
    (hU : IsCompact (closure (U : Set X))) (hF : ∀ x ∈ frontier (U : Set X), F x ≠ x) :
    IsCompact {x : U | F.comp U.subtypeVal x = x} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert hU.inter_right (isClosed_eq F.continuous continuous_id) using 1
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨subset_closure y.property, hy⟩, fun ⟨hx, hFx⟩ ↦ ?_⟩
  have hxU : x ∈ U := by_contra fun hxU ↦ hF x (U.isOpen.frontier_eq ▸ ⟨hx, hxU⟩) hFx
  exact ⟨⟨x, hxU⟩, hFx, rfl⟩

/-- **The fixed-point index is locally constant in the compact-open topology.** Let `X` be a
Euclidean neighbourhood retract, `U ⊆ X` an open set with compact closure, and `F₀` a continuous
self-map of `X` with no fixed point on the frontier of `U`. Then every self-map `F` close enough to
`F₀` in the compact-open topology has the same fixed-point index on `U` as `F₀`. The fixed points
of `F₀` in `U` may be degenerate, and need not be isolated. -/
theorem eventually_retractFixedPointIndex_comp_subtypeVal_eq [IsEuclideanNeighborhoodRetract X]
    {F₀ : C(X, X)} {U : Opens X} (hU : IsCompact (closure (U : Set X)))
    (hF₀ : ∀ x ∈ frontier (U : Set X), F₀ x ≠ x) :
    ∀ᶠ F in 𝓝 F₀, (F.comp U.subtypeVal).retractFixedPointIndex =
      (F₀.comp U.subtypeVal).retractFixedPointIndex := by
  obtain ⟨n, ⟨ρ⟩⟩ := IsEuclideanNeighborhoodRetract.exists_neighborhoodRetraction (X := X)
  let i : C(X, EuclideanSpace ℝ (Fin n)) := ⟨fun x ↦ ρ.incl x, by fun_prop⟩
  have hiinj : Function.Injective i := ρ.incl_injective
  -- The fixed points of `F₀` in the closure of `U` lie in `U`.
  have hmemU (x : X) (hx : x ∈ closure (U : Set X)) (hFx : F₀ x = x) : x ∈ U := by
    by_contra hxU
    exact hF₀ x (U.isOpen.frontier_eq ▸ ⟨hx, hxU⟩) hFx
  -- The stability theorem for the reading of `F₀` in `ℝⁿ`.
  obtain ⟨V, hVU, hfV, -, -, δ, hδ, hst⟩ := exists_pos_forall_fixedPointIndex_eq
    (ρ.transfer (F₀.comp U.subtypeVal))
    ((ρ.isCompact_setOf_transfer_apply_eq_iff (F₀.comp U.subtypeVal)).2
      (isCompact_setOf_comp_subtypeVal_apply_eq hU hF₀))
  -- On the points of the closure of `U` that `i` does not send into `V`, the displacement of
  -- `F₀` is bounded below.
  set K₁ : Set X := closure (U : Set X) \ i ⁻¹' V
  have hK₁ : IsCompact K₁ := hU.diff (V.isOpen.preimage i.continuous)
  have hK₁F₀ (x : X) (hx : x ∈ K₁) : F₀ x ≠ x := fun hFx ↦ hx.2 <|
    hfV ⟨i x, NeighborhoodRetraction.incl_mem_preimage.2 (hmemU x hx.1 hFx)⟩
      ((ρ.transfer_apply_eq_iff _ _).2 ⟨⟨x, hmemU x hx.1 hFx⟩, hFx, rfl⟩)
  obtain ⟨η, hη, hηK₁⟩ := hK₁.exists_forall_le' (f := fun x ↦ dist (i (F₀ x)) (i x))
    (by fun_prop) (a := 0) fun x hx ↦ dist_pos.2 fun h ↦ hK₁F₀ x hx (hiinj h)
  -- Postcomposition with `i` is continuous for the compact-open topology, which is that of uniform
  -- convergence on compact sets, so `i ∘ F` is uniformly close to `i ∘ F₀` on the closure of `U`.
  have hi := (continuous_postcomp i).tendsto F₀
  rw [tendsto_iff_forall_isCompact_tendstoUniformlyOn] at hi
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hi _ hU) _ (lt_min hδ hη)] with F hF'
  have hF (x : X) (hx : x ∈ closure (U : Set X)) : dist (i (F x)) (i (F₀ x)) < min δ η := by
    rw [dist_comm]
    exact hF' x hx
  -- Close to `F₀`, `F` has no fixed point in `K₁`, so its fixed points in `U` are read in `V`.
  have hK₁F (x : X) (hx : x ∈ K₁) : F x ≠ x := fun hFx ↦ by
    have h₁ := hF x hx.1
    have h₂ := hηK₁ x hx
    rw [hFx, dist_comm] at h₁
    exact (min_le_right δ η).not_gt (h₁.trans_le' h₂)
  have hFV (z : ρ.preimage U) (hz : ρ.transfer (F.comp U.subtypeVal) z = z) :
      (z : EuclideanSpace ℝ (Fin n)) ∈ V := by
    obtain ⟨x, hx, hzx⟩ := (ρ.transfer_apply_eq_iff _ _).1 hz
    by_contra hzV
    exact hK₁F x ⟨subset_closure x.property, fun hxV ↦ hzV (hzx ▸ hxV)⟩ hx
  rw [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ,
    retractFixedPointIndex_eq_fixedPointIndex_transfer ρ,
    ← fixedPointIndex_comp_inclusion hVU _ hFV]
  refine (hst _ fun z ↦ ?_).2
  -- On `V` the two readings differ by `i (F y) - i (F₀ y)` at the retracted point `y ∈ U`.
  rw [← dist_eq_norm, comp_apply, NeighborhoodRetraction.transfer_apply,
    NeighborhoodRetraction.transfer_apply]
  exact (hF _ (subset_closure (ρ.retractRestrict U (inclusion hVU z)).property)).trans_le
    (min_le_left δ η)

end ContinuousMap
