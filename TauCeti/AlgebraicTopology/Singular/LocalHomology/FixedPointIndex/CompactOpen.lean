/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Perturbation
import TauCeti.Topology.Compactness.Compact

/-!
# The fixed-point index is locally constant in the compact-open topology

Let `X` be a Euclidean neighbourhood retract, `U ⊆ X` an open set with compact closure and `F₀` a
continuous self-map of `X` with no fixed point on the frontier of `U`. The fixed points of `F₀` in
`U` then form a compact set, the fixed points of `F₀` in the closure of `U`
(`ContinuousMap.isCompact_setOf_comp_subtypeVal_apply_eq`), and the restriction of `F₀` to `U`
has a fixed-point index (`ContinuousMap.retractFixedPointIndex`). This file shows that
every self-map close enough to `F₀` in the compact-open topology of `C(X, X)` has the same index
on `U` as `F₀` (`ContinuousMap.eventually_retractFixedPointIndex_comp_subtypeVal_eq`). Such a map
has no fixed point on the frontier of `U` either (`ContinuousMap.eventually_forall_apply_ne`).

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
  -- `i` is the inclusion `ρ.incl` with values in `ℝⁿ`, as a continuous map.
  have hincl (x : X) : i x = ρ.incl x := rfl
  have hiinj : Function.Injective i := fun x y hxy ↦ ρ.incl_injective (by rwa [hincl, hincl] at hxy)
  -- The fixed points of `F₀` in the closure of `U` lie in `U`.
  have hmemU (x : X) (hx : x ∈ closure (U : Set X)) (hFx : F₀ x = x) : x ∈ U :=
    Function.IsFixedPt.mem_of_mem_closure hFx U.isOpen hx hF₀
  -- The stability theorem for the reading of `F₀` in `ℝⁿ`.
  obtain ⟨V, hVU, hfV, -, -, δ, hδ, hst⟩ := exists_pos_forall_fixedPointIndex_eq
    (ρ.transfer (F₀.comp U.subtypeVal))
    ((ρ.isCompact_setOf_transfer_apply_eq_iff (F₀.comp U.subtypeVal)).2
      (isCompact_setOf_comp_subtypeVal_apply_eq hU hF₀))
  -- On the points of the closure of `U` that `i` does not send into `V`, the displacement of
  -- `F₀` is bounded below.
  set K₁ : Set X := closure (U : Set X) \ i ⁻¹' V
  have hK₁ : IsCompact K₁ := hU.diff (V.isOpen.preimage i.continuous)
  have hK₁F₀ (x : X) (hx : x ∈ K₁) : F₀ x ≠ x := fun hFx ↦ hx.2 <| by
    rw [mem_preimage, hincl, SetLike.mem_coe]
    exact hfV ⟨ρ.incl x, NeighborhoodRetraction.incl_mem_preimage.2 (hmemU x hx.1 hFx)⟩
      ((ρ.transfer_apply_eq_iff _ _).2 ⟨⟨x, hmemU x hx.1 hFx⟩, hFx, rfl⟩)
  obtain ⟨η, hη, hηK₁⟩ := hK₁.exists_forall_le' (f := fun x ↦ dist (i (F₀ x)) (i x))
    (by fun_prop) (a := 0) fun x hx ↦ dist_pos.2 fun h ↦ hK₁F₀ x hx (hiinj h)
  -- Postcomposition with `i` is continuous for the compact-open topology, which is that of uniform
  -- convergence on compact sets, so `i ∘ F` is uniformly close to `i ∘ F₀` on the closure of `U`.
  have hi := (continuous_postcomp i).tendsto F₀
  rw [tendsto_iff_forall_isCompact_tendstoUniformlyOn] at hi
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hi _ hU) _ (lt_min hδ hη)] with F hF'
  have hF (x : X) (hx : x ∈ closure (U : Set X)) : dist (i (F x)) (i (F₀ x)) < min δ η :=
    (dist_comm _ _).trans_lt (hF' x hx)
  -- Close to `F₀`, `F` has no fixed point in `K₁`, so its fixed points in `U` are read in `V`.
  have hK₁F (x : X) (hx : x ∈ K₁) : F x ≠ x := fun hFx ↦ by
    have h₁ := hF x hx.1
    rw [hFx, dist_comm] at h₁
    exact (min_le_right δ η).not_gt (h₁.trans_le' (hηK₁ x hx))
  have hFV (z : ρ.preimage U) (hz : ρ.transfer (F.comp U.subtypeVal) z = z) :
      (z : EuclideanSpace ℝ (Fin n)) ∈ V := by
    obtain ⟨x, hx, hzx⟩ := (ρ.transfer_apply_eq_iff _ _).1 hz
    refine by_contra fun hzV ↦ hK₁F x ⟨subset_closure x.property, fun hxV ↦ hzV ?_⟩ hx
    rwa [hzx, ← hincl, ← SetLike.mem_coe, ← mem_preimage]
  rw [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ,
    retractFixedPointIndex_eq_fixedPointIndex_transfer ρ,
    ← fixedPointIndex_comp_inclusion hVU _ hFV]
  refine (hst _ fun z ↦ ?_).2
  -- On `V` the two readings differ by `i (F y) - i (F₀ y)` at the retracted point `y ∈ U`.
  rw [← dist_eq_norm, comp_apply, NeighborhoodRetraction.transfer_apply,
    NeighborhoodRetraction.transfer_apply]
  simp only [comp_apply, Opens.subtypeVal_apply, ← hincl]
  exact (hF _ (subset_closure (ρ.retractRestrict U (inclusion hVU z)).property)).trans_le
    (min_le_left δ η)

end ContinuousMap
