/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Discrete
import TauCeti.Topology.UnitInterval.Basic

/-!
# Homotopy invariance of the fixed-point index of a part of the fixed set

Let `H` be a homotopy from `F₀` to `F₁` among continuous self-maps of a space `X`, and let `O` be
an open subset of `[0, 1] × X` whose points fixed by `H`,
`K = {(t, x) ∈ O | H (t, x) = x}`, form a compact set. At each time `t` the slice
`O_t = {x | (t, x) ∈ O}` is open in `X` and the fixed points of `H_t = H (t, ·)` in it form the
compact slice `K_t`, so `H_t` has a fixed-point index on `O_t`. This index does not depend on `t`
(`ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_isOpen`): the fixed points in `O` may
move, appear and disappear, but they may not leave `O` through its boundary.

For a product `O = [0, 1] × U` this is the homotopy invariance
`ContinuousMap.retractFixedPointIndex_eq_of_homotopy` of the restrictions to `U`. Allowing the
open set to vary with `t` isolates a part of the fixed set that the rest of the fixed set may
approach at other times. Its main use is a **labelled** form. Let `ℓ` be a function on
`[0, 1] × X`, with values in a discrete space, that is continuous on the fixed set
`{(t, x) | H (t, x) = x}` of `H`, assumed compact; for the iterates of a family of maps, `ℓ` can
record the homology class of the closed orbit through a periodic point. The points with a given
label `g` form a compact part of the fixed set, open in it, and the index of `H_t` on an open set
isolating its fixed points of label `g` does not depend on `t`
(`ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_continuousOn`). For self-maps of a
manifold with nondegenerate fixed points this says that the signed count of the fixed points of
each label is a homotopy invariant (`TauCeti.sum_fixedPointSign_eq_of_homotopy`, in
`TauCeti.Geometry.Manifold.FixedPointIndex.Homotopy`), whereas the global index
(`ContinuousMap.globalFixedPointIndex_eq_of_homotopic`) only controls the sum over all labels.

**The proof.** Write `i(t)` for the index of `H_t` on `O_t`; it is enough to show that `i` is
locally constant on the connected interval. Near a time `t₀`, a tube lemma
(`IsCompact.exists_isOpen_eventually_preimage_prodMk_subset`) gives an open set `V ⊆ X` with
`K_t ⊆ V ⊆ O_t` for all `t` near `t₀`, so excision
(`ContinuousMap.retractFixedPointIndex_comp_inclusion`) computes `i(t)` on the fixed open set
`V`. On `V` the maps `H_t` for `t` in a small interval about `t₀` are joined by
the restriction of `H` along the segment from `t₀` to `t`, whose fixed set is compact, so their
indices agree by the homotopy invariance on `V`.

## Main results

* `ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_isOpen`: homotopy invariance of the index
  on the slices of an open subset of `[0, 1] × X` whose fixed points form a compact set.
* `ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_continuousOn`: homotopy invariance of the
  index of the fixed points of a given label, for a label continuous on a compact fixed set.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5 (the fixed-point
  index of maps of Euclidean neighbourhood retracts and its homotopy invariance).
-/

public section

open Set Topology TopologicalSpace unitInterval

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The slice `{x | (t, x) ∈ O}` of an open subset `O` of `[0, 1] × X` at a time `t`. -/
private def sliceOpens {O : Set (I × X)} (hO : IsOpen O) (t : I) : Opens X :=
  ⟨Prod.mk t ⁻¹' O, hO.preimage (continuous_const.prodMk continuous_id)⟩

variable {F₀ F₁ : C(X, X)}

/-- Let the points of an open set `O ⊆ [0, 1] × X` fixed by the homotopy `H` form a compact set
`K`, and let `V ⊆ X` be open, contained in the slices of `O` and containing the slices of `K` at
the times of a set `N`. If the segment from `t₀` to `t` lies in `N`, the restriction of `H` to `V`
along that segment has a compact fixed set. -/
private theorem isCompact_setOf_apply_convexComb_eq [T2Space X] (H : F₀.Homotopy F₁)
    {O : Set (I × X)} (hK : IsCompact {p | p ∈ O ∧ H p = p.2}) {V : Opens X} {N : Set I}
    (hN : ∀ s ∈ N, Prod.mk s ⁻¹' {p | p ∈ O ∧ H p = p.2} ⊆ V ∧ (V : Set X) ⊆ Prod.mk s ⁻¹' O)
    {t₀ t : I} (hseg : ∀ s, Icc.convexComb t₀ t s ∈ N) :
    IsCompact {p : I × V | H (Icc.convexComb t₀ t p.1, p.2) = p.2} := by
  -- The embedding `I × V → I × X` carries the fixed set onto the closed set of the `(s, y)` with
  -- `(convexComb t₀ t s, y) ∈ K`, which lies in the compact set `I × pr₂ K`.
  have hT : IsCompact {q : I × X | (Icc.convexComb t₀ t q.1, q.2) ∈ {p | p ∈ O ∧ H p = p.2}} :=
    (isCompact_univ.prod (hK.image continuous_snd)).of_isClosed_subset
      (hK.isClosed.preimage (by fun_prop)) fun q hq ↦ ⟨mem_univ _, _, hq, rfl⟩
  have he : IsEmbedding (Prod.map (id : I → I) ((↑) : V → X)) :=
    IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  rw [he.isCompact_iff]
  convert hT using 1
  ext ⟨s, y⟩
  refine ⟨?_, fun hy ↦ ⟨(s, ⟨y, (hN _ (hseg s)).1 hy⟩), hy.2, rfl⟩⟩
  rintro ⟨⟨s', x⟩, hx, hsx⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hsx
  exact ⟨(hN _ (hseg s')).2 x.property, hx⟩

/-- **Local constancy of the index along the slices.** Let the points of an open set
`O ⊆ [0, 1] × X` fixed by the homotopy `H` form a compact set. Then the fixed-point index of
`H (t, ·)` on the slice `{x | (t, x) ∈ O}` is a locally constant function of `t`. -/
private theorem isLocallyConstant_retractFixedPointIndex_sliceOpens [T2Space X]
    (H : F₀.Homotopy F₁) {O : Set (I × X)} (hO : IsOpen O)
    (hK : IsCompact {p | p ∈ O ∧ H p = p.2}) :
    IsLocallyConstant fun t : I ↦
      ((H.curry t).comp (sliceOpens hO t).subtypeVal).retractFixedPointIndex := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t₀
  obtain ⟨V, hV, hN⟩ :=
    hK.exists_isOpen_eventually_preimage_prodMk_subset hO (fun p hp ↦ hp.1) t₀
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  -- Near `t₀`, `V` lies in the slice of `O` and contains its fixed points: it computes the index.
  -- The restriction of `H (s, ·)` to the slice, further restricted to `V`, is `H (s, ·)` on `V`.
  have hexc (s : I) (hs : s ∈ Metric.ball t₀ ε) :
      ((H.curry s).comp (sliceOpens hO s).subtypeVal).retractFixedPointIndex =
        ((H.curry s).comp (⟨V, hV⟩ : Opens X).subtypeVal).retractFixedPointIndex :=
    (retractFixedPointIndex_comp_inclusion (V := ⟨V, hV⟩) (U := sliceOpens hO s)
      (fun _ hx ↦ (hεN hs).2 hx) _ fun x hx ↦ (hεN hs).1 ⟨x.property, by simpa using hx⟩).symm
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  rw [hexc t ht, hexc t₀ (Metric.mem_ball_self hε)]
  -- On `V`, the maps at times `t₀` and `t` are joined by the restriction of `H` along the segment
  -- from `t₀` to `t`, which stays in the ball.
  let G : ((H.curry t₀).comp (⟨V, hV⟩ : Opens X).subtypeVal).Homotopy
      ((H.curry t).comp (⟨V, hV⟩ : Opens X).subtypeVal) :=
    { toFun := fun p ↦ H (Icc.convexComb t₀ t p.1, p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  exact (retractFixedPointIndex_eq_of_homotopy G (isCompact_setOf_apply_convexComb_eq H hK
    (fun s hs ↦ hεN hs) fun s ↦ (Icc.dist_convexComb_left t₀ t s).trans_lt
      ((mul_le_of_le_one_left dist_nonneg s.property.2).trans_lt
        (Metric.mem_ball'.1 ht)))).symm

/-- **Homotopy invariance of the fixed-point index on a varying open set.** Let `H` be a homotopy
from `F₀` to `F₁` among self-maps of a space `X`, and `O ⊆ [0, 1] × X` an open set whose points
fixed by `H`, the `(t, x) ∈ O` with `H (t, x) = x`, form a compact set. Let the open sets `U₀` and
`U₁` contain the same fixed points of `F₀` and of `F₁` as the slices `{x | (0, x) ∈ O}` and
`{x | (1, x) ∈ O}`. Then `F₀` on `U₀` and `F₁` on `U₁` have the same fixed-point index. For a
product `O = [0, 1] × U` this is the homotopy invariance
`ContinuousMap.retractFixedPointIndex_eq_of_homotopy` of the restrictions to `U`. -/
theorem retractFixedPointIndex_eq_of_homotopy_of_isOpen (H : F₀.Homotopy F₁) {O : Set (I × X)}
    (hO : IsOpen O) (hK : IsCompact {p | p ∈ O ∧ H p = p.2}) {U₀ U₁ : Opens X}
    (hU₀ : ∀ x, F₀ x = x → (x ∈ U₀ ↔ (0, x) ∈ O)) (hU₁ : ∀ x, F₁ x = x → (x ∈ U₁ ↔ (1, x) ∈ O)) :
    (F₀.comp U₀.subtypeVal).retractFixedPointIndex =
      (F₁.comp U₁.subtypeVal).retractFixedPointIndex := by
  -- Off Euclidean neighbourhood retracts both indices vanish; these are Hausdorff.
  by_cases hX : TauCeti.IsEuclideanNeighborhoodRetract X
  swap
  · simp only [retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hX]
  have h := IsLocallyConstant.apply_eq_of_preconnectedSpace
    (isLocallyConstant_retractFixedPointIndex_sliceOpens H hO hK) 0 1
  simp only [Homotopy.curry_zero, Homotopy.curry_one] at h
  rw [F₀.retractFixedPointIndex_comp_subtypeVal_eq_of_forall_mem_iff (W := sliceOpens hO 0) hU₀,
    F₁.retractFixedPointIndex_comp_subtypeVal_eq_of_forall_mem_iff (W := sliceOpens hO 1) hU₁]
  exact h

/-- **Homotopy invariance of the fixed-point index of the fixed points of a given label.** Let `H`
be a homotopy from `F₀` to `F₁` among self-maps of a space `X` whose fixed set
`{(t, x) | H (t, x) = x}` is compact, as it is when `X` is compact and Hausdorff, and let `ℓ` be a
function on `[0, 1] × X` with values in a discrete space, continuous on that fixed set. For a
label `g`, let the open sets `U₀` and `U₁` contain exactly the fixed points of `F₀` and of `F₁` of
label `g` among all their fixed points. Then `F₀` on `U₀` and `F₁` on `U₁` have the same
fixed-point index. -/
theorem retractFixedPointIndex_eq_of_homotopy_of_continuousOn {G : Type*} [TopologicalSpace G]
    [DiscreteTopology G] (H : F₀.Homotopy F₁) (hF : IsCompact {p : I × X | H p = p.2})
    {ℓ : I × X → G} (hℓ : ContinuousOn ℓ {p | H p = p.2}) (g : G) {U₀ U₁ : Opens X}
    (hU₀ : ∀ x, F₀ x = x → (x ∈ U₀ ↔ ℓ (0, x) = g))
    (hU₁ : ∀ x, F₁ x = x → (x ∈ U₁ ↔ ℓ (1, x) = g)) :
    (F₀.comp U₀.subtypeVal).retractFixedPointIndex =
      (F₁.comp U₁.subtypeVal).retractFixedPointIndex := by
  -- Off Euclidean neighbourhood retracts both indices vanish; these are Hausdorff.
  by_cases hX : TauCeti.IsEuclideanNeighborhoodRetract X
  swap
  · simp only [retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hX]
  -- Apply the varying-open-set form to the open set of points that are not fixed points of a
  -- label other than `g`; its fixed points are those of label `g`, a closed part of the fixed set.
  have hK : IsCompact {p | (H p = p.2 → ℓ p = g) ∧ H p = p.2} := by
    refine hF.of_isClosed_subset ?_ fun p hp ↦ hp.2
    convert hℓ.preimage_isClosed_of_isClosed hF.isClosed (isClosed_discrete {g}) using 1
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨h, hp⟩ ↦ ⟨hp, h hp⟩, fun ⟨hp, h⟩ ↦ ⟨fun _ ↦ h, hp⟩⟩
  refine retractFixedPointIndex_eq_of_homotopy_of_isOpen H
    (hℓ.isOpen_setOf_mem_imp_eq hF.isClosed g) hK
    (fun x hx ↦ (hU₀ x hx).trans (imp_iff_right (by simpa using hx)).symm)
    (fun x hx ↦ (hU₁ x hx).trans (imp_iff_right (by simpa using hx)).symm)

end ContinuousMap
