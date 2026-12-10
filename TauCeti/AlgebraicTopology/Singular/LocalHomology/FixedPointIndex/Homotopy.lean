/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
import Mathlib.Topology.LocallyConstant.Basic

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
locally constant on the connected interval. Near a time `t₀`, the tube lemma
(`generalized_tube_lemma`) gives an open neighbourhood `u` of `t₀` and an open neighbourhood `V`
of `K_{t₀}` with `u × V ⊆ O`. The times `t` at which `K_t` leaves `V` form the projection of the
compact set `K ∩ ([0, 1] × Vᶜ)`, a closed set missing `t₀`. Near `t₀`, therefore, `V ⊆ O_t` and
`K_t ⊆ V`, so excision (`ContinuousMap.retractFixedPointIndex_comp_inclusion`) computes `i(t)` on
the fixed open set `V`. On `V` the maps `H_t` for `t` in a small interval about `t₀` are joined by
the restriction of `H` along the segment from `t₀` to `t`, whose fixed set is compact, so their
indices agree by the homotopy invariance on `V`.

## Main results

* `ContinuousMap.retractFixedPointIndex_comp_subtypeVal_eq_of_forall_mem_iff`: the index of the
  restriction of a self-map to an open set depends only on the fixed points the open set contains.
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

/-- **The index of a restriction depends only on the fixed points it sees.** If the open sets `U`
and `W` contain the same fixed points of the self-map `f`, the restrictions of `f` to `U` and to
`W` have the same fixed-point index. -/
theorem retractFixedPointIndex_comp_subtypeVal_eq_of_forall_mem_iff (f : C(X, X))
    {U W : Opens X} (h : ∀ x, f x = x → (x ∈ U ↔ x ∈ W)) :
    (f.comp U.subtypeVal).retractFixedPointIndex =
      (f.comp W.subtypeVal).retractFixedPointIndex := by
  rw [← retractFixedPointIndex_comp_inclusion (inf_le_left : U ⊓ W ≤ U) _
      fun x hx ↦ ⟨x.property, (h x hx).1 x.property⟩,
    ← retractFixedPointIndex_comp_inclusion (inf_le_right : U ⊓ W ≤ W) _
      fun x hx ↦ ⟨(h x hx).2 x.property, x.property⟩]
  -- Both sides are `f` restricted to `U ⊓ W`, through the inclusions into `U` and into `W`.
  rfl

/-- The slice `{x | (t, x) ∈ O}` of an open subset `O` of `[0, 1] × X` at a time `t`. -/
private def sliceOpens {O : Set (I × X)} (hO : IsOpen O) (t : I) : Opens X :=
  ⟨Prod.mk t ⁻¹' O, hO.preimage (continuous_const.prodMk continuous_id)⟩

/-- The convex combinations of `t₀` and `t` stay in every ball about `t₀` that contains `t`. -/
private theorem dist_convexComb_le (t₀ t s : I) : dist (Icc.convexComb t₀ t s) t₀ ≤ dist t t₀ := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Icc.coe_convexComb,
    show (1 - (s : ℝ)) * t₀ + s * t - t₀ = s * (t - t₀) by ring, abs_mul,
    abs_of_nonneg s.property.1]
  exact mul_le_of_le_one_left (abs_nonneg _) s.property.2

/-- **A product neighbourhood of a compact set over a small interval of times.** Let `K` be a
compact subset of an open set `O ⊆ [0, 1] × X`. Every time `t₀` has a ball about it and an open set
`V ⊆ X` such that, at every time `t` of the ball, `V` lies in the slice `{x | (t, x) ∈ O}` and
contains the slice `{x | (t, x) ∈ K}`. -/
private theorem exists_opens_forall_mem_ball {O K : Set (I × X)} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) (t₀ : I) :
    ∃ V : Opens X, ∃ ε > 0, ∀ t ∈ Metric.ball t₀ ε,
      (∀ x ∈ V, (t, x) ∈ O) ∧ ∀ x, (t, x) ∈ K → x ∈ V := by
  -- A product neighbourhood `u × V ⊆ O` of the slice of `K` at time `t₀`.
  have hK₀ : IsCompact (Prod.snd '' (K ∩ {p | p.1 = t₀})) :=
    (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  obtain ⟨u, V, hu, hV, ht₀u, hK₀V, huV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := t₀)) hK₀ hO (by
      rintro ⟨t, x⟩ ⟨ht, p, ⟨hpK, hp₁⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      simp only at ht ⊢
      rw [ht, ← hp₁]
      exact hKO hpK)
  -- The times at which a point of `K` lies outside `V` form a closed set missing `t₀`.
  have hB : IsClosed (Prod.fst '' (K ∩ {p | p.2 ∉ V})) :=
    ((hK.inter_right (hV.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have ht₀B : t₀ ∉ Prod.fst '' (K ∩ {p | p.2 ∉ V}) := by
    rintro ⟨p, ⟨hpK, hpV⟩, rfl⟩
    exact hpV (hK₀V ⟨p, ⟨hpK, rfl⟩, rfl⟩)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hu.mem_nhds (ht₀u (mem_singleton t₀))) (hB.isOpen_compl.mem_nhds ht₀B))
  refine ⟨⟨V, hV⟩, ε, hε, fun t ht ↦ ⟨fun x hx ↦ huV ⟨(hεN ht).1, hx⟩, fun x hx ↦ ?_⟩⟩
  by_contra hxV
  exact (hεN ht).2 ⟨(t, x), ⟨hx, hxV⟩, rfl⟩

variable {F₀ F₁ : C(X, X)}

/-- Let the points of an open set `O ⊆ [0, 1] × X` fixed by the homotopy `H` form a compact set
`K`, and let `V ⊆ X` be open, contained in the slices of `O` and containing the slices of `K` at
the times of a set `N`. If the segment from `t₀` to `t` lies in `N`, the restriction of `H` to `V`
along that segment has a compact fixed set. -/
private theorem isCompact_setOf_apply_convexComb_eq [T2Space X] (H : F₀.Homotopy F₁)
    {O : Set (I × X)} (hK : IsCompact {p | p ∈ O ∧ H p = p.2}) {V : Opens X} {N : Set I}
    (hN : ∀ s ∈ N, (∀ x ∈ V, (s, x) ∈ O) ∧ ∀ x, (s, x) ∈ {p | p ∈ O ∧ H p = p.2} → x ∈ V)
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
  refine ⟨?_, fun hy ↦ ⟨(s, ⟨y, (hN _ (hseg s)).2 y hy⟩), hy.2, rfl⟩⟩
  rintro ⟨⟨s', x⟩, hx, hsx⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hsx
  exact ⟨(hN _ (hseg s')).1 x x.property, hx⟩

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
  obtain ⟨V, ε, hε, hN⟩ := exists_opens_forall_mem_ball hO hK (fun p hp ↦ hp.1) t₀
  -- Near `t₀`, `V` lies in the slice of `O` and contains its fixed points: it computes the index.
  -- The restriction of `H (s, ·)` to the slice, further restricted to `V`, is `H (s, ·)` on `V`.
  have hexc (s : I) (hs : s ∈ Metric.ball t₀ ε) :
      ((H.curry s).comp (sliceOpens hO s).subtypeVal).retractFixedPointIndex =
        ((H.curry s).comp V.subtypeVal).retractFixedPointIndex :=
    (retractFixedPointIndex_comp_inclusion (V := V) (U := sliceOpens hO s)
      (fun x hx ↦ (hN s hs).1 x hx) _ fun x hx ↦ (hN s hs).2 x ⟨x.property, by simpa using hx⟩).symm
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  rw [hexc t ht, hexc t₀ (Metric.mem_ball_self hε)]
  -- On `V`, the maps at times `t₀` and `t` are joined by the restriction of `H` along the segment
  -- from `t₀` to `t`, which stays in the ball.
  let G : ((H.curry t₀).comp V.subtypeVal).Homotopy ((H.curry t).comp V.subtypeVal) :=
    { toFun := fun p ↦ H (Icc.convexComb t₀ t p.1, p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  exact (retractFixedPointIndex_eq_of_homotopy G (isCompact_setOf_apply_convexComb_eq H hK hN
    fun s ↦ (dist_convexComb_le t₀ t s).trans_lt ht)).symm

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
  set F := {p : I × X | H p = p.2}
  -- The fixed points of the other labels form a closed set; `O` is its complement.
  have hC : IsClosed (F ∩ ℓ ⁻¹' {g}ᶜ) :=
    hℓ.preimage_isClosed_of_isClosed hF.isClosed (isClosed_discrete _)
  have hK : IsCompact {p | p ∈ (F ∩ ℓ ⁻¹' {g}ᶜ)ᶜ ∧ H p = p.2} := by
    refine hF.of_isClosed_subset ?_ fun p hp ↦ hp.2
    convert hℓ.preimage_isClosed_of_isClosed hF.isClosed (isClosed_discrete {g}) using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, mem_singleton_iff,
      not_and, not_not]
    exact ⟨fun ⟨h, hp⟩ ↦ ⟨hp, h hp⟩, fun ⟨hp, h⟩ ↦ ⟨fun _ ↦ h, hp⟩⟩
  have hmem (t : I) (x : X) (hx : H (t, x) = x) :
      (t, x) ∈ (F ∩ ℓ ⁻¹' {g}ᶜ)ᶜ ↔ ℓ (t, x) = g := by
    simp [F, hx]
  refine retractFixedPointIndex_eq_of_homotopy_of_isOpen H hC.isOpen_compl hK
    (fun x hx ↦ (hU₀ x hx).trans (hmem 0 x (by simpa using hx)).symm)
    (fun x hx ↦ (hU₁ x hx).trans (hmem 1 x (by simpa using hx)).symm)

end ContinuousMap
