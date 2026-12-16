/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Homotopy
public import TauCeti.Geometry.Manifold.FixedPointIndex.Basic
import TauCeti.Topology.Discrete

/-!
# Signed counts of labelled fixed points along a homotopy

Let `M` be a compact manifold without boundary and `Φ` a homotopy from `F₀` to `F₁` among
continuous self-maps of `M`. The count `∑ sgn det (1 - dF_x)` of the fixed points of a self-map
with nondegenerate fixed points is its fixed-point index
(`TauCeti.globalFixedPointIndex_eq_sum_fixedPointSign`), so it is the same for `F₀` and `F₁`. This
file refines that count by a label. Let `ℓ` be a function on `[0, 1] × M`, with values in a
discrete space, continuous on the fixed set `{(t, x) | Φ (t, x) = x}` of the homotopy, assumed
compact. Then for every label `g`, the signed count of the nondegenerate fixed points of label `g`
is the same at both ends (`TauCeti.sum_fixedPointSign_eq_of_homotopy`), although fixed points may
be created or cancelled at intermediate times.

For example, for the iterate `F_t = ψ_t^[n]` of an isotopy of maps `ψ_t`, the label of a fixed
point can be the class in `H₁` of the mapping torus of the closed orbit of the suspension through
it.

The proof restricts each `F_t` to the open set of the points that are not fixed points of another
label (`ContinuousMap.Homotopy.labelOpens`). There the index is the signed count of the fixed
points of label `g` (`TauCeti.retractFixedPointIndex_eq_sum_localFixedPointIndex`,
`TauCeti.IsNondegenerateFixedPt.localFixedPointIndex_eq_fixedPointSign`), and it is a homotopy
invariant (`ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_continuousOn`).

## Main results

* `ContinuousMap.Homotopy.labelOpens`: at time `t`, the open set of the points that are not fixed
  points of `Φ (t, ·)` of a label other than `g`.
* `TauCeti.retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign`: on an open set whose
  fixed points are exactly those of a label `g`, the index is the signed count of those points.
* `TauCeti.retractFixedPointIndex_eq_sum_fixedPointSign_of_homotopy`: the signed count of the
  fixed points of label `g` at the end of a homotopy is the index of its start on such an open set,
  even if the start has degenerate fixed points.
* `TauCeti.sum_fixedPointSign_eq_of_homotopy`: along a homotopy of self-maps of a compact manifold,
  the signed count of the nondegenerate fixed points of each label is invariant.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
-/

public section

open Set TopologicalSpace

namespace ContinuousMap.Homotopy

variable {X : Type*} [TopologicalSpace X] {F₀ F₁ : C(X, X)} (Φ : F₀.Homotopy F₁)
  (hF : IsClosed {p : unitInterval × X | Φ p = p.2}) {G : Type*} [TopologicalSpace G]
  [DiscreteTopology G] {ℓ : unitInterval × X → G} (hℓ : ContinuousOn ℓ {p | Φ p = p.2}) (g : G)

/-- **The points that are not fixed points of another label.** Let `ℓ` be a function on
`[0, 1] × X` with values in a discrete space, continuous on the closed fixed set
`{(t, x) | Φ (t, x) = x}` of a homotopy `Φ` of self-maps of `X`. At time `t`, this is the open set
of the points `x` such that `x` is a fixed point of `Φ (t, ·)` only if `ℓ (t, x) = g`. -/
def labelOpens (t : unitInterval) : Opens X :=
  ⟨{x | Φ (t, x) = x → ℓ (t, x) = g},
    (hℓ.isOpen_setOf_mem_imp_eq hF g).preimage (Continuous.prodMk_right t)⟩

/-- A fixed point of `Φ (t, ·)` lies in `Φ.labelOpens hF hℓ g t` exactly when its label is `g`. -/
theorem mem_labelOpens_iff {t : unitInterval} {x : X} (hx : Φ (t, x) = x) :
    x ∈ Φ.labelOpens hF hℓ g t ↔ ℓ (t, x) = g :=
  imp_iff_right hx

end ContinuousMap.Homotopy

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsEuclideanNeighborhoodRetract M]

variable (I) in
/-- **The index on the points that are not fixed points of another label.** Let `ℓ` label the
points of `M`, and let `U` be an open set whose fixed points of `F` are exactly those of label
`g`. If the fixed points `s` of `F` of label `g` are all nondegenerate, then the fixed-point index
of `F` on `U` is `∑_{x ∈ s} sgn det (1 - dF_x)`. -/
theorem retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign {F : C(M, M)} {G : Type*}
    {ℓ : M → G} {g : G} {U : Opens M} (hU : ∀ x, F x = x → (x ∈ U ↔ ℓ x = g)) {s : Finset M}
    (hs : ∀ x, x ∈ s ↔ F x = x ∧ ℓ x = g) (h : ∀ x ∈ s, IsNondegenerateFixedPt I F x) :
    (F.comp U.subtypeVal).retractFixedPointIndex = ∑ x ∈ s, fixedPointSign I F x := by
  rw [retractFixedPointIndex_eq_sum_localFixedPointIndex I (F := F) (fun _ ↦ rfl) fun x ↦ ?_]
  · exact Finset.sum_congr rfl fun x hx ↦ (h x hx).localFixedPointIndex_eq_fixedPointSign
  · rw [hs x]
    exact ⟨fun ⟨hx, hℓx⟩ ↦ ⟨(hU x hx).2 hℓx, hx⟩, fun ⟨hxU, hx⟩ ↦ ⟨hx, (hU x hx).1 hxU⟩⟩

variable (I) in
/-- **The labelled count at the end of a homotopy is an index at its start.** Let `Φ` be a
homotopy from `F₀` to `F₁` among continuous self-maps of `M`, with compact fixed set, and let `ℓ`
be a function on `[0, 1] × M` with values in a discrete space, continuous on that fixed set. For a
label `g`, let `U₀` be an open set whose fixed points of `F₀` are exactly those of label `g`, and
let `s₁` be the fixed points of `F₁` of label `g`, all nondegenerate. Then the fixed-point index of
`F₀` on `U₀` is `∑_{x ∈ s₁} sgn det (1 - dF₁_x)`. The map `F₀` may have degenerate fixed points. -/
theorem retractFixedPointIndex_eq_sum_fixedPointSign_of_homotopy {F₀ F₁ : C(M, M)}
    (Φ : F₀.Homotopy F₁) (hF : IsCompact {p : unitInterval × M | Φ p = p.2}) {G : Type*}
    [TopologicalSpace G] [DiscreteTopology G] {ℓ : unitInterval × M → G}
    (hℓ : ContinuousOn ℓ {p | Φ p = p.2}) (g : G) {U₀ : Opens M}
    (hU₀ : ∀ x, F₀ x = x → (x ∈ U₀ ↔ ℓ (0, x) = g)) {s₁ : Finset M}
    (hs₁ : ∀ x, x ∈ s₁ ↔ F₁ x = x ∧ ℓ (1, x) = g) (h₁ : ∀ x ∈ s₁, IsNondegenerateFixedPt I F₁ x) :
    (F₀.comp U₀.subtypeVal).retractFixedPointIndex = ∑ x ∈ s₁, fixedPointSign I F₁ x := by
  have hU₁ (x : M) (hx : F₁ x = x) : x ∈ Φ.labelOpens hF.isClosed hℓ g 1 ↔ ℓ (1, x) = g :=
    Φ.mem_labelOpens_iff hF.isClosed hℓ g (by rwa [Φ.apply_one])
  rw [ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_continuousOn Φ hF hℓ g hU₀ hU₁]
  exact retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign I
    (ℓ := fun x ↦ ℓ (1, x)) hU₁ hs₁ h₁

variable (I) in
/-- **Signed counts of labelled fixed points are homotopy invariant.** Let `Φ` be a homotopy from
`F₀` to `F₁` among continuous self-maps of a manifold `M` without boundary that is a Euclidean
neighbourhood retract, such as a compact smooth manifold
(`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`), with compact fixed set
`{(t, x) | Φ (t, x) = x}`, as when `M` is compact. Let `ℓ` be a function on `[0, 1] × M` with
values in a discrete space, continuous on that fixed set. For a label `g`, let `s₀` and `s₁` be
the fixed points of `F₀` and of `F₁` of label `g`, all nondegenerate. Then
`∑_{x ∈ s₀} sgn det (1 - dF₀_x) = ∑_{x ∈ s₁} sgn det (1 - dF₁_x)`. -/
theorem sum_fixedPointSign_eq_of_homotopy {F₀ F₁ : C(M, M)} (Φ : F₀.Homotopy F₁)
    (hF : IsCompact {p : unitInterval × M | Φ p = p.2}) {G : Type*} [TopologicalSpace G]
    [DiscreteTopology G] {ℓ : unitInterval × M → G} (hℓ : ContinuousOn ℓ {p | Φ p = p.2}) (g : G)
    {s₀ s₁ : Finset M}
    (hs₀ : ∀ x, x ∈ s₀ ↔ F₀ x = x ∧ ℓ (0, x) = g) (hs₁ : ∀ x, x ∈ s₁ ↔ F₁ x = x ∧ ℓ (1, x) = g)
    (h₀ : ∀ x ∈ s₀, IsNondegenerateFixedPt I F₀ x) (h₁ : ∀ x ∈ s₁, IsNondegenerateFixedPt I F₁ x) :
    ∑ x ∈ s₀, fixedPointSign I F₀ x = ∑ x ∈ s₁, fixedPointSign I F₁ x := by
  have hU₀ (x : M) (hx : F₀ x = x) : x ∈ Φ.labelOpens hF.isClosed hℓ g 0 ↔ ℓ (0, x) = g :=
    Φ.mem_labelOpens_iff hF.isClosed hℓ g (by rwa [Φ.apply_zero])
  rw [← retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign I
    (ℓ := fun x ↦ ℓ (0, x)) hU₀ hs₀ h₀]
  exact retractFixedPointIndex_eq_sum_fixedPointSign_of_homotopy I Φ hF hℓ g hU₀ hs₁ h₁

end TauCeti
