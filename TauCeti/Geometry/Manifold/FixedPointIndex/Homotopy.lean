/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Homotopy
public import TauCeti.Geometry.Manifold.FixedPointIndex.Basic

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

This is the comparison that the orbit zeta function of a perturbation of a surface map, indexed by
the classes in `H₁` of the mapping torus rather than only by periods, needs along an isotopy: for
the iterate `F_t = ψ_t^[n]` of an isotopy of perturbations `ψ_t`, the label of a fixed point is the
class of the closed orbit of the suspension through it. That this label is continuous on the fixed
set of the isotopy is not proved here.

The proof restricts each `F_t` to the open set of the points that are not fixed points of another
label. There the index is the signed count of the fixed points of label `g`
(`TauCeti.retractFixedPointIndex_eq_sum_localFixedPointIndex`,
`TauCeti.IsNondegenerateFixedPt.localFixedPointIndex_eq_fixedPointSign`), and it is a homotopy
invariant (`ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_continuousOn`).

## Main results

* `TauCeti.sum_fixedPointSign_eq_of_homotopy`: along a homotopy of self-maps of a compact manifold,
  the signed count of the nondegenerate fixed points of each label is invariant.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
-/

public section

open Set TopologicalSpace

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsEuclideanNeighborhoodRetract M]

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
  -- At time `t`, the points that are not fixed points of `Φ (t, ·)` of a label other than `g`.
  have hC : IsClosed ({p : unitInterval × M | Φ p = p.2} ∩ ℓ ⁻¹' {g}ᶜ) :=
    hℓ.preimage_isClosed_of_isClosed hF.isClosed (isClosed_discrete _)
  let U (t : unitInterval) : Opens M :=
    ⟨(Prod.mk t ⁻¹' ({p : unitInterval × M | Φ p = p.2} ∩ ℓ ⁻¹' {g}ᶜ))ᶜ,
      (hC.preimage (continuous_const.prodMk continuous_id)).isOpen_compl⟩
  have hU (t : unitInterval) (x : M) (hx : Φ (t, x) = x) : x ∈ U t ↔ ℓ (t, x) = g := by
    simp [U, hx]
  -- On `U t` the index of `Φ (t, ·)` is the signed count of the fixed points of label `g`.
  have hcount (F : C(M, M)) (t : unitInterval) (hFt : ∀ x, F x = Φ (t, x)) (s : Finset M)
      (hs : ∀ x, x ∈ s ↔ F x = x ∧ ℓ (t, x) = g) (h : ∀ x ∈ s, IsNondegenerateFixedPt I F x) :
      (F.comp (U t).subtypeVal).retractFixedPointIndex = ∑ x ∈ s, fixedPointSign I F x := by
    rw [retractFixedPointIndex_eq_sum_localFixedPointIndex I (F := F) (fun _ ↦ rfl) fun x ↦ ?_]
    · exact Finset.sum_congr rfl fun x hx ↦ (h x hx).localFixedPointIndex_eq_fixedPointSign
    · rw [hs x]
      refine ⟨fun ⟨hx, hℓx⟩ ↦ ⟨(hU t x (by rw [← hFt, hx])).2 hℓx, hx⟩, fun ⟨hxU, hx⟩ ↦ ?_⟩
      exact ⟨hx, (hU t x (by rw [← hFt, hx])).1 hxU⟩
  rw [← hcount F₀ 0 (fun x ↦ (Φ.apply_zero x).symm) s₀ hs₀ h₀,
    ← hcount F₁ 1 (fun x ↦ (Φ.apply_one x).symm) s₁ hs₁ h₁]
  exact ContinuousMap.retractFixedPointIndex_eq_of_homotopy_of_continuousOn Φ hF hℓ g
    (fun x hx ↦ hU 0 x (by rwa [Φ.apply_zero])) (fun x hx ↦ hU 1 x (by rwa [Φ.apply_one]))

end TauCeti
