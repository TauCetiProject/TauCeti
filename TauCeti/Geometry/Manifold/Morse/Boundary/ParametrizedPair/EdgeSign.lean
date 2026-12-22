/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDigonHomotopy

/-!
# The signs of the points over the edges of a family of pairs

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with pseudo-gradients
`X₀` and `X₁` adapted to them and orientation data `𝔬₀`, `𝔬₁` orienting their unstable manifolds,
and `Φ : ℝ → M → M` a family of maps. For critical points `p` of `f₀` and `q` of `f₁` of the same
index, the parametrized intersection from `p` to `q`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) is one-dimensional when the family is
Morse–Smale, and its points over the edges `λ = 0` and `λ = 1` are among its ends. For the
transition maps of a family of continuations, these are the continuation trajectories along the two
edges of the digon, whose signed counts the boundary identity of the integral digon homotopy
compares with the broken configurations
(`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SignedEnds`). This file signs them.

A point `z = (λ, y)` over an edge of a family with transverse edges is transverse to the levels of
`λ`: the restriction `v ↦ C (0, v)` of the comparison map `C : ℝ × Vp → Vq` of
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison` to `Vp` is an isomorphism
(`TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison_comp_inr`). Its sign from the
orientation of `Vp` to that of `Vq` (`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeSign`) only
involves the derivative of `Φ λ`, and is `1` exactly when the orientation of the parametrized
intersection points towards increasing `λ`
(`basis_orientation_eq_parametrizedPairIntersectionOrientation_iff`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
The signed counts of the edge points
(`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeCoeff`) are the coefficients of the signed edge
maps (`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeMap`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `parametrizedEdgeSign`: the sign of a point of a parametrized intersection at fixed parameter.
* `parametrizedEdgeCoeff`: the signed count of the points of `W^u_{X₀}(p) ∩ (Φ λ)⁻¹ (W^s_{X₁}(q))`.
* `parametrizedEdgeMap`: the linear map between Morse chains with these coefficients.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `bijective_parametrizedPairComparison_comp_inr`: at the points over the edges of a family with
  transverse edges, the comparison map at fixed parameter is an isomorphism.
* `parametrizedEdgeSign_eq_one_or_eq_neg_one`, `parametrizedEdgeSign_eq_one_or_eq_neg_one_of_edge`:
  the signs of these points are `±1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations give chain homotopic maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### The sign of a point at fixed parameter -/

section EdgeSign

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁) {p q : M}
  (φp : MorseChart E f₀ p) (φq : MorseChart E f₁ q) (Φ : ℝ → M → M)

/-- The **sign of a point at fixed parameter** `z = (λ, y)` of a parametrized intersection from `p`
to `q`, where `ind p = ind q`, for orientations `op` and `oq` of the unstable manifolds of `X₀` at
`p` and of `X₁` at `q`: the sign `Orientation.linearMapSign` of the restriction `v ↦ C (0, v)` of
the comparison map `C` to `Vp`, from `op` to `oq` reindexed. This restriction reads the derivative
of `Φ λ` alone on the unstable frame, in the normal coordinates of `W^s_{X₁}(q)`. At the points
over the edges of a family with transverse edges it is an isomorphism
(`TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison_comp_inr`), and the sign is
`1` exactly when the orientation of the parametrized intersection points towards increasing `λ`
(`basis_orientation_eq_parametrizedPairIntersectionOrientation_iff`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). -/
noncomputable def parametrizedEdgeSign
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) (z : ℝ × M) : ℤ :=
  op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
    ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))

/-- The sign of a point at fixed parameter is the sign of the comparison map restricted to the
unstable directions. -/
theorem parametrizedEdgeSign_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) (z : ℝ × M) :
    hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq z =
      op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
        ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) :=
  (rfl)

variable {hX₀ hX₁ φp φq Φ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-- **The comparison map at fixed parameter is an isomorphism over the edges.** For a family with
transverse edges, `f₀` Morse and `ind p = ind q`, at every point `z = (λ, y)` of the parametrized
intersection from `p` to `q` with `λ = 0` or `λ = 1`, the restriction `v ↦ C (0, v)` of the
comparison map to `Vp` is bijective: every vector of `Vq` is the normal coordinates of the image
under the derivative of `Φ λ` of a tangent vector of `W^u_{X₀}(p)`, up to a tangent vector of
`W^s_{X₁}(q)`, and `Vp` and `Vq` have the same dimension. -/
theorem bijective_parametrizedPairComparison_comp_inr (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (he : z.1 = 0 ∨ z.1 = 1) :
    Bijective ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hs : Surjective ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) := by
    intro w
    obtain ⟨u, rfl⟩ := hX₁.surjective_stableNormal_of_mem hφq hzs w
    -- Tangent vectors at `Φ λ y` are read as vectors of the model space `E`.
    obtain ⟨u', hu'⟩ : ∃ u' : E, u = u' := ⟨_, rfl⟩
    have hu : u' ∈ (((⊥ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q) (Φ z.1 z.2)) := by
      rw [hedge.map_sup_span_mtangentConeAt_eq_top hz he]
      exact Submodule.mem_top
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Submodule.mem_sup.1 hu
    obtain ⟨⟨μ, v₁⟩, hv₁, hd⟩ := Submodule.mem_map.1 hu₁
    obtain ⟨hμ, hv₁⟩ := Submodule.mem_prod.1 hv₁
    obtain rfl : μ = 0 := (Submodule.mem_bot ℝ).1 hμ
    obtain ⟨v, rfl⟩ := (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hzu) v₁).2 hv₁
    have hN : hX₁.stableNormal φq (Φ z.1 z.2) u' = hX₁.stableNormal φq (Φ z.1 z.2) u₁ := by
      rw [← hu₁₂]
      exact stableNormal_add_of_mem_span hφq hzs u₁ hu₂
    refine ⟨v, ?_⟩
    rw [hu', hN, ← hd]
    exact parametrizedPairComparison_apply hX₀ hX₁ φp φq Φ z (0, v)
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [φp.finrank_negativeWeight_fun, φq.finrank_negativeWeight_fun, hpq]

/-- **The sign of a point over an edge is `±1`**, for a family with transverse edges and a Morse
function `f₀`. -/
theorem parametrizedEdgeSign_eq_one_or_eq_neg_one (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
    {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (he : z.1 = 0 ∨ z.1 = 1) :
    hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq z = 1 ∨
      hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq z = -1 :=
  Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective
    (bijective_parametrizedPairComparison_comp_inr hφp hφq hedge hf₀ hpq hz he)

/-- **The sign of the point `(l, y)` over the edge `λ = l` is `±1`**, for `l = 0` or `l = 1`,
`y ∈ W^u_{X₀}(p)` with `Φ l y ∈ W^s_{X₁}(q)`, a family with transverse edges and a Morse function
`f₀`. -/
theorem parametrizedEdgeSign_eq_one_or_eq_neg_one_of_edge (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
    {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {l : ℝ}
    (hl : l = 0 ∨ l = 1) {y : M} (hy : y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q) :
    hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq (l, y) = 1 ∨
      hX₀.parametrizedEdgeSign hX₁ φp φq Φ op oq hpq (l, y) = -1 :=
  parametrizedEdgeSign_eq_one_or_eq_neg_one hφp hφq hedge hf₀ hpq
    (mem_parametrizedPairSlice_of_edge hl hy) hl

end EdgeSign

/-! ### The signed counts of the edge points -/

section EdgeCoeff

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (Φ : ℝ → M → M)

/-- The **signed count of the points of the edge `λ = l`** of the parametrized intersections from
the critical point `p` of `f₀` to the critical point `q` of `f₁`, for the orientation data `𝔬₀`
and `𝔬₁`: when `ind p = ind q`, the number of points `y` of `W^u_{X₀}(p) ∩ (Φ l)⁻¹ (W^s_{X₁}(q))`
counted with the signs `TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeSign` of `(l, y)`, and `0`
otherwise. When infinitely many points have nonzero sign, the count is the junk value `0`. -/
noncomputable def parametrizedEdgeCoeff (l : ℝ) (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) : ℤ :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q then
    ∑ᶠ y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q,
      hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
        (𝔬₁.orientation q) hpq (l, y)
  else 0

variable {hX₀ hX₁ 𝔬₀ 𝔬₁ Φ} {l : ℝ} {p : criticalPoints 𝓘(ℝ, E) f₀}
  {q : criticalPoints 𝓘(ℝ, E) f₁}

/-- For critical points of the same index, the edge count is the signed count of the points of
`W^u_{X₀}(p) ∩ (Φ l)⁻¹ (W^s_{X₁}(q))`. -/
theorem parametrizedEdgeCoeff_of_morseIndex_eq
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q =
      ∑ᶠ y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q,
        hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
          (𝔬₁.orientation q) hpq (l, y) :=
  dite_eq_left hpq

/-- The edge count vanishes between critical points of different indices. -/
@[simp]
theorem parametrizedEdgeCoeff_eq_zero_of_morseIndex_ne
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q = 0 :=
  dite_eq_right hpq

variable (hX₀ hX₁ 𝔬₀ 𝔬₁ Φ) in
/-- The **signed edge map** of the edge `λ = l` with coefficients in a ring `R`: the `R`-linear map
from the free module on the critical points of `f₀` to that on the critical points of `f₁` sending
`p` to the sum of the critical points `q` weighted by the signed counts
`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeCoeff` of the points of
`W^u_{X₀}(p) ∩ (Φ l)⁻¹ (W^s_{X₁}(q))`. -/
noncomputable def parametrizedEdgeMap (l : ℝ) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (R : Type*) [Ring R] :
    (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap R (hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l)

/-- The coefficient of `q` in the image of a chain `c` under the signed edge map is the sum over
the critical points `p` of `c p` times the signed count of the edge points from `p` to `q`. -/
theorem parametrizedEdgeMap_apply (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [Ring R]
    (c : criticalPoints 𝓘(ℝ, E) f₀ →₀ R) (q : criticalPoints 𝓘(ℝ, E) f₁) :
    hX₀.parametrizedEdgeMap hX₁ 𝔬₀ 𝔬₁ Φ l hf₁ R c q =
      c.sum fun p a ↦ a * (hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_apply _ c q

/-- The coefficient of `q` in the image of `a • p` under the signed edge map is `a` times the
signed count of the edge points from `p` to `q`. -/
@[simp]
theorem parametrizedEdgeMap_single_apply (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type*} [Ring R] (a : R) :
    hX₀.parametrizedEdgeMap hX₁ 𝔬₀ 𝔬₁ Φ l hf₁ R (Finsupp.single p a) q =
      a * (hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ l p q : R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  Finsupp.intMatrixMap_single_apply _ p a q

end EdgeCoeff

end IsAdaptedPseudoGradient

end TauCeti
