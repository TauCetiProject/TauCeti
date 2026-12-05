/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Orientation
import TauCeti.Analysis.Normed.Module.Orientation.KernelLine
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.TangentCone.Curve

/-!
# Orienting coordinates on the one-dimensional parametrized intersections

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with pseudo-gradients
`X₀` and `X₁` adapted to them, and `Φ : ℝ → M → M` a family of maps with `(λ, y) ↦ Φ λ y` of class
`C¹`, forming a Morse–Smale family
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`). Let `p` and `q` be critical
points of `f₀` and `f₁` with `ind p = ind q`. The parametrized intersection `P` from `p` to `q`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`), the pairs `(λ, y)` with `λ ∈ [0, 1]`,
`y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(q)`, is then one-dimensional, and orientations `op` and `oq`
of the unstable manifolds of `p` and `q` orient its tangent line at each point
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`): the tangent line is
the image of the kernel of the comparison map `C : ℝ × Vp → Vq` under `(μ, v) ↦ (μ, F_p v)`, `F_p`
the unstable frame, which the orientations induce with the subspace first. For the transition maps
of a family of continuations these are the arcs of digon trajectories, whose oriented ends the
integral digon homotopy counts. This file turns the pointwise orientations into an orientation of
`P` by local coordinates (`TauCeti.IsOrientingCoordinates`), the form in which the oriented count
of the endpoints of a compact one-manifold
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`)
consumes an orientation. Write `A ⊇ P` for the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and
`Φ λ y ∈ W^s_{X₁}(q)`, `λ` unrestricted, which slice charts of `ℝ × M` flatten near the points of
`P` (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet`).

* **The derivative of a function along the orientation.** For a function `g` on `ℝ × M` which is
  `C¹` at a point `x` of `A`, the derivative `dg ∘ (id × F_p)` is a linear form on `ℝ × Vp`. If it
  is positive on a positive vector of the kernel at `x`, then at every point `y` of `A` near `x` a
  vector of the kernel at `y` is positive exactly when `dg ∘ (id × F_p)` is positive on it
  (`eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_pos`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`). This is the reading of the orientations of a continuous
  family of lines of kernels by a continuous family of linear forms
  (`Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos`), applied to the
  comparison maps (`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_parametrizedPairComparison`)
  and to
  `dg ∘ (id × F_p)` along `A`
  (`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame`).
* **Functions increasing along the same tangent vector order `A` alike** near a point of `P`
  (`IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos`).
  In particular, at a point of `P` transverse to the levels of `λ`, as at the points over the
  edges `λ = 0` and `λ = 1` of a family with transverse edges, such a function orders `A` as `ε λ`
  does, `ε = ± 1` the sign of the comparison map at fixed parameter
  (`IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.eventually_lt_iff_mul_fst_lt`): this is
  how the orientation meets the edges.
* **Orienting coordinates.** At each point `x` of `P`, a linear form read in a chart flattening `A`
  near `x`, with its sign chosen to increase along the orientation at `x`, is a local coordinate of
  `A` (`TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos`). On a neighbourhood of `x` it
  increases along the orientation, so any two of these coordinates order `P` alike where both are
  defined: they orient `P`, edges included
  (`TauCeti.isOrientingCoordinates_of_mvfderiv_pos_of_subset`,
  `IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair.exists_isOrientingCoordinates`).

This is the parametrized counterpart of
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.OrientingCoordinates`, for the one-dimensional
intersections of a single pair. On `ℝ × M` the slice-chart lemmas of curves are applied to the
charts of `ℝ × M` read on the model vector space `ℝ × E`, across
`𝓘(ℝ, ℝ × E) = 𝓘(ℝ).prod 𝓘(ℝ, E)` (`modelWithCornersSelf_prod`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_pos`: near a point where the
  derivative of `g` is positive along the orientation, the positive vectors of the parametrized
  intersection are those on which the derivative of `g` is positive.
* `IsParametrizedMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos`: functions with positive
  derivatives along the same tangent vector order the parametrized intersection alike near the
  point.
* `IsParametrizedMorseSmalePair.eventually_lt_iff_mul_fst_lt`: at a point transverse to the levels
  of the parameter, a function increasing along the orientation orders it as `ε λ` does.
* `IsParametrizedMorseSmalePair.exists_isOrientingCoordinates`: the orientations of the
  one-dimensional parametrized intersection orient it by local coordinates, increasing along the
  orientation.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces) and §4.2 (the chain
  homotopy between the continuation maps of homotopic paths).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (oriented one-manifolds and the signed count of their boundary points).
-/

public section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p q : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {Φ : ℝ → M → M}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-! ### The derivative of a function along the orientation -/

/-- **The derivative of a function along the orientation of a one-dimensional parametrized
intersection.** Let `x` be a point of the set `A` of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and
`Φ λ y ∈ W^s_{X₁}(q)`, `ind p = ind q`, at which the comparison map is onto, and `g` a function on
`ℝ × M` which is `C¹` at `x`. If the derivative of `g` on the parameter direction and the unstable
frame is positive on a positive vector `b₀ 0` of the kernel of the comparison map at `x`, then at
the points `y` of `A` near `x`, a vector of the kernel at `y` is positive for the orientation of the
parametrized intersection exactly when this derivative of `g` is positive on it. -/
theorem eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_pos
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    {x : ℝ × M} (hx : x ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q)
    (hC₀ : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ x)) {g : ℝ × M → ℝ}
    (hg : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 g x)
    (b₀ : Basis (Fin 1) ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ x).toLinearMap))
    (hb₀ : b₀.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk x hC₀)
    (hpos : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g x).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp x.2)) (b₀ 0)) :
    ∀ᶠ y in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q] x,
      ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ y))
        (b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ y).toLinearMap)),
        (b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk y hC ↔
          0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g y).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp y.2)) (b 0)) := by
  set A := univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q
  -- Read on `A`, the comparison map and the derivative of `g` along the frame are continuous.
  have hL := (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1
    (continuousWithinAt_parametrizedPairComparison hφp hφq hf₀ hΦ hx)
  have hl := (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1
    ((continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame hφp hf₀ hg hx.1.2).mono
      fun _ hz ↦ hz.1.2)
  rw [parametrizedPairIntersectionOrientation_def] at hb₀
  have h := Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos hL hl hC₀ _
    φq.finrank_negativeWeight_fun _ _ b₀ hb₀ hpos
  refine (eventually_nhds_subtype_iff A ⟨x, hx⟩ (fun y ↦
    ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ y))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ y).toLinearMap)),
      (b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk y hC ↔
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g y).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp y.2)) (b 0)))).1
    (h.mono fun y hy hC b ↦ ?_)
  rw [parametrizedPairIntersectionOrientation_def]
  exact hy hC (finrank_ker_parametrizedPairComparison hC hk) b

/-! ### Orienting coordinates -/

namespace IsParametrizedMorseSmalePair

omit hφp hφq in
/-- The tangent spaces of a parametrized intersection of a Morse–Smale family are lines when
`ind p = ind q`. -/
private theorem finrank_parametrizedPairTangent_eq_one
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    {z : ℝ × M} (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    finrank ℝ (hX₀.parametrizedPairTangent hX₁ Φ p q z) = 1 := by
  have := finrank_parametrizedPairTangent_add_manifoldMorseIndex hX₀ hf₀ hz
    (h.map_sup_span_mtangentConeAt_eq_top hz)
  omega

/-- The unstable frame carries the kernel of the comparison map into the tangent space of the set
of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(q)`. -/
private theorem mem_span_mtangentConeAt_of_mem_ker (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {z : ℝ × M} (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q)
    {v : ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : v ∈ LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) :
    ((v.1, (hX₀.unstableFrame φp z.2 v.2 : E)) : ℝ × E) ∈ Submodule.span ℝ
      (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
        (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) z) := by
  rw [span_mtangentConeAt_univ_prod_unstableSet_inter_preimage_stableSet hX₀ hf₀ hΦ hz
    (h.map_sup_span_mtangentConeAt_eq_top hz)]
  exact (mem_ker_parametrizedPairComparison_iff hφp hφq hf₀ hz v).1 hv

/-- **Functions increasing along the same tangent vector order the parametrized intersection
alike.** Let `z` be a point of the parametrized intersection from `p` to `q` of a Morse–Smale
family, with `ind p = ind q`, and `v` a vector of the kernel of the comparison map at `z`, so that
`(v.1, F v.2)` is tangent to the intersection. If two functions `g` and `g'` on `ℝ × M`,
differentiable at `z`, have positive derivatives along it, then near `z` a point `w` of the set of
pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(q)` lies above `z` for `g` exactly when
it lies above `z` for `g'`. -/
theorem eventually_lt_iff_lt_of_mvfderiv_pos (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    {z : ℝ × M} (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) {g g' : ℝ × M → ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g z)
    (hg' : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g' z)
    {v : ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : v ∈ LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)
    (hgv : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v)
    (hg'v : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g' z).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) v) :
    ∀ᶠ w in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q] z,
      (g z < g w ↔ g' z < g' w) := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  obtain ⟨r, hzr, hr, hs⟩ := exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet
    hX₀ hf₀ hΦ hz (h.map_sup_span_mtangentConeAt_eq_top hz)
  have hτ := mem_span_mtangentConeAt_of_mem_ker hφp hφq h hf₀ hΦ hz hv
  have hgv' : 0 < mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g z
      ((v.1, (hX₀.unstableFrame φp z.2 v.2 : E)) : ℝ × E) := hgv
  have hg'v' : 0 < mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g' z
      ((v.1, (hX₀.unstableFrame φp z.2 v.2 : E)) : ℝ × E) := hg'v
  -- Read `ℝ × M` as a manifold modelled on the vector space `ℝ × E`, as the slice-chart lemmas of
  -- curves need.
  let _ : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    rw [modelWithCornersSelf_prod]; exact (inferInstance : IsManifold (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
  rw [← modelWithCornersSelf_prod] at hr hg hg' hτ hgv' hg'v'
  exact hs.eventually_lt_iff_lt_of_mvfderiv_pos one_ne_zero hr
    (finrank_parametrizedPairTangent_eq_one h hf₀ hk hz) hzr ⟨⟨mem_univ _, hzu⟩, hzs⟩ hg hg' hτ
    hgv' hg'v'

/-- **The orientation at a point transverse to the levels of the parameter, read by the
parameter.** Let `z` be a point of the one-dimensional parametrized intersection from `p` to `q`
of a Morse–Smale family at which the restriction `v ↦ C (0, v)` of the comparison map to `Vp` is an
isomorphism, as at the points over the edges of a family with transverse edges, and let `ε` be its
sign `Orientation.linearMapSign` from `op` to `oq`. A function `g` on `ℝ × M` with positive
derivative along the positive vectors of the kernel of `C` at `z` then orders the points near `z`
of the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(q)` as `ε λ` does. -/
theorem eventually_lt_iff_mul_fst_lt (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q)
    (hL : Bijective ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))) {g : ℝ × M → ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) g z)
    (hgpos : ∀ b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap),
      b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq
        (congrArg (1 + ·) hpq) z (Surjective.of_comp hL.2) →
      0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) g z).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0)) :
    ∀ᶠ w in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q] z,
      (g z < g w ↔
        (op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
          ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
            LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) : ℝ) * z.1 <
        (op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
          ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
            LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) : ℝ) * w.1) := by
  set ε : ℝ := (op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
    ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) : ℝ)
  have hC := Surjective.of_comp (f := (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)
    hL.2
  have hcard : Fintype.card (Fin 1) =
      finrank ℝ (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) := by
    rw [Fintype.card_fin, finrank_ker_parametrizedPairComparison hC (congrArg (1 + ·) hpq)]
  set b := (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq
    (congrArg (1 + ·) hpq) z hC).someBasis hcard
  have hb := Orientation.someBasis_orientation (hX₀.parametrizedPairIntersectionOrientation hX₁ φp
    φq Φ op oq (congrArg (1 + ·) hpq) z hC) hcard
  -- The function `ε λ` increases along the positive vector `b 0`: its parameter component has the
  -- sign `ε`.
  have hε : 0 < ε * (b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1 :=
    (basis_orientation_eq_parametrizedPairIntersectionOrientation_iff hpq hL b).1 hb
  have hfst (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) z) :
      mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((fun l : ℝ ↦ ε * l) ∘ Prod.fst) z v = ε * v.1 := by
    refine (mvfderiv_comp_fst_apply _ _ _).trans ((mvfderiv_eq_fderiv_apply _ _ _).trans ?_)
    simp [mul_comm]
  have hd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ((fun l : ℝ ↦ ε * l) ∘ Prod.fst) z :=
    ((contDiff_const.mul contDiff_id).contMDiff.mdifferentiableAt one_ne_zero).comp z
      mdifferentiableAt_fst
  exact eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq h hf₀ hΦ (congrArg (1 + ·) hpq) hz hg hd
    (b 0).property (hgpos b hb) ((hfst _).trans_gt hε)

/-- At each point `x` of a one-dimensional parametrized intersection there are a chart `r` of the
maximal atlas of `ℝ × M`, a linear form `ℓ` and an open neighbourhood `V` of `x` in the source of
`r`, such that `ℓ ∘ r` is injective along the set `A` of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and
`Φ λ y ∈ W^s_{X₁}(q)` on the source of `r`, and, at the points of `A` in `V`, its derivative on the
parameter direction and the unstable frame is positive exactly on the positive vectors of the kernel
of the comparison map. -/
private theorem exists_orientingCoordinate (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    {x : ℝ × M} (hx : x ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    ∃ (r : OpenPartialHomeomorph (ℝ × M) (ℝ × E)) (ℓ : ℝ × E →L[ℝ] ℝ) (V : Set (ℝ × M)),
      r ∈ IsManifold.maximalAtlas (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M) ∧ IsOpen V ∧ x ∈ V ∧
      V ⊆ r.source ∧
      InjOn (ℓ ∘ r)
        (r.source ∩ (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q)) ∧
      ∀ z ∈ V ∩ (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q),
        ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
          (b : Basis (Fin 1) ℝ
            (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)),
          (b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC ↔
            0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℓ ∘ r) z).comp
              ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2)) (b 0)) := by
  obtain ⟨-, hxu, hxs⟩ := mem_parametrizedPairSlice.1 hx
  have hxA : x ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q :=
    ⟨⟨mem_univ _, hxu⟩, hxs⟩
  obtain ⟨r, hxr, hr, hs⟩ := exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet
    hX₀ hf₀ hΦ hx (h.map_sup_span_mtangentConeAt_eq_top hx)
  have hC₀ := surjective_parametrizedPairComparison hφp hφq h hf₀ hx
  -- A positive vector `b₀ 0` of the kernel at `x`, and its image `τ` tangent to the intersection.
  set b₀ := (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk x hC₀).someBasis
    (by rw [Fintype.card_fin, finrank_ker_parametrizedPairComparison hC₀ hk])
  have hb₀ : b₀.orientation =
      hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk x hC₀ :=
    Orientation.someBasis_orientation _ _
  have hτ := mem_span_mtangentConeAt_of_mem_ker hφp hφq h hf₀ hΦ hx (b₀ 0).property
  have hτ0 : (((b₀ 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1,
      (hX₀.unstableFrame φp x.2 (b₀ 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2 : E)) : ℝ × E) ≠ 0 := by
    intro h0
    have h₁ : (b₀ 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1 = 0 := congrArg Prod.fst h0
    have h₂ : (b₀ 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2 = 0 :=
      injective_unstableFrame_of_mem hφp hf₀ hxu ((congrArg Prod.snd h0).trans (map_zero _).symm)
    exact b₀.ne_zero 0 (Submodule.coe_eq_zero.1
      (Prod.ext h₁ h₂ : (b₀ 0 : ℝ × ({i // φp.weight i < 0} → ℝ)) = 0))
  -- Read `ℝ × M` as a manifold modelled on the vector space `ℝ × E`, as the slice-chart lemmas of
  -- curves need.
  let _ : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    rw [modelWithCornersSelf_prod]; exact (inferInstance : IsManifold (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
  have hr' := hr
  rw [← modelWithCornersSelf_prod] at hr' hτ
  obtain ⟨ℓ, hinj, hpos⟩ := hs.exists_injOn_comp_mvfderiv_pos one_ne_zero hr'
    (finrank_parametrizedPairTangent_eq_one h hf₀ hk hx) hxr hxA hτ hτ0
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) 1 (ℓ ∘ r) x :=
    ℓ.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hr' hxr)
  rw [modelWithCornersSelf_prod] at hg hpos
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1
    (eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_pos hφp hφq hf₀ hΦ op oq hk
      hxA hC₀ hg b₀ hb₀ hpos)
  exact ⟨r, ℓ, V ∩ r.source, hr, hV.inter r.open_source, ⟨hxV, hxr⟩, inter_subset_right, hinj,
    fun z hz hC b ↦ hVS ⟨hz.1.1, hz.2⟩ hC b⟩

/-- **Orienting coordinates on a one-dimensional parametrized intersection of a Morse–Smale
family.** Let `ind p = ind q`, `(λ, y) ↦ Φ λ y` be of class `C¹`, and orient the parametrized
intersection from `p` to `q` at each of its points by orientations `op` and `oq` of the unstable
manifolds of `p` and `q`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`). Then the parametrized
intersection, edges `λ = 0` and `λ = 1` included, is oriented by local coordinates
(`TauCeti.IsOrientingCoordinates`): the coordinate `g x` at a point `x` is defined on an open
neighbourhood `U x` of `x`, `C¹` there, and increasing along the orientation, its derivative on the
parameter direction and the unstable frame being positive on the positive vectors of the kernel of
the comparison map. -/
theorem exists_isOrientingCoordinates (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    ∃ (U : ↥(hX₀.parametrizedPairSlice hX₁ Φ p q) → Set ↥(hX₀.parametrizedPairSlice hX₁ Φ p q))
      (g : ↥(hX₀.parametrizedPairSlice hX₁ Φ p q) → ℝ × M → ℝ),
      IsOrientingCoordinates U (fun x z ↦ g x z) ∧
      ∀ x, ∀ z ∈ U x, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 (g x) z ∧
        ∀ b : Basis (Fin 1) ℝ
            (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap),
          b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z
            (surjective_parametrizedPairComparison hφp hφq h hf₀ z.property) →
          0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (g x) z).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (z : ℝ × M).2)) (b 0) := by
  set P := hX₀.parametrizedPairSlice hX₁ Φ p q
  set A := univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q
  have hPA : P ⊆ A := fun z hz ↦ by
    obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
    exact ⟨⟨mem_univ _, hzu⟩, hzs⟩
  choose r ℓ V hr hV hxV hVr hinj hpos using fun x : P ↦
    exists_orientingCoordinate hφp hφq h hf₀ hΦ op oq hk x.property
  -- Read `ℝ × M` as a manifold modelled on the vector space `ℝ × E`, as the slice-chart lemmas of
  -- curves need.
  let _ : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  have : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    rw [modelWithCornersSelf_prod]; exact (inferInstance : IsManifold (𝓘(ℝ).prod 𝓘(ℝ, E)) 1 (ℝ × M))
  have hr' (x : P) : r x ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × E) 1 (ℝ × M) := by
    have := hr x
    rwa [← modelWithCornersSelf_prod] at this
  have hdiff' (x : P) (z : ℝ × M) (hz : z ∈ V x) :
      ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) 1 (ℓ x ∘ r x) z :=
    (ℓ x).contDiff.contMDiff.contMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas (hr' x) (hVr x hz))
  have hdiff (x : P) (z : ℝ × M) (hz : z ∈ V x) :
      ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 (ℓ x ∘ r x) z := by
    have := hdiff' x z hz
    rwa [modelWithCornersSelf_prod] at this
  refine ⟨fun x ↦ Subtype.val ⁻¹' V x, fun x ↦ ℓ x ∘ r x,
    isOrientingCoordinates_of_mvfderiv_pos_of_subset (n := 1) (s := P) (t := A) (V := V)
      (g := fun x ↦ ℓ x ∘ r x) one_ne_zero hPA (fun z hz ↦ ?_) hV hxV
      (fun x z hz ↦ (hdiff' x z hz).mdifferentiableAt one_ne_zero)
      (fun x ↦ (hinj x).mono (inter_subset_inter (hVr x) hPA)) (fun z hz ↦ ?_),
    fun x z hz ↦ ⟨hdiff x z hz, fun b hb ↦ (hpos x z ⟨hz, hPA z.property⟩ _ b).1 hb⟩⟩
  · obtain ⟨q', hzq, hq, hs⟩ := exists_isSliceChart_univ_prod_unstableSet_inter_preimage_stableSet
      hX₀ hf₀ hΦ hz (h.map_sup_span_mtangentConeAt_eq_top hz)
    rw [← modelWithCornersSelf_prod] at hq
    exact ⟨q', hq, hzq, _, hs, finrank_parametrizedPairTangent_eq_one h hf₀ hk hz⟩
  · -- Every coordinate defined at `z` increases along a positive vector of the kernel at `z`.
    have hC := surjective_parametrizedPairComparison hφp hφq h hf₀ hz
    have hcard : Fintype.card (Fin 1) =
        finrank ℝ (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) := by
      rw [Fintype.card_fin, finrank_ker_parametrizedPairComparison hC hk]
    set b := (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC).someBasis hcard
    have hb := Orientation.someBasis_orientation
      (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC) hcard
    have hτ := mem_span_mtangentConeAt_of_mem_ker hφp hφq h hf₀ hΦ hz (b 0).property
    rw [← modelWithCornersSelf_prod] at hτ
    refine ⟨_, hτ, fun x hzx ↦ ?_⟩
    have hp := (hpos x z ⟨hzx, hPA hz⟩ hC b).1 hb
    rw [← modelWithCornersSelf_prod] at hp
    exact hp

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
