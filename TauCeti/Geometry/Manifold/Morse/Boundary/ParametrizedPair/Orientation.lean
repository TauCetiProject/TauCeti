/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDigonHomotopy
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametricFrame
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold
public import TauCeti.LinearAlgebra.Orientation.ParameterKernel

/-!
# Orientations of the parametrized intersections of a family of pairs

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with pseudo-gradients
`X₀` and `X₁` adapted to them, and let `Φ : ℝ → M → M` be a one-parameter family of maps. The
parametrized intersection from `p` to `q`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) is the set of pairs `(λ, y)` with
`λ ∈ [0, 1]`, `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(q)`. Where the family is Morse–Smale it has
dimension `ind p - ind q + 1`
(`TauCeti.IsAdaptedPseudoGradient.finrank_parametrizedPairTangent_add_manifoldMorseIndex`). For the
transition maps of a family of continuation fields these are the spaces of digon trajectories:
rigid ones when `ind q = ind p + 1`, counted with the signs
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign` by the integral digon homotopy, and arcs
when `ind q = ind p`, whose ends are the broken configurations and the points over the edges
`λ = 0` and `λ = 1`. Comparing the signed counts of these ends needs the arcs oriented. This file
orients the tangent space of the parametrized intersection at each of its points, following the
convention

`ℝ ⊕ T W^u_{X₀}(p) = T (parametrized intersection) ⊕ T W^u_{X₁}(q)`,

with the parameter line first, the intersection before the unstable manifold of `q`, and the
unstable manifold of `q` standing for the normal space of `W^s_{X₁}(q)`.

Fix Morse charts `φp` of `f₀` at `p` and `φq` of `f₁` at `q` in which `X₀` and `X₁` are linear,
and orientations `op` and `oq` of their spaces `Vp` and `Vq` of coordinates of negative weight. At
a point `z = (λ, y)` of the parametrized intersection, the comparison map `C : ℝ × Vp → Vq`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison`) reads the derivative of
`(λ, y) ↦ Φ λ y` on a parameter velocity and a vector of the unstable frame of `W^u_{X₀}(p)` through
the normal coordinates of `W^s_{X₁}(q)`. Its kernel is the tangent space of the parametrized
intersection, read through the unstable frame
(`TauCeti.IsAdaptedPseudoGradient.mem_ker_parametrizedPairComparison_iff`). For a Morse–Smale
family `C` is onto (`TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison`) and its
kernel has dimension `ind p - ind q + 1`
(`TauCeti.IsAdaptedPseudoGradient.finrank_ker_parametrizedPairComparison_add`). So
`0 → ker C → ℝ × Vp → Vq → 0` is a short exact sequence, and the standard orientation of `ℝ`
followed by `op`, together with `oq`, induces an orientation of `ker C`, subspace first
(`Orientation.shortExactLeft`). This is the orientation of the parametrized intersection at `z`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`). It reverses when either
of `op` and `oq` does, and it does not depend on the Morse charts. When `(λ, y) ↦ Φ λ y` is of class
`C¹`, the comparison maps vary continuously with the point
(`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_parametrizedPairComparison`), which makes the
orientation locally constant along the parametrized intersection.

When `ind p = ind q`, the parametrized intersection is one-dimensional. At a point `z = (λ, y)`
where the restriction `v ↦ C (0, v)` of the comparison map to `Vp` is already an isomorphism, as at
the points over the edges `λ = 0` and `λ = 1` of a family with transverse edges, the intersection is
transverse to the levels of `λ`. The orientation of the parametrized intersection at `z` then points
towards increasing `λ` exactly when this restriction, which only involves the derivative of `Φ` in
the directions of `M`, carries `op` to `oq`
(`basis_orientation_eq_parametrizedPairIntersectionOrientation_iff`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). So a point over the edge `λ = 1` is an outgoing end of its arc
exactly when this sign is `1`, and a point over the edge `λ = 0` is an incoming end exactly when it
is `1`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`: the orientation of the
  tangent space of a parametrized intersection at one of its points.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `mem_ker_parametrizedPairComparison_iff`: the kernel of the comparison map is the tangent space
  of the parametrized intersection.
* `finrank_ker_parametrizedPairComparison_add`, `finrank_ker_parametrizedPairComparison`: where it
  is onto, the kernel of the comparison map has dimension `ind p - ind q + 1`; likewise for any
  surjective map `ℝ × Vp → Vq` (`finrank_ker_prod_add_of_surjective`,
  `finrank_ker_prod_of_surjective`).
* `parametrizedPairComparison_eq_comp_mvfderiv`: the comparison map is read through the flow of
  `X₁` and a Morse chart at `q`, as the derivative of a function on `ℝ × M`.
* `continuousWithinAt_parametrizedPairComparison`, `continuousOn_parametrizedPairComparison`: for
  `(λ, y) ↦ Φ λ y` of class `C¹`, the comparison maps vary continuously along the set of pairs
  `(λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(q)`, so the orientations are locally
  constant along it; `tendsto_parametrizedPairComparison_of_mem`: hence they converge along any
  sequence of such pairs tending to a point of that set.
* `shortExact_parametrizedPairIntersectionOrientation`,
  `parametrizedPairIntersectionOrientation_eq_iff`: the orientation is the unique one inducing the
  orientation `[ℝ][op]` with the subspace first.
* `parametrizedPairIntersectionOrientation_eq_orientation_iff`: its positive bases.
* `parametrizedPairIntersectionOrientation_neg_left`,
  `parametrizedPairIntersectionOrientation_neg_right`: reversing an orientation of an unstable
  manifold reverses it.
* `map_ker_parametrizedPairComparison_negativeChange`,
  `parametrizedPairIntersectionOrientation_map_negativeChange`: it does not depend on the Morse
  charts.
* `basis_orientation_eq_parametrizedPairIntersectionOrientation_iff`: on a one-dimensional
  parametrized intersection, at a point transverse to the levels of the parameter, the orientation
  points towards increasing parameter exactly when the comparison map at fixed parameter preserves
  orientations.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces) and §4.2 (the chain
  homotopy between the continuation maps of homotopic paths).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p q : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {Φ : ℝ → M → M} {z : ℝ × M}

/-! ### The kernel of the comparison map -/

/-- **The kernel of the comparison map is the tangent space of the parametrized intersection.** At
a point `z = (λ, y)` of the parametrized intersection from `p` to `q`, a parameter velocity `μ` and
a vector `v` of coordinates of negative weight lie in the kernel of the comparison map exactly when
`μ` followed by the vector of the unstable frame of `W^u_{X₀}(p)` on `v` is tangent to the
parametrized intersection. No transversality is needed. -/
theorem mem_ker_parametrizedPairComparison_iff
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q)
    (w : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    w ∈ LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ↔
      ((w.1, (hX₀.unstableFrame φp z.2 w.2 : E)) : ℝ × E) ∈
        hX₀.parametrizedPairTangent hX₁ Φ p q z := by
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hu : hX₀.unstableFrame φp z.2 w.2 ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) z.2) :=
    (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hzu) _).1 ⟨w.2, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, parametrizedPairComparison_apply,
    mem_parametrizedPairTangent]
  exact ⟨fun h ↦ ⟨hu, (stableNormal_eq_zero_iff hφq hzs _).1 h⟩,
    fun h ↦ (stableNormal_eq_zero_iff hφq hzs _).2 h.2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **The dimension of the kernel of a map out of `ℝ × Vp`.** A linear map from `ℝ × Vp`, for the
unstable directions `Vp` of a Morse chart at `p`, onto the unstable directions `Vq` of a Morse
chart at `q`, as are the comparison maps of a Morse–Smale family and their limits at broken
configurations, has a kernel of dimension `ind p - ind q + 1`. -/
theorem finrank_ker_prod_add_of_surjective
    {G : ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φq.weight i < 0} → ℝ)}
    (hG : Surjective G) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) + manifoldMorseIndex 𝓘(ℝ, E) f₁ q =
      1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
  have h := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φq.finrank_negativeWeight_fun,
    φp.finrank_prod_negativeWeight_fun] at h
  omega

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **The dimension of the kernel of a map out of `ℝ × Vp`**, when `1 + ind p = k + ind q`. -/
theorem finrank_ker_prod_of_surjective {k : ℕ}
    {G : ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φq.weight i < 0} → ℝ)}
    (hG : Surjective G)
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) = k := by
  have := finrank_ker_prod_add_of_surjective hG
  omega

/-- **The dimension of the kernel of the comparison map.** Where the comparison map `ℝ × Vp → Vq`
is onto, as at every point of a parametrized intersection of a Morse–Smale family
(`TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison`), its kernel, the tangent
space of the parametrized intersection, has dimension `ind p - ind q + 1`. -/
theorem finrank_ker_parametrizedPairComparison_add
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    Module.finrank ℝ (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p :=
  finrank_ker_prod_add_of_surjective hC

/-- **The dimension of the kernel of the comparison map**, when `1 + ind p = k + ind q`. This is
the dimension at which `TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`
orients the kernel. -/
theorem finrank_ker_parametrizedPairComparison {k : ℕ}
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    Module.finrank ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) = k :=
  finrank_ker_prod_of_surjective hC hk

/-! ### Continuity of the comparison maps -/

/-- **The comparison map read through the flow.** At a point `z` where `(λ, y) ↦ Φ λ y` is `C¹`
and whose image `Φ z` has a time `T` of linear forward flow in the Morse chart `φq`, the comparison
map is `e^{-T}` times the coordinates of negative weight of the derivative of `(φq ∘ Ψ_T) ∘ Φ`,
for the flow `Ψ` of `X₁`, on the parameter direction and the unstable frame. -/
theorem parametrizedPairComparison_eq_comp_mvfderiv
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    {z : ℝ × M} (hΦ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) z) {T : ℝ}
    (hT : T ∈ hX₁.linearForwardTimes φq (Φ z.1 z.2)) :
    hX₀.parametrizedPairComparison hX₁ φp φq Φ z =
      (Real.exp (-T) • LinearMap.toContinuousLinearMap φq.negativeCoord).comp
        ((mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((φq.toChart ∘ hX₁.flow T) ∘ uncurry Φ) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2))) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [parametrizedPairComparison_apply, stableNormal_eq_comp_mvfderiv hφq hT]
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg (Real.exp (-T) • LinearMap.toContinuousLinearMap φq.negativeCoord)
    (mvfderiv_comp_apply z
      ((hX₁.contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes hT).mdifferentiableAt
        one_ne_zero) (hΦ.mdifferentiableAt one_ne_zero) _).symm

/-- **The comparison maps vary continuously.** For `(λ, y) ↦ Φ λ y` of class `C¹`, the comparison
map at `z` is continuous at every point `z₀` of the set of pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and
`Φ λ y ∈ W^s_{X₁}(q)`, within that set, as a function of `z` with values in the fixed space of
linear maps from `ℝ × Vp` to `Vq`. No index or transversality condition is needed, and the
parameter `λ` is unrestricted. -/
theorem continuousWithinAt_parametrizedPairComparison
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {z₀ : ℝ × M}
    (hz₀ : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) :
    ContinuousWithinAt (hX₀.parametrizedPairComparison hX₁ φp φq Φ)
      (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) z₀ := by
  -- Near `Φ z₀` on `W^s_{X₁}(q)`, the comparison maps are read at one time `T` of linear forward
  -- flow (`parametrizedPairComparison_eq_comp_mvfderiv`), and the derivative of
  -- `(φq ∘ Φ¹_T) ∘ Φ` on the parameter direction and the unstable frame is continuous along
  -- `ℝ × W^u_{X₀}(p)`.
  obtain ⟨T, hT⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφq hz₀.2
  have hCh : ContinuousWithinAt
      (fun z ↦ (Real.exp (-T) • LinearMap.toContinuousLinearMap φq.negativeCoord).comp
        ((mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((φq.toChart ∘ hX₁.flow T) ∘ uncurry Φ) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z.2))))
      (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) z₀ :=
    continuousWithinAt_const.clm_comp
      ((continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame hφp hf₀
        ((hX₁.contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes
          (hT.self_of_nhds hz₀.2)).comp z₀ (hΦ z₀)) hz₀.1.2).mono fun _ hz ↦ hz.1.2)
  refine hCh.congr_of_eventuallyEq_of_mem ?_ hz₀
  filter_upwards [nhdsWithin_le_nhds (hΦ.continuous.continuousAt.eventually hT),
    self_mem_nhdsWithin] with z hzT hz
  exact parametrizedPairComparison_eq_comp_mvfderiv hφq (hΦ z) (hzT hz.2)

/-- **The comparison maps vary continuously** on the whole set of pairs `(λ, y)` with
`y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(q)`, for `(λ, y) ↦ Φ λ y` of class `C¹`. -/
theorem continuousOn_parametrizedPairComparison
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ)) :
    ContinuousOn (hX₀.parametrizedPairComparison hX₁ φp φq Φ)
      (univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q) :=
  fun _ hz ↦ continuousWithinAt_parametrizedPairComparison hφp hφq hf₀ hΦ hz

/-- Comparison maps of a parametrized pair converge at a point of the parametrized intersection. -/
theorem tendsto_parametrizedPairComparison_of_mem
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {x₀ : ℝ × M} (hp : x₀.2 ∈ hX₀.flow.unstableSet p) (hq : Φ x₀.1 x₀.2 ∈ hX₁.flow.stableSet q)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} (hw : Tendsto w l (𝓝 x₀))
    (hwp : ∀ᶠ n in l, (w n).2 ∈ hX₀.flow.unstableSet p)
    (hwq : ∀ᶠ n in l, Φ (w n).1 (w n).2 ∈ hX₁.flow.stableSet q) :
    Tendsto (fun n ↦ hX₀.parametrizedPairComparison hX₁ φp φq Φ (w n)) l
      (𝓝 (hX₀.parametrizedPairComparison hX₁ φp φq Φ x₀)) :=
  (continuousWithinAt_parametrizedPairComparison hφp hφq hf₀ hΦ
    ⟨⟨mem_univ _, hp⟩, hq⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hw, hwp.mp (hwq.mono fun _ h h' ↦ ⟨⟨mem_univ _, h'⟩, h⟩)⟩)

/-! ### The orientation of the parametrized intersection -/

section Orientation

variable {k : ℕ}

variable (hX₀ hX₁ φp φq Φ) in
/-- The **orientation of the parametrized intersection** from `p` to `q` at one of its points `z`:
the orientation of the kernel of the comparison map `C : ℝ × Vp → Vq` induced, subspace first, by
the standard orientation of the parameter line followed by the orientation `op` of `Vp`, and by the
orientation `oq` of `Vq`. This is the convention
`ℝ ⊕ T W^u_{X₀}(p) = T (parametrized intersection) ⊕ T W^u_{X₁}(q)`. It is defined when `C` is onto,
which holds at every point of the parametrized intersection for a Morse–Smale family
(`TauCeti.IsAdaptedPseudoGradient.surjective_parametrizedPairComparison`), and `k` is the dimension
`ind p - ind q + 1` of the parametrized intersection. -/
noncomputable def parametrizedPairIntersectionOrientation
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (z : ℝ × M) (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    Orientation ℝ (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)
      (Fin k) :=
  Orientation.shortExactLeft
    (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
    (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_parametrizedPairComparison hC hk)
    φq.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr hk)
      ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
        φp.finrank_negativeWeight_fun)) oq

variable (hX₀ hX₁ φp φq Φ) in
/-- The defining formula of the orientation of a parametrized intersection,
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`. -/
theorem parametrizedPairIntersectionOrientation_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (z : ℝ × M) (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC =
      Orientation.shortExactLeft
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_parametrizedPairComparison hC hk)
        φq.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr hk)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun)) oq :=
  (rfl)

variable
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q}

/-- The orientation of the parametrized intersection, followed by `oq`, induces the standard
orientation of the parameter line followed by `op` on `ℝ × Vp`. -/
@[simp]
theorem shortExact_parametrizedPairIntersectionOrientation
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (ha : Module.finrank ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) = k)
    (hc : Module.finrank ℝ ({i // φq.weight i < 0} → ℝ) = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    Orientation.shortExact
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC
        (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC) oq ha hc =
      Orientation.reindex ℝ _ (finCongr hk)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- **The characterization of the orientation of the parametrized intersection**: it is the unique
orientation of the kernel of the comparison map which, followed by `oq`, induces the standard
orientation of the parameter line followed by `op`. -/
theorem parametrizedPairIntersectionOrientation_eq_iff
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (ha : Module.finrank ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) = k)
    (hc : Module.finrank ℝ ({i // φq.weight i < 0} → ℝ) = manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (o : Orientation ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap) (Fin k)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC = o ↔
      Orientation.shortExact
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hC o oq ha hc =
        Orientation.reindex ℝ _ (finCongr hk)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun) :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- **The positive bases of the parametrized intersection.** Let `b` be a basis of the kernel of
the comparison map `C`, `e` a basis of `Vq`, and `B` a basis of `ℝ × Vp` made of `b` followed by
lifts along `C` of the vectors of `e`. Then `b` is positive for the orientation of the parametrized
intersection defined by `op` and the orientation of `e` exactly when `B` is positive for the
standard orientation of the parameter line followed by `op`. -/
theorem parametrizedPairIntersectionOrientation_eq_orientation_iff
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (b : Module.Basis (Fin k) ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap))
    (e : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)) ℝ ({i // φq.weight i < 0} → ℝ))
    (B : Module.Basis (Fin (k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)) ℝ
      (ℝ × ({i // φp.weight i < 0} → ℝ)))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) = b i)
    (hB₂ : ∀ j, hX₀.parametrizedPairComparison hX₁ φp φq Φ z (B (Fin.natAdd k j)) = e j) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op e.orientation hk z hC =
        b.orientation ↔
      B.orientation = Orientation.reindex ℝ _ (finCongr hk)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) := by
  rw [parametrizedPairIntersectionOrientation_eq_iff hC
      (finrank_ker_parametrizedPairComparison hC hk) φq.finrank_negativeWeight_fun,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b e B hB₁ hB₂]

/-- **Reversing the orientation at the source reverses the orientation of the parametrized
intersection.** -/
@[simp]
theorem parametrizedPairIntersectionOrientation_neg_left
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ (-op) oq hk z hC =
      -hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC := by
  rw [parametrizedPairIntersectionOrientation_def, parametrizedPairIntersectionOrientation_def,
    Orientation.prod_neg_right, Orientation.reindex_neg, Orientation.shortExactLeft_neg_left]

/-- **Reversing the orientation at the target reverses the orientation of the parametrized
intersection.** -/
@[simp]
theorem parametrizedPairIntersectionOrientation_neg_right
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op (-oq) hk z hC =
      -hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC := by
  rw [parametrizedPairIntersectionOrientation_def, parametrizedPairIntersectionOrientation_def,
    Orientation.shortExactLeft_neg_right]

/-- **The orientation at a point transverse to the levels of the parameter.** Let `ind p = ind q`,
so that the parametrized intersection is one-dimensional, and let `z` be a point at which the
restriction `v ↦ C (0, v)` of the comparison map `C` to `Vp` is an isomorphism, as at the points
over the edges of a family with transverse edges; then `C` is onto. A basis vector of the kernel of
`C` is positive for the orientation of the parametrized intersection exactly when its parameter
component, multiplied by the sign `Orientation.linearMapSign` of the restriction of `C` to `Vp` from
`op` to `oq`, is positive. So the parametrized intersection is oriented towards increasing
parameter exactly when this restriction carries `op` to `oq`. -/
theorem basis_orientation_eq_parametrizedPairIntersectionOrientation_iff
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (hL : Bijective ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)))
    (b : Module.Basis (Fin 1) ℝ
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)) :
    b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq
        (congrArg (1 + ·) hpq) z
        (Surjective.of_comp (f := (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap)
          hL.2) ↔
      0 < (op.linearMapSign (Orientation.reindex ℝ _ (finCongr hpq.symm) oq)
        ((hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) : ℝ) *
        (b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1 :=
  Orientation.basis_orientation_eq_shortExactLeft_ker_prod_iff hL _ φp.finrank_negativeWeight_fun
    φq.finrank_negativeWeight_fun _ op oq b

end Orientation

/-! ### Changing the Morse charts -/

section ChartChange

variable {φp' : MorseChart E f₀ p} {φq' : MorseChart E f₁ q} {k : ℕ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφp' : ∀ y ∈ φp'.toChart.source,
    φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart y (X₀ y)) =
      fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφq' : ∀ y ∈ φq'.toChart.source,
    φq'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq'.toChart y (X₁ y)) =
      fun i ↦ -(φq'.weight i * φq'.coord (φq'.toChart y) i))
include hφp hφp' hφq hφq'

/-- **The kernel of the comparison map in other Morse charts.** At a point of the parametrized
intersection from `p` to `q`, the identity of the parameter line times the change of negative
coordinates at `p` carries the kernel of the comparison map in the charts `φp`, `φq` onto the kernel
of the comparison map in the charts `φp'`, `φq'`. -/
theorem map_ker_parametrizedPairComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) :
    (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).map
        ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp') :
          ℝ × ({i // φp.weight i < 0} → ℝ) →ₗ[ℝ] ℝ × ({i // φp'.weight i < 0} → ℝ)) =
      LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp' φq' Φ z).toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext w
  obtain ⟨w, rfl⟩ := ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).surjective w
  simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe,
    parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz,
    LinearEquiv.map_eq_zero_iff]

/-- **The orientation of the parametrized intersection does not depend on the Morse charts.** At a
point of the parametrized intersection from `p` to `q`, replacing the Morse charts `φp` and `φq` by
`φp'` and `φq'` and transporting `op` and `oq` along the changes of negative coordinates transports
the orientation of the parametrized intersection along the isomorphism of the kernels of the
comparison maps induced by the identity of the parameter line times the change of negative
coordinates at `p`. -/
theorem parametrizedPairIntersectionOrientation_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φq Φ z))
    (hC' : Surjective (hX₀.parametrizedPairComparison hX₁ φp' φq' Φ z)) :
    hX₀.parametrizedPairIntersectionOrientation hX₁ φp' φq' Φ
        (Orientation.map _ (φp.negativeChange φp') op)
        (Orientation.map _ (φq.negativeChange φq') oq) hk z hC' =
      Orientation.map _ (((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).ofSubmodules
          _ _ (map_ker_parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz))
        (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φq Φ op oq hk z hC) := by
  have hK := map_ker_parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz
  set eK := ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).ofSubmodules _ _ hK
  have hprod : (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      (Orientation.map _ (φp.negativeChange φp') op) (Module.finrank_self ℝ)
        φp'.finrank_negativeWeight_fun =
      Orientation.map _ ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp'))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod op (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) := by
    rw [Orientation.map_prod, Orientation.map_refl, Equiv.refl_apply]
  rw [parametrizedPairIntersectionOrientation_eq_iff hC'
      (finrank_ker_parametrizedPairComparison hC' hk) φq'.finrank_negativeWeight_fun,
    ← Orientation.map_shortExact
      (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φq Φ z).toLinearMap).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_parametrizedPairComparison hC hk)
      φq.finrank_negativeWeight_fun _ _ _ eK
      ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')) (φq.negativeChange φq')
      (LinearMap.ext fun w ↦ (LinearEquiv.ofSubmodules_apply _ hK w).symm)
      (LinearMap.ext fun w ↦ parametrizedPairComparison_negativeChange hφp hφp' hφq hφq' hf₀ hz w),
    shortExact_parametrizedPairIntersectionOrientation, hprod, Orientation.map_reindex]

end ChartChange

end IsAdaptedPseudoGradient

end TauCeti
