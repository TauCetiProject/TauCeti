/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Sign
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# Orientations of the intersections of a Morse–Smale pair

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with pseudo-gradients
`X₀` and `X₁` adapted to them forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and let `p` and `r` be critical points of
`f₀` and `f₁`. The intersection `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is a manifold of dimension
`k = ind p - ind r`. For the pair transported by the transition diffeomorphism of a continuation,
these intersections are the spaces of continuation trajectories
(`TauCeti.IsContinuationField.eventually_morseContinuationSlice_eq_preimage_mpullback`): rigid ones
when `k = 0`, counted with the signs `TauCeti.IsAdaptedPseudoGradient.pairSign` by the integral
continuation map, and arcs when `k = 1`, whose ends are the broken configurations of
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation`. Comparing the signed counts of these
ends needs the arcs oriented. This file constructs the orientation of the tangent space of the
intersection at each of its points, following the convention

`T W^u_{X₀}(p) = T (W^u_{X₀}(p) ∩ W^s_{X₁}(r)) ⊕ T W^u_{X₁}(r)`,

with the intersection first and the unstable manifold of `r` standing for the normal space of
`W^s_{X₁}(r)`.

Fix Morse charts `φp` of `f₀` at `p` and `φr` of `f₁` at `r` in which `X₀` and `X₁` are linear,
and orientations `op` and `or` of their spaces `Vp` and `Vr` of coordinates of negative weight. At
a point `y` of the intersection, the comparison map `C : Vp → Vr`
(`TauCeti.IsAdaptedPseudoGradient.pairComparison`) reads the vector `Fp v` of the unstable frame
of `W^u_{X₀}(p)` through the normal coordinates of `W^s_{X₁}(r)`. For a Morse–Smale pair:

* `C` is onto (`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison`): the tangent spaces of
  `W^u_{X₀}(p)` and `W^s_{X₁}(r)` span the tangent space of `M`, and the normal coordinates
  vanish on the second;
* its kernel is the tangent space of the intersection, read through the unstable frame
  (`TauCeti.IsAdaptedPseudoGradient.mem_ker_pairComparison_iff`), of dimension `k`
  (`TauCeti.IsAdaptedPseudoGradient.finrank_ker_pairComparison_add`).

So `0 → ker C → Vp → Vr → 0` is a short exact sequence, and `op` and `or` induce an orientation of
`ker C`, subspace first (`Orientation.shortExactLeft`). This is the orientation of the
intersection at `y` (`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`). Concretely, a
basis of `ker C` is positive exactly when it is followed to an `op`-positive basis of `Vp` by lifts
along `C` of an `or`-positive basis of `Vr`
(`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_eq_orientation_iff`).

When `k = 0` the comparison map is an isomorphism, and whether it carries `op` to `or` is the sign
`TauCeti.IsAdaptedPseudoGradient.pairSign` of the point. Unlike the spaces of trajectories of a
single pseudo-gradient, the intersection is not invariant under a flow, so no flow direction is
split off and the convention has two factors rather than three.

The orientation reverses when either of `op` and `or` does
(`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_neg_left`,
`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_neg_right`), and it does not depend on
the Morse charts: changing them and transporting `op` and `or` along the changes of negative
coordinates transports the orientation along the induced isomorphism of the kernels
(`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation_map_negativeChange`).

The comparison map depends continuously on the point of the intersection
(`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_pairComparison`), so the orientation is
locally constant along the intersection: read on bases of the kernels converging to a basis of the
kernel at `y₀`, the orientations at the points near `y₀` are the orientation at `y₀`
(`TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff`). This is what
makes the pointwise orientations an orientation of the arcs of the one-dimensional intersections.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`: the orientation of the tangent
  space of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at one of its points.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `surjective_pairComparison`: for a Morse–Smale pair the comparison map is onto.
* `mem_ker_pairComparison_iff`: its kernel is the tangent space of the intersection.
* `finrank_ker_pairComparison_add`, `finrank_ker_pairComparison`: where it is onto, its kernel has
  dimension `ind p - ind r`.
* `shortExact_pairIntersectionOrientation`, `pairIntersectionOrientation_eq_iff`: the orientation
  is the unique one inducing `op` with the subspace first.
* `pairIntersectionOrientation_eq_orientation_iff`: its positive bases.
* `pairIntersectionOrientation_neg_left`, `pairIntersectionOrientation_neg_right`: reversing an
  orientation of an unstable manifold reverses it.
* `map_ker_pairComparison_negativeChange`, `pairIntersectionOrientation_map_negativeChange`: it
  does not depend on the Morse charts.
* `continuousWithinAt_pairComparison`, `continuousOn_pairComparison`: the comparison maps vary
  continuously along the intersection.
* `eventually_pairIntersectionOrientation_eq_iff`: the orientation is locally constant along the
  intersection.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds and of the
  moduli spaces) and §4.1 (continuation maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p r : M}
  {φp : MorseChart E f₀ p} {φr : MorseChart E f₁ r}

/-! ### The comparison map on the intersection -/

section Comparison

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφr

/-- **The comparison map of a Morse–Smale pair is onto.** At every point `y` of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, the comparison map `Vp → Vr` is surjective: every vector of `Vr` is
the normal coordinates of a tangent vector at `y`, which splits along the transverse sum
`T W^u_{X₀}(p) + T W^s_{X₁}(r)`, and the normal coordinates vanish on the second summand. -/
theorem surjective_pairComparison (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {y : M} (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    Surjective (hX₀.pairComparison hX₁ φp φr y) := by
  intro w
  obtain ⟨u, rfl⟩ := hX₁.surjective_stableNormal_of_mem hφr hy.2 w
  -- Tangent vectors at `y` are read as vectors of the model space `E`.
  obtain ⟨u', hu'⟩ : ∃ u' : E, u = u' := ⟨_, rfl⟩
  have hu : u' ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet r) y) := by
    rw [h.span_mtangentConeAt_sup_eq_top hy]
    exact Submodule.mem_top
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Submodule.mem_sup.1 hu
  obtain ⟨v, hv⟩ := (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hy.1) u₁).2 hu₁
  have hNu₂ : hX₁.stableNormal φr y u₂ = 0 := (stableNormal_eq_zero_iff hφr hy.2 u₂).2 hu₂
  have hN : hX₁.stableNormal φr y u' = hX₁.stableNormal φr y u₁ := by
    rw [← hu₁₂]
    exact ((hX₁.stableNormal φr y).map_add u₁ u₂).trans (by rw [hNu₂, add_zero])
  refine ⟨v, ?_⟩
  rw [pairComparison_apply, hv]
  exact hN.symm.trans (congrArg (hX₁.stableNormal φr y) hu'.symm)

/-- **The kernel of the comparison map is the tangent space of the intersection.** For a
Morse–Smale pair, at a point `y` of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, the unstable frame of `X₀` carries
a vector `v` to a vector tangent to the intersection exactly when the comparison map vanishes on
`v`. -/
theorem mem_ker_pairComparison_iff (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {y : M} (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (v : {i // φp.weight i < 0} → ℝ) :
    v ∈ LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap ↔
      hX₀.unstableFrame φp y v ∈ Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) y) := by
  have hu : hX₀.unstableFrame φp y v ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) y) :=
    (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hy.1) _).1 ⟨v, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pairComparison_apply,
    h.span_mtangentConeAt_unstableSet_inter_stableSet hf₀ hy]
  exact ⟨fun h ↦ ⟨hu, (stableNormal_eq_zero_iff hφr hy.2 _).1 h⟩,
    fun h ↦ (stableNormal_eq_zero_iff hφr hy.2 _).2 h.2⟩

/-- **The comparison maps vary continuously on `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`.** The comparison map
at `y` is continuous at every point of the intersection within it, as a function of `y` with values
in the fixed space of linear maps from `Vp` to `Vr`. No index or transversality condition is
needed. -/
theorem continuousWithinAt_pairComparison (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    ContinuousWithinAt (hX₀.pairComparison hX₁ φp φr)
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) y₀ := by
  -- Near `y₀` on `W^s_{X₁}(r)`, the normal coordinates are, at one time `T` of linear forward
  -- flow, `e^{-T}` times the coordinates of negative weight of the derivative of
  -- `g = φr ∘ Φ¹_T`, and the derivative of `g` along the unstable frame of `X₀` is continuous on
  -- `W^u_{X₀}(p)`.
  obtain ⟨T, hT⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφr hy₀.2
  have hT₀ : T ∈ hX₁.linearForwardTimes φr y₀ := hT.self_of_nhds hy₀.2
  have hCh : ContinuousWithinAt
      (fun y ↦ (Real.exp (-T) • LinearMap.toContinuousLinearMap φr.negativeCoord).comp
        ((mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX₁.flow T) y).comp (hX₀.unstableFrame φp y)))
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) y₀ :=
    continuousWithinAt_const.clm_comp
      ((hX₀.continuousWithinAt_mvfderiv_comp_unstableFrame hφp hf₀
        ((hX₁.contMDiffAt_toChart_comp_flow ((hX₁.mem_linearForwardTimes φr).1 hT₀).1).of_le
          (by norm_cast)) hy₀.1).mono
        (inter_subset_left (t := hX₁.flow.stableSet r)))
  refine hCh.congr_of_eventuallyEq_of_mem ?_ hy₀
  filter_upwards [nhdsWithin_le_nhds hT, self_mem_nhdsWithin] with y hyT hy
  ext v : 1
  rw [pairComparison_apply, stableNormal_eq_comp_mvfderiv hφr (hyT hy.2)]
  simp only [ContinuousLinearMap.comp_apply]

/-- **The comparison maps vary continuously on all of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`.** -/
theorem continuousOn_pairComparison (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    ContinuousOn (hX₀.pairComparison hX₁ φp φr)
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :=
  fun _ hy ↦ continuousWithinAt_pairComparison hφp hφr hf₀ hy

end Comparison

/-- **The dimension of the kernel of the comparison map.** Where the comparison map is onto, as at
every point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` for a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison`), its kernel, the tangent space of the
intersection, has dimension `ind p - ind r`. -/
theorem finrank_ker_pairComparison_add {y : M}
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    Module.finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) +
      manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
  have h := LinearMap.finrank_range_add_finrank_ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap
  rw [LinearMap.range_eq_top.2 hC, finrank_top, φr.finrank_negativeWeight_fun,
    φp.finrank_negativeWeight_fun] at h
  omega

/-! ### The orientation of the intersection -/

section Orientation

variable {y : M} {k : ℕ}

/-- **The dimension of the intersection.** Where the comparison map is onto, its kernel has
dimension `k` when `ind p = k + ind r`. This is the dimension at which
`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients the kernel. -/
theorem finrank_ker_pairComparison (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    Module.finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) = k := by
  have := finrank_ker_pairComparison_add hC
  omega

variable (hX₀ hX₁ φp φr)

/-- The **orientation of the intersection** `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` of a pair at one of its
points `y`: the orientation of the kernel of the comparison map `C : Vp → Vr` induced, subspace
first, by the orientations `op` of `Vp` and `or` of `Vr`. This is the convention
`T W^u_{X₀}(p) = T (W^u_{X₀}(p) ∩ W^s_{X₁}(r)) ⊕ T W^u_{X₁}(r)`. It is defined when `C` is onto,
which holds at every point of the intersection for a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison`), and `k` is the dimension
`ind p - ind r` of the intersection. -/
noncomputable def pairIntersectionOrientation
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) (y : M)
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    Orientation ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) (Fin k) :=
  Orientation.shortExactLeft
    (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
    (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_pairComparison hC hk)
    φr.finrank_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr hk) op) or

/-- The defining formula of `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`. -/
theorem pairIntersectionOrientation_def
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) (y : M)
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC =
      Orientation.shortExactLeft
        (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_pairComparison hC hk)
        φr.finrank_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr hk) op) or :=
  (rfl)

variable {hX₀ hX₁ φp φr}

variable
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r))}
  {hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r}

/-- The orientation of the intersection, followed by `or`, induces `op` on `Vp`. -/
@[simp]
theorem shortExact_pairIntersectionOrientation
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (ha : Module.finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) = k)
    (hc : Module.finrank ℝ ({i // φr.weight i < 0} → ℝ) = manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    Orientation.shortExact
        (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC
        (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC) or ha hc =
      Orientation.reindex ℝ _ (finCongr hk) op :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- **The characterization of the orientation of the intersection**: it is the unique orientation
of the kernel of the comparison map which, followed by `or`, induces `op`. -/
theorem pairIntersectionOrientation_eq_iff (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (ha : Module.finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) = k)
    (hc : Module.finrank ℝ ({i // φr.weight i < 0} → ℝ) = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (o : Orientation ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap) (Fin k)) :
    hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC = o ↔
      Orientation.shortExact
        (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hC o or ha hc =
        Orientation.reindex ℝ _ (finCongr hk) op :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- **The positive bases of the intersection.** Let `b` be a basis of the kernel of the comparison
map `C`, `e` a basis of `Vr`, and `B` a basis of `Vp` made of `b` followed by lifts along `C` of
the vectors of `e`. Then `b` is positive for the orientation of the intersection defined by `op`
and the orientation of `e` exactly when `B` is positive for `op`. -/
theorem pairIntersectionOrientation_eq_orientation_iff
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (b : Module.Basis (Fin k) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap))
    (e : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)) ℝ ({i // φr.weight i < 0} → ℝ))
    (B : Module.Basis (Fin (k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)) ℝ
      ({i // φp.weight i < 0} → ℝ))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) = b i)
    (hB₂ : ∀ j, hX₀.pairComparison hX₁ φp φr y (B (Fin.natAdd k j)) = e j) :
    hX₀.pairIntersectionOrientation hX₁ φp φr op e.orientation hk y hC = b.orientation ↔
      B.orientation = Orientation.reindex ℝ _ (finCongr hk) op := by
  rw [pairIntersectionOrientation_eq_iff hC (finrank_ker_pairComparison hC hk)
      φr.finrank_negativeWeight_fun,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b e B hB₁ hB₂]

/-- **Reversing the orientation at the source reverses the orientation of the intersection.** -/
@[simp]
theorem pairIntersectionOrientation_neg_left
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    hX₀.pairIntersectionOrientation hX₁ φp φr (-op) or hk y hC =
      -hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC := by
  rw [pairIntersectionOrientation_def, pairIntersectionOrientation_def, Orientation.reindex_neg,
    Orientation.shortExactLeft_neg_left]

/-- **Reversing the orientation at the target reverses the orientation of the intersection.** -/
@[simp]
theorem pairIntersectionOrientation_neg_right
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) :
    hX₀.pairIntersectionOrientation hX₁ φp φr op (-or) hk y hC =
      -hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC := by
  rw [pairIntersectionOrientation_def, pairIntersectionOrientation_def,
    Orientation.shortExactLeft_neg_right]

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφr

/-- **The orientation of the intersection is locally constant.** Let `y₀` be a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at which the comparison map is onto, `b₀` a basis of its kernel, and
`v y` families of vectors of `Vp` tending to `b₀` as `y` tends to `y₀` in the intersection. Then
at the points `y` of the intersection near `y₀`, a basis of the kernel of the comparison map at `y`
made of the vectors `v y` is positive for the orientation of the intersection at `y` exactly when
`b₀` is positive for the orientation at `y₀`. The comparison maps are continuous
(`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_pairComparison`), so this is the local
constancy of the orientations of the kernels of a continuous family of surjections. -/
theorem eventually_pairIntersectionOrientation_eq_iff
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (hC₀ : Surjective (hX₀.pairComparison hX₁ φp φr y₀))
    (b₀ : Module.Basis (Fin k) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y₀).toLinearMap))
    {v : M → Fin k → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v (𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] y₀)
      (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ y in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] y₀,
      ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
        (b : Module.Basis (Fin k) ℝ
          (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap)),
        (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v y i) →
        (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC = b.orientation ↔
          hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y₀ hC₀ = b₀.orientation) := by
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (continuousWithinAt_pairComparison hφp hφr hf₀ hy₀) hC₀ b₀ hv φr.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr hk) op) or] with y hy hC b hb
  rw [eq_comm, eq_comm (a := hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y₀ hC₀)]
  exact hy hC (finrank_ker_pairComparison hC hk) b hb

end Orientation

/-! ### Changing the Morse charts -/

section ChartChange

variable {φp' : MorseChart E f₀ p} {φr' : MorseChart E f₁ r} {y : M} {k : ℕ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφp' : ∀ y ∈ φp'.toChart.source,
    φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart y (X₀ y)) =
      fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφr' : ∀ y ∈ φr'.toChart.source,
    φr'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr'.toChart y (X₁ y)) =
      fun i ↦ -(φr'.weight i * φr'.coord (φr'.toChart y) i))
include hφp hφp' hφr hφr'

/-- **The kernel of the comparison map in other Morse charts.** At a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, the change of negative coordinates at `p` carries the kernel of the
comparison map in the charts `φp`, `φr` onto the kernel of the comparison map in the charts `φp'`,
`φr'`. -/
theorem map_ker_pairComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).map
        (φp.negativeChange φp' : ({i // φp.weight i < 0} → ℝ) →ₗ[ℝ] {i // φp'.weight i < 0} → ℝ) =
      LinearMap.ker (hX₀.pairComparison hX₁ φp' φr' y).toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext v
  obtain ⟨w, rfl⟩ := (φp.negativeChange φp').surjective v
  simp [-pairComparison_apply, pairComparison_negativeChange hφp hφp' hφr hφr' hf₀ hy]

/-- **The orientation of the intersection does not depend on the Morse charts.** At a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, replacing the Morse charts `φp` and `φr` by `φp'` and `φr'` and
transporting `op` and `or` along the changes of negative coordinates transports the orientation of
the intersection along the isomorphism of the kernels of the comparison maps induced by the change
of negative coordinates at `p`. -/
theorem pairIntersectionOrientation_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
    (hC' : Surjective (hX₀.pairComparison hX₁ φp' φr' y)) :
    hX₀.pairIntersectionOrientation hX₁ φp' φr' (Orientation.map _ (φp.negativeChange φp') op)
        (Orientation.map _ (φr.negativeChange φr') or) hk y hC' =
      Orientation.map _ ((φp.negativeChange φp').ofSubmodules _ _
          (map_ker_pairComparison_negativeChange hφp hφp' hφr hφr' hf₀ hy))
        (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC) := by
  have hK := map_ker_pairComparison_negativeChange hφp hφp' hφr hφr' hf₀ hy
  set eK := (φp.negativeChange φp').ofSubmodules _ _ hK
  rw [pairIntersectionOrientation_eq_iff hC' (finrank_ker_pairComparison hC' hk)
      φr'.finrank_negativeWeight_fun,
    ← Orientation.map_shortExact
      (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_pairComparison hC hk)
      φr.finrank_negativeWeight_fun _ _ _ eK
      (φp.negativeChange φp') (φr.negativeChange φr')
      (LinearMap.ext fun v ↦ (LinearEquiv.ofSubmodules_apply _ hK v).symm)
      (LinearMap.ext fun v ↦ pairComparison_negativeChange hφp hφp' hφr hφr' hf₀ hy v),
    shortExact_pairIntersectionOrientation, Orientation.map_reindex]

end ChartChange

end IsAdaptedPseudoGradient

end TauCeti
