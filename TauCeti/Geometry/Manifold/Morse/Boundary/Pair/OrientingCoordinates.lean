/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Orientation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.TangentCone.Curve
import TauCeti.LinearAlgebra.Orientation.Breaking

/-!
# Orienting coordinates on the one-dimensional intersections of a Morse–Smale pair

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with pseudo-gradients
`X₀` and `X₁` adapted to them forming a Morse–Smale pair, and let `p` and `r` be critical points of
`f₀` and `f₁` with `ind p = ind r + 1`. The intersection `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is then
one-dimensional, and orientations `op` and `or` of the unstable manifolds of `p` and `r` orient its
tangent line at each point (`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`): the
tangent line is the image under the unstable frame `F_p` of the kernel of the comparison map
`C : Vp → Vr`, which the orientations induce with the subspace first. This file turns these
pointwise orientations into an orientation of `S` by local coordinates
(`TauCeti.IsOrientingCoordinates`), the form in which the oriented count of the endpoints of a
compact one-manifold
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`)
consumes an orientation.

* **The derivative of a function along the orientation.** For a function `g` which is `C¹` at a
  point `x` of `S`, the derivative `dg ∘ F_p` is a linear form on `Vp`. If it is positive on a
  positive vector of the kernel at `x`, then at every point `y` of `S` near `x` a vector of the
  kernel at `y` is positive exactly when `dg ∘ F_p` is positive on it
  (`IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_mvfderiv_pos`). Indeed
  the map `(dg ∘ F_p, C) : Vp → ℝ × Vr` is an isomorphism at `x`, so it transports `op` near `x`
  as it does at `x` (`Orientation.eventually_map_eq_map_of_continuousAt`), and its sign
  determines the orientation of the kernel
  (`Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff`).
* **Functions increasing along the same tangent vector order `S` alike.** If two functions `g` and
  `g'` have positive derivatives along the same vector `F_p v` tangent to `S` at `z`, then near
  `z` a point of `S` lies above `z` for `g` exactly when it does for `g'`
  (`IsAdaptedPseudoGradient.IsMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos`). This reads
  `S` in a chart flattening it onto a line
  (`TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`).
* **Orienting coordinates.** At each point `x` of `S`, a linear form read in a chart flattening
  `S` near `x`, with its sign chosen to increase along the orientation at `x`, is a local
  coordinate of `S`. On a neighbourhood of `x` it increases along the orientation, so any two of
  these coordinates order `S` alike where both are defined: they orient `S`
  (`IsAdaptedPseudoGradient.IsMorseSmalePair.exists_isOrientingCoordinates`).

The compactified intersection adds to `S` the configurations broken at the source and at the
target, its endpoints. The orientation of `S` points out of it or into it there according to the
signs of these configurations, which is the comparison the integral continuation chain-map
identity needs.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmalePair.IsIncreasingAlongOrientation`: functions `g z`, one for each point `z` of the
  intersection, increasing at `z` along its orientation.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_pairIntersectionOrientation_eq_iff_mvfderiv_pos`: near a point where the derivative
  of `g` is positive along the orientation, the positive vectors of the intersection are those on
  which the derivative of `g` is positive.
* `IsMorseSmalePair.eventually_lt_iff_lt_of_mvfderiv_pos`: functions with positive derivatives
  along the same tangent vector of a one-dimensional intersection order it alike near the point.
* `IsMorseSmalePair.eventually_mul_lt_iff_and_of_mvfderiv_pos`: the signed form, for a function
  ordering the intersection like one increasing, up to the sign `ε = ± 1`, along a tangent vector.
* `IsMorseSmalePair.exists_isOrientingCoordinates`: the orientations of the one-dimensional
  intersection orient it by local coordinates, increasing along the orientation.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces) and §4.1
  (continuation maps).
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

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p r : M}
  {φp : MorseChart E f₀ p} {φr : MorseChart E f₁ r}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφr

/-! ### The derivative of a function along the orientation -/

omit hφp hφr in
/-- Let an isomorphism `F = (l, C) : Vp ≃ ℝ × Vr`, completing the comparison map `C` by a linear
form `l`, carry `op` to `u` times the orientation `[ℝ][or]`. Then a vector of the kernel of `C` is
positive for the orientation of the intersection exactly when `u l` is positive on it. -/
private theorem pairIntersectionOrientation_eq_iff_of_coe_eq
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {y : M}
    (hC : Surjective (hX₀.pairComparison hX₁ φp φr y)) (l : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ)
    (F : ({i // φp.weight i < 0} → ℝ) ≃L[ℝ] ℝ × ({i // φr.weight i < 0} → ℝ))
    (hF : (F : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × ({i // φr.weight i < 0} → ℝ)) =
      l.prod (hX₀.pairComparison hX₁ φp φr y)) (u : ℝˣ)
    (hu : Orientation.map (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)) F.toLinearEquiv
      (Orientation.reindex ℝ _ (finCongr hk) op) =
        u • (Basis.singleton (Fin 1) ℝ).orientation.prod or (finrank_self ℝ)
          φr.finrank_negativeWeight_fun)
    (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap)) :
    b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC ↔
      0 < (u : ℝ) * l (b 0) := by
  have hFv (v : {i // φp.weight i < 0} → ℝ) : F v = (l v, hX₀.pairComparison hX₁ φp φr y v) :=
    congrArg (fun L ↦ L v) hF
  rw [pairIntersectionOrientation_def,
    Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff F.toLinearEquiv
      (G := (hX₀.pairComparison hX₁ φp φr y).toLinearMap) (fun v ↦ by simp [hFv]) hC
      (finrank_ker_pairComparison hC hk) φr.finrank_negativeWeight_fun _ or hu b]
  simp [hFv]

/-- **The derivative of a function along the orientation of a one-dimensional intersection.** Let
`x` be a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, with `ind p = 1 + ind r`, at which the comparison map
is onto, and `g` a function which is `C¹` at `x`. If the derivative of `g` along the unstable frame
is positive on a positive vector `b₀ 0` of the kernel of the comparison map at `x`, then at the
points `y` of the intersection near `x`, a vector of the kernel at `y` is positive for the
orientation of the intersection exactly when the derivative of `g` along the unstable frame is
positive on it. -/
theorem eventually_pairIntersectionOrientation_eq_iff_mvfderiv_pos
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {x : M}
    (hx : x ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (hC₀ : Surjective (hX₀.pairComparison hX₁ φp φr x)) {g : M → ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g x)
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr x).toLinearMap))
    (hb₀ : b₀.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk x hC₀)
    (hpos : 0 < mvfderiv 𝓘(ℝ, E) g x (hX₀.unstableFrame φp x (b₀ 0))) :
    ∀ᶠ y in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] x,
      ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
        (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap)),
        (b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC ↔
          0 < mvfderiv 𝓘(ℝ, E) g y (hX₀.unstableFrame φp y (b 0))) := by
  set S := hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r
  have hcr := φr.finrank_negativeWeight_fun
  let op' := Orientation.reindex ℝ _ (finCongr hk) op
  -- The derivative of `g` along the frame, next to the comparison map.
  set Λ : M → ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × ({i // φr.weight i < 0} → ℝ) :=
    fun y ↦ ((mvfderiv 𝓘(ℝ, E) g y).comp (hX₀.unstableFrame φp y)).prod
      (hX₀.pairComparison hX₁ φp φr y)
  have hΛc : ContinuousWithinAt Λ S x :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp_continuousWithinAt
      (((continuousWithinAt_mvfderiv_comp_unstableFrame (hX := hX₀) hφp hf₀ hg hx.1).mono
        inter_subset_left).prodMk (continuousWithinAt_pairComparison hφp hφr hf₀ hx))
  -- At `x` it is an isomorphism: it is injective, between spaces of dimension `1 + ind r`.
  have hinj : Injective (Λ x) := LinearMap.injective_prod_of_finrank_ker_eq_one
    (finrank_ker_pairComparison hC₀ hk) (b₀ 0).property hpos.ne'
  have hdim : finrank ℝ ({i // φp.weight i < 0} → ℝ) =
      finrank ℝ (ℝ × ({i // φr.weight i < 0} → ℝ)) := by
    rw [φp.finrank_negativeWeight_fun, finrank_prod, finrank_self, hcr, hk]
  set F₀ : ({i // φp.weight i < 0} → ℝ) ≃L[ℝ] ℝ × ({i // φr.weight i < 0} → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (Λ x).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hF₀ : (F₀ : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × ({i // φr.weight i < 0} → ℝ)) = Λ x :=
    ContinuousLinearMap.ext fun v ↦ by
      simp only [F₀, ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
        ← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofInjectiveOfFinrankEq,
        ContinuousLinearMap.coe_coe]
  set o := (Basis.singleton (Fin 1) ℝ).orientation.prod or (finrank_self ℝ) hcr
  -- At `x` the isomorphism carries `op` to `[ℝ][or]`, since `b₀ 0` is positive.
  have hsign : Orientation.map (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r))
      F₀.toLinearEquiv op' = (1 : ℝˣ) • o := by
    rw [one_smul]
    have hcard : Nat.card (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)) =
        finrank ℝ (ℝ × ({i // φr.weight i < 0} → ℝ)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, finrank_prod, finrank_self, hcr]
    refine (Orientation.eq_or_eq_neg _ o hcard).resolve_right fun h ↦ ?_
    have hneg := (pairIntersectionOrientation_eq_iff_of_coe_eq op or hk hC₀ _ F₀ hF₀ (-1)
      (by rw [h]; exact (Module.Ray.units_smul_of_neg (-1) (by simp) o).symm) b₀).1 hb₀
    rw [Units.val_neg, Units.val_one, neg_one_mul, neg_pos] at hneg
    exact hneg.not_gt hpos
  -- Near `x` the maps `Λ y` are isomorphisms transporting `op` as `Λ x` does.
  have hev := Orientation.eventually_map_eq_map_of_continuousAt (X := S) (x₀ := ⟨x, hx⟩)
    (by rw [Fintype.card_fin, φp.finrank_negativeWeight_fun, hk]) op'
    (L := fun y : S ↦ Λ y) (fun _ ↦ (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1 hΛc)
    hF₀.symm
  filter_upwards [(eventually_nhds_subtype_iff S ⟨x, hx⟩ (fun y ↦
      ∀ F : ({i // φp.weight i < 0} → ℝ) ≃L[ℝ] ℝ × ({i // φr.weight i < 0} → ℝ),
        (F : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × ({i // φr.weight i < 0} → ℝ)) = Λ y →
        Orientation.map _ F.toLinearEquiv op' = Orientation.map _ F₀.toLinearEquiv op')).1 hev,
    hΛc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨F₀, hF₀⟩)] with y hy hyo hC b
  obtain ⟨F, hF⟩ := hyo
  have h := pairIntersectionOrientation_eq_iff_of_coe_eq op or hk hC _ F hF 1
    (by rw [hy F hF, hsign]) b
  rwa [Units.val_one, one_mul] at h

/-! ### Orienting coordinates -/

namespace IsMorseSmalePair

omit hφp hφr in
/-- The tangent spaces of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` are lines when `ind p = 1 + ind r`. -/
private theorem finrank_span_mtangentConeAt_inf_eq_one (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {z : M}
    (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) z) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet r) z)) = 1 := by
  rw [← h.span_mtangentConeAt_unstableSet_inter_stableSet hf₀ hz]
  have := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hf₀ hz
  omega

/-- **Functions increasing along the same tangent vector order the intersection alike.** Let `z`
be a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, with `ind p = 1 + ind r`, and `v` a vector of the
kernel of the comparison map at `z`, so that the unstable frame carries it to a vector tangent to
the intersection. If two functions `g` and `g'`, differentiable at `z`, have positive derivatives
along it, then near `z` a point of the intersection lies above `z` for `g` exactly when it lies
above `z` for `g'`. -/
theorem eventually_lt_iff_lt_of_mvfderiv_pos (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {z : M}
    (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) {g g' : M → ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z) (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z)
    {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap)
    (hgv : 0 < mvfderiv 𝓘(ℝ, E) g z (hX₀.unstableFrame φp z v))
    (hg'v : 0 < mvfderiv 𝓘(ℝ, E) g' z (hX₀.unstableFrame φp z v)) :
    ∀ᶠ w in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] z, (g z < g w ↔ g' z < g' w) := by
  obtain ⟨q, hzq, hq, hs⟩ := h.exists_isSliceChart_unstableSet_inter_stableSet hf₀ hz
  exact hs.eventually_lt_iff_lt_of_mvfderiv_pos (by simp) hq
    (finrank_span_mtangentConeAt_inf_eq_one h hf₀ hk hz) hzq hz hg hg'
    ((mem_ker_pairComparison_iff hφp hφr h hf₀ hz v).1 hv) hgv hg'v

/-- **Signed orders along the intersection.** Let `z` be a point of the one-dimensional
intersection `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` and `v` a vector of the kernel of the comparison map at
`z`, along which a function `g'` increases and `ε G` increases, `ε = ± 1`. If near `z` the
function `κ` orders the intersection as `G` does, then near `z`, `ε κ` orders it as `g'` does, on
both sides of `z`. -/
theorem eventually_mul_lt_iff_and_of_mvfderiv_pos (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {z : M}
    (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) {G g' κ : M → ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) G z) (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z)
    {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hGv : 0 < (ε : ℝ) * mvfderiv 𝓘(ℝ, E) G z (hX₀.unstableFrame φp z v))
    (hg'v : 0 < mvfderiv 𝓘(ℝ, E) g' z (hX₀.unstableFrame φp z v))
    (hκ : ∀ᶠ w in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] z,
      (κ z < κ w ↔ G z < G w) ∧ (κ w < κ z ↔ G w < G z)) :
    ∀ᶠ w in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] z,
      ((ε : ℝ) * κ z < ε * κ w ↔ g' z < g' w) ∧ ((ε : ℝ) * κ w < ε * κ z ↔ g' w < g' z) := by
  -- Derivatives of negated functions along negated vectors.
  have hneg (k : M → ℝ) (u : {i // φp.weight i < 0} → ℝ) :
      mvfderiv 𝓘(ℝ, E) (-k) z (hX₀.unstableFrame φp z u) =
        -mvfderiv 𝓘(ℝ, E) k z (hX₀.unstableFrame φp z u) := by
    rw [mvfderiv_neg, neg_apply]
  have hnegv (k : M → ℝ) :
      mvfderiv 𝓘(ℝ, E) k z (hX₀.unstableFrame φp z (-v)) =
        -mvfderiv 𝓘(ℝ, E) k z (hX₀.unstableFrame φp z v) := by
    rw [map_neg, map_neg]
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul] at hGv ⊢
    have E₁ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hG hg' hv hGv hg'v
    have E₂ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hG.neg hg'.neg
      (neg_mem hv) (by rw [hneg, hnegv, neg_neg]; exact hGv)
      (by rw [hneg, hnegv, neg_neg]; exact hg'v)
    filter_upwards [E₁, E₂, hκ] with w h₁ h₂ h₃
    refine ⟨h₃.1.trans h₁, h₃.2.trans ?_⟩
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₂
  · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_neg_iff] at hGv ⊢
    have E₁ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hG.neg hg' hv
      (by rw [hneg]; exact hGv) hg'v
    have E₂ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hG hg'.neg
      (neg_mem hv) (by rw [hnegv]; exact hGv) (by rw [hneg, hnegv, neg_neg]; exact hg'v)
    filter_upwards [E₁, E₂, hκ] with w h₁ h₂ h₃
    refine ⟨h₃.2.trans ?_, h₃.1.trans ?_⟩
    · simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₁
    · simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₂

/-- At each point `x` of a one-dimensional intersection there are a chart `q` of the maximal
atlas, a linear form `ℓ` and an open neighbourhood `V` of `x` in the source of `q`, such that
`ℓ ∘ q` is injective along the intersection on the source of `q`, and, at the points of the
intersection in `V`, its derivative along the unstable frame is positive exactly on the positive
vectors of the kernel of the comparison map. -/
private theorem exists_orientingCoordinate (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {x : M}
    (hx : x ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    ∃ (q : OpenPartialHomeomorph M E) (ℓ : E →L[ℝ] ℝ) (V : Set M),
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ q.source ∧
      InjOn (ℓ ∘ q) (q.source ∩ (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)) ∧
      ∀ z ∈ V ∩ (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r),
        ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap)),
          (b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z hC ↔
            0 < mvfderiv 𝓘(ℝ, E) (ℓ ∘ q) z (hX₀.unstableFrame φp z (b 0))) := by
  obtain ⟨q, hxq, hq, hs⟩ := h.exists_isSliceChart_unstableSet_inter_stableSet hf₀ hx
  have hL := finrank_span_mtangentConeAt_inf_eq_one h hf₀ hk hx
  have hC₀ := surjective_pairComparison hφp hφr h hf₀ hx
  -- A positive vector `b₀ 0` of the kernel at `x`, and its image `τ` tangent to the intersection.
  set b₀ := (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk x hC₀).someBasis
    (by rw [Fintype.card_fin, finrank_ker_pairComparison hC₀ hk])
  have hb₀ : b₀.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk x hC₀ :=
    Orientation.someBasis_orientation _ _
  set τ := hX₀.unstableFrame φp x (b₀ 0)
  have hτ := (mem_ker_pairComparison_iff hφp hφr h hf₀ hx _).1 (b₀ 0).property
  have hτ0 : τ ≠ 0 := by
    rw [ne_eq, ← map_zero (hX₀.unstableFrame φp x),
      (injective_unstableFrame_of_mem hφp hf₀ hx.1).eq_iff]
    exact fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)
  -- Read in the chart, `τ` is a nonzero vector `u` of the model line.
  obtain ⟨u, hu⟩ : ∃ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x τ = u := ⟨_, rfl⟩
  have huL : u ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) x) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet r) x) :=
    hu ▸ hs.mfderiv_mem_of_mem_span (by simp) hq (Submodule.isClosed_of_finiteDimensional _) hxq hx
      hτ
  have hqd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q x :=
    (contMDiffAt_of_mem_maximalAtlas hq hxq).mdifferentiableAt (by simp)
  -- The derivative of the chart is invertible.
  have hqτ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x τ ≠ 0 :=
    (map_ne_zero_iff _ (isInvertible_mfderiv_chart
      (IsManifold.maximalAtlas_subset_of_le (by simp) hq) hxq).injective).2 hτ0
  have hu0 : u ≠ 0 := hu ▸ hqτ
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (ℓ ∘ q) x :=
    ℓ.contDiff.contMDiff.contMDiffAt.comp x
      ((contMDiffAt_of_mem_maximalAtlas hq hxq).of_le (by simp))
  have hpos : 0 < mvfderiv 𝓘(ℝ, E) (ℓ ∘ q) x τ := by
    rw [ℓ.mvfderiv_comp_apply hqd τ, mvfderiv_apply_eq_mfderiv_apply, hu, hℓ]
    exact one_pos
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1
    (eventually_pairIntersectionOrientation_eq_iff_mvfderiv_pos hφp hφr hf₀ op or hk hx hC₀ hg b₀
      hb₀ hpos)
  exact ⟨q, ℓ, V ∩ q.source, hq, hV.inter q.open_source, ⟨hxV, hxq⟩, inter_subset_right,
    ContinuousLinearMap.coe_coe ℓ ▸ hs.injOn_comp (ℓ := (ℓ : E →ₗ[ℝ] ℝ)) hL huL
      (by rw [ContinuousLinearMap.coe_coe, hℓ]; exact one_ne_zero),
    fun z hz hC b ↦ hVS ⟨hz.1.1, hz.2⟩ hC b⟩

/-- **Orienting coordinates on a one-dimensional intersection of a Morse–Smale pair.** Let
`ind p = 1 + ind r`, and orient `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at each of its points by orientations
`op` and `or` of the unstable manifolds of `p` and `r`
(`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`). Then the intersection is oriented
by local coordinates (`TauCeti.IsOrientingCoordinates`): the coordinate `g x` at a point `x` is
defined on an open neighbourhood `U x` of `x`, smooth there, and increasing along the orientation,
its derivative along the unstable frame being positive on the positive vectors of the kernel of
the comparison map. -/
theorem exists_isOrientingCoordinates (h : IsMorseSmalePair hX₀ hX₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    ∃ (U : ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) →
        Set ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r))
      (g : ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) → M → ℝ),
      IsOrientingCoordinates U (fun x z ↦ g x z) ∧
      ∀ x, ∀ z ∈ U x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g x) z ∧
        ∀ b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap),
          b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z
            (surjective_pairComparison hφp hφr h hf₀ z.property) →
          0 < mvfderiv 𝓘(ℝ, E) (g x) z (hX₀.unstableFrame φp z (b 0)) := by
  set S := hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r
  choose q ℓ V hq hV hxV hVq hinj hpos using fun x : S ↦
    exists_orientingCoordinate hφp hφr h hf₀ op or hk x.property
  have hC (z : S) := surjective_pairComparison hφp hφr h hf₀ z.property
  have hdiff (x z : S) (hz : (z : M) ∈ V x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ℓ x ∘ q x) z :=
    (ℓ x).contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas (hq x) (hVq x hz))
  refine ⟨fun x ↦ Subtype.val ⁻¹' V x, fun x ↦ ℓ x ∘ q x,
    ⟨fun x ↦ (hV x).preimage continuous_subtypeVal, hxV, fun x ↦ ?_, fun x ↦ ?_,
      fun x y z hz ↦ ?_⟩,
    fun x z hz ↦ ⟨hdiff x z hz, fun b hb ↦ (hpos x z ⟨hz, z.property⟩ _ b).1 hb⟩⟩
  · exact (ℓ x).continuous.comp_continuousOn
      ((q x).continuousOn.comp continuous_subtypeVal.continuousOn fun z hz ↦ hVq x hz)
  · exact fun z hz z' hz' hzz' ↦
      Subtype.ext (hinj x ⟨hVq x hz, z.property⟩ ⟨hVq x hz', z'.property⟩ hzz')
  · -- Both coordinates increase along a positive vector of the kernel at `z`.
    have hcard : Fintype.card (Fin 1) =
        finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap) := by
      rw [Fintype.card_fin, finrank_ker_pairComparison (hC z) hk]
    set b := (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z (hC z)).someBasis hcard
    have hb := Orientation.someBasis_orientation
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z (hC z)) hcard
    exact (eventually_nhds_subtype_iff S z (fun w ↦ (ℓ x ∘ q x) z < (ℓ x ∘ q x) w ↔
      (ℓ y ∘ q y) z < (ℓ y ∘ q y) w)).2
      (eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk z.property
        ((hdiff x z hz.1).mdifferentiableAt (by simp))
        ((hdiff y z hz.2).mdifferentiableAt (by simp)) (b 0).property
        ((hpos x z ⟨hz.1, z.property⟩ _ b).1 hb) ((hpos y z ⟨hz.2, z.property⟩ _ b).1 hb))


/-! ### Functions increasing along the orientation -/

/-- Functions `g z`, one for each point `z` of the one-dimensional intersection
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, are *increasing along its orientation* given by `op` and `or`
(`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`) when each `g z` is differentiable
at `z`, with a positive derivative there along every positively oriented vector of the
intersection. The orienting coordinates of `IsMorseSmalePair.exists_isOrientingCoordinates` are
such functions (`IsMorseSmalePair.isIncreasingAlongOrientation_of_forall_mem`). -/
def IsIncreasingAlongOrientation (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (g : M → M → ℝ) : Prop :=
  ∀ z (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r),
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
      ∀ b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap),
        b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z
          (surjective_pairComparison hφp hφr h hf₀ hz) →
        0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame φp z (b 0))

section IsIncreasingAlongOrientation

variable {hφp hφr} {h : IsMorseSmalePair hX₀ hX₁} {hf₀ : IsMorse 𝓘(ℝ, E) f₀}
  {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r))}
  {hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r} {g : M → M → ℝ}

/-- Unfolding `IsMorseSmalePair.IsIncreasingAlongOrientation`. -/
theorem isIncreasingAlongOrientation_iff :
    h.IsIncreasingAlongOrientation hφp hφr hf₀ op or hk g ↔
      ∀ z (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r),
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
          ∀ b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap),
            b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z
              (surjective_pairComparison hφp hφr h hf₀ hz) →
            0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame φp z (b 0)) :=
  Iff.rfl

/-- Functions increasing along the orientation are differentiable at their base points. -/
theorem IsIncreasingAlongOrientation.mdifferentiableAt
    (hg : h.IsIncreasingAlongOrientation hφp hφr hf₀ op or hk g) {z : M}
    (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z :=
  (hg z hz).1

/-- A function increasing along the orientation has a positive derivative along the positive
vectors of the intersection. -/
theorem IsIncreasingAlongOrientation.mvfderiv_pos
    (hg : h.IsIncreasingAlongOrientation hφp hφr hf₀ op or hk g) {z : M}
    (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)
    (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap))
    (hb : b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z
      (surjective_pairComparison hφp hφr h hf₀ hz)) :
    0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame φp z (b 0)) :=
  (hg z hz).2 b hb

/-- **Orienting coordinates increase along the orientation.** Let coordinates `g' x`, one for each
point `x` of the intersection `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, be smooth on sets `U x ∋ x`, with
positive derivatives there along the positive vectors of `S`, as those of
`IsMorseSmalePair.exists_isOrientingCoordinates` are. Then any functions `g z`, for `z ∈ S`, equal
to the coordinate `g' z` at `z`, are increasing along the orientation of `S`. -/
theorem isIncreasingAlongOrientation_of_forall_mem
    {U : ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) →
      Set ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)}
    {g' : ↥(hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) → M → ℝ} (hU : ∀ x, x ∈ U x)
    (hg' : ∀ x, ∀ z ∈ U x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g' x) z ∧
      ∀ b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap),
        b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z
          (surjective_pairComparison hφp hφr h hf₀ z.property) →
        0 < mvfderiv 𝓘(ℝ, E) (g' x) z (hX₀.unstableFrame φp z (b 0)))
    (hg : ∀ z (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r), g z = g' ⟨z, hz⟩) :
    h.IsIncreasingAlongOrientation hφp hφr hf₀ op or hk g := fun z hz ↦ by
  rw [hg z hz]
  exact ⟨(hg' ⟨z, hz⟩ ⟨z, hz⟩ (hU _)).1.mdifferentiableAt (by simp), (hg' ⟨z, hz⟩ ⟨z, hz⟩ (hU _)).2⟩

end IsIncreasingAlongOrientation

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
