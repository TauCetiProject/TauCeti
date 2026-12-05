/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Orientation
import TauCeti.Analysis.Normed.Module.Orientation.KernelLine
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.TangentCone.Curve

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
  (`IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_mvfderiv_pos`). This is
  the reading of the orientations of a continuous family of lines of kernels by a continuous
  family of linear forms (`Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos`),
  applied to the comparison maps and to `dg ∘ F_p` along `S`.
* **Functions increasing along the same tangent vector order `S` alike.** If two functions `g` and
  `g'` have positive derivatives along the same vector `F_p v` tangent to `S` at `z`, then near
  `z` a point of `S` lies above `z` for `g` exactly when it does for `g'`: read `S` in a chart
  flattening it onto a line (`TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`).
* **Orienting coordinates.** At each point `x` of `S`, a linear form read in a chart flattening
  `S` near `x`, with its sign chosen to increase along the orientation at `x`, is a local
  coordinate of `S` (`TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos`). On a neighbourhood
  of `x` it increases along the orientation, so any two of these coordinates order `S` alike where
  both are defined: they orient `S` (`TauCeti.isOrientingCoordinates_of_mvfderiv_pos`,
  `IsAdaptedPseudoGradient.IsMorseSmalePair.exists_isOrientingCoordinates`).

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
  -- Read on `S`, the comparison map and the derivative of `g` along the frame are continuous.
  have hL := (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1
    (continuousWithinAt_pairComparison hφp hφr hf₀ hx)
  have hl := (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1
    ((continuousWithinAt_mvfderiv_comp_unstableFrame (hX := hX₀) hφp hf₀ hg hx.1).mono
      (inter_subset_left (t := hX₁.flow.stableSet r)))
  rw [pairIntersectionOrientation_def] at hb₀
  have h := Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos hL hl hC₀ _
    φr.finrank_negativeWeight_fun _ _ b₀ hb₀ hpos
  refine (eventually_nhds_subtype_iff S ⟨x, hx⟩ (fun y ↦
    ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr y))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr y).toLinearMap)),
      (b.orientation = hX₀.pairIntersectionOrientation hX₁ φp φr op or hk y hC ↔
        0 < mvfderiv 𝓘(ℝ, E) g y (hX₀.unstableFrame φp y (b 0))))).1 (h.mono fun y hy hC b ↦ ?_)
  rw [pairIntersectionOrientation_def]
  exact hy hC (finrank_ker_pairComparison hC hk) b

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
  obtain ⟨ℓ, hinj, hpos⟩ := hs.exists_injOn_comp_mvfderiv_pos (by simp) hq hL hxq hx hτ hτ0
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (ℓ ∘ q) x :=
    ℓ.contDiff.contMDiff.contMDiffAt.comp x
      ((contMDiffAt_of_mem_maximalAtlas hq hxq).of_le (by simp))
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1
    (eventually_pairIntersectionOrientation_eq_iff_mvfderiv_pos hφp hφr hf₀ op or hk hx hC₀ hg b₀
      hb₀ hpos)
  exact ⟨q, ℓ, V ∩ q.source, hq, hV.inter q.open_source, ⟨hxV, hxq⟩, inter_subset_right, hinj,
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
  have hdiff (x : S) (z : M) (hz : z ∈ V x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ℓ x ∘ q x) z :=
    (ℓ x).contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas (hq x) (hVq x hz))
  refine ⟨fun x ↦ Subtype.val ⁻¹' V x, fun x ↦ ℓ x ∘ q x,
    isOrientingCoordinates_of_mvfderiv_pos (n := ∞) (s := S) (V := V) (g := fun x ↦ ℓ x ∘ q x)
      (by simp) (fun z hz ↦ ?_) hV hxV (fun x z hz ↦ (hdiff x z hz).mdifferentiableAt (by simp))
      (fun x ↦ (hinj x).mono (inter_subset_inter_left _ (hVq x))) (fun z hz ↦ ?_),
    fun x z hz ↦ ⟨hdiff x z hz, fun b hb ↦ (hpos x z ⟨hz, z.property⟩ _ b).1 hb⟩⟩
  · obtain ⟨q, hzq, hq, hs⟩ := h.exists_isSliceChart_unstableSet_inter_stableSet hf₀ hz
    exact ⟨q, hq, hzq, _, hs, finrank_span_mtangentConeAt_inf_eq_one h hf₀ hk hz⟩
  · -- Every coordinate defined at `z` increases along a positive vector of the kernel at `z`.
    have hC := surjective_pairComparison hφp hφr h hf₀ hz
    have hcard : Fintype.card (Fin 1) =
        finrank ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap) := by
      rw [Fintype.card_fin, finrank_ker_pairComparison hC hk]
    set b := (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z hC).someBasis hcard
    have hb := Orientation.someBasis_orientation
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or hk z hC) hcard
    exact ⟨_, (mem_ker_pairComparison_iff hφp hφr h hf₀ hz _).1 (b 0).property,
      fun x hzx ↦ (hpos x z ⟨hzx, hz⟩ hC b).1 hb⟩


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
