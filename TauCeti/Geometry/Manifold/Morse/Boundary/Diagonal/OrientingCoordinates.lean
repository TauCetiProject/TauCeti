/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.YSliceOrientation
import TauCeti.Analysis.Normed.Module.Orientation.KernelLine
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.TangentCone.Curve

/-!
# Orienting coordinates on the one-dimensional Y-slices of a Morse–Smale triple

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them forming a Morse–Smale triple, and let `p`, `q`
and `r` be critical points of `f₀`, `f₁` and `f₂` with `ind p = 1 + (ind q + ind r)`. The Y-slice
`S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` is then one-dimensional, and orientations `o₀`, `o₁`
and `o₂` of the unstable manifolds of `p`, `q` and `r` orient its tangent line at each point
(`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`): the tangent line is the image under the
unstable frame `F_p` of the kernel of the comparison map `C : Vp → Vq × Vr`, which the orientations
induce with the subspace first. This file turns these pointwise orientations into an orientation of
`S` by local coordinates (`TauCeti.IsOrientingCoordinates`), the form in which the oriented count of
the endpoints of a compact one-manifold
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`)
consumes an orientation. It is the Y-slice analogue of
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.OrientingCoordinates`.

* **The derivative of a function along the orientation.** For a function `g` which is `C¹` at a
  point `x` of `S`, the derivative `dg ∘ F_p` is a linear form on `Vp`. If it is positive on a
  positive vector of the kernel at `x`, then at every point `y` of `S` near `x` a vector of the
  kernel at `y` is positive exactly when `dg ∘ F_p` is positive on it
  (`IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff_mvfderiv_pos`). This is the
  reading of the orientations of a continuous family of lines of kernels by a continuous family of
  linear forms (`Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos`), applied to
  the comparison maps of the triple and to `dg ∘ F_p` along `S`.
* **Functions increasing along the same tangent vector order `S` alike.** If two functions `g` and
  `g'` have positive derivatives along the same vector `F_p v` tangent to `S` at `z`, then near `z`
  a point of `S` lies above `z` for `g` exactly when it does for `g'`: read `S` in a chart
  flattening it onto a line (`TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`).
* **Orienting coordinates.** At each point `x` of `S`, a linear form read in a chart flattening
  `S` near `x`, with its sign chosen to increase along the orientation at `x`, is a local
  coordinate of `S` (`TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos`). On a neighbourhood of
  `x` it increases along the orientation, so any two of these coordinates order `S` alike where
  both are defined: they orient `S` (`TauCeti.isOrientingCoordinates_of_mvfderiv_pos`,
  `IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_isOrientingCoordinates`).

The compactified Y-slice adds to `S` the Y-flow lines broken at the root, at the first leaf and at
the second leaf, its endpoints. Near them, the orientation of `S` is the direction in which a
function read through the flow increases, up to the sign of the broken Y-flow line
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Direction`). The functions increasing along the
orientation defined here are what those directions are compared with in the oriented count of the
endpoints, which is the comparison the Leibniz rule of the integral Morse cup product needs.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTriple.IsIncreasingAlongOrientation`: functions `g z`, one for each point `z` of the
  Y-slice, increasing at `z` along its orientation.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_morseYSliceOrientation_eq_iff_mvfderiv_pos`: near a point where the derivative of `g`
  is positive along the orientation, the positive vectors of the Y-slice are those on which the
  derivative of `g` is positive.
* `IsMorseSmaleTriple.eventually_lt_iff_lt_of_mvfderiv_pos`: functions with positive derivatives
  along the same tangent vector of a one-dimensional Y-slice order it alike near the point.
* `IsMorseSmaleTriple.eventually_mul_lt_iff_and_of_mvfderiv_pos`: the signed form, for a function
  ordering the Y-slice like one increasing, up to the sign `ε = ± 1`, along a tangent vector.
* `IsMorseSmaleTriple.exists_isOrientingCoordinates`: the orientations of the one-dimensional
  Y-slice orient it by local coordinates, increasing along the orientation.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (Y-flow lines, their
  orientations, and the boundary of their one-dimensional moduli spaces).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces).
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
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {p q r : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφq hφr

/-! ### The derivative of a function along the orientation -/

/-- **The derivative of a function along the orientation of a one-dimensional Y-slice.** Let `x` be
a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, with `ind p = 1 + (ind q + ind r)`, at which
the comparison map is onto, and `g` a function which is `C¹` at `x`. If the derivative of `g` along
the unstable frame is positive on a positive vector `b₀ 0` of the kernel of the comparison map at
`x`, then at the points `y` of the Y-slice near `x`, a vector of the kernel at `y` is positive for
the orientation of the Y-slice exactly when the derivative of `g` along the unstable frame is
positive on it. -/
theorem eventually_morseYSliceOrientation_eq_iff_mvfderiv_pos (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) {x : M}
    (hx : x ∈ hX₀.morseYSlice hX₁ hX₂ p q r)
    (hC₀ : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr x)) {g : M → ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g x)
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr x).toLinearMap))
    (hb₀ : b₀.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk x hC₀)
    (hpos : 0 < mvfderiv 𝓘(ℝ, E) g x (hX₀.unstableFrame φp x (b₀ 0))) :
    ∀ᶠ y in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] x,
      ∀ (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y))
        (b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap)),
        (b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC ↔
          0 < mvfderiv 𝓘(ℝ, E) g y (hX₀.unstableFrame φp y (b 0))) := by
  set S := hX₀.morseYSlice hX₁ hX₂ p q r
  have hSu : S ⊆ hX₀.flow.unstableSet p := fun y hy ↦ ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).1
  -- Read on `S`, the comparison map and the derivative of `g` along the frame are continuous.
  have hL := (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1
    (continuousWithinAt_morseYComparison hφp hφq hφr hf₀ hx)
  have hl := (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1
    ((continuousWithinAt_mvfderiv_comp_unstableFrame (hX := hX₀) hφp hf₀ hg (hSu hx)).mono hSu)
  rw [morseYSliceOrientation_def] at hb₀
  have h := Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos hL hl hC₀ _
    (φq.finrank_negativeWeight_fun_prod φr) _ _ b₀ hb₀ hpos
  refine (eventually_nhds_subtype_iff S ⟨x, hx⟩ (fun y ↦
    ∀ (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap)),
      (b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC ↔
        0 < mvfderiv 𝓘(ℝ, E) g y (hX₀.unstableFrame φp y (b 0))))).1 (h.mono fun y hy hC b ↦ ?_)
  rw [morseYSliceOrientation_def]
  exact hy hC (finrank_ker_of_surjective_prod hC hk) b

/-! ### Orienting coordinates -/

namespace IsMorseSmaleTriple

omit hφp hφq hφr in
/-- The tangent spaces of `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` are lines when
`ind p = 1 + (ind q + ind r)`. -/
private theorem finrank_span_mtangentConeAt_inf_inf_eq_one (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) {z : M}
    (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) z) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q) z) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet r) z)) = 1 := by
  rw [← h.span_mtangentConeAt_morseYSlice hf₀ hz]
  have := h.finrank_span_mtangentConeAt_morseYSlice_add_manifoldMorseIndex hf₀ hz
  omega

/-- **Functions increasing along the same tangent vector order the Y-slice alike.** Let `z` be a
point of `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, with `ind p = 1 + (ind q + ind r)`, and `v` a
vector of the kernel of the comparison map at `z`, so that the unstable frame carries it to a vector
tangent to the Y-slice. If two functions `g` and `g'`, differentiable at `z`, have positive
derivatives along it, then near `z` a point of the Y-slice lies above `z` for `g` exactly when it
lies above `z` for `g'`. -/
theorem eventually_lt_iff_lt_of_mvfderiv_pos (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) {z : M}
    (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r) {g g' : M → ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z) (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z)
    {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap)
    (hgv : 0 < mvfderiv 𝓘(ℝ, E) g z (hX₀.unstableFrame φp z v))
    (hg'v : 0 < mvfderiv 𝓘(ℝ, E) g' z (hX₀.unstableFrame φp z v)) :
    ∀ᶠ w in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] z, (g z < g w ↔ g' z < g' w) := by
  obtain ⟨s, hzs, hs, hsl⟩ := h.exists_isSliceChart_morseYSlice hf₀ hz
  exact hsl.eventually_lt_iff_lt_of_mvfderiv_pos (by simp) hs
    (finrank_span_mtangentConeAt_inf_inf_eq_one h hf₀ hk hz) hzs hz hg hg'
    ((mem_ker_morseYComparison_iff hφp hφq hφr h hf₀ hz v).1 hv) hgv hg'v

/-- **Signed orders along the Y-slice.** Let `z` be a point of the one-dimensional Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` and `v` a vector of the kernel of the comparison map at
`z`, along which a function `g'` increases and `ε G` increases, `ε = ± 1`. If near `z` the function
`κ` orders the Y-slice as `G` does, then near `z`, `ε κ` orders it as `g'` does, on both sides of
`z`. -/
theorem eventually_mul_lt_iff_and_of_mvfderiv_pos (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) {z : M}
    (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r) {G g' κ : M → ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) G z) (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z)
    {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hGv : 0 < (ε : ℝ) * mvfderiv 𝓘(ℝ, E) G z (hX₀.unstableFrame φp z v))
    (hg'v : 0 < mvfderiv 𝓘(ℝ, E) g' z (hX₀.unstableFrame φp z v))
    (hκ : ∀ᶠ w in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] z,
      (κ z < κ w ↔ G z < G w) ∧ (κ w < κ z ↔ G w < G z)) :
    ∀ᶠ w in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] z,
      ((ε : ℝ) * κ z < ε * κ w ↔ g' z < g' w) ∧ ((ε : ℝ) * κ w < ε * κ z ↔ g' w < g' z) := by
  obtain ⟨s, hzs, hs, hsl⟩ := h.exists_isSliceChart_morseYSlice hf₀ hz
  exact hsl.eventually_mul_lt_iff_and_of_mvfderiv_pos (by simp) hs
    (finrank_span_mtangentConeAt_inf_inf_eq_one h hf₀ hk hz) hzs hz hG hg'
    ((mem_ker_morseYComparison_iff hφp hφq hφr h hf₀ hz v).1 hv) hε hGv hg'v hκ

/-- At each point `x` of a one-dimensional Y-slice there are a chart `s` of the maximal atlas, a
linear form `ℓ` and an open neighbourhood `V` of `x` in the source of `s`, such that `ℓ ∘ s` is
injective along the Y-slice on the source of `s`, and, at the points of the Y-slice in `V`, its
derivative along the unstable frame is positive exactly on the positive vectors of the kernel of the
comparison map. -/
private theorem exists_orientingCoordinate (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) {x : M}
    (hx : x ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    ∃ (s : OpenPartialHomeomorph M E) (ℓ : E →L[ℝ] ℝ) (V : Set M),
      s ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ s.source ∧
      InjOn (ℓ ∘ s) (s.source ∩ hX₀.morseYSlice hX₁ hX₂ p q r) ∧
      ∀ z ∈ V ∩ hX₀.morseYSlice hX₁ hX₂ p q r,
        ∀ (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr z))
          (b : Basis (Fin 1) ℝ
            (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap)),
          (b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk z hC ↔
            0 < mvfderiv 𝓘(ℝ, E) (ℓ ∘ s) z (hX₀.unstableFrame φp z (b 0))) := by
  obtain ⟨s, hxs, hs, hsl⟩ := h.exists_isSliceChart_morseYSlice hf₀ hx
  have hL := finrank_span_mtangentConeAt_inf_inf_eq_one h hf₀ hk hx
  have hC₀ := surjective_morseYComparison hφp hφq hφr h hf₀ hx
  -- A positive vector `b₀ 0` of the kernel at `x`, and its image `τ` tangent to the Y-slice.
  set b₀ := (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk x hC₀).someBasis
    (by rw [Fintype.card_fin, finrank_ker_of_surjective_prod hC₀ hk])
  have hb₀ : b₀.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk x hC₀ :=
    Orientation.someBasis_orientation _ _
  set τ := hX₀.unstableFrame φp x (b₀ 0)
  have hτ := (mem_ker_morseYComparison_iff hφp hφq hφr h hf₀ hx _).1 (b₀ 0).property
  have hτ0 : τ ≠ 0 := by
    rw [ne_eq, ← map_zero (hX₀.unstableFrame φp x),
      (injective_unstableFrame_of_mem hφp hf₀ ((hX₀.mem_morseYSlice hX₁ hX₂).1 hx).1).eq_iff]
    exact fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)
  obtain ⟨ℓ, hinj, hpos⟩ := hsl.exists_injOn_comp_mvfderiv_pos (by simp) hs hL hxs hx hτ hτ0
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (ℓ ∘ s) x :=
    ℓ.contDiff.contMDiff.contMDiffAt.comp x
      ((contMDiffAt_of_mem_maximalAtlas hs hxs).of_le (by simp))
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1
    (eventually_morseYSliceOrientation_eq_iff_mvfderiv_pos hφp hφq hφr hf₀ o₀ o₁ o₂ hk hx hC₀ hg b₀
      hb₀ hpos)
  exact ⟨s, ℓ, V ∩ s.source, hs, hV.inter s.open_source, ⟨hxV, hxs⟩, inter_subset_right, hinj,
    fun z hz hC b ↦ hVS ⟨hz.1.1, hz.2⟩ hC b⟩

/-- **Orienting coordinates on a one-dimensional Y-slice of a Morse–Smale triple.** Let
`ind p = 1 + (ind q + ind r)`, and orient `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` at each of its
points by orientations `o₀`, `o₁` and `o₂` of the unstable manifolds of `p`, `q` and `r`
(`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`). Then the Y-slice is oriented by local
coordinates (`TauCeti.IsOrientingCoordinates`): the coordinate `g x` at a point `x` is defined on an
open neighbourhood `U x` of `x`, smooth there, and increasing along the orientation, its derivative
along the unstable frame being positive on the positive vectors of the kernel of the comparison
map. -/
theorem exists_isOrientingCoordinates (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) :
    ∃ (U : ↥(hX₀.morseYSlice hX₁ hX₂ p q r) → Set ↥(hX₀.morseYSlice hX₁ hX₂ p q r))
      (g : ↥(hX₀.morseYSlice hX₁ hX₂ p q r) → M → ℝ),
      IsOrientingCoordinates U (fun x z ↦ g x z) ∧
      ∀ x, ∀ z ∈ U x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g x) z ∧
        ∀ b : Basis (Fin 1) ℝ
            (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap),
          b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk z
            (surjective_morseYComparison hφp hφq hφr h hf₀ z.property) →
          0 < mvfderiv 𝓘(ℝ, E) (g x) z (hX₀.unstableFrame φp z (b 0)) := by
  set S := hX₀.morseYSlice hX₁ hX₂ p q r
  choose s ℓ V hs hV hxV hVs hinj hpos using fun x : S ↦
    exists_orientingCoordinate hφp hφq hφr h hf₀ o₀ o₁ o₂ hk x.property
  have hdiff (x : S) (z : M) (hz : z ∈ V x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ℓ x ∘ s x) z :=
    (ℓ x).contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas (hs x) (hVs x hz))
  refine ⟨fun x ↦ Subtype.val ⁻¹' V x, fun x ↦ ℓ x ∘ s x,
    isOrientingCoordinates_of_mvfderiv_pos (n := ∞) (s := S) (V := V) (g := fun x ↦ ℓ x ∘ s x)
      (by simp) (fun z hz ↦ ?_) hV hxV (fun x z hz ↦ (hdiff x z hz).mdifferentiableAt (by simp))
      (fun x ↦ (hinj x).mono (inter_subset_inter_left _ (hVs x))) (fun z hz ↦ ?_),
    fun x z hz ↦ ⟨hdiff x z hz, fun b hb ↦ (hpos x z ⟨hz, z.property⟩ _ b).1 hb⟩⟩
  · obtain ⟨s, hzs, hs, hsl⟩ := h.exists_isSliceChart_morseYSlice hf₀ hz
    exact ⟨s, hs, hzs, _, hsl, finrank_span_mtangentConeAt_inf_inf_eq_one h hf₀ hk hz⟩
  · -- Every coordinate defined at `z` increases along a positive vector of the kernel at `z`.
    have hC := surjective_morseYComparison hφp hφq hφr h hf₀ hz
    have hcard : Fintype.card (Fin 1) =
        finrank ℝ (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap) := by
      rw [Fintype.card_fin, finrank_ker_of_surjective_prod hC hk]
    set b := (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk z hC).someBasis hcard
    have hb := Orientation.someBasis_orientation
      (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk z hC) hcard
    exact ⟨_, (mem_ker_morseYComparison_iff hφp hφq hφr h hf₀ hz _).1 (b 0).property,
      fun x hzx ↦ (hpos x z ⟨hzx, hz⟩ hC b).1 hb⟩

/-! ### Functions increasing along the orientation -/

/-- Functions `g z`, one for each point `z` of the one-dimensional Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, are *increasing along its orientation* given by `o₀`,
`o₁` and `o₂` (`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`) when each `g z` is
differentiable at `z`, with a positive derivative there along every positively oriented vector of
the Y-slice. The orienting coordinates of `IsMorseSmaleTriple.exists_isOrientingCoordinates` are
such functions (`IsMorseSmaleTriple.isIncreasingAlongOrientation_of_forall_mem`). -/
def IsIncreasingAlongOrientation (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r))
    (g : M → M → ℝ) : Prop :=
  ∀ z (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r),
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
      ∀ b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap),
        b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk z
          (surjective_morseYComparison hφp hφq hφr h hf₀ hz) →
        0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame φp z (b 0))

section IsIncreasingAlongOrientation

variable {hφp hφq hφr} {h : IsMorseSmaleTriple hX₀ hX₁ hX₂} {hf₀ : IsMorse 𝓘(ℝ, E) f₀}
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
    1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)} {g : M → M → ℝ}

/-- Unfolding `IsMorseSmaleTriple.IsIncreasingAlongOrientation`. -/
theorem isIncreasingAlongOrientation_iff :
    h.IsIncreasingAlongOrientation hφp hφq hφr hf₀ o₀ o₁ o₂ hk g ↔
      ∀ z (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r),
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
          ∀ b : Basis (Fin 1) ℝ
              (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap),
            b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk z
              (surjective_morseYComparison hφp hφq hφr h hf₀ hz) →
            0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame φp z (b 0)) :=
  Iff.rfl

/-- Functions increasing along the orientation are differentiable at their base points. -/
theorem IsIncreasingAlongOrientation.mdifferentiableAt
    (hg : h.IsIncreasingAlongOrientation hφp hφq hφr hf₀ o₀ o₁ o₂ hk g) {z : M}
    (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z :=
  (hg z hz).1

/-- A function increasing along the orientation has a positive derivative along the positive
vectors of the Y-slice. -/
theorem IsIncreasingAlongOrientation.mvfderiv_pos
    (hg : h.IsIncreasingAlongOrientation hφp hφq hφr hf₀ o₀ o₁ o₂ hk g) {z : M}
    (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r)
    (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap))
    (hb : b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk z
      (surjective_morseYComparison hφp hφq hφr h hf₀ hz)) :
    0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame φp z (b 0)) :=
  (hg z hz).2 b hb

/-- **Orienting coordinates increase along the orientation.** Let coordinates `g' x`, one for each
point `x` of the Y-slice `S = W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, be smooth on sets `U x ∋ x`,
with positive derivatives there along the positive vectors of `S`, as those of
`IsMorseSmaleTriple.exists_isOrientingCoordinates` are. Then any functions `g z`, for `z ∈ S`, equal
to the coordinate `g' z` at `z`, are increasing along the orientation of `S`. -/
theorem isIncreasingAlongOrientation_of_forall_mem
    {U : ↥(hX₀.morseYSlice hX₁ hX₂ p q r) → Set ↥(hX₀.morseYSlice hX₁ hX₂ p q r)}
    {g' : ↥(hX₀.morseYSlice hX₁ hX₂ p q r) → M → ℝ} (hU : ∀ x, x ∈ U x)
    (hg' : ∀ x, ∀ z ∈ U x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g' x) z ∧
      ∀ b : Basis (Fin 1) ℝ
          (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr z).toLinearMap),
        b.orientation = hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk z
          (surjective_morseYComparison hφp hφq hφr h hf₀ z.property) →
        0 < mvfderiv 𝓘(ℝ, E) (g' x) z (hX₀.unstableFrame φp z (b 0)))
    (hg : ∀ z (hz : z ∈ hX₀.morseYSlice hX₁ hX₂ p q r), g z = g' ⟨z, hz⟩) :
    h.IsIncreasingAlongOrientation hφp hφq hφr hf₀ o₀ o₁ o₂ hk g := fun z hz ↦ by
  rw [hg z hz]
  exact ⟨(hg' ⟨z, hz⟩ ⟨z, hz⟩ (hU _)).1.mdifferentiableAt (by simp), (hg' ⟨z, hz⟩ ⟨z, hz⟩ (hU _)).2⟩

end IsIncreasingAlongOrientation

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

end TauCeti
