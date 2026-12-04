/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.TrajectoryOrientation
import TauCeti.Analysis.Normed.Module.Orientation.KernelLine
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Geometry.Manifold.TangentCone.Curve

/-!
# Orienting coordinates on the one-dimensional spaces of Morse trajectories

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and `p`, `q` critical points with `ind p = ind q + 2`, at which `X`
is linear in Morse charts `φp`, `φq` (the hypotheses `hφp`, `hφq` of every result here). The space
of trajectories from `p` to `q` is then one-dimensional: it is the level slice
`S = W^u(p) ∩ W^s(q) ∩ {f = c}` for a regular value `c` between `f q` and `f p`. Orientations `op`
and `oq` of the unstable manifolds of `p` and `q` orient its tangent line at each point
(`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`): the tangent line is the image under
the unstable frame `F_p` of the kernel of the comparison map `C = (df ∘ F_p, N_q ∘ F_p)`, which
the orientations induce with the subspace first. This file turns these pointwise orientations into
an orientation of `S` by local coordinates (`TauCeti.IsOrientingCoordinates`), the form in which
the oriented count of the endpoints of a compact one-manifold
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`)
consumes an orientation.

* **The derivative of a function along the orientation.** For a function `g` which is `C¹` at a
  point `x` of `W^u(p) ∩ W^s(q)`, the derivative `dg ∘ F_p` is a linear form on `Vp`. If it is
  positive on a positive vector of the kernel at `x`, then at every point `y` of
  `W^u(p) ∩ W^s(q)` near `x` a vector of the kernel at `y` is positive exactly when `dg ∘ F_p` is
  positive on it
  (`IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos`). This is
  the reading of the orientations of a continuous family of lines of kernels by a continuous
  family of linear forms (`Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos`),
  applied to the comparison maps and to `dg ∘ F_p` along `W^u(p) ∩ W^s(q)`.
* **Functions increasing along the same tangent vector order `S` alike.** If two functions `g` and
  `g'` have positive derivatives along the same vector `F_p v` tangent to `S` at `z`, then near
  `z` a point of `S` lies above `z` for `g` exactly when it does for `g'`: read `S` in a chart
  flattening it onto a line (`TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`,
  `IsAdaptedPseudoGradient.IsMorseSmale.eventually_lt_iff_lt_of_mvfderiv_pos`). With signs, `ε κ`
  orders `S` as `g'` does whenever `κ` orders it as a function `G` with `ε G` increasing along that
  vector (`IsAdaptedPseudoGradient.IsMorseSmale.eventually_mul_lt_iff_and_of_mvfderiv_pos`).
* **Orienting coordinates.** At each point `x` of `S`, a linear form read in a chart flattening
  `S` near `x`, with its sign chosen to increase along the orientation at `x`, is a local
  coordinate of `S` (`TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos`). On a neighbourhood
  of `x` it increases along the orientation, so any two of these coordinates order `S` alike where
  both are defined: they orient `S` (`TauCeti.isOrientingCoordinates_of_mvfderiv_pos`,
  `IsAdaptedPseudoGradient.IsMorseSmale.exists_isOrientingCoordinates`).

The construction follows the one for the one-dimensional intersections of a Morse–Smale pair,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.exists_isOrientingCoordinates` in
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.OrientingCoordinates`, with the level slice in place
of the intersection and the comparison map `(df ∘ F_p, N_q ∘ F_p)` in place of the pair comparison
map.

The compactified space of trajectories adds to `S` the trajectories broken once at a critical
point of intermediate index, its endpoints. The orientation of `S` points out of it or into it
there according to the signs of these broken trajectories
(`TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Orientation`), which is the comparison through
which the integral Morse boundary squares to zero.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos`: near a point where the derivative
  of `g` is positive along the orientation, the positive vectors of the space of trajectories are
  those on which the derivative of `g` is positive.
* `IsMorseSmale.eventually_lt_iff_lt_of_mvfderiv_pos`,
  `IsMorseSmale.eventually_mul_lt_iff_and_of_mvfderiv_pos`: functions increasing along the same
  tangent vector order a one-dimensional level slice alike near its base point.
* `IsMorseSmale.exists_isOrientingCoordinates`: the orientations of the one-dimensional spaces of
  trajectories orient their level slices by local coordinates, increasing along the orientation.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and the proof
  of `∂² = 0` over `ℤ`).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (orientations of the spaces of trajectories).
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
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p q : M}
  {φp : MorseChart E f p} {φq : MorseChart E f q}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-! ### The derivative of a function along the orientation -/

/-- **The derivative of a function along the orientation of a one-dimensional space of
trajectories.** Let `X` be linear in Morse charts `φp`, `φq` (`hφp`, `hφq`), `x` a point of
`W^u(p) ∩ W^s(q)`, with `ind p = 1 + (1 + ind q)`, at which the comparison map is onto, and `g` a
function which is `C¹` at `x`. If the derivative of `g` along the unstable frame is positive on a
positive vector `b₀ 0` of the kernel of the comparison map at `x`, then at the points `y` of
`W^u(p) ∩ W^s(q)` near `x`, a vector of the kernel at `y` is positive for the orientation of the
space of trajectories exactly when the derivative of `g` along the unstable frame is positive on
it. -/
theorem eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos (hf : IsMorse 𝓘(ℝ, E) f)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {x : M}
    (hx : x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (hC₀ : Surjective (hX.trajectoryComparison φp φq x)) {g : M → ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g x)
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq x).toLinearMap))
    (hb₀ : hX.trajectorySpaceOrientation φp φq op oq hk x hC₀ = b₀.orientation)
    (hpos : 0 < mvfderiv 𝓘(ℝ, E) g x (hX.unstableFrame φp x (b₀ 0))) :
    ∀ᶠ y in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q] x,
      ∀ (hC : Surjective (hX.trajectoryComparison φp φq y))
        (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap)),
        (hX.trajectorySpaceOrientation φp φq op oq hk y hC = b.orientation ↔
          0 < mvfderiv 𝓘(ℝ, E) g y (hX.unstableFrame φp y (b 0))) := by
  set S := hX.flow.unstableSet p ∩ hX.flow.stableSet q
  -- Read on `S`, the comparison map and the derivative of `g` along the frame are continuous.
  have hL := (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1
    (continuousWithinAt_trajectoryComparison hφp hφq hf hx)
  have hl := (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1
    ((continuousWithinAt_mvfderiv_comp_unstableFrame (hX := hX) hφp hf hg hx.1).mono
      (inter_subset_left (t := hX.flow.stableSet q)))
  rw [trajectorySpaceOrientation_def, eq_comm] at hb₀
  have h := Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos hL hl hC₀ _
    φq.finrank_prod_negativeWeight_fun _ _ b₀ hb₀ hpos
  refine (eventually_nhds_subtype_iff S ⟨x, hx⟩ (fun y ↦
    ∀ (hC : Surjective (hX.trajectoryComparison φp φq y))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap)),
      (hX.trajectorySpaceOrientation φp φq op oq hk y hC = b.orientation ↔
        0 < mvfderiv 𝓘(ℝ, E) g y (hX.unstableFrame φp y (b 0))))).1 (h.mono fun y hy hC b ↦ ?_)
  rw [trajectorySpaceOrientation_def, eq_comm]
  exact hy hC (finrank_ker_trajectoryComparison hC hk) b

/-! ### Orienting coordinates -/

namespace IsMorseSmale

/-- The level slice of `W^u(p) ∩ W^s(q)` through a point `z` is flattened near `z`, by a chart of
the maximal atlas, onto its tangent space at `z`, which is a line when `ind p = 1 + (1 + ind q)`
and contains the image under the unstable frame of the kernel of the comparison map. -/
private theorem exists_isSliceChart_level (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {z : M}
    (hz : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    ∃ q' : OpenPartialHomeomorph M E, z ∈ q'.source ∧
      q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q' (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = f z}) z) : Set E)
        (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = f z}) ∧
      finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = f z}) z)) = 1 ∧
      ∀ v ∈ LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap,
        hX.unstableFrame φp z v ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = f z}) z) := by
  have hpq : p ≠ q := by rintro rfl; omega
  have htr := hMS.span_mtangentConeAt_sup_eq_top hz
  obtain ⟨q', hzq', hq', hs⟩ := hX.exists_unstableSet_inter_stableSet_level_chart hf hpq hz htr rfl
  have hspan := hX.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hpq hz htr
    (c := f z) rfl
  have hdim :=
    hX.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf hpq
      hz htr (c := f z) rfl
  refine ⟨q', hzq', hq', hspan ▸ hs, by omega, fun v hv ↦ ?_⟩
  -- A vector of the kernel is tangent to `W^u(p) ∩ W^s(q)` and killed by `df`.
  obtain ⟨hvT, hvf⟩ := (mem_ker_trajectoryComparison_iff hφp hφq hMS hf hz v).1 hv
  rw [hspan, ← hX.span_mtangentConeAt_unstableSet_inter_stableSet hX hf hz htr]
  exact (Submodule.mem_inf (M := E)).2 ⟨hvT, (LinearMap.mem_ker (M := E)).2 hvf⟩

/-- **Functions increasing along the same tangent vector order the space of trajectories alike.**
Let `z` be a point of a level slice `S = W^u(p) ∩ W^s(q) ∩ {f = c}`, with `ind p = 1 + (1 + ind q)`,
and `v` a vector of the kernel of the comparison map at `z`, so that the unstable frame carries it
to a vector tangent to `S`. If two functions `g` and `g'`, differentiable at `z`, have positive
derivatives along it, then near `z` a point of `S` lies above `z` for `g` exactly when it lies
above `z` for `g'`. -/
theorem eventually_lt_iff_lt_of_mvfderiv_pos (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {c : ℝ}
    {z : M} (hz : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})
    {g g' : M → ℝ} (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z)
    (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z) {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap)
    (hgv : 0 < mvfderiv 𝓘(ℝ, E) g z (hX.unstableFrame φp z v))
    (hg'v : 0 < mvfderiv 𝓘(ℝ, E) g' z (hX.unstableFrame φp z v)) :
    ∀ᶠ w in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}] z,
      (g z < g w ↔ g' z < g' w) := by
  obtain ⟨q', hzq', hq', hs, hL, hker⟩ := exists_isSliceChart_level hφp hφq hMS hf hk hz.1
  rw [← hz.2]
  exact hs.eventually_lt_iff_lt_of_mvfderiv_pos (by simp) hq' hL hzq' ⟨hz.1, rfl⟩ hg hg'
    (hker v hv) hgv hg'v

/-- **Signed orders along the space of trajectories.** Let `z` be a point of a one-dimensional
level slice `S = W^u(p) ∩ W^s(q) ∩ {f = c}` and `v` a vector of the kernel of the comparison map at
`z`, along which a function `g'` increases and `ε G` increases, `ε = ± 1`. If near `z` the function
`κ` orders `S` as `G` does, then near `z`, `ε κ` orders `S` as `g'` does, on both sides of `z`. -/
theorem eventually_mul_lt_iff_and_of_mvfderiv_pos (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {c : ℝ}
    {z : M} (hz : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})
    {G g' κ : M → ℝ} (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) G z)
    (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z) {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hGv : 0 < (ε : ℝ) * mvfderiv 𝓘(ℝ, E) G z (hX.unstableFrame φp z v))
    (hg'v : 0 < mvfderiv 𝓘(ℝ, E) g' z (hX.unstableFrame φp z v))
    (hκ : ∀ᶠ w in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}] z,
      (κ z < κ w ↔ G z < G w) ∧ (κ w < κ z ↔ G w < G z)) :
    ∀ᶠ w in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}] z,
      ((ε : ℝ) * κ z < ε * κ w ↔ g' z < g' w) ∧ ((ε : ℝ) * κ w < ε * κ z ↔ g' w < g' z) := by
  -- Derivatives of negated functions along negated vectors.
  have hneg (k : M → ℝ) (u : {i // φp.weight i < 0} → ℝ) :
      mvfderiv 𝓘(ℝ, E) (-k) z (hX.unstableFrame φp z u) =
        -mvfderiv 𝓘(ℝ, E) k z (hX.unstableFrame φp z u) := by
    rw [mvfderiv_neg, neg_apply]
  have hnegv (k : M → ℝ) :
      mvfderiv 𝓘(ℝ, E) k z (hX.unstableFrame φp z (-v)) =
        -mvfderiv 𝓘(ℝ, E) k z (hX.unstableFrame φp z v) := by
    rw [map_neg, map_neg]
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul] at hGv ⊢
    have E₁ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq hMS hf hk hz hG hg' hv hGv hg'v
    have E₂ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq hMS hf hk hz hG.neg hg'.neg
      (neg_mem hv) (by rw [hneg, hnegv, neg_neg]; exact hGv)
      (by rw [hneg, hnegv, neg_neg]; exact hg'v)
    filter_upwards [E₁, E₂, hκ] with w h₁ h₂ h₃
    refine ⟨h₃.1.trans h₁, h₃.2.trans ?_⟩
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₂
  · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_neg_iff] at hGv ⊢
    have E₁ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq hMS hf hk hz hG.neg hg' hv
      (by rw [hneg]; exact hGv) hg'v
    have E₂ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq hMS hf hk hz hG hg'.neg
      (neg_mem hv) (by rw [hnegv]; exact hGv) (by rw [hneg, hnegv, neg_neg]; exact hg'v)
    filter_upwards [E₁, E₂, hκ] with w h₁ h₂ h₃
    refine ⟨h₃.2.trans ?_, h₃.1.trans ?_⟩
    · simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₁
    · simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₂

/-- At each point `x` of a one-dimensional level slice of `W^u(p) ∩ W^s(q)` there are a chart `q'`
of the maximal atlas, a linear form `ℓ` and an open neighbourhood `V` of `x` in the source of `q'`,
such that `ℓ ∘ q'` is injective along the level slice on the source of `q'`, and, at the points of
`W^u(p) ∩ W^s(q)` in `V`, its derivative along the unstable frame is positive exactly on the
positive vectors of the kernel of the comparison map. -/
private theorem exists_orientingCoordinate (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {x : M}
    (hx : x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    ∃ (q' : OpenPartialHomeomorph M E) (ℓ : E →L[ℝ] ℝ) (V : Set M),
      q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ q'.source ∧
      InjOn (ℓ ∘ q') (q'.source ∩ (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩
        {y | f y = f x})) ∧
      ∀ z ∈ V ∩ (hX.flow.unstableSet p ∩ hX.flow.stableSet q),
        ∀ (hC : Surjective (hX.trajectoryComparison φp φq z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap)),
          (hX.trajectorySpaceOrientation φp φq op oq hk z hC = b.orientation ↔
            0 < mvfderiv 𝓘(ℝ, E) (ℓ ∘ q') z (hX.unstableFrame φp z (b 0))) := by
  obtain ⟨q', hxq', hq', hs, hL, hker⟩ := exists_isSliceChart_level hφp hφq hMS hf hk hx
  have hC₀ := surjective_trajectoryComparison hφp hφq hMS hf (by rintro rfl; omega) hx
  -- A positive vector `b₀ 0` of the kernel at `x`, whose image under the frame is tangent to the
  -- level slice and nonzero.
  set b₀ := (hX.trajectorySpaceOrientation φp φq op oq hk x hC₀).someBasis
    (by rw [Fintype.card_fin, finrank_ker_trajectoryComparison hC₀ hk])
  have hb₀ : hX.trajectorySpaceOrientation φp φq op oq hk x hC₀ = b₀.orientation :=
    (Orientation.someBasis_orientation _ _).symm
  have hτ0 : hX.unstableFrame φp x (b₀ 0) ≠ 0 := by
    rw [ne_eq, ← map_zero (hX.unstableFrame φp x),
      (injective_unstableFrame_of_mem hφp hf hx.1).eq_iff]
    exact fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)
  obtain ⟨ℓ, hinj, hpos⟩ := hs.exists_injOn_comp_mvfderiv_pos (by simp) hq' hL hxq' ⟨hx, rfl⟩
    (hker _ (b₀ 0).property) hτ0
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (ℓ ∘ q') x :=
    ℓ.contDiff.contMDiff.contMDiffAt.comp x
      ((contMDiffAt_of_mem_maximalAtlas hq' hxq').of_le (by simp))
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1
    (eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos hφp hφq hf op oq hk hx hC₀ hg b₀
      hb₀ hpos)
  exact ⟨q', ℓ, V ∩ q'.source, hq', hV.inter q'.open_source, ⟨hxV, hxq'⟩, inter_subset_right,
    hinj, fun z hz hC b ↦ hVS ⟨hz.1.1, hz.2⟩ hC b⟩

/-- **Orienting coordinates on a one-dimensional space of trajectories.** Let `X` be linear in
Morse charts `φp`, `φq` at `p` and `q` (`hφp`, `hφq`), let `ind p = 1 + (1 + ind q)`, and orient
`W^u(p) ∩ W^s(q)` at each of its points by orientations `op` and `oq` of the unstable manifolds of
`p` and `q`
(`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`). Then every level slice
`W^u(p) ∩ W^s(q) ∩ {f = c}`, a copy of the space of trajectories from `p` to `q` when `c` lies
strictly between `f q` and `f p`, is oriented by local coordinates
(`TauCeti.IsOrientingCoordinates`): the coordinate `g x` at a point `x` is defined on an open
neighbourhood `U x` of `x`, smooth there, and increasing along the orientation, its derivative
along the unstable frame being positive on the positive vectors of the kernel of the comparison
map. -/
theorem exists_isOrientingCoordinates (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) (c : ℝ) :
    ∃ (U : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) →
        Set ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}))
      (g : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) → M → ℝ),
      IsOrientingCoordinates U (fun x z ↦ g x z) ∧
      ∀ x, ∀ z ∈ U x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g x) z ∧
        ∀ (hC : Surjective (hX.trajectoryComparison φp φq z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap)),
          hX.trajectorySpaceOrientation φp φq op oq hk z hC = b.orientation →
          0 < mvfderiv 𝓘(ℝ, E) (g x) z (hX.unstableFrame φp z (b 0)) := by
  set S := hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}
  choose q' ℓ V hq' hV hxV hVq hinj hpos using fun x : S ↦
    exists_orientingCoordinate hφp hφq hMS hf op oq hk x.property.1
  have hdiff (x : S) (z : M) (hz : z ∈ V x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ℓ x ∘ q' x) z :=
    (ℓ x).contDiff.contMDiff.contMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas (hq' x) (hVq x hz))
  -- Every point of `S` lies on the level of every other point of `S`.
  have hlevel {x : M} (hx : x ∈ S) :
      S = hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {y | f y = f x} := by
    rw [hx.2]
  refine ⟨fun x ↦ Subtype.val ⁻¹' V x, fun x ↦ ℓ x ∘ q' x,
    isOrientingCoordinates_of_mvfderiv_pos (n := ∞) (s := S) (V := V) (g := fun x ↦ ℓ x ∘ q' x)
      (by simp) (fun z hz ↦ ?_) hV hxV (fun x z hz ↦ (hdiff x z hz).mdifferentiableAt (by simp))
      (fun x ↦ (hinj x).mono (inter_subset_inter (hVq x) (hlevel x.property).subset))
      (fun z hz ↦ ?_),
    fun x z hz ↦ ⟨hdiff x z hz, fun hC b hb ↦ (hpos x z ⟨hz, z.property.1⟩ hC b).1 hb⟩⟩
  · obtain ⟨q, hzq, hq, hs, hL, -⟩ := exists_isSliceChart_level hφp hφq hMS hf hk hz.1
    refine ⟨q, hq, hzq, ?_⟩
    rw [hlevel hz]
    exact ⟨_, hs, hL⟩
  · -- Every coordinate defined at `z` increases along a positive vector of the kernel at `z`.
    obtain ⟨-, -, -, -, -, hker⟩ := exists_isSliceChart_level hφp hφq hMS hf hk hz.1
    have hC := surjective_trajectoryComparison hφp hφq hMS hf (by rintro rfl; omega) hz.1
    have hcard : Fintype.card (Fin 1) =
        finrank ℝ (LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap) := by
      rw [Fintype.card_fin, finrank_ker_trajectoryComparison hC hk]
    set b := (hX.trajectorySpaceOrientation φp φq op oq hk z hC).someBasis hcard
    have hb := (Orientation.someBasis_orientation
      (hX.trajectorySpaceOrientation φp φq op oq hk z hC) hcard).symm
    have hτ := hker _ (b 0).property
    rw [← hlevel hz] at hτ
    exact ⟨_, hτ, fun x hzx ↦ (hpos x z ⟨hzx, hz.1⟩ hC b).1 hb⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
