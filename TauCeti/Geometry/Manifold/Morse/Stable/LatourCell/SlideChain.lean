/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Augment
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CellChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.Prism
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Slide

/-!
# Cell chain systems from slides along unbroken trajectories

Let `f` be a Morse function on a compact boundaryless manifold, with an adapted pseudo-gradient,
with a critical point `q` of index `0` such that every other critical point has index `k + 1` and
no trajectory to `q` breaks, as for the height functions on the spheres and the circle. A cell
chain system on the Latour cells (`TauCeti.CellChainSystem`) over a twisting chain system `S` on
the trajectory spaces, graded by the Morse index, asks for chains of the cells of degree the index
whose boundaries are their cell sums.

The chain of the Latour cell of `q` is the point chain of the trivial half-trajectory at `q`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`), of augmentation `1`. The cell sum of every
other critical point `x` has the single term `w ↦ κ (w, (q, (q)ᵢ))` pushing forward the `k`-chain
`s` of `S` from `x` to `q`. Sliding along the trajectories
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellSlide`) is a homotopy from the constant map at the
trivial half-trajectory at `x` to that map, and its prism applied to `s` is the chain of `x`, as
soon as the boundary of that prism is the push-forward of `s`. By the prism identity this holds
when `s` is a cycle of positive dimension, and when `s` is a `0`-chain of augmentation zero.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.slideCellChainSystem`: the cell chain system whose chains are
  the point chain at `q` and the prisms of the slides to `q`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `slideCellChainSystem_chain_self`, `slideCellChainSystem_chain_of_ne`: its chains.
* `augment_slideCellChainSystem_chain`: the chain of the Latour cell of `q` has augmentation `1`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the Latour cells and
  the fibration theorem, Theorem 7.2.1).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {R : Type*} [CommRing R]
  {q : criticalPoints 𝓘(ℝ, E) f}
  (hb : ∀ x : criticalPoints 𝓘(ℝ, E) f, hX.morseBrokenTrajectorySpaceBoundary c x q = ∅)
  (k : ℕ) (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0)
  (hk : ∀ x, x ≠ q → manifoldMorseIndex 𝓘(ℝ, E) f x = k + 1)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) R)

open Classical in
/-- The chain of the Latour cell of `x`: the point chain of the trivial half-trajectory at `q`,
and otherwise the prism of the slide to `q` applied to the `k`-chain of `S` from `x` to `q`. -/
private def slideCellChain (x : criticalPoints 𝓘(ℝ, E) f) :
    normalizedCubicalChainAlgebra (hX.morseLatourCell c x) R :=
  if x = q then cubicalChainPoint _ R (hX.morseLatourCellBase c x)
  else cubicalChainLof _ R (k + 1)
    (NormalizedCubicalChain.prism R (hX.morseLatourCellSlide hc hf (hdense x q) (hb x)) k
      (S.chain x q k))

include hq hk in
/-- The chain of the Latour cell of `x` has cohomological degree `-ind x`. -/
private theorem slideCellChain_mem (x : criticalPoints 𝓘(ℝ, E) f) :
    hX.slideCellChain hc hf hdense hb k S x ∈ cubicalChainGrading (hX.morseLatourCell c x) R
      (-(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) := by
  unfold slideCellChain
  split_ifs with hxq
  · subst hxq
    rw [hq, Nat.cast_zero, neg_zero]
    exact cubicalChainPoint_mem _
  · rw [hk x hxq]
    exact cubicalChainLof_mem _ _ _

variable (hprism : ∀ x, x ≠ q →
  NormalizedCubicalChain.boundary _ R k
      (NormalizedCubicalChain.prism R (hX.morseLatourCellSlide hc hf (hdense x q) (hb x)) k
        (S.chain x q k)) =
    NormalizedCubicalChain.map R ((hX.morseLatourCellComp hc x q).comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (hX.morseLatourCellBase c q)))) k
      (S.chain x q k))

/-- **The cell chain system of the slides to a critical point of index `0`.** Let `q` be a
critical point of index `0` such that every other critical point has index `k + 1` and no
trajectory to `q` breaks, and let `S` be a twisting chain system on the trajectory spaces, graded
by the Morse index, such that for every `x ≠ q` the boundary of the prism of the slide from `x` to
`q` applied to the `k`-chain of `S` from `x` to `q` is its push-forward along
`w ↦ κ (w, (q, (q)ᵢ))`. Then the chain of the Latour cell of `q` is the point chain of the trivial
half-trajectory at `q`, and the chain of the Latour cell of `x ≠ q` is that prism. -/
def slideCellChainSystem : CellChainSystem (hX.morseLatourCellComp hc) S where
  chain := hX.slideCellChain hc hf hdense hb k S
  mem_graded := hX.slideCellChain_mem hc hf hdense hb k hq hk S
  differential_chain x := by
    by_cases hxq : x = q
    · -- The point `q` has index `0`, so its cell sum vanishes.
      rw [cellChainSum_eq_zero_of_nonpos (x := x) S.mem_graded
        (hX.slideCellChain_mem hc hf hdense hb k hq hk S) (by simp [hxq, hq])]
      simp only [slideCellChain, hxq, ↓reduceIte, cubicalChainDifferential_cubicalChainPoint]
    -- Only `q` contributes to the cell sum of `x`.
    rw [cellChainSum_def, Finset.sum_eq_single q (fun y _ hy ↦ by
      rw [S.chain_eq_zero_of_le (by rw [hk x hxq, hk y hy]), map_zero, LinearMap.zero_apply])
      (fun h ↦ absurd (Finset.mem_univ q) h)]
    simp only [slideCellChain, hxq, ↓reduceIte, cubicalChainDifferential_lof_succ,
      cubicalChainSumPairing_cubicalChainPoint_right]
    -- The chain of `S` from `x` to `q` is a `k`-chain.
    have hs : cubicalChainLof _ R k (S.chain x q k) = S.chain x q :=
      cubicalChainLof_apply_self_of_mem (by
        have := S.mem_graded x q
        rwa [hq, hk x hxq, show ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by
          push_cast; ring] at this)
    rw [hprism x hxq, ← cubicalChainSumMap_lof, hs]

/-- The chain of the Latour cell of `q` is the point chain of the trivial half-trajectory at
`q`. -/
@[simp]
theorem slideCellChainSystem_chain_self :
    (hX.slideCellChainSystem hc hf hdense hb k hq hk S hprism).chain q =
      cubicalChainPoint _ R (hX.morseLatourCellBase c q) := by
  simp only [slideCellChainSystem, slideCellChain, ↓reduceIte]

/-- The chain of the Latour cell of a critical point `x ≠ q` is the prism of the slide from `x` to
`q` applied to the `k`-chain of `S` from `x` to `q`. -/
theorem slideCellChainSystem_chain_of_ne {x : criticalPoints 𝓘(ℝ, E) f} (hxq : x ≠ q) :
    (hX.slideCellChainSystem hc hf hdense hb k hq hk S hprism).chain x =
      cubicalChainLof _ R (k + 1)
        (NormalizedCubicalChain.prism R (hX.morseLatourCellSlide hc hf (hdense x q) (hb x)) k
          (S.chain x q k)) := by
  simp only [slideCellChainSystem, slideCellChain, hxq, ↓reduceIte]

/-- **The chain of the Latour cell of `q` has augmentation `1`**: it is the point chain of the
trivial half-trajectory at `q`. -/
theorem augment_slideCellChainSystem_chain :
    NormalizedCubicalChain.augment _ R
      ((hX.slideCellChainSystem hc hf hdense hb k hq hk S hprism).chain q 0) = 1 := by
  rw [slideCellChainSystem_chain_self, cubicalChainPoint_def, DirectSum.lof_apply,
    NormalizedCubicalChain.augment_ofCube]

end IsAdaptedPseudoGradient

end TauCeti
