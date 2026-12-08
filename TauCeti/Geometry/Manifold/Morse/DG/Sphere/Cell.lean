/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Prism
public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Basic
public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Slide

/-!
# The cell chain system of the height function on the sphere

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`Sⁿ`, `n = m + 2`, with its maximum at the north pole `v` and its minimum at the south pole `-v`.
The Barraud–Cornea cocycle of a twisting chain system `S` on the trajectory spaces, paired with a
cell chain system over `S` on the Latour cells (`TauCeti.CellChainSystem`), gives the comparison of
the DG Morse complex with the chains on the total space of a fibration over the sphere. The
fibration theorem for the sphere
(`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`) takes such a cell chain system as a hypothesis,
asking only that the chain of the Latour cell of the south pole have unit augmentation. This file
constructs one over every twisting chain system
(`TauCeti.IsAdaptedPseudoGradient.sphereHeightCellChainSystem`).

The south pole `q` has index `0`, and its Latour cell contains the trivial half-trajectory at `q`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`); its point chain, of augmentation `1`
(`TauCeti.IsAdaptedPseudoGradient.augment_sphereHeightCellChainSystem_chain`), is the chain of `q`.
Every other critical point `x` is the north pole, of index `n`, and the equation of a cell chain
system asks for a chain of its Latour cell whose boundary is the push-forward of the chain `s` of
`S` on `L(x, q) ≅ Sⁿ⁻¹` along `w ↦ κ (w, (q, (q)ᵢ))`. The chain `s` is a cycle
(`TauCeti.IsAdaptedPseudoGradient.cubicalChainDifferential_chain_sphereHeight_eq_zero`), and sliding
along the trajectories (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellSlide`) is a homotopy from
the constant map at the trivial half-trajectory at `x` to `w ↦ κ (w, (q, (q)ᵢ))`. Its prism applied
to `s` is the chain of `x`: by the prism identity its boundary is the push-forward of `s` minus the
push-forward of `s` along a constant map, which vanishes since `s` has positive dimension `n - 1`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.sphereHeightCellChainSystem`: a cell chain system over every
  twisting chain system of the height function on the sphere.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.sphereHeightCellChainSystem_chain_self`,
  `TauCeti.IsAdaptedPseudoGradient.sphereHeightCellChainSystem_chain_of_ne`: its chains.
* `TauCeti.IsAdaptedPseudoGradient.augment_sphereHeightCellChainSystem_chain`: its chain of the
  Latour cell of the south pole has augmentation `1`.
* The fibration theorem for the sphere with this cell chain system, which then needs no
  hypothesis on the cell chains: the theorem of this file whose name ends in
  `morseFibrationComparison_add_eq_sphereHeightCellChainSystem`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the Latour cells and
  the fibration theorem, Theorem 7.2.1).
-/

public section

noncomputable section

open Metric Module Set
open scoped Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Cell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
  [Fact (finrank ℝ E = m + 2 + 1)] [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
  {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {ι : Type*} {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {R : Type*} [CommRing R]
  {q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hq : (q : sphere (0 : E) 1) = -v)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- Sliding along the trajectories from `x` to the south pole, for the height function on the
sphere, where no trajectory breaks. -/
private def sphereSlide (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :=
  hX.morseLatourCellSlide hc (isMorse_sphereHeight v) (hdense x q)
    (hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property))

open Classical in
/-- The chain of the Latour cell of `x`: the point chain of the trivial half-trajectory at the
south pole `q`, and otherwise the prism of the slide applied to the chain of `S` from `x` to `q`. -/
private def sphereCellChain (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
    normalizedCubicalChainAlgebra (hX.morseLatourCell c x) R :=
  if x = q then cubicalChainPoint _ R (hX.morseLatourCellBase c x)
  else cubicalChainLof _ R (m + 1 + 1)
    (NormalizedCubicalChain.prism R (hX.sphereSlide hc hdense (q := q) x) (m + 1)
      (S.chain x q (m + 1)))

include hq in
/-- The chain of the Latour cell of `x` has cohomological degree `-ind x`. -/
private theorem sphereCellChain_mem (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
    hX.sphereCellChain hc hdense (q := q) S x ∈ cubicalChainGrading (hX.morseLatourCell c x) R
      (-(manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ)) := by
  unfold sphereCellChain
  split_ifs with hxq
  · subst hxq
    rw [natCast_manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq, neg_zero]
    exact cubicalChainPoint_mem _
  · rw [natCast_manifoldMorseIndex_sphereHeight_of_ne hq hxq]
    exact cubicalChainLof_mem _ _ _

/-- **The cell chain system of the height function on the sphere.** For every twisting chain system
`S` on the trajectory spaces of a pseudo-gradient adapted to the height function on `Sⁿ`,
`n = m + 2`, with the south pole `q`, the chain of the Latour cell of `q` is the point chain of the
trivial half-trajectory at `q`, and the chain of the Latour cell of the north pole is the prism of
the slide along the trajectories applied to the chain of `S` on `L(v, q) ≅ Sⁿ⁻¹`. -/
def sphereHeightCellChainSystem : CellChainSystem (hX.morseLatourCellComp hc) S where
  chain := hX.sphereCellChain hc hdense S
  mem_graded := hX.sphereCellChain_mem hc hdense hq S
  differential_chain x := by
    by_cases hxq : x = q
    · -- The south pole has index `0`, so its cell sum vanishes.
      rw [cellChainSum_eq_zero_of_nonpos (x := x) S.mem_graded
        (hX.sphereCellChain_mem hc hdense hq S)
        (by rw [hxq, natCast_manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq])]
      simp only [sphereCellChain, hxq, ↓reduceIte, cubicalChainDifferential_cubicalChainPoint]
    -- Only the south pole contributes to the cell sum of the north pole.
    have hind (y : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) (hy : y ≠ q) :
        (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ) ≤
          manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) y := by
      rw [natCast_manifoldMorseIndex_sphereHeight_of_ne hq hxq,
        natCast_manifoldMorseIndex_sphereHeight_of_ne hq hy]
    rw [cellChainSum_def, Finset.sum_eq_single q (fun y _ hy ↦ by
      rw [S.chain_eq_zero_of_le (hind y hy), map_zero, LinearMap.zero_apply])
      (fun h ↦ absurd (Finset.mem_univ q) h)]
    simp only [sphereCellChain, hxq, ↓reduceIte, cubicalChainDifferential_lof_succ]
    rw [cubicalChainSumPairing_cubicalChainPoint_right]
    -- The chain of `S` from `x` to `q` is a cycle of dimension `m + 1`.
    set s := S.chain x q (m + 1)
    have hdeg : (0 : ℤ) - (m + 2 : ℕ) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hS : cubicalChainLof _ R (m + 1) s = S.chain x q :=
      cubicalChainLof_apply_self_of_mem (by
        have := S.mem_graded x q
        rwa [natCast_manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq,
          natCast_manifoldMorseIndex_sphereHeight_of_ne hq hxq, hdeg] at this)
    have hs : NormalizedCubicalChain.boundary _ R m s = 0 := by
      rw [← cubicalChainDifferential_apply,
        hX.cubicalChainDifferential_chain_sphereHeight_eq_zero hc hdense S x q,
        DirectSum.zero_apply]
    -- By the prism identity, the boundary of the prism is the push-forward along the composite.
    have hprism := NormalizedCubicalChain.boundary_prism_add_prism_boundary R
      (hX.sphereSlide hc hdense (q := q) x) m s
    rw [hs, map_zero, add_zero, NormalizedCubicalChain.map_const_succ, LinearMap.zero_apply,
      sub_zero] at hprism
    rw [hprism, ← hS, cubicalChainSumMap_lof]

/-- The chain of the Latour cell of the south pole is the point chain of the trivial
half-trajectory at the south pole. -/
@[simp]
theorem sphereHeightCellChainSystem_chain_self :
    (hX.sphereHeightCellChainSystem hc hdense hq S).chain q =
      cubicalChainPoint _ R (hX.morseLatourCellBase c q) := by
  simp only [sphereHeightCellChainSystem, sphereCellChain, ↓reduceIte]

/-- The chain of the Latour cell of a critical point `x` other than the south pole `q` is the prism
of the slide along the trajectories from `x` to `q` applied to the chain of `S` on `L(x, q)`. -/
theorem sphereHeightCellChainSystem_chain_of_ne {x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)}
    (hxq : x ≠ q) :
    (hX.sphereHeightCellChainSystem hc hdense hq S).chain x =
      cubicalChainLof _ R (m + 1 + 1) (NormalizedCubicalChain.prism R
        (hX.morseLatourCellSlide hc (isMorse_sphereHeight v) (hdense x q)
          (hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c
            (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
            (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property))) (m + 1)
        (S.chain x q (m + 1))) := by
  simp only [sphereHeightCellChainSystem, sphereCellChain, hxq, ↓reduceIte, sphereSlide]

/-- **The chain of the Latour cell of the south pole has augmentation `1`**: it is the point chain
of the trivial half-trajectory at the south pole. This is the hypothesis on the cell chain system
of the fibration theorem for the sphere. -/
theorem augment_sphereHeightCellChainSystem_chain :
    NormalizedCubicalChain.augment _ R
      ((hX.sphereHeightCellChainSystem hc hdense hq S).chain q 0) = 1 := by
  rw [sphereHeightCellChainSystem_chain_self, cubicalChainPoint_def, DirectSum.lof_apply,
    NormalizedCubicalChain.augment_ofCube]

end Cell

section Fibration

variable {ι : Type} [Fintype ι] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)]
  {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere _ 1) = v)
  (hq : (q : sphere _ 1) = -v) (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} [Countable κ] {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
  {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
  (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k)
  (K : Type*)

include hp hq in
/-- **The fibration theorem for the height function of the sphere, with its cell chain system**
(Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, for `B = Sⁿ`, `n = m + 2`). Let `p` and `q`
be the north and south poles, as critical points, and `θ` a map homotopic to the identity and
sending them to the pole `b = spherePolePoint h` of the two-cell decomposition. Suppose that the
chain of `S` on the trajectory space `L(p, q) ≅ Sⁿ⁻¹` represents a class `μ` generating the local
homology of `L(p, q)` at some trajectory, as a fundamental class does. Then with the cell chain
system `TauCeti.IsAdaptedPseudoGradient.sphereHeightCellChainSystem` over `S`, for every map
`p' : Z → Sⁿ` and every CW structure on the sphere, the Morse fibration comparison
`C_*(F'_b) ⊗ ⟨Crit⟩ → C_*(Z')` is a quasi-isomorphism: every relative cycle `(u, w)`, with
`D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem
  exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeightCellChainSystem
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (t : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self t)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤)
    {W : Set (sphere (0 : EuclideanSpace ℝ ι) 1)} [Topology.CWComplex W] (hW : W = univ)
    (τ : ∀ (n : ℕ) (j : Topology.RelCWComplex.cell W n),
      MoorePathBetween (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)
        (Topology.RelCWComplex.map n j 0))
    {Z : Type} [TopologicalSpace Z] {p' : C(Z, sphere (0 : EuclideanSpace ℝ ι) 1)}
    (u : criticalPoints (𝓡 (m + 2)) (sphereHeight v) →₀
      cubicalChainModule (MooreReplacement.Fiber p' (spherePolePoint h))
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k)
    (w : cubicalChainModule (MooreReplacement p') K k)
    (hu : RowFiniteTwistingCocycle.coefficientDifferential
      (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' (spherePolePoint h))
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u = 0)
    (hw : hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc
        hdense hθ K (hX.sphereHeightCellChainSystem hc hdense hq S) p' u =
      cubicalChainModuleDifferential (MooreReplacement p') K k w) :
    ∃ u' w', RowFiniteTwistingCocycle.coefficientDifferential
        (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' (spherePolePoint h))
          (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u' = u ∧
      hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc hdense
          hθ K (hX.sphereHeightCellChainSystem hc hdense hq S) p' u' +
        cubicalChainModuleDifferential (MooreReplacement p') K k w' = w :=
  exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight hp hq h hX hc
    hdense hθ S K (hX.sphereHeightCellChainSystem hc hdense hq S) hθh hμS t hμ
    (by rw [augment_sphereHeightCellChainSystem_chain]; exact isUnit_one) hW τ u w hu hw

end Fibration

end IsAdaptedPseudoGradient

end TauCeti
