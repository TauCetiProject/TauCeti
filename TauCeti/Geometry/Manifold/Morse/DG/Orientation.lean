/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Gauge

/-!
# The integral DG Morse complex under a change of the orientations of the unstable manifolds

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and `𝔬` orientation data for the unstable manifolds
(`TauCeti.MorseOrientation f X`). With integral coefficients, the DG Morse complex of Barraud,
Damian, Humilière and Oancea is built from a twisting chain system on the spaces `L(x, y)` of
broken trajectories which represents fundamental classes `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); ℤ)` relative to the boundary, and whose `0`-chains are
the signed counts of the rigid trajectories for `𝔬`. Such systems exist in index differences at
most two (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_morseOrientation`).

This file shows that the choice of `𝔬` does not matter, among orientation data in the same Morse
charts. Reversing the orientations at the critical points of a set `T`
(`TauCeti.MorseOrientation.reverse`) multiplies the sign of a trajectory from `x` to `y` by
`ε x * ε y`, where `ε p` is `-1` on `T` and `1` off `T`
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign_reverse`). The gauge transformation of the chain
system by the units `ε` (`TauCeti.TwistingChainSystem.gauge`) multiplies the chain of `(x, y)` by
the same factor, since `ε x⁻¹ = ε x`. So it turns a chain system for `𝔬` into one for the
reversed orientations: its `0`-chains are the signed counts for `𝔬.reverse T`
(`IsAdaptedPseudoGradient.IsMorseSmale.zeroEquiv_gauge_chain_eq_trajectorySign_reverse`), it
represents the classes `ε x * ε y • μ x y` (`TauCeti.TwistingChainSystem.IsRepresenting.gauge`),
which are again fundamental classes (`TauCeti.isFundamentalClassRel_smul_iff`), and its DG Morse
complex is isomorphic to that of the original system, with coefficients in every DG local system
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfGauge`). Any two orientation data in the
same charts differ by such a reversal (`TauCeti.MorseOrientation.exists_reverse_eq`), so every
integral representing chain system for `𝔬` yields one for `𝔬'` with isomorphic DG Morse complexes
(`IsMorseSmale.exists_isRepresenting_and_nonempty_dgMorseComplex_iso_of_chart_eq`).

This needs no bound on the index differences. It does not compare an arbitrary integral
representing chain system for `𝔬'` with the gauge of one for `𝔬`: the fundamental classes `μ`
asked of these systems are not determined by `𝔬` when `L(x, y)` has closed components, such as
circles in index difference two, whose orientations no boundary condition fixes.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `zeroEquiv_gauge_chain_eq_trajectorySign_reverse`: the gauge by the signs of a reversal turns
  the signed counts for `𝔬` into the signed counts for the reversed orientations.
* `exists_isRepresenting_and_nonempty_dgMorseComplex_iso_of_chart_eq`: an integral representing
  chain system for `𝔬` gives one for any orientation data `𝔬'` in the same Morse charts, with
  isomorphic DG Morse complexes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces, relation (5.11)) and Chapter 6 (independence of the choices).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the independence of the integral Morse complex from the choice of orientations).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (𝔬 : MorseOrientation f X)

/-- **The gauge by the signs of a reversal turns the signed counts for `𝔬` into those for the
reversed orientations.** Let `S` be a twisting chain system with integral coefficients on the
trajectory spaces, and `x`, `y` critical points with `ind x = ind y + 1` such that the `0`-chain
of `S` at `(x, y)` gives every rigid trajectory `w` its sign `ε(w)` for `𝔬`. Then the `0`-chain at
`(x, y)` of the gauge transformation of `S` by the signs `-1` on `T` and `1` off `T` gives every
`w` its sign for the orientations `𝔬.reverse T` reversed on `T`. -/
theorem zeroEquiv_gauge_chain_eq_trajectorySign_reverse
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (T : Set (criticalPoints 𝓘(ℝ, E) f))
    [DecidablePred (· ∈ T)]
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) ℤ}
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (hS : ∀ w : hX.morseBrokenTrajectorySpace c x y,
      NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
    (w : hX.morseBrokenTrajectorySpace c x y) :
    NormalizedCubicalChain.zeroEquiv _ ℤ
        ((S.gauge fun p ↦ if p ∈ T then -1 else 1).chain x y 0) w =
      hX.trajectorySign ((𝔬.reverse T).chart x) ((𝔬.reverse T).chart y)
        ((𝔬.reverse T).orientation x) ((𝔬.reverse T).orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) := by
  rw [TwistingChainSystem.gauge_chain, DirectSum.smul_apply, map_smul, Finsupp.smul_apply, hS,
    trajectorySign_reverse, smul_eq_mul]
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]

/-- **A representing chain system for one choice of orientations gives one for another, with an
isomorphic DG Morse complex**, among orientation data in the same Morse charts, with integral
coefficients. Let `𝔬` and `𝔬'` be orientation data with the same Morse charts, and `S` a twisting
chain system with integral coefficients on the trajectory spaces which represents classes `μ x y`
of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); ℤ)` that are fundamental classes relative to the
boundary, and whose `0`-chains are the signed counts of the rigid trajectories for `𝔬`, as the
chain systems of `exists_isRepresenting_of_morseOrientation` are. Then some twisting chain system
`S'` has the same properties for `𝔬'`, and for every DG local system `𝓕` the DG Morse complexes of
`S` and `S'` are isomorphic. The system `S'` is the gauge transformation of `S` by the signs `-1`
at the critical points where `𝔬` and `𝔬'` disagree and `1` elsewhere, and the isomorphism is
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfGauge`. -/
theorem exists_isRepresenting_and_nonempty_dgMorseComplex_iso_of_chart_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] {𝔬' : MorseOrientation f X}
    (hchart : 𝔬.chart = 𝔬'.chart)
    {μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μ x y))
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) ℤ}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    (hsign : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w)) :
    ∃ μ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex ℤ).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ' x y)) ∧
      ∃ S' : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) ℤ,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ' ∧
        (∀ (x y : criticalPoints 𝓘(ℝ, E) f)
          (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
          (w : hX.morseBrokenTrajectorySpace c x y),
          NormalizedCubicalChain.zeroEquiv _ ℤ (S'.chain x y 0) w =
            hX.trajectorySign (𝔬'.chart x) (𝔬'.chart y) (𝔬'.orientation x) (𝔬'.orientation y)
              hxy (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w)) ∧
        ∀ {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
          (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (𝓕 : DGLocalSystem Y y₀ ℤ),
          Nonempty (hX.dgMorseComplex hf hdense hθ hc S 𝓕 ≅
            hX.dgMorseComplex hf hdense hθ hc S' 𝓕) := by
  classical
  -- `𝔬'` is `𝔬` reversed on the critical points where they disagree.
  obtain ⟨T, rfl⟩ := 𝔬.exists_reverse_eq hchart
  let u : criticalPoints 𝓘(ℝ, E) f → ℤˣ := fun p ↦ if p ∈ T then -1 else 1
  refine ⟨_, fun x y hyx ↦ ?_, S.gauge u, hS.gauge u, fun x y hxy w ↦ ?_,
    fun hθ 𝓕 ↦ ⟨hX.dgMorseComplexIsoOfGauge hf hdense hθ hc S u 𝓕⟩⟩
  · exact (isFundamentalClassRel_smul_iff ((Units.isUnit _).mul (Units.isUnit _)) _).2
      (hμ x y hyx)
  · exact h.zeroEquiv_gauge_chain_eq_trajectorySign_reverse hf hc hdense 𝔬 T hxy (hsign x y hxy) w

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
