/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationChange
public import TauCeti.Geometry.Manifold.Morse.DG.Gauge

/-!
# The integral DG Morse complex under a change of the orientations of the unstable manifolds

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and `𝔬` orientation data for the unstable manifolds
(`TauCeti.MorseOrientation f X`): a Morse chart at every critical point and an orientation of its
coordinates of negative weight. With integral coefficients, the DG Morse complex of Barraud,
Damian, Humilière and Oancea is built from a twisting chain system on the spaces `L(x, y)` of
broken trajectories which represents fundamental classes `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); ℤ)` relative to the boundary, and whose `0`-chains are
the signed counts of the rigid trajectories for `𝔬`. Such systems exist in index differences at
most two (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_morseOrientation`).

This file shows that the choice of `𝔬` does not matter. Let `𝔬'` be other orientation data,
possibly in other Morse charts. Its orientations are those of `𝔬`, carried into the charts of `𝔬'`
along the changes of negative coordinates, and then reversed on the reversal set of `𝔬` and `𝔬'`
(`TauCeti.MorseOrientation.reversalSet`). The transport keeps the sign of every trajectory
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign_transport`), and the reversal multiplies the sign
of a trajectory from `x` to `y` by `ε x * ε y`, where `ε p` is `-1` on the reversal set and `1` off
it (`TauCeti.IsAdaptedPseudoGradient.trajectorySign_reversalSet`). The gauge transformation of the
chain system by the units `ε` (`TauCeti.TwistingChainSystem.gauge`) multiplies the chain of
`(x, y)` by the same factor, since `ε x⁻¹ = ε x`. So it turns a chain system for `𝔬` into one for
`𝔬'`: its `0`-chains are the signed counts for `𝔬'`
(`IsAdaptedPseudoGradient.IsMorseSmale.zeroEquiv_gauge_chain_eq_trajectorySign_reversalSet`), it
represents the classes `ε x * ε y • μ x y` (`TauCeti.TwistingChainSystem.IsRepresenting.gauge`),
which are again fundamental classes (`TauCeti.isFundamentalClassRel_smul_iff`), and its DG Morse
complex is isomorphic to that of the original system, with coefficients in every DG local system
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfGauge`). Hence every integral representing
chain system for `𝔬` yields one for `𝔬'` with isomorphic DG Morse complexes
(`IsMorseSmale.exists_isRepresenting_and_nonempty_dgMorseComplex_iso`).

This needs no bound on the index differences. It does not compare an arbitrary integral
representing chain system for `𝔬'` with the gauge of one for `𝔬`: the fundamental classes `μ`
asked of these systems are not determined by `𝔬` when `L(x, y)` has closed components, such as
circles in index difference two, whose orientations no boundary condition fixes. They are determined
up to such a gauge when cell chain systems over the representing chain systems represent fundamental
classes of the compactified unstable manifolds relative to their boundaries
(`IsMorseSmale.exists_units_smul_eq_of_cellChainSystem`, in
`TauCeti.Geometry.Manifold.Morse.DG.Cell.Uniqueness`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `zeroEquiv_gauge_chain_eq_trajectorySign_reversalSet`: the gauge by the signs of the reversal set
  turns the signed counts for `𝔬` into the signed counts for `𝔬'`.
* `exists_isRepresenting_and_nonempty_dgMorseComplex_iso`: an integral representing chain system
  for `𝔬` gives one for any orientation data `𝔬'`, with isomorphic DG Morse complexes.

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

/-- **The gauge by the signs of the reversal set turns the signed counts for `𝔬` into those for
`𝔬'`.** Let `𝔬'` be orientation data, possibly in other Morse charts than `𝔬`, let `S` be a
twisting chain system with integral coefficients on the trajectory spaces, and `x`, `y` critical
points with `ind x = ind y + 1` such that the `0`-chain of `S` at `(x, y)` gives every rigid
trajectory `w` its sign for `𝔬`. Then the `0`-chain at `(x, y)` of the gauge transformation of `S`
by the signs `-1` on the reversal set of `𝔬` and `𝔬'` and `1` off it gives every `w` its sign for
`𝔬'`. -/
theorem zeroEquiv_gauge_chain_eq_trajectorySign_reversalSet
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (𝔬' : MorseOrientation f X)
    [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]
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
        ((S.gauge fun p ↦ if p ∈ 𝔬.reversalSet 𝔬' then -1 else 1).chain x y 0) w =
      hX.trajectorySign (𝔬'.chart x) (𝔬'.chart y) (𝔬'.orientation x) (𝔬'.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) := by
  have hw := hX.morseTrajectorySlice_subset x y
    (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w).property
  rw [TwistingChainSystem.gauge_chain, trajectorySign_reversalSet 𝔬 𝔬' hf hxy hw, ← hS]
  simp [DirectSum.smul_apply]
  by_cases hx : x ∈ 𝔬.reversalSet 𝔬' <;> by_cases hy : y ∈ 𝔬.reversalSet 𝔬' <;> simp [hx, hy]

/-- **A representing chain system for one choice of orientations gives one for another, with an
isomorphic DG Morse complex**, with integral coefficients. Let `𝔬` and `𝔬'` be orientation data,
possibly in different Morse charts, and `S` a twisting chain system with integral coefficients on
the trajectory spaces which represents classes `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); ℤ)` that are fundamental classes relative to the
boundary, and whose `0`-chains are the signed counts of the rigid trajectories for `𝔬`, as the
chain systems of `exists_isRepresenting_of_morseOrientation` are. Then some twisting chain system
`S'` has the same properties for `𝔬'`, and for every DG local system `𝓕` the DG Morse complexes of
`S` and `S'` are isomorphic. The system `S'` is the gauge transformation of `S` by the signs `-1`
on the reversal set of `𝔬` and `𝔬'` (`TauCeti.MorseOrientation.reversalSet`) and `1` elsewhere,
and the isomorphism is `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexIsoOfGauge`. -/
theorem exists_isRepresenting_and_nonempty_dgMorseComplex_iso
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] {𝔬' : MorseOrientation f X}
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
  let u : criticalPoints 𝓘(ℝ, E) f → ℤˣ := fun p ↦ if p ∈ 𝔬.reversalSet 𝔬' then -1 else 1
  refine ⟨_, fun x y hyx ↦ ?_, S.gauge u, hS.gauge u, fun x y hxy w ↦ ?_,
    fun hθ 𝓕 ↦ ⟨hX.dgMorseComplexIsoOfGauge hf hdense hθ hc S u 𝓕⟩⟩
  · exact (isFundamentalClassRel_smul_iff ((Units.isUnit _).mul (Units.isUnit _)) _).2
      (hμ x y hyx)
  · exact h.zeroEquiv_gauge_chain_eq_trajectorySign_reversalSet hf hc hdense 𝔬 𝔬' hxy
      (hsign x y hxy) w

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
