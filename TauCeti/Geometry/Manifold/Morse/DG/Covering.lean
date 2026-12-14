/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Covering
public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.LocalSystem

/-!
# DG Morse homology with coefficients in the fibre chains of a covering

Let `f` be a Morse function on a compact boundaryless connected manifold `M`, with a Morse–Smale
adapted pseudo-gradient, and let `S` be a twisting chain system on its trajectory spaces that gives
each trajectory between critical points of consecutive index its sign. Evaluate its Barraud–Cornea
cocycle into the Moore loops of `M` itself through a map `θ : M → M` homotopic to the identity and
sending every critical point to `y₀`, such as the collapse of a tree through the critical points
followed by a homotopy inverse. For a covering map `p : Z → M`, the coefficients of the fibration
theorem of Barraud, Damian, Humilière and Oancea are the chains `C_*(F')` on the fibre over `y₀` of
the Moore-path replacement of `p` (`TauCeti.fibrationLocalSystem`). This file shows that the DG
Morse homology `H_*(M; C_*(F'))` is the Morse homology of `f` with coefficients in the permutation
local system of `p` (`IsCoveringMap.permutationLocalSystem`), whose fibre over a point is the free
module on the sheets over it
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexCoveringHomologyIso`).

Three identifications are composed.

* Transport along the lifting function of `p` is a quasi-isomorphism from `C_*(F')` onto the chains
  `C_*(F)` on the fibre `F = p⁻¹(y₀)` itself, and so induces a quasi-isomorphism of DG Morse
  complexes
  (`TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom`).
* The chains on the discrete fibre are the DG local system of the permutation local system,
  concentrated in degree zero (`IsCoveringMap.liftingLocalSystemPermutationIso`).
* With coefficients concentrated in degree zero, the DG Morse complex is the Morse complex with
  local coefficients
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalHomotopyIso`).

Classically, the Morse homology with coefficients in the permutation local system of a covering is
the homology of its total space, which is what the fibration theorem predicts for `H_*(M; C_*(F'))`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexCoveringHomologyIso`:
  the DG Morse homology with coefficients in the fibre chains of a covering is the Morse homology
  with coefficients in its permutation local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1, the
  fibration theorem).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {θ : C(M, TopCat.of M)} {y₀ : TopCat.of M} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (H : θ.Homotopy (ContinuousMap.id M)) {Z : TopCat.{u}} {p : Z ⟶ TopCat.of M}
  (hp : IsCoveringMap p)

include hS H in
/-- **DG Morse homology with coefficients in the fibre chains of a covering is Morse homology with
coefficients in its permutation local system.** Under the Morse–Smale condition, let `S` give each
trajectory between critical points of consecutive index its sign, with its Barraud–Cornea cocycle
evaluated through a map `θ : M → M` homotopic to the identity. For a covering map `p : Z → M` of
the connected manifold `M`, the DG Morse homology with coefficients in the chains `C_*(F')` on the
fibre of the Moore-path replacement of `p` is, in every degree, the homology of the Morse complex
with coefficients in the permutation local system of `p`. -/
noncomputable def dgMorseComplexCoveringHomologyIso (n : ℤ) :
    (hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem R p.hom y₀)).homology n ≅
      (h.twistedMorseComplex hf 𝔬 (hp.permutationLocalSystem R)).homology n :=
  haveI := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S
    (hp.isTransitive hp.mooreLiftingFunction)
  isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
      (transportLocalSystemHom (hp.isTransitive hp.mooreLiftingFunction) y₀)) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((hX.dgMorseComplexFunctor hf hdense hθ hc S).mapIso
          (hp.liftingLocalSystemPermutationIso R hp.mooreLiftingFunction y₀) ≪≫
        h.dgMorseComplexClassicalHomotopyIso hf hdense hθ hc S 𝔬 hS H _)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
