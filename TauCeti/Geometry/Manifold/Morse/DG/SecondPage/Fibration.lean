/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomology
public import TauCeti.Geometry.Manifold.Morse.DG.SecondPage

/-!
# The second page of the DG Morse complex with coefficients in the chains on a fibre

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X` satisfying the Morse–Smale condition, and let `S` be a twisting chain system on
the spaces of broken trajectories that gives each trajectory between critical points of consecutive
index its sign. Its Barraud–Cornea cocycle is evaluated into the chains on the Moore loops of a
space `B` at `y₀`, through a map `θ : M → B` sending every critical point to `y₀`.

For a Hurewicz fibration `p : Z → B`, given by a lifting function `Λ`, the coefficients of the
fibration theorem of Barraud, Damian, Humilière and Oancea are the DG local system
`C_*(F')` of `p` at `y₀` (`TauCeti.fibrationLocalSystem`), the chains on the fibre of its
Moore-path replacement. The second page of the index spectral sequence of the DG Morse complex
with these coefficients is Morse homology with coefficients in the homology of `C_*(F')`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseSpectralSequenceSecondPageXIso`), and this
homology is the homology of the fibre `p⁻¹(y₀)`, with the fundamental group acting by fibre
transport (`TauCeti.fiberLocalSystemCohomologyRepresentationEquiv`). Together they identify the
second page with Morse homology with coefficients in the local system of fibre homology
`b ↦ H_n(p⁻¹(b))` (`TauCeti.fiberLocalSystem`):

`E²_{p,q} ≅ H_p(M; θ^* H_q(F))`

in the homological grading of the source (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystem`).
In Mathlib's numbering the second page is page `3`, and its object at `(a, b)` is `E²_{p,q}` for
`p = b + 1` and `q = n`, where `a + 2 * b + 1 = -n`.

When the fibration is over `M` itself and `θ` is homotopic to the identity, as for the collapse of
a tree through the critical points followed by a homotopy inverse, the pullback disappears:

`E²_{p,q} ≅ H_p(M; H_q(F))`

(`IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystemOfHomotopy`, in the same
namespace).
This is the Morse side of the identification of the second page in the fibration theorem. On the
singular side the second page of the Serre spectral sequence of `p` is the singular homology
`H_p(M; H_q(F))`, whose local system is identified with `TauCeti.fiberLocalSystem` by
`TauCeti.TopCat.serreFiberLocalSystemIsoFiberLocalSystem`; in Tau Ceti this identification of the
second page is made in every row and column for a Serre fibration whose base contains a CW complex
`C` containing the path component of the base point
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`), and for the row `q = 0` over
a relative CW complex (`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`).
The comparison of Morse homology with local coefficients and singular homology with local
coefficients is not made here. When `θ` is a weak homotopy equivalence to a path-connected base, and
for a chain system representing cell-oriented fundamental classes of the trajectory spaces
(`TauCeti.IsAdaptedPseudoGradient.RepresentsCellOrientedFundamentalClasses`), the two spectral
sequences of a Serre fibration are isomorphic from their second pages on (in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystem`: the second page of the index spectral
  sequence of the DG Morse complex with coefficients in `C_*(F')` is Morse homology with
  coefficients in `θ^* H_q(F)`.
* `dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystemOfHomotopy`: the same with coefficients in
  `H_q(F)` itself, for a fibration over `M` and `θ` homotopic to the identity.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and Theorem 7.2.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem 3.39.
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u

namespace TauCeti.IsAdaptedPseudoGradient.IsMorseSmale

/-! ### Fibrations over an arbitrary space -/

section Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {Z B : TopCat.{u}} {p : Z ⟶ B} (Λ : LiftingFunction p.hom) {θ : C(M, B)} {y₀ : B}
  {R : Type u} [CommRing R]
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

include h hS in
/-- **The second page of the DG Morse complex with coefficients in the chains on a fibre.** For a
Hurewicz fibration `p : Z → B` with lifting function `Λ`, the object at `(a, b)` of the second page
(page `3` in Mathlib's numbering) of the index spectral sequence of the DG Morse complex with
coefficients in the DG local system `C_*(F')` of `p` at `y₀` is the Morse homology in degree
`b + 1` with coefficients in the pullback along `θ` of the local system `H_n(p⁻¹(-))` of fibre
homology, where `a + 2 * b + 1 = -n`. In the homological grading of the source, with `p = b + 1`
and `q = n`, this is `E²_{p,q} ≅ H_p(M; θ^* H_q(F))`. -/
noncomputable def dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystem {a b : ℤ} {n : ℕ}
    (hab : a + 2 * b + 1 = -(n : ℤ)) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence
        (fibrationLocalSystem R p.hom y₀).differential
        (fibrationLocalSystem R p.hom y₀).isDGRightModule).page 3).X (a, b) ≅
      (h.twistedMorseComplex hf 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj
        (fiberLocalSystem Λ R n))).homology (-(b + 1)) :=
  dgMorseSpectralSequenceSecondPageXIso hθ (fibrationLocalSystem R p.hom y₀)
    (fiberLocalSystem Λ R n) h hf hdense hc S 𝔬 hS
    (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ y₀ n hab)

include h hS in
/-- The second-page isomorphism with coefficients in the chains on a fibre is
`dgMorseSpectralSequenceSecondPageXIso` for the identification of the fibre homology at `y₀` with
the homology of `C_*(F')`, `TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq`. -/
theorem dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystem_eq {a b : ℤ} {n : ℕ}
    (hab : a + 2 * b + 1 = -(n : ℤ)) :
    dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystem h hf Λ hdense hθ hc S 𝔬 hS hab =
      dgMorseSpectralSequenceSecondPageXIso hθ (fibrationLocalSystem R p.hom y₀)
        (fiberLocalSystem Λ R n) h hf hdense hc S 𝔬 hS
        (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ y₀ n hab) :=
  (rfl)

end Base

/-! ### Fibrations over the manifold, through a map homotopic to the identity -/

section Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {Z : TopCat.{u}} {p : Z ⟶ TopCat.of M} (Λ : LiftingFunction p.hom)
  {θ : C(M, TopCat.of M)} {y₀ : TopCat.of M} {R : Type u} [CommRing R]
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
  (H : θ.Homotopy (ContinuousMap.id M))

include h hS in
/-- **The second page of the fibration theorem on the Morse side.** For a Hurewicz fibration
`p : Z → M` over the manifold itself, with lifting function `Λ`, and a map `θ : M → M` homotopic to
the identity, as the collapse of a tree through the critical points followed by a homotopy inverse
is, the object at `(a, b)` of the second page of the index spectral sequence of the DG Morse complex
with coefficients in the DG local system `C_*(F')` of `p` at `y₀` is the Morse homology of `M` in
degree `b + 1` with coefficients in the local system `H_n(p⁻¹(-))` of fibre homology, where
`a + 2 * b + 1 = -n`. In the homological grading of the source, `E²_{p,q} ≅ H_p(M; H_q(F))`, the
Morse form of the second page `H_p(M; H_q(F))` of the Serre spectral sequence of `p`. -/
noncomputable def dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystemOfHomotopy {a b : ℤ}
    {n : ℕ} (hab : a + 2 * b + 1 = -(n : ℤ)) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence
        (fibrationLocalSystem R p.hom y₀).differential
        (fibrationLocalSystem R p.hom y₀).isDGRightModule).page 3).X (a, b) ≅
      (h.twistedMorseComplex hf 𝔬 (fiberLocalSystem Λ R n)).homology (-(b + 1)) :=
  dgMorseSpectralSequenceSecondPageXIsoOfHomotopy h hf hdense hθ hc S 𝔬 hS H
    (fibrationLocalSystem R p.hom y₀) (fiberLocalSystem Λ R n)
    (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ y₀ n hab)

include h hS in
/-- The second-page isomorphism for a fibration over `M` and `θ` homotopic to the identity is
`dgMorseSpectralSequenceSecondPageXIsoOfHomotopy` for the identification of the fibre homology at
`y₀` with the homology of `C_*(F')`, `TauCeti.fiberLocalSystemCohomologyRepresentationEquivOfEq`. -/
theorem dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystemOfHomotopy_eq {a b : ℤ} {n : ℕ}
    (hab : a + 2 * b + 1 = -(n : ℤ)) :
    dgMorseSpectralSequenceSecondPageXIsoFiberLocalSystemOfHomotopy h hf Λ hdense hθ hc S 𝔬 hS H
        hab =
      dgMorseSpectralSequenceSecondPageXIsoOfHomotopy h hf hdense hθ hc S 𝔬 hS H
        (fibrationLocalSystem R p.hom y₀) (fiberLocalSystem Λ R n)
        (fiberLocalSystemCohomologyRepresentationEquivOfEq R Λ y₀ n hab) :=
  (rfl)

end Homotopy

end TauCeti.IsAdaptedPseudoGradient.IsMorseSmale
