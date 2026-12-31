/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration.Pullback

/-!
# DG Morse homology, the constant loops and the double loop space

Let `f` be a Morse function on a compact boundaryless manifold `M` whose DG Morse complex has
coefficients in DG local systems on a path-connected space `(Y, y₀)`, through a map `θ : M → Y`
sending every critical point to `y₀`; for a connected `M`, one takes `Y = M` and `θ` homotopic to
the identity. Let `i : Y → 𝓛₀Y` be the inclusion of the constant loops into the contractible free
loops (`TauCeti.constContractibleLoop`), `⋆` the constant loop at `y₀`, and `𝓕 = C_*(Ω𝓛₀Y)` the DG
local system on `𝓛₀Y` of the inclusion of `⋆`. This file computes the DG Morse homology of `M` with
coefficients in `i^* 𝓕` and the kernel of the direct map of the constant loops

`i_* : H_*(M; i^* 𝓕) → H_*(𝓛₀Y; 𝓕)`.

* The homotopy pullback of `i` and `⋆` is homotopy equivalent to the double loop space `Ω²Y`, so the
  fibration theorem with pulled-back coefficients
  (`TauCeti.IsAdaptedPseudoGradient.dgMorsePullbackFibrationHomologyIso`) gives
  `H_*(M; i^* 𝓕) ≅ H_*(Ω²Y)`.
* The homology `H_*(𝓛₀Y; 𝓕)` is that of a point, and `i_*` is the map induced by `Ω²Y → pt`. So its
  kernel is the reduced homology of `Ω²Y`. In degree zero it is free on the nontrivial elements of
  `π₂(Y, y₀)`, and over `ℤ` the first nontrivial homotopy group `π_{n+3}(Y, y₀)` above `π₂` is the
  kernel in degree `n + 1`, if `π₂(Y, y₀)` is trivial.

Barraud, Damian, Humilière and Oancea compute this kernel in the proof of their Proposition 5.11.
It is the source of the classes which they use to find closed characteristics on hypersurfaces of
cotangent bundles.

The space `𝓛₀Y` is not a manifold, so its homology with DG coefficients is computed by a Brown model
`N'` (`TauCeti.BrownModel`; one exists by `TauCeti.nonempty_brownModel`), and `i_*` is the direct
map `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexRowFiniteDirectHom` along a continuation cocycle
`ψ` lifting `i` up to a homotopy. The Barraud–Cornea cocycle of `f` must be the cocycle of a Brown
model `N` of `Y`. For a Morse function on a closed connected manifold, over every commutative ring,
such as `ℤ`, all of this data exists
(`TauCeti.IsMorse.exists_dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso`). Over `ℤ` this
gives Proposition 5.11 for the DG Morse homology of the manifold, in the namespace `TauCeti.IsMorse`
(`exists_zsmul_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso`: `H_n(M; i^* 𝓕) ≅ H_n(Ω²Y)`.
* `dgMorseConstContractibleLoopPullbackSingularHomologyIso`: `H_n(M; i^* 𝓕) ≅ H_n(P_{⋆→Y} 𝓛₀Y)`
  in singular homology, for the space `P_{⋆→Y} 𝓛₀Y` of Moore paths from `⋆` to a constant loop.
* `kernelHomologyMapDGMorseConstContractibleLoopIso`: `ker i_* ≅ H~_n(Ω²Y)`.
* `kernelHomologyMapDGMorseConstContractibleLoopZeroLinearEquiv`: in degree zero,
  `ker i_* ≃ₗ[R] ({a : π₂(Y, y₀) // a ≠ 1} →₀ R)`.
* `kernelHomologyMapDGMorseConstContractibleLoopAddEquiv`: over `ℤ`, `ker i_* ≃+ π_{n+3}(Y, y₀)` in
  degree `n + 1` if `π_{j+2}(Y, y₀)` vanishes for `j ≤ n`.

## Main results

* `homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop` in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: `i_*` is the map induced by `Ω²Y → pt`.
* `exists_zsmul_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop` in the
  namespace `TauCeti.IsAdaptedPseudoGradient`: over `ℤ`, the kernel of `i_*` is not killed by an
  integer which the homotopy groups of `Y` detect.
* `exists_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop_zmod_two` in
  the namespace `TauCeti.IsAdaptedPseudoGradient`: over `ℤ/2`, the kernel of `i_*` is nonzero if
  `π₂(Y)` is nontrivial or squaring is not onto some `π_{ℓ+3}(Y)`.
* `TauCeti.IsMorse.exists_dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso`: a Morse
  function on a closed connected manifold has such a DG Morse complex, with `Y = M`.
* `exists_zsmul_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop` in the
  namespace `TauCeti.IsMorse`: over `ℤ`, for a closed connected manifold `M`, the kernel of `i_*` is
  not killed by an integer which the homotopy groups of `M` detect.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and its proof.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 7.2.1 and
  Proposition 13.2.5.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Limits Set
open scoped ContDiff Manifold Topology Topology.Homotopy

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] {θ : C(M, Y)} {y₀ : Y}
  {K : Type*} {P : Type} {indP : P → ℤ} [Fintype (criticalPoints 𝓘(ℝ, E) f)]

section ConstantLoop

variable {ι : Type*} (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type} [CommRing R]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  {N : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ, E) f)
    fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)}
  (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)

/-- **DG Morse homology with coefficients pulled back along the constant loops is the homology of
the double loop space.** Let `N` be a Brown model of a path-connected space `Y` whose cocycle is the
Barraud–Cornea cocycle of the chain system `S`, `⋆` the constant loop at `y₀` in the contractible
free loops `𝓛₀Y`, `𝓕 = C_*(Ω𝓛₀Y)` the DG local system of the inclusion of `⋆` into `𝓛₀Y`, and
`i : Y → 𝓛₀Y` the constant loops. The DG Morse homology in degree `-n` with coefficients in `i^* 𝓕`
is the cubical singular homology `H_n(Ω²Y)` of `Ω²Y = Ω (Ω Y y₀) (Path.refl y₀)`. It is the homology
of the homotopy pullback of `i` and `⋆`
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePullbackFibrationHomologyIso`), which is the space
`P_{⋆→Y} 𝓛₀Y` of Moore paths in `𝓛₀Y` from `⋆` to a constant loop, homotopy equivalent to `Ω²Y`. -/
def dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso (n : ℕ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop y₀))
            (constContractibleLoop y₀)))).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of (Ω (Ω Y y₀) (Path.refl y₀)))).homology n :=
  hX.dgMorsePullbackFibrationHomologyIso hf hdense hθ hc hN constContractibleLoop rfl _ n ≪≫
    (ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv R
      ((constContractibleLoopPullbackHomeomorph Y y₀).toHomotopyEquiv.trans
        (basedConstContractibleMoorePathsHomotopyEquiv Y y₀))).toHomologyIso n

/-- The isomorphism onto the homology of `Ω²Y` is the fibration isomorphism with coefficients pulled
back along the constant loops, followed by the map induced by the homeomorphism of the homotopy
pullback with `P_{⋆→Y} 𝓛₀Y` and the homotopy equivalence `P_{⋆→Y} 𝓛₀Y ≃ Ω²Y`. -/
theorem dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso_hom (n : ℕ) :
    (hX.dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso hf hdense hθ hc hN n).hom =
      (hX.dgMorsePullbackFibrationHomologyIso hf hdense hθ hc hN constContractibleLoop rfl
          (ContinuousMap.const Unit (constContractibleLoop y₀)) n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          ((constContractibleLoopPullbackHomeomorph Y y₀).toHomotopyEquiv.trans
            (basedConstContractibleMoorePathsHomotopyEquiv Y y₀)).toFun)) n := by
  rw [dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso, Iso.trans_hom,
    HomotopyEquiv.toHomologyIso_hom,
    ContinuousMap.HomotopyEquiv.normalizedCubicalChainComplexHomotopyEquiv_hom]

/-- **DG Morse homology with coefficients pulled back along the constant loops, as singular
homology.** In the setting of `dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso`, the DG
Morse homology in degree `-n` with coefficients in `i^* 𝓕` is the singular homology
`H_n(P_{⋆→Y} 𝓛₀Y; R)` of the space of Moore paths in `𝓛₀Y` from `⋆` to a constant loop. -/
def dgMorseConstContractibleLoopPullbackSingularHomologyIso (n : ℕ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop y₀))
            (constContractibleLoop y₀)))).homology (-n) ≅
      ((singularChains R).obj (TopCat.of (BasedConstContractibleMoorePaths Y y₀))).homology n :=
  (homologyFunctor (ModuleCat R) _ (-(n : ℤ))).mapIso
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite
        ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop y₀))
            (constContractibleLoop y₀))).isDGRightModule) ≪≫
    (N.copy _ hN).constContractibleLoopPullbackSingularHomologyIso Y y₀ n

/-- The inverse of the isomorphism onto the singular homology of `P_{⋆→Y} 𝓛₀Y` is that of the Brown
model followed by the identification of the row-finite twisted complex with the DG Morse complex. -/
theorem dgMorseConstContractibleLoopPullbackSingularHomologyIso_inv (n : ℕ) :
    (hX.dgMorseConstContractibleLoopPullbackSingularHomologyIso hf hdense hθ hc hN n).inv =
      ((N.copy _ hN).constContractibleLoopPullbackSingularHomologyIso Y y₀ n).inv ≫
        homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc
          S).twistedCochainComplexIsoToRowFinite
            ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
              (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop y₀))
                (constContractibleLoop y₀))).isDGRightModule).inv (-n) :=
  (rfl)

/-- The isomorphism onto the singular homology of `P_{⋆→Y} 𝓛₀Y` is the fibration isomorphism with
coefficients pulled back along the constant loops, followed by the map induced by the homeomorphism
of the homotopy pullback with `P_{⋆→Y} 𝓛₀Y` and the comparison from cubical to singular chains. -/
theorem dgMorseConstContractibleLoopPullbackSingularHomologyIso_hom (n : ℕ) :
    (hX.dgMorseConstContractibleLoopPullbackSingularHomologyIso hf hdense hθ hc hN n).hom =
      (hX.dgMorsePullbackFibrationHomologyIso hf hdense hθ hc hN constContractibleLoop rfl
          (ContinuousMap.const Unit (constContractibleLoop y₀)) n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          (constContractibleLoopPullbackHomeomorph Y y₀).toContinuousMap)) n ≫
        homologyMap ((cubicalToSingular R).app
          (TopCat.of (BasedConstContractibleMoorePaths Y y₀))) n := by
  rw [dgMorsePullbackFibrationHomologyIso_hom]
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseComplex`, so the
  -- formula for the copy of the Brown model is pasted as a term.
  refine (whisker_eq _ ?_).trans (Category.assoc _ _ _).symm
  rw [BrownModel.constContractibleLoopPullbackSingularHomologyIso_hom,
    BrownModel.constContractibleLoopPullbackHomologyIso_hom, Category.assoc]
  rfl

section DirectMap

variable (N' : BrownModel (contractibleLoops Y) (constContractibleLoop y₀) K R P indP)
  (ψ : RowFiniteContinuationCocycle
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
      (loopChainMap R constContractibleLoop rfl)) N'.cocycle)
  {k : criticalPoints 𝓘(ℝ, E) f →
    cubicalChainModule (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K R}
  (hk_mem : ∀ x : criticalPoints 𝓘(ℝ, E) f, k x ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K R
      (-(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1))
  (hk : ∀ x : criticalPoints 𝓘(ℝ, E) f, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K R (k x) +
      rowFiniteSignedMap (R := R)
        (A := loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) R)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Y) (constContractibleLoop y₀)) R) k
        (((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
          (loopChainMap R constContractibleLoop rfl)).m x) =
    cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
        (N.comparison x) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) R) N'.comparison
        (ψ.ν x))

include hN hk_mem hk

/-- **The direct map of the constant loops is the map from the double loop space to a point.** Let
`ψ` lift the constant loops `i : Y → 𝓛₀Y`, up to a homotopy `k`, to a continuation cocycle from the
Barraud–Cornea cocycle, the cocycle of a Brown model `N` of `Y`, to that of a Brown model `N'` of
`𝓛₀Y` at `⋆`. Under the isomorphisms `H(M; i^* 𝓕) ≅ H_n(Ω²Y)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso`) and
`H(𝓛₀Y; 𝓕) ≅ H_n(pt)` (`TauCeti.BrownModel.fibrationHomologyIso`), the direct map `i_*` along `ψ`,
with coefficients in `𝓕 = C_*(Ω𝓛₀Y)`, is the map induced by `Ω²Y → pt`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop (n : ℕ) :
    homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ constContractibleLoop rfl ψ
          (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop y₀))
            (constContractibleLoop y₀))) (-n) ≫
        (N'.fibrationHomologyIso (ContinuousMap.const Unit (constContractibleLoop y₀)) n).hom =
      (hX.dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso hf hdense hθ hc hN n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (ContinuousMap.const (Ω (Ω Y y₀) (Path.refl y₀)) ()))) n := by
  rw [homologyMap_dgMorseComplexRowFiniteDirectHom_fibrationHomologyIso_hom hX hf hdense hθ hc hN N'
      ψ hk_mem hk, dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso_hom, Category.assoc,
    ← homologyMap_comp, ← CategoryTheory.Functor.map_comp]
  -- The two sides differ only in their map to `Unit`, and any two such maps are equal.
  exact congrArg (fun g ↦ _ ≫ homologyMap ((normalizedCubicalChainComplex R).map g) n)
    (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))

/-- **The kernel of the direct map of the constant loops is the reduced homology of the double loop
space** (Barraud–Damian–Humilière–Oancea, in the proof of their Proposition 5.11). In the setting of
`homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop`, the kernel of
`i_* : H(M; i^* 𝓕) → H(𝓛₀Y; 𝓕)` in degree `-n`, computed by the DG Morse complex of `M`, is the
reduced singular homology `H~_n(Ω²Y; R)`. -/
def kernelHomologyMapDGMorseConstContractibleLoopIso (n : ℕ) :
    kernel (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ constContractibleLoop
        rfl ψ (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop y₀))
          (constContractibleLoop y₀))) (-n)) ≅
      (reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj
        (TopCat.of (Ω (Ω Y y₀) (Path.refl y₀))) :=
  hX.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso hf hc hdense hθ constContractibleLoop rfl
      ψ _ _ ≪≫
    (N.copy _ hN).kernelHomologyMapDirectMapConstContractibleLoopIso Y y₀ N' ψ hk_mem hk n

/-- Under `kernelHomologyMapDGMorseConstContractibleLoopIso`, the inclusion of the kernel of `i_*`
is the map induced on reduced homology by the homotopy inverse `Ω²Y → P_{⋆→Y} 𝓛₀Y`, followed by the
inclusion of reduced homology and the inverse of
`dgMorseConstContractibleLoopPullbackSingularHomologyIso`. -/
@[reassoc]
theorem kernelHomologyMapDGMorseConstContractibleLoopIso_inv_ι (n : ℕ) :
    (hX.kernelHomologyMapDGMorseConstContractibleLoopIso hf hdense hθ hc hN N' ψ hk_mem hk n).inv ≫
        kernel.ι _ =
      (reducedSingularHomologyFunctor (ModuleCat.of R R) n).map
          (TopCat.ofHom (basedConstContractibleMoorePathsHomotopyEquiv Y y₀).invFun) ≫
        (reducedSingularHomologyι (ModuleCat.of R R) n).app
          (TopCat.of (BasedConstContractibleMoorePaths Y y₀)) ≫
        (hX.dgMorseConstContractibleLoopPullbackSingularHomologyIso hf hdense hθ hc hN n).inv := by
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseComplex`, so the two
  -- compatibilities are pasted as terms.
  exact (Category.assoc _ _ _).trans <| (whisker_eq _
    (hX.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso_inv_ι hf hc hdense hθ
      constContractibleLoop rfl ψ _ _)).trans <|
    ((N.copy _ hN).kernelHomologyMapDirectMapConstContractibleLoopIso_inv_ι_assoc Y y₀ N' ψ hk_mem
      hk n _)

/-- **The kernel of `i_*` in degree zero is free on the nontrivial elements of `π₂(Y, y₀)`.** In the
setting of `homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop`, the kernel in
degree `0` is the reduced homology `H~₀(Ω²Y; R)`, the kernel of the augmentation
`R[π₂(Y, y₀)] → R`, and has the basis `[γ] - [1]` indexed by the nontrivial `γ ∈ π₂(Y, y₀)`. -/
def kernelHomologyMapDGMorseConstContractibleLoopZeroLinearEquiv :
    ↑(kernel (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ
        constContractibleLoop rfl ψ (fibrationLocalSystem R
          (ContinuousMap.const Unit (constContractibleLoop y₀)) (constContractibleLoop y₀))) 0))
      ≃ₗ[R] ({a : π_ 2 Y y₀ // a ≠ 1} →₀ R) :=
  (hX.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso hf hc hdense hθ constContractibleLoop rfl
      ψ _ 0).toLinearEquiv.trans
    ((N.copy _ hN).kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv Y y₀ N' ψ hk_mem
      hk)

/-- The class of the kernel of `i_*` in degree zero given by the value `r` at the class of a
nontrivial double loop `γ` is, read in `H₀(Ω²Y; R)` through
`kernelHomologyMapDGMorseConstContractibleLoopIso`, the image of `r` under the difference
`[γ] - [1]` of the classes of the points `γ` and `1`, that is `r • ([γ] - [1])`. -/
theorem kernelHomologyMapDGMorseConstContractibleLoopZeroLinearEquiv_symm_single
    (γ : Ω (Ω Y y₀) (Path.refl y₀)) (h : zerothHomotopyDoubleLoopSpaceEquiv y₀ (.mk γ) ≠ 1)
    (r : R) :
    (reducedSingularHomologyι (ModuleCat.of R R) 0).app (TopCat.of (Ω (Ω Y y₀) (Path.refl y₀)))
        ((hX.kernelHomologyMapDGMorseConstContractibleLoopIso hf hdense hθ hc hN N' ψ hk_mem hk
          0).hom ((hX.kernelHomologyMapDGMorseConstContractibleLoopZeroLinearEquiv hf hdense hθ hc
            hN N' ψ hk_mem hk).symm (Finsupp.single ⟨_, h⟩ r))) =
      (singularHomology₀Section (ModuleCat.of R R) (X := TopCat.of (Ω (Ω Y y₀) (Path.refl y₀))) γ -
        singularHomology₀Section (ModuleCat.of R R) (X := TopCat.of (Ω (Ω Y y₀) (Path.refl y₀)))
          (Path.refl (Path.refl y₀))).hom r := by
  rw [← (N.copy _ hN).kernelHomologyMapDirectMapConstContractibleLoopZeroLinearEquiv_symm_single Y
    y₀ N' ψ hk_mem hk γ h r]
  -- Both sides start from the same class of the kernel of the direct map of `ψ`, on the left
  -- carried to the kernel of `i_*` and back.
  exact congrArg _ (congrArg _ (Iso.inv_hom_id_apply
    (hX.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso hf hc hdense hθ constContractibleLoop
      rfl ψ _ 0) _))

/-- **The direct map of the constant loops vanishes in negative cohomological degrees.** In the
setting of `homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop`, the homology
`H(𝓛₀Y; 𝓕)` is that of a point, so `i_*` is zero in degree `-(n + 1)` and its kernel there is all of
`H(M; i^* 𝓕)`. -/
theorem homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop_succ_eq_zero (n : ℕ) :
    homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ constContractibleLoop rfl ψ
        (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop y₀))
          (constContractibleLoop y₀))) (-(n + 1 : ℕ)) = 0 := by
  rw [homologyMap_dgMorseComplexRowFiniteDirectHom]
  -- The DG Morse complex is the twisted complex of the copy of `N` only up to unfolding
  -- `dgMorseComplex` and `BrownModel.copy`, so the vanishing for Brown models is pasted as a term.
  exact (whisker_eq _ ((N.copy _ hN).homologyMap_directMap_constContractibleLoop_succ_eq_zero Y y₀
    N' ψ hk_mem hk n)).trans comp_zero

end DirectMap

end ConstantLoop

/-! ### Integral coefficients -/

section Integral

variable {ι : Type*} (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) ℤ}
  {N : BrownModel Y y₀ K ℤ (criticalPoints 𝓘(ℝ, E) f)
    fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)}
  (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
  (N' : BrownModel (contractibleLoops Y) (constContractibleLoop y₀) K ℤ P indP)
  (ψ : RowFiniteContinuationCocycle
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
      (loopChainMap ℤ constContractibleLoop rfl)) N'.cocycle)
  {k : criticalPoints 𝓘(ℝ, E) f →
    cubicalChainModule (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K ℤ}
  (hk_mem : ∀ x : criticalPoints 𝓘(ℝ, E) f, k x ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K ℤ
      (-(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1))
  (hk : ∀ x : criticalPoints 𝓘(ℝ, E) f, cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K ℤ (k x) +
      rowFiniteSignedMap (R := ℤ)
        (A := loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) ℤ)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Y) (constContractibleLoop y₀)) ℤ) k
        (((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
          (loopChainMap ℤ constContractibleLoop rfl)).m x) =
    cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
        (N.comparison x) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) ℤ) N'.comparison
        (ψ.ν x))

include hN hk_mem hk

/-- **The kernel of `i_*` over `ℤ` below the first nontrivial higher homotopy group.** In the
setting of `homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop` with integral
coefficients, if `π_{j+2}(Y, y₀)` vanishes for `j ≤ n`, then the kernel of `i_*` in degree
`-(n + 1)` is isomorphic to `π_{n+3}(Y, y₀)`. -/
def kernelHomologyMapDGMorseConstContractibleLoopAddEquiv (n : ℕ)
    (hY : ∀ j ≤ n, Subsingleton (π_ (j + 2) Y y₀)) :
    Additive (π_ (n + 3) Y y₀) ≃+ ↑(kernel (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc
      hdense hθ constContractibleLoop rfl ψ (fibrationLocalSystem ℤ
        (ContinuousMap.const Unit (constContractibleLoop y₀)) (constContractibleLoop y₀)))
          (-(n + 1 : ℕ))) : ModuleCat.{0} ℤ) :=
  (BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv (M := N.copy _ hN) ψ hk_mem
      hk n hY).trans
    (hX.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso hf hc hdense hθ constContractibleLoop
      rfl ψ _ _).symm.toLinearEquiv.toAddEquiv

/-- `kernelHomologyMapDGMorseConstContractibleLoopAddEquiv`, followed by the inclusion of the kernel
of `i_*`, is the Hurewicz isomorphism `TauCeti.basedConstContractibleMoorePathsHomologyAddEquiv` of
the path space `P_{⋆→Y} 𝓛₀Y`, followed by the inverse of
`dgMorseConstContractibleLoopPullbackSingularHomologyIso`. -/
theorem kernel_ι_kernelHomologyMapDGMorseConstContractibleLoopAddEquiv_apply (n : ℕ)
    (hY : ∀ j ≤ n, Subsingleton (π_ (j + 2) Y y₀)) (a : Additive (π_ (n + 3) Y y₀)) :
    kernel.ι (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ
        constContractibleLoop rfl ψ (fibrationLocalSystem ℤ
          (ContinuousMap.const Unit (constContractibleLoop y₀)) (constContractibleLoop y₀)))
            (-(n + 1 : ℕ)))
        (hX.kernelHomologyMapDGMorseConstContractibleLoopAddEquiv hf hdense hθ hc hN N' ψ hk_mem
          hk n hY a) =
      (hX.dgMorseConstContractibleLoopPullbackSingularHomologyIso hf hdense hθ hc hN (n + 1)).inv
        (basedConstContractibleMoorePathsHomologyAddEquiv y₀ n hY a) := by
  rw [dgMorseConstContractibleLoopPullbackSingularHomologyIso_inv]
  -- The DG Morse complex is the twisted complex of the copy of `N` only up to unfolding
  -- `dgMorseComplex` and `BrownModel.copy`, so the compatibility of the kernels and the formula for
  -- Brown models are pasted as terms.
  refine (ConcreteCategory.congr_hom
    (hX.kernelHomologyMapDGMorseComplexRowFiniteDirectHomIso_inv_ι hf hc hdense hθ
      constContractibleLoop rfl ψ _ _) _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans
    (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
  apply congrArg
  exact BrownModel.kernel_ι_kernelHomologyMapDirectMapConstContractibleLoopAddEquiv_apply
    (M := N.copy _ hN) ψ hk_mem hk n hY a

/-- **Proposition 5.11 of Barraud–Damian–Humilière–Oancea for DG Morse homology.** In the setting of
`homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop` with integral coefficients, if
the homotopy groups of `Y` at `y₀` detect the integer `d` (`TauCeti.HomotopyGroupsDetectDegree`),
then the kernel of `i_* : H(M; i^* 𝓕) → H(𝓛₀Y; 𝓕)` is not killed by `d`: in some degree `-n` it has
an element `z` with `d • z ≠ 0`. -/
theorem exists_zsmul_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop
    {d : ℤ} (hY : HomotopyGroupsDetectDegree Y y₀ d) :
    ∃ n : ℕ, ∃ z, (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ
        constContractibleLoop rfl ψ (fibrationLocalSystem ℤ
          (ContinuousMap.const Unit (constContractibleLoop y₀)) (constContractibleLoop y₀)))
        (-(n : ℤ))).hom z = 0 ∧ d • z ≠ 0 := by
  obtain ⟨n, z, hz, hdz⟩ :=
    BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop Y y₀ hY (N.copy _ hN)
      N' ψ hk_mem hk
  obtain ⟨z', hz', hdz'⟩ :=
    hX.exists_homologyMap_dgMorseComplexRowFiniteDirectHom_eq_zero_and_smul_ne_zero hf hc hdense hθ
      _ _ ψ _ d _ ⟨z, hz, fun h0 ↦ hdz ((int_smul_eq_zsmul _ _ _).symm.trans h0)⟩
  exact ⟨n, z', hz', fun h0 ↦ hdz' ((int_smul_eq_zsmul _ _ _).trans h0)⟩

end Integral

/-! ### Mod 2 coefficients -/

/-- **The constant loops kill a nonzero class** of DG Morse homology, over `ℤ/2`. In the setting of
`homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop` with coefficients in `ℤ/2`, if
`π₂(Y, y₀)` is nontrivial or squaring is not onto some `π_{ℓ+3}(Y, y₀)`, then the kernel of
`i_* : H(M; i^* 𝓕) → H(𝓛₀Y; 𝓕)` is nonzero in some degree `-n`. -/
theorem exists_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop_zmod_two
    {ι : Type*} (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) (ZMod 2)}
    {N : BrownModel Y y₀ K (ZMod 2) (criticalPoints 𝓘(ℝ, E) f)
      fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)}
    (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
    (N' : BrownModel (contractibleLoops Y) (constContractibleLoop y₀) K (ZMod 2) P indP)
    (ψ : RowFiniteContinuationCocycle
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
        (loopChainMap (ZMod 2) constContractibleLoop rfl)) N'.cocycle)
    {k : criticalPoints 𝓘(ℝ, E) f → cubicalChainModule
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2)}
    (hk_mem : ∀ x : criticalPoints 𝓘(ℝ, E) f, k x ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2)
        (-(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1))
    (hk : ∀ x : criticalPoints 𝓘(ℝ, E) f, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2) (k x) +
        rowFiniteSignedMap (R := ZMod 2)
          (A := loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) (ZMod 2))
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Y) (constContractibleLoop y₀)) (ZMod 2)) k
          (((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
            (loopChainMap (ZMod 2) constContractibleLoop rfl)).m x) =
      cubicalChainModuleLinearMap (ZMod 2) (MoorePathFrom.map constContractibleLoop rfl)
          (N.comparison x) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) (ZMod 2))
          N'.comparison (ψ.ν x))
    (hY : Nontrivial (π_ 2 Y y₀) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) Y y₀ ↦ a ^ 2) :
    ∃ n : ℕ, ∃ z, (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ
        constContractibleLoop rfl ψ (fibrationLocalSystem (ZMod 2)
          (ContinuousMap.const Unit (constContractibleLoop y₀)) (constContractibleLoop y₀)))
        (-(n : ℤ))).hom z = 0 ∧ z ≠ 0 := by
  -- `ψ` starts at the cocycle of the copy of `N`, which reduces to the Barraud–Cornea cocycle.
  obtain ⟨n, z, hz, hz₀⟩ :=
    BrownModel.exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two Y y₀ hY
      (N.copy _ hN) N' ψ hk_mem hk
  obtain ⟨z', hz', h⟩ :=
    hX.exists_homologyMap_dgMorseComplexRowFiniteDirectHom_eq_zero_and_smul_ne_zero hf hc hdense hθ
      _ _ ψ _ (1 : ZMod 2) _ ⟨z, hz, smul_ne_zero one_ne_zero hz₀⟩
  exact ⟨n, z', hz', (smul_ne_zero_iff.1 h).2⟩

end IsAdaptedPseudoGradient

/-! ### Closed manifolds -/

/-- **The kernel of the constant loops on the DG Morse homology of a closed connected manifold**,
with coefficients in any commutative ring, such as `ℤ`. Let `f` be a Morse function on a closed
connected manifold `M` and `m₀` a point of `M`. Then `f` has a Morse–Smale adapted pseudo-gradient
`X`, levels `c` on which to record its trajectories, a map `θ : M → M` homotopic to the identity
which sends every critical point to `m₀`, and a chain system `S` representing fundamental classes of
the trajectory spaces and extending to the Latour cells, with the following property. For every
Brown model `N'` of the contractible free loops `𝓛₀M` at the constant loop `⋆` at `m₀`, some
continuation cocycle `ψ` lifts the constant loops `i : M → 𝓛₀M` up to a homotopy `k`, and with
coefficients in `𝓕 = C_*(Ω𝓛₀M)`:

* the DG Morse homology `H(M; i^* 𝓕)` in degree `-n` is isomorphic to `H_n(Ω²M)`;
* under this isomorphism and `H(𝓛₀M; 𝓕) ≅ H_n(pt)`, the direct map `i_*` along `ψ` is the map
  induced by `Ω²M → pt`;
* the kernel of `i_*` in degree `-n` is isomorphic to the reduced homology `H~_n(Ω²M; R)`.

Brown models `N'` exist, by `TauCeti.nonempty_brownModel`. The manifold is connected through the
instance `PathConnectedSpace M`, on which the Brown models of the statement depend. -/
theorem IsMorse.exists_dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] [PathConnectedSpace M] {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
    (m₀ : M) [Fintype (criticalPoints 𝓘(ℝ, E) f)] (K : Type*) (R : Type) [CommRing R] :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X) (ι : Type)
      (_ : Countable ι) (c : ι → ℝ) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
      (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
      (θ : C(M, M)) (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = m₀)
      (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R),
      hX.IsMorseSmale ∧ (ContinuousMap.id M).Homotopic θ ∧ hX.RepresentsFundamentalClasses hc S ∧
      hX.ExtendsToLatourCells hc S ∧
      ∀ (P : Type) (indP : P → ℤ)
        (N' : BrownModel (contractibleLoops M) (constContractibleLoop m₀) K R P indP),
        ∃ (N : BrownModel M m₀ K R (criticalPoints 𝓘(ℝ, E) f)
            fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
          (ψ : RowFiniteContinuationCocycle
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
              (loopChainMap R constContractibleLoop rfl)) N'.cocycle)
          (k : criticalPoints 𝓘(ℝ, E) f → cubicalChainModule
            (MoorePathFrom (contractibleLoops M) (constContractibleLoop m₀)) K R)
          (Ψ : ∀ n : ℕ, (hX.dgMorseComplex hf hdense hθ hc S
              ((DGLocalSystem.pullback R constContractibleLoop rfl).obj
                (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop m₀))
                  (constContractibleLoop m₀)))).homology (-n) ≅
            ((normalizedCubicalChainComplex R).obj
              (TopCat.of (Ω (Ω M m₀) (Path.refl m₀)))).homology n),
          (∀ x : criticalPoints 𝓘(ℝ, E) f, k x ∈ cubicalChainModuleGrading
            (MoorePathFrom (contractibleLoops M) (constContractibleLoop m₀)) K R
              (-(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1)) ∧
          (∀ x : criticalPoints 𝓘(ℝ, E) f, cubicalChainModuleDifferential
              (MoorePathFrom (contractibleLoops M) (constContractibleLoop m₀)) K R (k x) +
              rowFiniteSignedMap (R := R)
                (A := loopChainAlgebra (contractibleLoops M) (constContractibleLoop m₀) R)
                (𝒜 := cubicalChainGrading
                  (MooreLoopSpace (contractibleLoops M) (constContractibleLoop m₀)) R) k
                (((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
                  (loopChainMap R constContractibleLoop rfl)).m x) =
            cubicalChainModuleLinearMap R (MoorePathFrom.map constContractibleLoop rfl)
                (N.comparison x) -
              Finsupp.linearCombination
                (loopChainAlgebra (contractibleLoops M) (constContractibleLoop m₀) R)
                N'.comparison (ψ.ν x)) ∧ ∀ n : ℕ,
            homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ constContractibleLoop
                rfl ψ (fibrationLocalSystem R (ContinuousMap.const Unit (constContractibleLoop m₀))
                  (constContractibleLoop m₀))) (-n) ≫
                (N'.fibrationHomologyIso (ContinuousMap.const Unit (constContractibleLoop m₀))
                  n).hom =
            (Ψ n).hom ≫ homologyMap ((normalizedCubicalChainComplex R).map
              (TopCat.ofHom (ContinuousMap.const (Ω (Ω M m₀) (Path.refl m₀)) ()))) n ∧
            Nonempty (kernel (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ
                constContractibleLoop rfl ψ (fibrationLocalSystem R
                  (ContinuousMap.const Unit (constContractibleLoop m₀)) (constContractibleLoop m₀)))
                  (-n)) ≅
              (reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj
                (TopCat.of (Ω (Ω M m₀) (Path.refl m₀)))) := by
  obtain ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS, hSΓ⟩ :=
    hf.exists_isMorseSmale_extendsToLatourCells m₀ R
  refine ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS, hSΓ, fun P indP N' ↦ ?_⟩
  obtain ⟨N, hN, ψ, k, hk_mem, hk⟩ :=
    h.exists_brownModel_rowFiniteContinuationCocycle_map_homotopy hf hdense _ hc hSΓ
      (.of_homotopic .id hθ) constContractibleLoop rfl N'
  exact ⟨N, hN, ψ, k,
    hX.dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso hf hdense _ hc hN, hk_mem, hk,
    fun n ↦
      ⟨hX.homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop hf hdense _ hc hN N'
        ψ hk_mem hk n,
      ⟨hX.kernelHomologyMapDGMorseConstContractibleLoopIso hf hdense _ hc hN N' ψ hk_mem hk n⟩⟩⟩

/-- **Proposition 5.11 of Barraud–Damian–Humilière–Oancea over a closed connected manifold.** Let
`f` be a Morse function on a closed connected manifold `M` and `m₀` a point of `M`. Then `f` has a
Morse–Smale adapted pseudo-gradient `X`, levels `c` on which to record its trajectories, a map
`θ : M → M` homotopic to the identity which sends every critical point to `m₀`, and an integral
chain system `S` representing fundamental classes of the trajectory spaces and extending to the
Latour cells, with the following property. For every Brown model `N'` over `ℤ` of the contractible
free loops `𝓛₀M` at the constant loop `⋆` at `m₀`, some continuation cocycle `ψ` lifts the constant
loops `i : M → 𝓛₀M` up to a homotopy `k`, and for `𝓕 = C_*(Ω𝓛₀M)` and every integer `d` which the
homotopy groups of `M` at `m₀` detect (`TauCeti.HomotopyGroupsDetectDegree`), the kernel of the
direct map `i_* : H(M; i^* 𝓕) → H(𝓛₀M; 𝓕)` along `ψ` is not killed by `d`: in some degree `-n` it
has an element `z` with `d • z ≠ 0`. -/
theorem
    IsMorse.exists_zsmul_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
    (m₀ : M) [Fintype (criticalPoints 𝓘(ℝ, E) f)] (K : Type*) :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X) (ι : Type)
      (_ : Countable ι) (c : ι → ℝ) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
      (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
      (θ : C(M, M)) (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = m₀)
      (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) ℤ),
      hX.IsMorseSmale ∧ (ContinuousMap.id M).Homotopic θ ∧
      hX.RepresentsFundamentalClasses hc S ∧ hX.ExtendsToLatourCells hc S ∧
      ∀ (P : Type) (indP : P → ℤ)
        (N' : BrownModel (contractibleLoops M) (constContractibleLoop m₀) K ℤ P indP),
        ∃ (N : BrownModel M m₀ K ℤ (criticalPoints 𝓘(ℝ, E) f)
            fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (_ : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
          (ψ : RowFiniteContinuationCocycle
            ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
              (loopChainMap ℤ constContractibleLoop rfl)) N'.cocycle)
          (k : criticalPoints 𝓘(ℝ, E) f → cubicalChainModule
            (MoorePathFrom (contractibleLoops M) (constContractibleLoop m₀)) K ℤ),
          (∀ x : criticalPoints 𝓘(ℝ, E) f, k x ∈ cubicalChainModuleGrading
            (MoorePathFrom (contractibleLoops M) (constContractibleLoop m₀)) K ℤ
              (-(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1)) ∧
          (∀ x : criticalPoints 𝓘(ℝ, E) f, cubicalChainModuleDifferential
              (MoorePathFrom (contractibleLoops M) (constContractibleLoop m₀)) K ℤ (k x) +
              rowFiniteSignedMap (R := ℤ)
                (A := loopChainAlgebra (contractibleLoops M) (constContractibleLoop m₀) ℤ)
                (𝒜 := cubicalChainGrading
                  (MooreLoopSpace (contractibleLoops M) (constContractibleLoop m₀)) ℤ) k
                (((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
                  (loopChainMap ℤ constContractibleLoop rfl)).m x) =
            cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
                (N.comparison x) -
              Finsupp.linearCombination
                (loopChainAlgebra (contractibleLoops M) (constContractibleLoop m₀) ℤ)
                N'.comparison (ψ.ν x)) ∧
          ∀ d : ℤ, HomotopyGroupsDetectDegree M m₀ d →
            ∃ n : ℕ, ∃ z, (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ
                constContractibleLoop rfl ψ (fibrationLocalSystem ℤ
                  (ContinuousMap.const Unit (constContractibleLoop m₀))
                    (constContractibleLoop m₀))) (-(n : ℤ))).hom z = 0 ∧ d • z ≠ 0 := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  obtain ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS, hSΓ, H⟩ :=
    hf.exists_dgMorseConstContractibleLoopPullbackDoubleLoopHomologyIso m₀ K ℤ
  refine ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS, hSΓ, fun P indP N' ↦ ?_⟩
  obtain ⟨N, hN, ψ, k, -, hk_mem, hk, -⟩ := H P indP N'
  exact ⟨N, hN, ψ, k, hk_mem, hk, fun d hd ↦
    hX.exists_zsmul_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop hf
      hdense hθm hc hN N' ψ hk_mem hk hd⟩

end TauCeti
