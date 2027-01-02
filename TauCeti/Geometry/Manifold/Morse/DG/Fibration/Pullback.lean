/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Pullback
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.RowFinite
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration.Homology

/-!
# DG Morse homology with coefficients pulled back from a fibration

Let `f` be a Morse function on a compact boundaryless manifold `M` whose DG Morse complex has
coefficients in DG local systems on `(Y, y₀)`, through a map `θ : M → Y` sending every critical
point to `y₀`. Let `φ : Y → Y'` be a map with `φ y₀ = y'` and `q : Z → Y'` any map. The chains
`C_*(F'_q)` on the fibre at `y'` of the Moore-path replacement `q' : E'_q → Y'` of `q` are a DG
local system on `(Y', y')` (`TauCeti.fibrationLocalSystem`), and `φ^* C_*(F'_q)` is one on
`(Y, y₀)`. This file computes the DG Morse homology of `M` with coefficients in `φ^* C_*(F'_q)`: it
is the homology of the homotopy pullback of `φ` and `q`,

`H_n(M; φ^* C_*(F'_q)) ≅ H_n(Y ×_{Y'} E'_q)`.

For a continuation cocycle `ψ` lifting `φ` up to a homotopy, it also identifies the direct map
`φ_* : H_n(M; φ^* C_*(F'_q)) → H_n(Y'; C_*(F'_q))` with the map of total spaces
`Y ×_{Y'} E'_q → E'_q → Z`. The space `Y'` need not be a manifold: its homology with DG coefficients
is computed by a Brown model (`TauCeti.BrownModel`), and the direct map is
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexRowFiniteDirectHom`. The contractible free loop space
of a manifold is such a `Y'`.

The hypothesis on `M` is that the Barraud–Cornea cocycle of `f` is the cocycle of a Brown model `N`
of `Y`. Over every commutative ring it holds when the adapted pseudo-gradient is Morse–Smale, `θ` is
a weak homotopy equivalence and the chain system on the trajectory spaces extends to the Latour
cells (`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`), and then a lift `ψ`
of any `φ` to any Brown model of `Y'` exists too.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorsePullbackFibrationHomologyIso`: the isomorphism
  `H_n(M; φ^* C_*(F'_q)) ≅ H_n(Y ×_{Y'} E'_q)`.

## Main results

* `homologyMap_dgMorseComplexRowFiniteDirectHom_fibrationHomologyIso_hom` in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the direct map is the map of total spaces.
* `exists_brownModel_rowFiniteContinuationCocycle_map_homotopy` in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`: the Brown model `N`, the lift `ψ` and its homotopy
  exist for a chain system extending to the Latour cells.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 7.2.1 and
  Proposition 13.2.5.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti

open MooreReplacement

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  {Y' : Type} [TopologicalSpace Y'] {y' : Y'} {K : Type*} {P : Type} {indP : P → ℤ}
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]

section Pullback

variable {ι : Type*} (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  [PathConnectedSpace Y]
  {N : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ, E) f)
    fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)}
  (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
  {Z : Type} [TopologicalSpace Z]

/-- **The fibration isomorphism of DG Morse homology with pulled-back coefficients.** Let `N` be a
Brown model of a path-connected space `Y` whose cocycle is the Barraud–Cornea cocycle of the chain
system `S`, let `φ : Y → Y'` satisfy `φ y₀ = y'`, and let `q : Z → Y'` be any map. The DG Morse
homology in degree `-n` with coefficients in the pullback `φ^* C_*(F'_q)` of the DG local system of
`q` is the cubical singular homology `H_n` of the base change `Y ×_{Y'} E'_q` along `φ` of the
Moore-path replacement `q' : E'_q → Y'` of `q`, the homotopy pullback of `φ` and `q`. -/
def dgMorsePullbackFibrationHomologyIso (φ : C(Y, Y')) (hφ : φ y₀ = y') (q : C(Z, Y')) (n : ℕ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        ((DGLocalSystem.pullback R φ hφ).obj (fibrationLocalSystem R q y'))).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of {x : Y × MooreReplacement q // φ x.1 = endpoint q x.2})).homology n :=
  (homologyFunctor (ModuleCat R) _ (-(n : ℤ))).mapIso
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite
        ((DGLocalSystem.pullback R φ hφ).obj (fibrationLocalSystem R q y')).isDGRightModule) ≪≫
    (N.copy _ hN).pullbackFibrationHomologyIso φ hφ q n

/-- The fibration isomorphism of DG Morse homology with pulled-back coefficients is the
identification of the DG Morse complex with the row-finite twisted complex followed by Brown's
isomorphism with pulled-back coefficients. -/
theorem dgMorsePullbackFibrationHomologyIso_hom (φ : C(Y, Y')) (hφ : φ y₀ = y') (q : C(Z, Y'))
    (n : ℕ) :
    (hX.dgMorsePullbackFibrationHomologyIso hf hdense hθ hc hN φ hφ q n).hom =
      homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc
          S).twistedCochainComplexIsoToRowFinite
            ((DGLocalSystem.pullback R φ hφ).obj (fibrationLocalSystem R q y')).isDGRightModule).hom
          (-n) ≫
        ((N.copy _ hN).pullbackFibrationHomologyIso φ hφ q n).hom :=
  (rfl)

/-- **The direct map out of a DG Morse complex is a map of total spaces.** Let `N` be a Brown model
of a path-connected space `Y` whose cocycle is the Barraud–Cornea cocycle of the chain system `S`,
`φ : Y → Y'` a map to a path-connected space with `φ y₀ = y'`, `N'` a Brown model of `Y'` at `y'`,
and `ψ` a continuation cocycle lifting `φ` up to a homotopy `k`, as given by
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. Under the isomorphisms
`H(M; φ^* C_*(F'_q)) ≅ H_n(Y ×_{Y'} E'_q)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePullbackFibrationHomologyIso`) and
`H(Y'; C_*(F'_q)) ≅ H_n(Z)` (`TauCeti.BrownModel.fibrationHomologyIso`), the direct map along `ψ` is
the map induced by `Y ×_{Y'} E'_q → E'_q → Z`, `(y, (z, γ)) ↦ z`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexRowFiniteDirectHom_fibrationHomologyIso_hom
    [PathConnectedSpace Y'] {φ : C(Y, Y')} {hφ : φ y₀ = y'} (N' : BrownModel Y' y' K R P indP)
    (ψ : RowFiniteContinuationCocycle
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map (loopChainMap R φ hφ))
      N'.cocycle)
    {k : criticalPoints 𝓘(ℝ, E) f → cubicalChainModule (MoorePathFrom Y' y') K R}
    (hk_mem : ∀ x : criticalPoints 𝓘(ℝ, E) f, k x ∈ cubicalChainModuleGrading
      (MoorePathFrom Y' y') K R (-(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1))
    (hk : ∀ x : criticalPoints 𝓘(ℝ, E) f, cubicalChainModuleDifferential
        (MoorePathFrom Y' y') K R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra Y' y' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y' y') R) k
          (((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
            (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (N.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra Y' y' R) N'.comparison
          (ψ.ν x))
    (q : C(Z, Y')) (n : ℕ) :
    homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ φ hφ ψ
          (fibrationLocalSystem R q y')) (-n) ≫ (N'.fibrationHomologyIso q n).hom =
      (hX.dgMorsePullbackFibrationHomologyIso hf hdense hθ hc hN φ hφ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ((proj q).comp
          (TopCat.pullbackSnd (TopCat.ofHom φ) (TopCat.ofHom (endpoint q))).hom))) n := by
  rw [homologyMap_dgMorseComplexRowFiniteDirectHom, dgMorsePullbackFibrationHomologyIso_hom]
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseComplex`, so the
  -- square of the Brown models is pasted as a term.
  exact (Category.assoc _ _ _).trans <| (whisker_eq _
    (BrownModel.homologyMap_directMap_fibrationHomologyIso_hom (N.copy _ hN) N' ψ hk_mem hk
      q n)).trans (Category.assoc _ _ _).symm

end Pullback

namespace IsMorseSmale

universe u

/-- **Lifts of maps out of a DG Morse complex exist**, over every commutative ring. Let `θ : M → Y`
be a weak homotopy equivalence sending the critical points of the Morse function `f` to `y₀`, and
`S` a chain system on the trajectory spaces extending to the Latour cells. For every map
`φ : Y → Y'` with `φ y₀ = y'` and every Brown model `N'` of `Y'` at `y'`, the Barraud–Cornea cocycle
of `S` is the cocycle of a Brown model `N` of `Y`, and some continuation cocycle `ψ` from its image
under `C_*(Ωφ)` to the cocycle of `N'` lifts `φ` up to a homotopy `k`. These are the data of
`homologyMap_dgMorseComplexRowFiniteDirectHom_fibrationHomologyIso_hom`. -/
theorem exists_brownModel_rowFiniteContinuationCocycle_map_homotopy
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] {θ : C(M, Y)} {y₀ : Y} {y' : Y'}
    {K : Type*} {P : Type u} {indP : P → ℤ} {R : Type u} [CommRing R]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] {ι : Type u} [Countable ι]
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (hS : hX.ExtendsToLatourCells hc S) (hθw : θ.IsWeakHomotopyEquivalence)
    (φ : C(Y, Y')) (hφ : φ y₀ = y') (N' : BrownModel Y' y' K R P indP) :
    ∃ (N : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ, E) f)
        fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
      (ψ : RowFiniteContinuationCocycle
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map (loopChainMap R φ hφ))
        N'.cocycle)
      (k : criticalPoints 𝓘(ℝ, E) f → cubicalChainModule (MoorePathFrom Y' y') K R),
      (∀ x : criticalPoints 𝓘(ℝ, E) f, k x ∈ cubicalChainModuleGrading
        (MoorePathFrom Y' y') K R (-(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1)) ∧
      ∀ x : criticalPoints 𝓘(ℝ, E) f, cubicalChainModuleDifferential
          (MoorePathFrom Y' y') K R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra Y' y' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace Y' y') R) k
            (((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map
              (loopChainMap R φ hφ)).m x) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (N.comparison x) -
          Finsupp.linearCombination (loopChainAlgebra Y' y' R) N'.comparison (ψ.ν x) := by
  obtain ⟨N, hN⟩ := h.exists_brownModel_cocycle_eq hf hdense hθ hc hS hθw K
  exact ⟨N, hN, (N.copy _ hN).exists_rowFiniteContinuationCocycle_map_homotopy N' φ hφ⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
