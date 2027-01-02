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

When `q` is a Hurewicz fibration, the base change `Y ×_{Y'} Z` itself may be used in place of the
homotopy pullback: for any commutative square over `φ` inducing a quasi-isomorphism of DG local
systems, the DG Morse homology of `M` with coefficients in `φ^* C_*(F'_q)` is the homology of the
total space over `Y`.

The hypothesis on `M` is that the Barraud–Cornea cocycle of `f` is the cocycle of a Brown model `N`
of `Y`. Over every commutative ring it holds when the adapted pseudo-gradient is Morse–Smale, `θ` is
a weak homotopy equivalence and the chain system on the trajectory spaces extends to the Latour
cells (`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`), and then a lift `ψ`
of any `φ` to any Brown model of `Y'` exists too.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorsePullbackFibrationHomologyIso`: the isomorphism
  `H_n(M; φ^* C_*(F'_q)) ≅ H_n(Y ×_{Y'} E'_q)`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseSquareFibrationHomologyIso`: for a commutative square
  `p' ∘ k = φ ∘ p`, with `p : Z → Y`, whose morphism of DG local systems is a quasi-isomorphism, the
  isomorphism `H_n(M; φ^* C_*(F'_{p'})) ≅ H_n(Z)`.

## Main results

* `homologyMap_dgMorseComplexRowFiniteDirectHom_fibrationHomologyIso_hom` in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the direct map is the map of total spaces.
* `homologyMap_dgMorseComplexFunctor_map_pullback_map_dgMorseSquareFibrationHomologyIso_hom` in the
  namespace `TauCeti.IsAdaptedPseudoGradient`: naturality in maps of squares.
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

/-! ### Coefficients pulled back along a square -/

section Square

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] {θ : C(M, Y)} {y₀ : Y} {y' : Y'}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  {K : Type*} {N : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ, E) f)
    fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)}
  (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
  {Z Z' W W' : Type u} [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace W]
  [TopologicalSpace W'] {p : C(Z, Y)} {p' : C(Z', Y')} {q : C(W, Y)} {q' : C(W', Y')}
  {φ : C(Y, Y')} {hφ : φ y₀ = y'} {k : C(Z, Z')} {hsq : p'.comp k = φ.comp p}
  (hk : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R k φ hsq hφ))

/-- **The fibration isomorphism of DG Morse homology with coefficients pulled back along a square.**
Let `N` be a Brown model whose cocycle is the Barraud–Cornea cocycle of the chain system `S`. For a
commutative square `p' ∘ k = φ ∘ p` whose morphism of DG local systems
`C_*(F'_p) → φ^* C_*(F'_{p'})` is a quasi-isomorphism, as for a base change of a Hurewicz fibration
(`TauCeti.isQuasiIso_fibrationLocalSystemPullbackSndMap`), the DG Morse homology in degree `-n` with
coefficients in `φ^* C_*(F'_{p'})` is the homology `H_n(Z)` of the total space of `p`. It is the
identification of the DG Morse complex with the row-finite twisted complex followed by
`TauCeti.BrownModel.squareFibrationHomologyIso`. For any map `p'` and its homotopy pullback along
`φ`, see `TauCeti.IsAdaptedPseudoGradient.dgMorsePullbackFibrationHomologyIso`. -/
def dgMorseSquareFibrationHomologyIso [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (hX.dgMorseComplex hf hdense hθ hc S
        ((DGLocalSystem.pullback R φ hφ).obj (fibrationLocalSystem R p' y'))).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology n :=
  (homologyFunctor (ModuleCat R) _ (-(n : ℤ))).mapIso
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite
        ((DGLocalSystem.pullback R φ hφ).obj (fibrationLocalSystem R p' y')).isDGRightModule) ≪≫
    BrownModel.squareFibrationHomologyIso hN hk n

/-- The map of DG Morse homology induced by the square on coefficients, followed by the fibration
isomorphism with coefficients pulled back along the square, is the fibration isomorphism of `p`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexFunctor_map_dgMorseSquareFibrationHomologyIso_hom
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (fibrationLocalSystemSquareMap R k φ hsq hφ)) (-n) ≫
        (hX.dgMorseSquareFibrationHomologyIso hf hdense hθ hc hN hk n).hom =
      (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n).hom := by
  -- The objects of `dgMorseComplexFunctor` are the twisted complexes only up to unfolding, so the
  -- naturality square of the row-finite form and the triangle of the Brown model are pasted as
  -- terms.
  have h := (CommSq.mk ((hX.barraudCorneaCocycle hf hdense hθ hc
    S).twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap _ _
      (fibrationLocalSystemSquareMap R k φ hsq hφ)).symm).map
        (homologyFunctor (ModuleCat R) _ (-(n : ℤ)))
  rw [dgMorseFibrationHomologyIso_hom,
    ← BrownModel.homologyMap_coefficientCochainComplexMap_squareFibrationHomologyIso_hom hN hk]
  exact (reassoc_of% h.w) _

/-- **Naturality of the fibration isomorphism with coefficients pulled back along a square.** For a
map of squares over `φ`, given by `l : Z → W` over `Y` and `l' : Z' → W'` over `Y'`, the map of DG
Morse homology induced by the pullback along `φ` of the morphism of DG local systems of `l'` is
`l_*` on the homology of the total spaces over `Y`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexFunctor_map_pullback_map_dgMorseSquareFibrationHomologyIso_hom
    {h : C(W, W')} {hsq' : q'.comp h = φ.comp q}
    (hh : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h φ hsq' hφ))
    (l : C(Z, W)) (hl : q.comp l = p) (l' : C(Z', W')) (hl' : q'.comp l' = p')
    (hll' : h.comp l = l'.comp k) [QuasiIso (N.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap q)] (n : ℕ) :
    homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R l' hl'))) (-n) ≫
        (hX.dgMorseSquareFibrationHomologyIso hf hdense hθ hc hN hh n).hom =
      (hX.dgMorseSquareFibrationHomologyIso hf hdense hθ hc hN hk n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l)) n := by
  -- As above, the two naturality squares are pasted as terms.
  have h₁ := (CommSq.mk ((hX.barraudCorneaCocycle hf hdense hθ hc
    S).twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap _ _
      ((DGLocalSystem.pullback R φ hφ).map (fibrationLocalSystemMap R l' hl'))).symm).map
        (homologyFunctor (ModuleCat R) _ (-(n : ℤ)))
  exact (h₁.vert_comp (CommSq.mk (BrownModel.homologyMap_pullback_map_squareFibrationHomologyIso_hom
    hN hk hh l hl l' hl' hll' n))).w

end Square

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
