/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Cochain
import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Duality

/-!
# The relative DG Morse complex of a closed manifold

Let `D` be a DG Morse datum of a closed manifold `M` of dimension `n`, that is, of the region `univ`
of `M`. Its relative complex (`TauCeti.DGMorseRegionDatum.relativeComplexFunctor`) is the DG Morse
complex of the opposite datum `D.neg`: the Morse function is `-f`, and the trajectory spaces of `f`
are read backwards (`TauCeti.DGMorseDatum.relativeComplexFunctorIsoNeg`). The isomorphism relabels
the critical points of `-f` as those of `f`, without signs. So the duality
`TauCeti.DGMorseRegionDatum.lefschetzDualityIso` for the region `univ` is a duality between the DG
Morse homology of `D.neg` and the DG Morse cohomology of `D`. This holds for every datum `D`.

The topological meaning of the two sides needs a hypothesis on `D`. If its chain system extends to
the Latour cells (`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`), the two sides are models
of `H_k(M; 𝓕 ⊗ or_M)` and `H^{n - k}(M; 𝓕)`, and the duality is Poincaré duality. The orientation
local system `or_M` appears because the signs of `D.neg` are those of the trajectories of `f`. These
identifications are not formalised here, and they fail for general chain systems over `ℤ`; see
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Cochain`.

## Main definitions

* `TauCeti.DGMorseDatum.relativeComplexFunctorIsoNeg`: the DG Morse complex of the opposite datum is
  the relative complex of the datum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 9.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti.DGMorseDatum

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {k : Type} [CommRing k] {Y : Type*} [TopologicalSpace Y] {p : C(M, Y)} {y₀ : Y}
  (D : DGMorseDatum E p y₀ k)

/-- The critical points of the opposite Morse function `-f` are those of `f` in the region
`univ`. -/
def criticalPointsNegEquiv :
    criticalPoints 𝓘(ℝ, E) (-D.morseFunction) ≃ criticalPointsIn 𝓘(ℝ, E) D.morseFunction univ :=
  (Set.equivOfEq criticalPoints_neg).trans (Equiv.subtypeUnivEquiv fun x ↦ mem_univ x.val).symm

/-- The equivalence between the critical points of `-f` and of `f` is the identity of points. -/
@[simp]
theorem coe_criticalPointsNegEquiv (x : criticalPoints 𝓘(ℝ, E) (-D.morseFunction)) :
    (D.criticalPointsNegEquiv x : criticalPoints 𝓘(ℝ, E) D.morseFunction) =
      Set.equivOfEq criticalPoints_neg x :=
  (rfl)

variable [DecidablePred (· ∈ (univ : Set M))]

/-- The cocycle of a DG Morse datum of a closed manifold, as a datum of the region `univ`, has the
entries of its Barraud–Cornea cocycle. -/
theorem cocycle_m_eq_barraudCorneaCocycle_m
    (x y : criticalPointsIn 𝓘(ℝ, E) D.morseFunction univ) :
    D.cocycle.m x y = D.barraudCorneaCocycle.m x y := by
  rw [DGMorseRegionDatum.cocycle_def, D.isAdapted.regionBarraudCorneaCocycle_eq_restrict _ _ _ _ _ _
    D.evalMap_eq fun m ↦ (D.evalMap_apply m).symm, TwistingCocycle.restrict_m,
    barraudCorneaCocycle_def]

/-- **The relative cocycle of a closed manifold is the cocycle of the opposite datum**, at the same
critical points. -/
theorem relativeCocycle_m_criticalPointsNegEquiv
    (x y : criticalPoints 𝓘(ℝ, E) (-D.morseFunction)) :
    D.relativeCocycle.m (D.criticalPointsNegEquiv x) (D.criticalPointsNegEquiv y) =
      D.neg.barraudCorneaCocycle.m x y := by
  rw [DGMorseRegionDatum.relativeCocycle_m, DGMorseRegionDatum.cochainCocycle_m,
    cocycle_m_eq_barraudCorneaCocycle_m, barraudCorneaCocycle_def D.neg]
  refine ((D.isAdapted.barraudCorneaCocycle_negMorseTwistingChainSystem_m D.isMorse
    D.subset_closure_range_level D.evalMap_eq D.level_ne D.chainSystem x y).trans ?_).symm
  rw [IsAdaptedPseudoGradient.barraudCorneaCochainCocycle_m, barraudCorneaCocycle_def]
  -- The critical points on the two sides agree by `coe_criticalPointsNegEquiv`, proved by `rfl`.
  rfl

/-- **The DG Morse complex of the opposite datum is the relative complex** of a DG Morse datum of a
closed manifold, naturally in the DG local system, by relabelling the critical points. -/
def relativeComplexFunctorIsoNeg :
    D.neg.dgMorseComplexFunctor.{uM} ≅ D.relativeComplexFunctor := by
  classical
  exact TwistingCocycle.twistedCochainComplexNatIsoOfEquiv (loopChain_isDGAlgebra Y y₀ k)
    D.criticalPointsNegEquiv
    (fun x ↦ (D.isMorse.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank x).symm)
    D.relativeCocycle_m_criticalPointsNegEquiv

/-- The isomorphism from the DG Morse complex of the opposite datum to the relative complex sends a
family of coefficients on the critical points of `-f` to the same family on those of `f`. -/
theorem twistedCochainComplexXEquiv_relativeComplexFunctorIsoNeg_hom_app_f
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (i : ℤ) (g : (D.neg.dgMorseComplexFunctor.obj 𝓕).X i) :
    (twistedCochainComplexXEquiv D.relativeCocycle.mem_graded D.relativeCocycle.twisting
        𝓕.isDGRightModule i (((D.relativeComplexFunctorIsoNeg.hom.app 𝓕).f i).hom g) :
          criticalPointsIn 𝓘(ℝ, E) D.morseFunction univ → 𝓕) =
      (twistedCochainComplexXEquiv D.neg.barraudCorneaCocycle.mem_graded
        D.neg.barraudCorneaCocycle.twisting 𝓕.isDGRightModule i g :
          criticalPoints 𝓘(ℝ, E) (-D.morseFunction) → 𝓕) ∘ D.criticalPointsNegEquiv.symm := by
  classical
  have hind (x : criticalPoints 𝓘(ℝ, E) (-D.morseFunction)) :=
    (D.isMorse.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank x).symm
  have h : D.relativeComplexFunctorIsoNeg.hom.app 𝓕 =
      (TwistingCocycle.twistedCochainComplexIsoOfEquiv D.criticalPointsNegEquiv hind
        D.relativeCocycle_m_criticalPointsNegEquiv 𝓕.isDGRightModule).hom :=
    congrArg Iso.hom (TwistingCocycle.twistedCochainComplexNatIsoOfEquiv_app
      D.criticalPointsNegEquiv hind D.relativeCocycle_m_criticalPointsNegEquiv 𝓕)
  rw [h]
  exact TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply
    D.criticalPointsNegEquiv hind D.relativeCocycle_m_criticalPointsNegEquiv 𝓕.isDGRightModule i g

end TauCeti.DGMorseDatum
