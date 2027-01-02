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
are read backwards (`TauCeti.DGMorseDatum.negDGMorseComplexFunctorIsoRelative`). The isomorphism
relabels the critical points of `-f` as those of `f`, without signs. So the duality
`TauCeti.DGMorseRegionDatum.lefschetzDualityIso` for the region `univ` is a duality between the DG
Morse homology of `D.neg` and the DG Morse cohomology of `D`. This holds for every datum `D`.

The topological meaning of the two sides needs a hypothesis on `D`. If its chain system extends to
the Latour cells (`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`), the two sides are models
of `H_k(M; 𝓕 ⊗ or_M)` and `H^{n - k}(M; 𝓕)`, and the duality is Poincaré duality. The orientation
local system `or_M` appears because the signs of `D.neg` are those of the trajectories of `f`. These
identifications are not formalised here, and they fail for general chain systems over `ℤ`; see
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Cochain`.

## Main definitions

* `TauCeti.DGMorseDatum.negDGMorseComplexFunctorIsoRelative`: the DG Morse complex of the opposite
  datum is the relative complex of the datum.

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

/-- The inverse of the equivalence between the critical points of `-f` and of `f` is the identity of
points. -/
@[simp]
theorem coe_criticalPointsNegEquiv_symm (x : criticalPointsIn 𝓘(ℝ, E) D.morseFunction univ) :
    ((D.criticalPointsNegEquiv.symm x : criticalPoints 𝓘(ℝ, E) (-D.morseFunction)) : M) = x :=
  (rfl)

/-- The degree of a critical point of `f` as a generator of the relative complex is its Morse index
for `-f`. -/
private theorem neg_manifoldMorseIndex_criticalPointsNegEquiv_add_finrank
    (x : criticalPoints 𝓘(ℝ, E) (-D.morseFunction)) :
    -(manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction (D.criticalPointsNegEquiv x : M) : ℤ) +
        Module.finrank ℝ E =
      manifoldMorseIndex 𝓘(ℝ, E) (-D.morseFunction) x := by
  rw [coe_criticalPointsNegEquiv, D.isMorse.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank]

variable [DecidablePred (· ∈ (univ : Set M))]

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
def negDGMorseComplexFunctorIsoRelative :
    D.neg.dgMorseComplexFunctor.{uM} ≅ D.relativeComplexFunctor := by
  classical
  -- The two functors are the twisted complex functors of the two cocycles, by
  -- `dgMorseComplexFunctor_eq_twistedCochainComplexFunctor` and
  -- `DGMorseRegionDatum.relativeComplexFunctor_def`, both proved by `rfl`.
  exact TwistingCocycle.twistedCochainComplexNatIsoOfEquiv (loopChain_isDGAlgebra Y y₀ k)
    D.criticalPointsNegEquiv D.neg_manifoldMorseIndex_criticalPointsNegEquiv_add_finrank
    D.relativeCocycle_m_criticalPointsNegEquiv

open Classical in
/-- At a DG local system, `negDGMorseComplexFunctorIsoRelative` is the isomorphism of twisted
complexes of the relabelling of the critical points. -/
private theorem negDGMorseComplexFunctorIsoRelative_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    D.negDGMorseComplexFunctorIsoRelative.app 𝓕 =
      TwistingCocycle.twistedCochainComplexIsoOfEquiv D.criticalPointsNegEquiv
        D.neg_manifoldMorseIndex_criticalPointsNegEquiv_add_finrank
        D.relativeCocycle_m_criticalPointsNegEquiv 𝓕.isDGRightModule :=
  -- The two sides are written with the functors and with the twisted complexes which are their
  -- values, as in the definition of `negDGMorseComplexFunctorIsoRelative`.
  TwistingCocycle.twistedCochainComplexNatIsoOfEquiv_app _ _ _ 𝓕

/-- The isomorphism from the DG Morse complex of the opposite datum to the relative complex sends a
family of coefficients on the critical points of `-f` to the same family on those of `f`. -/
theorem twistedCochainComplexXEquiv_negDGMorseComplexFunctorIsoRelative_hom_app_f
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (i : ℤ) (g : (D.neg.dgMorseComplexFunctor.obj 𝓕).X i) :
    (twistedCochainComplexXEquiv D.relativeCocycle.mem_graded D.relativeCocycle.twisting
        𝓕.isDGRightModule i (((D.negDGMorseComplexFunctorIsoRelative.hom.app 𝓕).f i).hom g) :
          criticalPointsIn 𝓘(ℝ, E) D.morseFunction univ → 𝓕) =
      (twistedCochainComplexXEquiv D.neg.barraudCorneaCocycle.mem_graded
        D.neg.barraudCorneaCocycle.twisting 𝓕.isDGRightModule i g :
          criticalPoints 𝓘(ℝ, E) (-D.morseFunction) → 𝓕) ∘ D.criticalPointsNegEquiv.symm := by
  classical
  rw [← Iso.app_hom, negDGMorseComplexFunctorIsoRelative_app]
  -- The values of the two functors at `𝓕` are the twisted complexes of the two cocycles, by
  -- `dgMorseComplexFunctor_eq_twistedCochainComplexFunctor` and
  -- `DGMorseRegionDatum.relativeComplexFunctor_def`, both proved by `rfl`.
  exact TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply
    _ _ _ 𝓕.isDGRightModule i g

/-- The inverse isomorphism, from the relative complex to the DG Morse complex of the opposite
datum, sends a family of coefficients on the critical points of `f` to the same family on those of
`-f`. -/
theorem twistedCochainComplexXEquiv_negDGMorseComplexFunctorIsoRelative_inv_app_f
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (i : ℤ) (g : (D.relativeComplexFunctor.obj 𝓕).X i) :
    (twistedCochainComplexXEquiv D.neg.barraudCorneaCocycle.mem_graded
        D.neg.barraudCorneaCocycle.twisting 𝓕.isDGRightModule i
        (((D.negDGMorseComplexFunctorIsoRelative.inv.app 𝓕).f i).hom g) :
          criticalPoints 𝓘(ℝ, E) (-D.morseFunction) → 𝓕) =
      (twistedCochainComplexXEquiv D.relativeCocycle.mem_graded D.relativeCocycle.twisting
        𝓕.isDGRightModule i g :
          criticalPointsIn 𝓘(ℝ, E) D.morseFunction univ → 𝓕) ∘ D.criticalPointsNegEquiv := by
  classical
  rw [← Iso.app_inv, negDGMorseComplexFunctorIsoRelative_app]
  -- The values of the two functors at `𝓕` are the twisted complexes of the two cocycles, by
  -- `dgMorseComplexFunctor_eq_twistedCochainComplexFunctor` and
  -- `DGMorseRegionDatum.relativeComplexFunctor_def`, both proved by `rfl`.
  exact TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_inv_f_apply
    _ _ _ 𝓕.isDGRightModule i g

end TauCeti.DGMorseDatum
