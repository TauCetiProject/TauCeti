/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange
public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Components
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
import TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Representing
import TauCeti.Geometry.Manifold.Morse.Stable.Existence
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting
import TauCeti.Topology.Homotopy.Extension.Finite

/-!
# DG Morse homology with coefficients in a fibration is the homology of the total space

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X`, `θ : M → Y` a weak homotopy equivalence sending every critical point to one
point `y₀`, and `S` a twisting chain system on the spaces of broken trajectories, recorded on
countably many levels which avoid the critical values and are dense between them. The DG Morse
complex (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) has coefficients in any DG local system
on `(Y, y₀)`. For a map `p : Z → Y` there is the DG local system `C_*(F')` of the chains on the
fibre at `y₀` of its Moore-path replacement (`TauCeti.fibrationLocalSystem`).

The **fibration theorem** of Barraud, Damian, Humilière and Oancea (their Theorem 7.2.1) is about a
fibration `p : Z → M` over the manifold itself, the case `Y = M` with `θ` homotopic to the identity.
It gives a chain map from the DG Morse complex to the chains on the total space which induces an
isomorphism from the index spectral sequence to the Serre spectral sequence, and so an isomorphism

`H_n(M; C_*(F')) ≅ H_n(Z)`.

This file proves the homology part, for every map `p` and every weak homotopy equivalence `θ` as
above: it constructs natural quasi-isomorphisms from the DG Morse complex to the chains on `Z`, for
coefficients in any commutative ring, such as `ℤ`, and for every chain system `S` extending to the
Latour cells (`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`), with no CW structure on the
base (`exists_quasiIso_dgMorseComplex_naturality` in
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`). For a closed connected manifold `M`, the case
`Y = M` and `θ` homotopic to the identity, all the data exist for every Morse function
(`TauCeti.IsMorse.exists_quasiIso_dgMorseComplex_naturality`).

That these chain maps are compatible with the spectral sequences is not proved here. For Serre
fibrations, `TauCeti.Geometry.Manifold.Morse.DG.Fibration.SpectralSequence` gives an isomorphism of
the two spectral sequences from `E²` on, which is not claimed to be induced by these chain maps.

The condition on `S` is that some chains of the Latour cells, the compactified unstable manifolds,
represent fundamental classes of the cells and have boundaries prescribed by `S`. So the fundamental
classes of the trajectory spaces which `S` represents have to be induced by orientations of the
unstable manifolds. When `1` is the only unit, as in `ZMod 2`, there is no choice of
orientation, and every `S` representing fundamental classes of the trajectory spaces extends
(`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses.extendsToLatourCells`). Over rings
with `2 ≠ 0`, such as `ℤ`, representing fundamental classes does not imply the condition: for the
height function of the circle some `S` with coefficient `1` on both trajectories from the maximum to
the minimum represents fundamental classes of the trajectory spaces but does not extend to the
Latour cells. The Barraud–Cornea cocycle of such an `S` is not that of a Brown model, so the proof
here does not apply to it (`TauCeti.Geometry.Manifold.Morse.DG.Circle.Extension`).

## Outline of the proof

* A Brown model whose cocycle is the Barraud–Cornea cocycle of `S` gives a chain map from the DG
  Morse complex to the chains on `Z`, over every commutative ring
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationComparison`): the DG Morse complex is the
  twisted complex of the model (`TauCeti.TwistingCocycle.twistedCochainComplexIsoToRowFinite`), from
  which the model has a comparison map (`TauCeti.BrownModel.projFibrationComparisonCochainMap`). It
  is a quasi-isomorphism when the comparison of the model is, as it is over a path-connected base
  when the spaces and the ring lie in `Type`.
* Such a model exists for every `S` extending to the Latour cells
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`): the evaluations in
  the path space of `Y` of the chains of the cells form a Brown model
  (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`).
* The space `Y` is path connected, since `f` has a critical point in every path component of `M`
  (`TauCeti.pathConnectedSpace_of_forall_criticalPoints_joined`), so the fibration comparison of
  this model is a quasi-isomorphism.
* Over every commutative ring, some `S` represents fundamental classes of the trajectory spaces and
  extends to the Latour cells
  (`IsMorseSmale.exists_representsFundamentalClasses_and_extendsToLatourCells`).

In homology, the comparison induces the isomorphism
`TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso` of the given Brown model. When `p` has
a transitive Moore lifting function `Φ`, transport identifies the DG Morse homology with
coefficients in `C_*(F')` with that with coefficients in the chains on the fibre `p⁻¹(y₀)` itself,
on which the loops act through `Φ`. So the latter is the homology of `Z` too
(`TauCeti.IsAdaptedPseudoGradient.dgMorseLiftingHomologyIso`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationComparison`: the chain map from the DG Morse
  complex to the chains on `Z` of a Brown model with the Barraud–Cornea cocycle.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso`: the isomorphism
  `H_n(M; C_*(F')) ≅ H_n(Z)` of a Brown model with the Barraud–Cornea cocycle.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseLiftingHomologyIso`: the same with coefficients in the
  chains on the fibre `p⁻¹(y₀)`, for a transitive lifting function.

## Main results

* `dgMorseComplexFunctor_map_comp_dgMorseFibrationComparison`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: naturality of the chain map in maps over `Y`.
* `homologyMap_dgMorseComplexFunctor_map_dgMorseFibrationHomologyIso_hom`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: naturality of the isomorphism in maps over `Y`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`: the Barraud–Cornea
  cocycle of a chain system extending to the Latour cells is the cocycle of a Brown model.
* `exists_quasiIso_dgMorseComplex_naturality`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`: the fibration theorem, as natural
  quasi-isomorphisms from the DG Morse complex to the chains on the total space.
* `TauCeti.IsMorse.exists_isMorseSmale_extendsToLatourCells`: over a closed connected
  manifold, every Morse function has the data the fibration theorem needs.
* `TauCeti.IsMorse.exists_quasiIso_dgMorseComplex_naturality`: the fibration theorem over a
  closed connected manifold.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The isomorphism of a Brown model -/

section BrownModel

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  {K : Type*} {N : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ, E) f)
    fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)}
  (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite)
  {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]

/-- **The fibration comparison of the DG Morse complex**, for a Brown model `N` whose cocycle is the
Barraud–Cornea cocycle of the chain system `S`, such as
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`: the chain map from the DG Morse complex with
coefficients in the chains on the fibre of the Moore-path replacement of `p : Z → Y` to the
normalized cubical chains on `Z`, reindexed as a cochain complex in nonpositive degrees. It is the
identification of the DG Morse complex with the row-finite twisted complex, followed by the
fibration comparison of the model (`TauCeti.BrownModel.projFibrationComparisonCochainMap`). -/
def dgMorseFibrationComparison (p : C(Z, Y)) :
    hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem R p y₀) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extend ComplexShape.embeddingDownNat :=
  ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite
    (fibrationLocalSystem R p y₀).isDGRightModule).hom ≫
      (N.copy _ hN).projFibrationComparisonCochainMap p

/-- The fibration comparison of the DG Morse complex is the identification of the DG Morse complex
with the row-finite twisted complex followed by the fibration comparison of the Brown model. -/
theorem dgMorseFibrationComparison_def (p : C(Z, Y)) :
    hX.dgMorseFibrationComparison hf hdense hθ hc hN p =
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite
        (fibrationLocalSystem R p y₀).isDGRightModule).hom ≫
          (N.copy _ hN).projFibrationComparisonCochainMap p :=
  (rfl)

/-- The fibration comparison of the DG Morse complex is a quasi-isomorphism when that of the Brown
model is, as it is over a path-connected `Y` when the spaces and the ring lie in `Type`
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`). -/
instance quasiIso_dgMorseFibrationComparison (p : C(Z, Y))
    [QuasiIso (N.projFibrationComparisonCochainMap p)] :
    QuasiIso (hX.dgMorseFibrationComparison hf hdense hθ hc hN p) := by
  rw [dgMorseFibrationComparison_def]
  -- `e` is retyped since `dgMorseComplex` is the twisted complex only up to unfolding.
  let e : hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem R p y₀) ≅
      (N.copy _ hN).cocycle.coefficientCochainComplex
        (fibrationLocalSystem R p y₀).isDGRightModule :=
    (hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite _
  exact quasiIso_comp e.hom _

/-- **Naturality of the fibration comparison in maps over `Y`.** For a map `l : Z → W` over `Y`,
from `p` to `q`, the map of DG Morse complexes induced by the morphism of DG local systems of `l`
(`TauCeti.fibrationLocalSystemMap`) corresponds to `l_*` on the chains on the total spaces. -/
@[reassoc]
theorem dgMorseComplexFunctor_map_comp_dgMorseFibrationComparison {p : C(Z, Y)} {q : C(W, Y)}
    (l : C(Z, W)) (hl : q.comp l = p) :
    (hX.dgMorseComplexFunctor hf hdense hθ hc S).map (fibrationLocalSystemMap R l hl) ≫
        hX.dgMorseFibrationComparison hf hdense hθ hc hN q =
      hX.dgMorseFibrationComparison hf hdense hθ hc hN p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l))
          ComplexShape.embeddingDownNat := by
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseComplex`, so the two
  -- naturality squares are pasted as terms.
  have h₁ := (hX.barraudCorneaCocycle hf hdense hθ hc
    S).twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap
      (fibrationLocalSystem R p y₀).isDGRightModule (fibrationLocalSystem R q y₀).isDGRightModule
      (fibrationLocalSystemMap R l hl)
  have h₂ := (N.copy _ hN).coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap l hl
  exact ((CommSq.mk h₁.symm).vert_comp (CommSq.mk h₂)).w

/-- **The fibration isomorphism of DG Morse homology**, for a Brown model `N` whose cocycle is the
Barraud–Cornea cocycle of the chain system `S`, such as
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. For a map `p : Z → Y` whose fibration comparison
is a quasi-isomorphism, as it is over a path-connected `Y` when the spaces and the ring lie in
`Type` (`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`), the
DG Morse homology in degree `-n` with coefficients in the chains `C_*(F')` on the fibre of the
Moore-path replacement of `p` is the cubical singular homology `H_n(Z)` of the total space. -/
def dgMorseFibrationHomologyIso (p : C(Z, Y)) [QuasiIso (N.projFibrationComparisonCochainMap p)]
    (n : ℕ) :
    (hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem R p y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology n :=
  (homologyFunctor (ModuleCat R) _ (-(n : ℤ))).mapIso
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite
        (fibrationLocalSystem R p y₀).isDGRightModule) ≪≫
    BrownModel.fibrationHomologyIsoOfCocycleEq hN p n

/-- The fibration isomorphism of DG Morse homology is the identification of the DG Morse complex
with the row-finite twisted complex followed by Brown's isomorphism. -/
theorem dgMorseFibrationHomologyIso_hom (p : C(Z, Y))
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n).hom =
      homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc
          S).twistedCochainComplexIsoToRowFinite
            (fibrationLocalSystem R p y₀).isDGRightModule).hom (-n) ≫
        (BrownModel.fibrationHomologyIsoOfCocycleEq hN p n).hom :=
  (rfl)

/-- The fibration isomorphism of DG Morse homology is induced by the fibration comparison of the DG
Morse complex, followed by the identification of the homology of the reindexed chain complex. -/
theorem dgMorseFibrationHomologyIso_hom_eq_homologyMap (p : C(Z, Y))
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n).hom =
      homologyMap (hX.dgMorseFibrationComparison hf hdense hθ hc hN p) (-n) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom := by
  rw [dgMorseFibrationHomologyIso_hom, BrownModel.fibrationHomologyIsoOfCocycleEq_hom,
    dgMorseFibrationComparison_def]
  -- The composite is over the cocycle of the copy of `N`, which is the Barraud–Cornea cocycle only
  -- up to unfolding `BrownModel.copy`, so `homologyMap_comp_assoc` is applied as a term.
  exact (homologyMap_comp_assoc _ _ _ _).symm

/-- **Naturality of the fibration isomorphism in maps over `Y`.** For a map `l : Z → W` over `Y`,
from `p` to `q`, the map of DG Morse homology induced by the morphism of DG local systems of `l`
(`TauCeti.fibrationLocalSystemMap`) is `l_*` on the homology of the total spaces. -/
@[reassoc]
theorem homologyMap_dgMorseComplexFunctor_map_dgMorseFibrationHomologyIso_hom {p : C(Z, Y)}
    {q : C(W, Y)} (l : C(Z, W)) (hl : q.comp l = p)
    [QuasiIso (N.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap q)] (n : ℕ) :
    homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (fibrationLocalSystemMap R l hl)) (-n) ≫
        (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN q n).hom =
      (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l)) n := by
  -- The squares are pasted as terms: `(homologyFunctor _ _ _).map` is `homologyMap`, and the
  -- objects of `dgMorseComplexFunctor` are the DG Morse complexes, only up to unfolding.
  have h₁ := (CommSq.mk (hX.dgMorseComplexFunctor_map_comp_dgMorseFibrationComparison hf hdense
    hθ hc hN l hl)).map (homologyFunctor (ModuleCat R) _ (-(n : ℤ)))
  rw [dgMorseFibrationHomologyIso_hom_eq_homologyMap,
    dgMorseFibrationHomologyIso_hom_eq_homologyMap]
  exact (h₁.vert_comp (CommSq.mk (extendHomologyIso_hom_naturality ..))).w

/-- **The fibration isomorphism for a transitive lifting function.** Let `Φ` be a transitive Moore
lifting function for `p : Z → Y`, so that the Moore loops at `y₀` act on the fibre `p⁻¹(y₀)`. The DG
Morse homology in degree `-n` with coefficients in the chains on this fibre is the homology
`H_n(Z)` of the total space: it is `TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso`
after the inverse of the isomorphism induced by transport from the fibre of the Moore-path
replacement. -/
def dgMorseLiftingHomologyIso {p : C(Z, Y)} {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    letI := hΦ.mulAction y₀
    letI := hΦ.continuousSMul y₀
    (hX.dgMorseComplex hf hdense hθ hc S (liftingLocalSystem (R := R) hΦ y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology n :=
  letI := hΦ.mulAction y₀
  letI := hΦ.continuousSMul y₀
  haveI := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S hΦ
  (isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
    (transportLocalSystemHom hΦ y₀)) (-n)).symm ≪≫
      hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n

/-- Transport from the fibre of the Moore-path replacement to the fibre `p⁻¹(y₀)`, followed by the
fibration isomorphism for the lifting function, is the fibration isomorphism of `p`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexFunctor_map_dgMorseLiftingHomologyIso_hom {p : C(Z, Y)}
    {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    letI := hΦ.mulAction y₀
    letI := hΦ.continuousSMul y₀
    homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
        (transportLocalSystemHom hΦ y₀)) (-n) ≫
        (hX.dgMorseLiftingHomologyIso hf hdense hθ hc hN hΦ n).hom =
      (hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n).hom := by
  let := hΦ.mulAction y₀
  let := hΦ.continuousSMul y₀
  have := hX.quasiIso_dgMorseComplexFunctor_map_transportLocalSystemHom hf hdense hθ hc S hΦ
  exact (isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
    (transportLocalSystemHom hΦ y₀)) (-n)).hom_inv_id_assoc _

end BrownModel

end IsAdaptedPseudoGradient

/-! ### The fibration theorem -/

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

universe u

section ExistsBrownModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {k : Type u} [CommRing k] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}

include h in
/-- **The Barraud–Cornea cocycle is the cocycle of a Brown model.** Let `θ : M → Y` be a weak
homotopy equivalence sending the critical points to `y₀`, and `S` a chain system on the trajectory
spaces extending to the Latour cells, over any commutative ring. Then some Brown model of `Y` at
`y₀` has the Barraud–Cornea cocycle of `S` as its cocycle: the evaluated chains of any cell chain
system over `S` representing fundamental classes of the Latour cells complete it to one. -/
theorem exists_brownModel_cocycle_eq (hS : hX.ExtendsToLatourCells hc S)
    (hθw : θ.IsWeakHomotopyEquivalence) (K : Type*) :
    ∃ N : BrownModel Y y₀ K k (criticalPoints 𝓘(ℝ, E) f)
        fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ),
      N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite := by
  obtain ⟨ν, hν, Γ, hΓ⟩ := (hX.extendsToLatourCells_iff hc).1 hS
  exact ⟨hX.morseBrownModel h hf hc hdense hθ K Γ fun u w hu hw ↦
    hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_isRepresenting h hf
      hc hdense hθ K Γ (fun _ ↦ rfl) hν hΓ hθw u w hu hw, hX.morseBrownModel_cocycle ..⟩

end ExistsBrownModel

section QuasiIso

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {k : Type} [CommRing k] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}

include h in
/-- **The fibration theorem for the DG Morse complex** (Barraud–Damian–Humilière–Oancea, Theorem
7.2.1, with coefficients in any commutative ring, such as `ℤ`). Let `θ : M → Y` be a weak homotopy
equivalence sending the critical points of the Morse function `f` to `y₀`, and `S` a chain system on
the trajectory spaces extending to the Latour cells. For every map `p : Z → Y`, there is a
quasi-isomorphism from the DG Morse complex with coefficients in the chains on the fibre of the
Moore-path replacement of `p` to the normalized cubical chains on `Z`, reindexed as a cochain
complex in nonpositive degrees, and these chain maps are natural in maps over `Y`. In particular the
DG Morse homology in degree `-n` is `H_n(Z)`. The spaces and the ring are in `Type`, as in Brown's
theorem over a path-connected base
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`).

The comparison of spectral sequences in Theorem 7.2.1 is not part of this statement. For Serre
fibrations, `exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence` in this namespace gives an
isomorphism from `E²` on, not claimed to be induced by these chain maps. -/
theorem exists_quasiIso_dgMorseComplex_naturality
    (hS : hX.ExtendsToLatourCells hc S) (hθw : θ.IsWeakHomotopyEquivalence) :
    ∃ Ψ : ∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, Y)),
        hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem k p y₀) ⟶
          ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).extend
            ComplexShape.embeddingDownNat,
      (∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, Y)), QuasiIso (Ψ Z p)) ∧
      ∀ (Z W : Type) [TopologicalSpace Z] [TopologicalSpace W] (p : C(Z, Y)) (q : C(W, Y))
        (l : C(Z, W)) (hl : q.comp l = p),
        (hX.dgMorseComplexFunctor hf hdense hθ hc S).map (fibrationLocalSystemMap k l hl) ≫
            Ψ W q =
          Ψ Z p ≫ extendMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l))
            ComplexShape.embeddingDownNat := by
  have := pathConnectedSpace_of_forall_criticalPoints_joined (y₀ := y₀) (fun x ↦ by rw [hθ x])
    hθw.exists_joined
  obtain ⟨N, hN⟩ := h.exists_brownModel_cocycle_eq hf hdense hθ hc hS hθw Unit
  exact ⟨fun _ _ p ↦ hX.dgMorseFibrationComparison hf hdense hθ hc hN p, fun _ _ _ ↦ inferInstance,
    fun _ _ _ _ _ _ l hl ↦
      hX.dgMorseComplexFunctor_map_comp_dgMorseFibrationComparison hf hdense hθ hc hN l hl⟩

end QuasiIso

end IsMorseSmale

end IsAdaptedPseudoGradient

/-- **Morse data on a closed connected manifold.** Let `f` be a Morse function on a closed connected
manifold `M` and `m₀` a point of `M`. Then `f` has a Morse–Smale adapted pseudo-gradient `X`, levels
`c` on which to record its trajectories, a map `θ : M → M` homotopic to the identity which sends
every critical point to `m₀`, and a chain system `S`, over any commutative ring, representing
fundamental classes of the trajectory spaces and extending to the Latour cells. These are the data
from which the DG Morse complex of `f` and its comparison with fibrations are built. -/
theorem IsMorse.exists_isMorseSmale_extendsToLatourCells
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, E) f) (m₀ : M)
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X) (ι : Type)
      (_ : Countable ι) (c : ι → ℝ) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
      (_ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
      (θ : C(M, M)) (_ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = m₀)
      (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k),
      hX.IsMorseSmale ∧ (ContinuousMap.id M).Homotopic θ ∧
      hX.RepresentsFundamentalClasses hc S ∧ hX.ExtendsToLatourCells hc S := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  obtain ⟨X, hX, h⟩ := hf.exists_isMorseSmale
  obtain ⟨c, hc, hdense⟩ := hf.exists_levels
  obtain ⟨θ, hθ, hθm⟩ := hf.finite_criticalPoints.exists_homotopic_forall_eq E
    (ContinuousMap.id M) (y := fun _ ↦ m₀) fun x _ ↦ PathConnectedSpace.joined x m₀
  obtain ⟨S, hS, hSΓ⟩ :=
    h.exists_representsFundamentalClasses_and_extendsToLatourCells hf hc hdense k
  exact ⟨X, hX, ℕ, inferInstance, c, hc, hdense, θ, fun x ↦ hθm x x.property, S, h, hθ, hS, hSΓ⟩

/-- **The fibration theorem over a closed connected manifold**
(Barraud–Damian–Humilière–Oancea, Theorem 7.2.1, with coefficients in any commutative ring, such as
`ℤ`). Let `f` be a Morse function on a closed connected manifold `M` and `m₀` a point of `M`. Then
`f` has a Morse–Smale adapted pseudo-gradient `X`, levels `c` on which to record its trajectories, a
map `θ : M → M` homotopic to the identity which sends every critical point to `m₀`, and a chain
system `S` representing fundamental classes of the trajectory spaces and extending to the Latour
cells. With all these data, for any map `p : Z → M`, in particular for any fibration, there is a
quasi-isomorphism from the DG Morse complex with coefficients in the chains on the fibre of the
Moore-path replacement of `p` to the normalized cubical chains on `Z`, reindexed as a cochain
complex in nonpositive degrees, and these chain maps are natural in maps over `M`. In particular the
DG Morse homology in degree `-n` is `H_n(Z)`.

The comparison of spectral sequences in Theorem 7.2.1 is not part of this statement. For Serre
fibrations, `TauCeti.IsMorse.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence` gives an
isomorphism from `E²` on, not claimed to be induced by these chain maps. -/
theorem IsMorse.exists_quasiIso_dgMorseComplex_naturality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, E) f) (m₀ : M)
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X) (ι : Type)
      (_ : Countable ι) (c : ι → ℝ) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
      (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
      (θ : C(M, M)) (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = m₀)
      (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k),
      hX.IsMorseSmale ∧ (ContinuousMap.id M).Homotopic θ ∧
      hX.RepresentsFundamentalClasses hc S ∧ hX.ExtendsToLatourCells hc S ∧
      ∃ Ψ : ∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, M)),
          hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem k p m₀) ⟶
            ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).extend
              ComplexShape.embeddingDownNat,
        (∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, M)), QuasiIso (Ψ Z p)) ∧
        ∀ (Z W : Type) [TopologicalSpace Z] [TopologicalSpace W] (p : C(Z, M)) (q : C(W, M))
          (l : C(Z, W)) (hl : q.comp l = p),
          (hX.dgMorseComplexFunctor hf hdense hθ hc S).map (fibrationLocalSystemMap k l hl) ≫
              Ψ W q =
            Ψ Z p ≫ extendMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l))
              ComplexShape.embeddingDownNat := by
  obtain ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS, hSΓ⟩ :=
    hf.exists_isMorseSmale_extendsToLatourCells m₀ k
  exact ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS, hSΓ,
    h.exists_quasiIso_dgMorseComplex_naturality hf hdense _ hc hSΓ
      (.of_homotopic .id hθ)⟩

end TauCeti
