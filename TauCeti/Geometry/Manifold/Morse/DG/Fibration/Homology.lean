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
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Homotopy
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
fibre at `y₀` of its Moore-path replacement (`TauCeti.fibrationLocalSystem`). The **fibration
theorem** of Barraud, Damian, Humilière and Oancea (their Theorem 7.2.1) says that the DG Morse
homology with these coefficients is the homology of the total space,

`H_n(M; C_*(F')) ≅ H_n(Z)`.

This file proves it for coefficients in any commutative ring, such as `ℤ`, and for every chain
system `S` with representing cell chains
(`TauCeti.IsAdaptedPseudoGradient.HasRepresentingCellChains`), with no CW structure on the base
(`exists_dgMorseFibrationHomologyIso_naturality` in `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`).
The space `Y` is then path connected, since every path component of `M` contains a critical point
(`ContinuousMap.IsWeakHomotopyEquivalence.pathConnectedSpace_of_criticalPoints_eq`). The
isomorphisms are natural in maps over `Y`. For a closed connected manifold `M`, the case `Y = M`
and `θ` homotopic to the identity, all the data exist for every Morse function and every commutative
ring, and `M` need not be orientable
(`TauCeti.IsMorse.exists_dgMorseFibrationHomologyIso_naturality`).

The condition on `S` says that some chains of the Latour cells, the compactified unstable manifolds,
represent their fundamental classes and have boundaries given by `S`. For a Morse–Smale
pseudo-gradient and levels as above, when `1` is the only unit, as in `ZMod 2`, every `S`
representing the fundamental classes of the trajectory spaces satisfies it
(`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses.hasRepresentingCellChains`). Over `ℤ`
fundamental classes of the trajectory spaces are not enough, since their signs need not fit
together: on the circle, with one maximum and one minimum, both trajectories can be given the sign
`1`, and the complex then has the differential `2`.

## Outline of the proof

* A Brown model whose cocycle is the Barraud–Cornea cocycle of `S` identifies the DG Morse homology
  with coefficients in `C_*(F')` with the homology of `Z`, over every commutative ring
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso`): the DG Morse complex is the
  twisted complex of the model (`TauCeti.TwistingCocycle.twistedCochainComplexIsoToRowFinite`), to
  which Brown's theorem applies (`TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq`).
* Such a model exists for every `S` with representing cell chains
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`): the evaluations of
  these chains in the path space of `Y` form a Brown model
  (`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`).
* Over every commutative ring, some `S` represents the fundamental classes of the trajectory spaces
  and has representing cell chains
  (`exists_representsFundamentalClasses_and_hasRepresentingCellChains`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`).

When `p` has a transitive Moore lifting function `Φ`, transport identifies the DG Morse homology
with coefficients in `C_*(F')` with that with coefficients in the chains on the fibre `p⁻¹(y₀)`
itself, on which the loops act through `Φ`. So the latter is the homology of `Z` too
(`TauCeti.IsAdaptedPseudoGradient.dgMorseLiftingHomologyIso`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso`: the isomorphism
  `H_n(M; C_*(F')) ≅ H_n(Z)` of a Brown model with the Barraud–Cornea cocycle.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseLiftingHomologyIso`: the same with coefficients in the
  chains on the fibre `p⁻¹(y₀)`, for a transitive lifting function.

## Main results

* `homologyMap_dgMorseComplexFunctor_map_dgMorseFibrationHomologyIso_hom`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: naturality in maps over `Y`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`: the Barraud–Cornea
  cocycle of a chain system with representing cell chains is the cocycle of a Brown model.
* `exists_dgMorseFibrationHomologyIso_naturality`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`: the fibration theorem.
* `TauCeti.IsMorse.exists_isMorseSmale_representsFundamentalClasses`: over a closed connected
  manifold, every Morse function has the data the fibration theorem needs.
* `TauCeti.IsMorse.exists_dgMorseFibrationHomologyIso_naturality`: the fibration theorem over a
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

/-- **The fibration isomorphism of DG Morse homology**, for a Brown model `N` whose cocycle is the
Barraud–Cornea cocycle of the chain system `S`, such as
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. For a map `p : Z → Y` whose fibration comparison
is a quasi-isomorphism, as it always is over a path-connected `Y`
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`), the DG
Morse homology in degree `-n` with coefficients in the chains `C_*(F')` on the fibre of the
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
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseComplex`, so the two
  -- naturality squares are pasted as terms.
  have h₁ := congrArg (homologyMap · (-(n : ℤ))) <|
    (hX.barraudCorneaCocycle hf hdense hθ hc
      S).twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap
        (fibrationLocalSystem R p y₀).isDGRightModule (fibrationLocalSystem R q y₀).isDGRightModule
        (fibrationLocalSystemMap R l hl)
  simp only [homologyMap_comp] at h₁
  have h₂ :=
    BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIsoOfCocycleEq_hom hN l hl
      n
  rw [dgMorseFibrationHomologyIso_hom, dgMorseFibrationHomologyIso_hom, dgMorseComplexFunctor_map]
  exact (Category.assoc _ _ _).symm.trans <| (eq_whisker h₁.symm _).trans <|
    (Category.assoc _ _ _).trans <| (whisker_eq _ h₂).trans (Category.assoc _ _ _).symm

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

/-! ### The fibration theorem -/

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
homotopy equivalence sending the critical points to `y₀`, and `S` a chain system with representing
cell chains. Then some Brown model of `Y` at `y₀` has the Barraud–Cornea cocycle of `S` as its
cocycle: the evaluated chains of any cell chain system over `S` representing the fundamental classes
of the Latour cells complete it to one. -/
theorem exists_brownModel_cocycle_eq (hS : hX.HasRepresentingCellChains hc S)
    (hθw : θ.IsWeakHomotopyEquivalence) (K : Type*) :
    ∃ N : BrownModel Y y₀ K k (criticalPoints 𝓘(ℝ, E) f)
        fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ),
      N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite := by
  obtain ⟨ν, hν, Γ, hΓ⟩ := (hX.hasRepresentingCellChains_iff hc).1 hS
  exact ⟨hX.morseBrownModel h hf hc hdense hθ K Γ fun u w hu hw ↦
    hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_isRepresenting h hf
      hc hdense hθ K Γ (fun _ ↦ rfl) hν hΓ hθw u w hu hw, hX.morseBrownModel_cocycle ..⟩

end ExistsBrownModel

section HomologyIso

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
/-- **The fibration theorem for DG Morse homology** (Barraud–Damian–Humilière–Oancea, Theorem
7.2.1), over every commutative ring. Let `θ : M → Y` be a weak homotopy equivalence sending the
critical points of the Morse function `f` to `y₀`, and `S` a chain system with representing cell
chains. For every map `p : Z → Y`, the DG Morse homology in degree `-n` with coefficients in the
chains on the fibre of the Moore-path replacement of `p` is isomorphic to `H_n(Z)`, naturally in
maps over `Y`. The spaces and the ring are in `Type`, as in Brown's theorem over a path-connected
base (`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`). -/
theorem exists_dgMorseFibrationHomologyIso_naturality
    (hS : hX.HasRepresentingCellChains hc S) (hθw : θ.IsWeakHomotopyEquivalence) :
    ∃ Ψ : ∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, Y)) (n : ℕ),
        (hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem k p y₀)).homology (-n) ≅
          ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology n,
      ∀ (Z W : Type) [TopologicalSpace Z] [TopologicalSpace W] (p : C(Z, Y)) (q : C(W, Y))
        (l : C(Z, W)) (hl : q.comp l = p) (n : ℕ),
        homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
            (fibrationLocalSystemMap k l hl)) (-n) ≫ (Ψ W q n).hom =
          (Ψ Z p n).hom ≫
            homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  have := hθw.pathConnectedSpace_of_criticalPoints_eq hf.contMDiff.continuous hθ
  obtain ⟨N, hN⟩ := h.exists_brownModel_cocycle_eq hf hdense hθ hc hS hθw Unit
  exact ⟨fun _ _ p n ↦ hX.dgMorseFibrationHomologyIso hf hdense hθ hc hN p n,
    fun _ _ _ _ _ _ l hl n ↦
      hX.homologyMap_dgMorseComplexFunctor_map_dgMorseFibrationHomologyIso_hom hf hdense hθ hc hN
        l hl n⟩

end HomologyIso

end IsMorseSmale

end IsAdaptedPseudoGradient

/-- **Morse data on a closed connected manifold.** Let `f` be a Morse function on a closed connected
manifold `M` and `m₀` a point of `M`. Then `f` has a Morse–Smale adapted pseudo-gradient `X`, levels
`c` on which to record its trajectories, a map `θ : M → M` homotopic to the identity which sends
every critical point to `m₀`, and, over any commutative ring, a chain system `S` representing the
fundamental classes of the trajectory spaces and with representing cell chains. These are the data
from which the DG Morse complex of `f` and its comparison with fibrations are built. -/
theorem IsMorse.exists_isMorseSmale_representsFundamentalClasses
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
      hX.RepresentsFundamentalClasses hc S ∧ hX.HasRepresentingCellChains hc S := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  obtain ⟨X, hX, h⟩ := hf.exists_isMorseSmale
  obtain ⟨c, hc, hdense⟩ := hf.exists_levels
  obtain ⟨θ, hθ, hθm⟩ := hf.finite_criticalPoints.exists_homotopic_forall_eq E
    (ContinuousMap.id M) (y := fun _ ↦ m₀) fun x _ ↦ PathConnectedSpace.joined x m₀
  obtain ⟨S, hS, hS'⟩ :=
    h.exists_representsFundamentalClasses_and_hasRepresentingCellChains hf hc hdense k
  exact ⟨X, hX, ℕ, inferInstance, c, hc, hdense, θ, fun x ↦ hθm x x.property, S, h, hθ, hS, hS'⟩

/-- **The fibration theorem over a closed connected manifold** (Barraud–Damian–Humilière–Oancea,
Theorem 7.2.1), with coefficients in any commutative ring, such as `ℤ`. The manifold need not be
orientable. Let `f` be a Morse function on a closed connected manifold `M` and `m₀` a point of `M`.
Then `f` has a Morse–Smale adapted pseudo-gradient `X`, levels `c` on which to record its
trajectories, a map `θ : M → M` homotopic to the identity which sends every critical point to `m₀`,
and a chain system `S` representing the fundamental classes of the trajectory spaces and with
representing cell chains. With all these data the DG Morse homology in degree `-n` with coefficients
in the chains on the fibre of the Moore-path replacement of any map `p : Z → M`, in particular of
any fibration, is isomorphic to `H_n(Z)`, naturally in maps over `M`. -/
theorem IsMorse.exists_dgMorseFibrationHomologyIso_naturality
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
      hX.RepresentsFundamentalClasses hc S ∧ hX.HasRepresentingCellChains hc S ∧
      ∃ Ψ : ∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, M)) (n : ℕ),
          (hX.dgMorseComplex hf hdense hθ hc S (fibrationLocalSystem k p m₀)).homology (-n) ≅
            ((normalizedCubicalChainComplex k).obj (TopCat.of Z)).homology n,
        ∀ (Z W : Type) [TopologicalSpace Z] [TopologicalSpace W] (p : C(Z, M)) (q : C(W, M))
          (l : C(Z, W)) (hl : q.comp l = p) (n : ℕ),
          homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map
              (fibrationLocalSystemMap k l hl)) (-n) ≫ (Ψ W q n).hom =
            (Ψ Z p n).hom ≫
              homologyMap ((normalizedCubicalChainComplex k).map (TopCat.ofHom l)) n := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  obtain ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS, hS'⟩ :=
    hf.exists_isMorseSmale_representsFundamentalClasses m₀ k
  exact ⟨X, hX, ι, hι, c, hc, hdense, θ, hθm, S, h, hθ, hS, hS',
    h.exists_dgMorseFibrationHomologyIso_naturality hf hdense _ hc hS'
      (.of_homotopic .id hθ)⟩

end TauCeti
