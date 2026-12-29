/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Datum.Umkehr
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.ConstantLoop
import TauCeti.AlgebraicTopology.Singular.LocalHomology.ModTwo.Coefficients

/-!
# Constant loops and the Umkehr map of a map of nonzero mod 2 degree

Let `j : M → M'` be a continuous map of nonzero mod 2 degree between closed manifolds of the same
dimension, with `M'` connected, and let `p₁ : M' → Y` be a weak homotopy equivalence, for instance
the identity. Let `i : Y → 𝓛₀Y` be the inclusion of the constant loops into the contractible free
loops (`TauCeti.constContractibleLoop`), and `𝓕 = C_*(Ω𝓛₀Y; ℤ/2)`, the DG local system on `𝓛₀Y` of
the inclusion of a point. This file proves that some class of the DG Morse homology of `M'` with
coefficients in `i^* 𝓕` is killed by the direct map `i_*` and not by the Umkehr map `j_!`, if
`π₂(Y)` is nontrivial or squaring is not onto some `π_{ℓ+3}(Y)`. No orientation is needed.

For fixed Morse data this is, in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`,
`exists_not_ker_homologyMap_dgMorseComplexRowFiniteDirectHom_le_ker_homologyMap_umkehrHom_zmod_two`,
whose module explains the argument and its use for closed characteristics on hypersurfaces of
cotangent bundles. Here it is stated for a map datum (`TauCeti.DGMorseDatum.MapDatum`), which exists
along every continuous map for all Morse functions (`TauCeti.DGMorseDatum.exists_mapDatum`), and the
chain systems on the Latour cells and the Brown model property of the complex of `-f₁` are proved.

The direct map `i_*` is computed by a Brown model `N` of `𝓛₀Y`, which exists by
`TauCeti.nonempty_brownModel`, and a continuation cocycle `ψ` lifting `i` up to a homotopy `κ`. For
every `N`, a Brown model `B` of `Y` with the cocycle of the opposite datum, `ψ` and `κ` exist by
`TauCeti.DGMorseDatum.exists_rowFiniteContinuationCocycle_map_homotopy`.

The hypothesis on `j` is that it does not kill the mod 2 fundamental class of `M`, and `M` need not
be connected.

## Main results

In the namespace `TauCeti.DGMorseDatum.MapDatum`:

* `exists_not_ker_homologyMap_directHom_le_ker_homologyMap_umkehrHom_zmod_two`:
  `ker i_* ⊄ ker j_!` in some degree, over `ℤ/2`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Propositions 5.11 and 5.13, and the proof of
  Theorem 5.15.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
-/

public section

open CategoryTheory HomologicalComplex Module Set
open scoped ContDiff Manifold Topology Topology.Homotopy

namespace TauCeti

namespace DGMorseDatum.MapDatum

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] [ConnectedSpace M']
  {Y₀ : Type*} [TopologicalSpace Y₀] {p₀ : C(M, Y₀)} {x₀ : Y₀}
  {Y : Type} [TopologicalSpace Y] {p₁ : C(M', Y)} {y₀ : Y}
  {D₀ : DGMorseDatum E p₀ x₀ (ZMod 2)} {D₁ : DGMorseDatum E' p₁ y₀ (ZMod 2)}
  {j : C(M, M')} {g : C(Y₀, Y)} {Hj : (g.comp p₀).Homotopy (p₁.comp j)}

-- `open ... in` shortens the name of the statement for fixed Morse data, which is applied in the
-- proof and nearly fills a line.
open IsAdaptedPseudoGradient.IsMorseSmaleMap in
/-- **Some class killed by the constant loops survives the Umkehr map**, over `ℤ/2`. Let `T` be a
map datum along a continuous map `j : M → M'` between closed manifolds of the same dimension, with
`M'` connected and `p₁ : M' → Y` a weak homotopy equivalence. Suppose that `j` does not kill the mod
2 fundamental class `μ` of `M`, that is, that it has nonzero mod 2 degree, and that `π₂(Y, y₀)` is
nontrivial or squaring is not onto some `π_{ℓ+3}(Y, y₀)`. Let `ψ` lift the inclusion `i : Y → 𝓛₀Y`
of the constant loops, up to the homotopy `κ`, from the Barraud–Cornea cocycle of the opposite of
`D₁` to the cocycle of a Brown model `N` of `𝓛₀Y`. Then, for the coefficients `i^* C_*(Ω𝓛₀Y)`, in
some degree `-n` the kernel of the direct map `i_*` along `ψ` is not contained in the kernel of the
Umkehr map `j_!` of `T`. -/
theorem exists_not_ker_homologyMap_directHom_le_ker_homologyMap_umkehrHom_zmod_two
    [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)] (T : D₀.MapDatum D₁ j g Hj)
    (hg : g x₀ = y₀) (hp₁ : p₁.IsWeakHomotopyEquivalence) (hdim : finrank ℝ E = finrank ℝ E')
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of (ZMod 2) (ZMod 2))
      (finrank ℝ E) : ModuleCat (ZMod 2))} (hμ : IsFundamentalClass μ)
    (hj : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat (ZMod 2)) (finrank ℝ E)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom j)).hom μ ≠ 0)
    (hY : Nontrivial (π_ 2 Y y₀) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) Y y₀ ↦ a ^ 2)
    {K : Type*} {P : Type} {ind : P → ℤ}
    {B : BrownModel Y y₀ K (ZMod 2) (criticalPoints 𝓘(ℝ, E') (-D₁.morseFunction))
      fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') (-D₁.morseFunction) x : ℤ)}
    (hB : B.cocycle = D₁.neg.barraudCorneaCocycle.toRowFinite)
    (N : BrownModel (contractibleLoops Y) (constContractibleLoop y₀) K (ZMod 2) P ind)
    (ψ : RowFiniteContinuationCocycle (D₁.neg.barraudCorneaCocycle.toRowFinite.map
      (loopChainMap (ZMod 2) constContractibleLoop rfl)) N.cocycle)
    {κ : criticalPoints 𝓘(ℝ, E') (-D₁.morseFunction) → cubicalChainModule
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2)}
    (hκ_mem : ∀ x : criticalPoints 𝓘(ℝ, E') (-D₁.morseFunction), κ x ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2)
        (-(manifoldMorseIndex 𝓘(ℝ, E') (-D₁.morseFunction) x : ℤ) - 1))
    (hκ : ∀ x : criticalPoints 𝓘(ℝ, E') (-D₁.morseFunction), cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2) (κ x) +
        rowFiniteSignedMap (R := ZMod 2)
          (A := loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) (ZMod 2))
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Y) (constContractibleLoop y₀)) (ZMod 2)) κ
          ((D₁.neg.barraudCorneaCocycle.toRowFinite.map
            (loopChainMap (ZMod 2) constContractibleLoop rfl)).m x) =
      cubicalChainModuleLinearMap (ZMod 2) (MoorePathFrom.map constContractibleLoop rfl)
          (B.comparison x) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) (ZMod 2))
          N.comparison (ψ.ν x)) :
    ∃ n : ℕ,
      ¬ LinearMap.ker (homologyMap (D₁.neg.isAdapted.dgMorseComplexRowFiniteDirectHom
          D₁.neg.isMorse D₁.neg.level_ne D₁.neg.subset_closure_range_level D₁.neg.evalMap_eq
          constContractibleLoop rfl ψ
          (fibrationLocalSystem (ZMod 2) (ContinuousMap.const Unit (constContractibleLoop y₀))
            (constContractibleLoop y₀))) (-(n : ℤ))).hom ≤
        LinearMap.ker (homologyMap ((T.umkehrHom hg).app
          ((DGLocalSystem.pullback (ZMod 2) constContractibleLoop rfl).obj
            (fibrationLocalSystem (ZMod 2) (ContinuousMap.const Unit (constContractibleLoop y₀))
              (constContractibleLoop y₀)))) (-(n : ℤ))).hom := by
  classical
  -- `Y` is path connected, since it is weakly equivalent to the connected manifold `M'`.
  have := ChartedSpace.locallyPathConnectedSpace E' M'
  have := hp₁.pathConnectedSpace_iff.1 (pathConnectedSpace_iff_connectedSpace.2 ‹_›)
  obtain ⟨μT, hμT, hT⟩ := (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T.continuation.representsFundamentalClasses
  obtain ⟨μT', hμT', hT'⟩ := (D₀.neg.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T.negContinuation.representsFundamentalClasses
  obtain ⟨μΓ, Γ, hμΓ, hΓ, hε⟩ := D₁.neg.exists_cellChainSystem_isRepresenting
    D₁.neg.hasRepresentingCellChains hp₁ Unit
  rw [ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic _ _ ⟨T.mapHomotopy⟩] at hj
  -- The degree is the coefficient of the image of `μ` in the fundamental class of `M'`.
  obtain ⟨ν, hν⟩ := exists_isFundamentalClass_of_two_eq_zero (M := M') (Λ := ZMod 2) (by decide)
    hdim.symm
  obtain ⟨d, hd, -⟩ := hν.existsUnique_eq_smul hdim.symm _
  rw [umkehrHom_app]
  -- The opposite chain systems of `D₀` and `D₁` are known before the data built from them are
  -- supplied.
  have key :=
  exists_not_ker_homologyMap_dgMorseComplexRowFiniteDirectHom_le_ker_homologyMap_umkehrHom_zmod_two
    T.continuation.isMorseSmaleMap D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₁.isMorse
    T.negContinuation.isMorseSmaleMap D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
    D₁.subset_closure_range_level D₀.evalMap_eq T.evalMap_map_eq D₁.evalMap_eq g hg T.evalHomotopy
    T.continuation.markedHomotopy T.continuation.chainSystem
  -- `hB`, `ψ` and `hκ` are stated with `D₁.neg.barraudCorneaCocycle`, and `key` expects the cocycle
  -- `negBarraudCorneaCocycle` of `D₁`. The two agree by `barraudCorneaCocycle_neg`, which holds by
  -- `rfl`. The type of `ψ` depends on the cocycle, so `rw` cannot replace it; `exact` unfolds it.
  exact key T.negContinuation.markedHomotopy T.negContinuation.chainSystem Unit Γ hε
    hB N ψ hκ_mem hκ T.contMDiff_map hT (fun x y _ ↦ hμT x y) hT' (fun x y _ ↦ hμT' x y)
    (fun x _ ↦ hμΓ x) hΓ hdim hμ hν hd (fun h0 ↦ hj (hd.trans (h0 ▸ zero_smul _ ν))) hY

end DGMorseDatum.MapDatum

end TauCeti
