/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop
public import TauCeti.Geometry.Manifold.Morse.DG.Datum.Umkehr.Sublevel
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.RowFinite
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.ModTwo.Coefficients
import TauCeti.Geometry.Manifold.Morse.DG.Fibration.ConstantLoop

/-!
# Constant loops and the Umkehr maps of closed manifolds and of sublevels

Let `j : M → M'` be a continuous map between closed manifolds, with `M'` connected, and let
`p₁ : M' → Y` be a weak homotopy equivalence, for instance the identity. (A DG Morse datum of `M'`
along such a `p₁` exists only when `M'` is connected.) Let `i : Y → 𝓛₀Y` be the inclusion of the
constant loops into the contractible free loops (`TauCeti.constContractibleLoop`), and `𝓕 =
C_*(Ω𝓛₀Y; ℤ/2)`, the DG local system on `𝓛₀Y` of the inclusion of a point. Suppose that `π₂(Y)` is
nontrivial or squaring is not onto some `π_{ℓ+3}(Y)`. This file proves that some class of the DG
Morse homology of `M'` with coefficients in `i^* 𝓕` is killed by the direct map `i_*` and not by an
Umkehr map, in two cases. No orientation is needed.

* **The Umkehr map `j_!`** of any map datum along `j`, when `M` and `M'` have the same dimension and
  `j` has nonzero mod 2 degree.
* **The Umkehr map `(j|_W)_!` of the restriction of `j` to a sublevel `W = {f₀ ≤ b}`** of a Morse
  function on `M`, when some map `u : S → M` from a closed manifold of the dimension `n` of `M'` has
  image in `{f₀ < b}` and `j ∘ u` is not zero on `H_n(-; ℤ/2)`. Here `M` is connected, of any
  dimension, and `p₁` is the identity of `M'`. For all Morse functions on `M` and `M'`, the
  statement is proved for some DG Morse data with these functions and some map datum along `j`,
  which are constructed. The sublevel `W` is a compact manifold with boundary for a regular value
  `b`, and the statement holds for every `b`, with the superlevel complex of `-f₀` at `-b` as the
  target of `(j|_W)_!`.

Barraud, Damian, Humilière and Oancea use such classes to find closed characteristics on
hypersurfaces of cotangent bundles. Let a hypersurface of `T^*Q` bound a relatively compact domain
`U`, with projection `π_U : U → Q`. Their criterion asks for a class in the kernel of the constant
loops of `Q` outside the kernel of the Umkehr map `π_{U!}`. The second case is this statement for a
domain which is a sublevel of a closed connected manifold, on all of which the projection is
defined, and for the constructed data.

**The proof.** Under the hypothesis on `Y` the kernel of `i_*` contains a nonzero class. The Umkehr
maps do not kill it: in the first case `j_* j_! = d · Id` with `d = 1`
(`TauCeti.DGMorseDatum.MapDatum.homologyMap_umkehrHom_comp_directHom_eq_smul`), and in the second
case `(j|_W)_!` is injective for the constructed map datum
(`TauCeti.IsMorse.exists_mapDatum_homologyMap_sublevelUmkehrHom_injective_zmod_two`). For fixed
Morse data, the first case and its form over `ℤ` are in
`TauCeti.Geometry.Manifold.Morse.DG.Umkehr.ConstantLoop`.

The direct map `i_*` is computed by a Brown model `N` of `𝓛₀Y`, which exists by
`TauCeti.nonempty_brownModel`, and a continuation cocycle `ψ` lifting `i` up to a homotopy `κ`. For
every `N`, a Brown model `B` of `Y` with the cocycle of the opposite datum, `ψ` and `κ` exist by
`TauCeti.DGMorseDatum.exists_rowFiniteContinuationCocycle_map_homotopy`.

The hypotheses on `j` and `j ∘ u` are that they do not vanish on the top mod 2 homology. In the
first case `M` need not be connected. In the second case `M` is assumed connected, and `S` need not
be.

## Main results

* In the namespace `TauCeti.DGMorseDatum`,
  `exists_ne_zero_homologyMap_rowFiniteDirectHom_constContractibleLoop_zmod_two`: the constant loops
  kill a nonzero class.
* In the namespace `TauCeti.DGMorseDatum.MapDatum`,
  `exists_not_ker_homologyMap_directHom_le_ker_homologyMap_umkehrHom_zmod_two`:
  `ker i_* ⊄ ker j_!` in some degree, over `ℤ/2`.
* `TauCeti.IsMorse.exists_mapDatum_not_ker_directHom_le_ker_homologyMap_sublevelUmkehrHom_zmod_two`:
  `ker i_* ⊄ ker (j|_W)_!` in some degree, over `ℤ/2`.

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

/-! ### The kernel of the constant loops -/

/-- **The constant loops kill a nonzero class** of DG Morse homology, over `ℤ/2`. Let `D` be a DG
Morse datum of a closed manifold `M` with a map `p : M → Y` to a path-connected space, such that
`π₂(Y, y₀)` is nontrivial or squaring is not onto some `π_{ℓ+3}(Y, y₀)`. Let `B` be a Brown model of
`Y` whose cocycle is the Barraud–Cornea cocycle of `D`, and let `ψ` lift the inclusion `i : Y → 𝓛₀Y`
of the constant loops from this cocycle to the cocycle of a Brown model `N` of `𝓛₀Y`, up to the
homotopy `κ` between the comparison maps of `B` and `N`. Then, for the coefficients `i^* C_*(Ω𝓛₀Y)`,
the direct map `i_*` along `ψ` kills a nonzero class in some degree `-n`. -/
theorem DGMorseDatum.exists_ne_zero_homologyMap_rowFiniteDirectHom_constContractibleLoop_zmod_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
    [T2Space M] {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] {p : C(M, Y)} {y₀ : Y}
    (D : DGMorseDatum E p y₀ (ZMod 2))
    (hY : Nontrivial (π_ 2 Y y₀) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) Y y₀ ↦ a ^ 2)
    {K : Type*} {P : Type} {ind : P → ℤ}
    {B : BrownModel Y y₀ K (ZMod 2) (criticalPoints 𝓘(ℝ, E) D.morseFunction)
      fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction x : ℤ)}
    (hB : B.cocycle = D.barraudCorneaCocycle.toRowFinite)
    (N : BrownModel (contractibleLoops Y) (constContractibleLoop y₀) K (ZMod 2) P ind)
    (ψ : RowFiniteContinuationCocycle (D.barraudCorneaCocycle.toRowFinite.map
      (loopChainMap (ZMod 2) constContractibleLoop rfl)) N.cocycle)
    {κ : criticalPoints 𝓘(ℝ, E) D.morseFunction → cubicalChainModule
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2)}
    (hκ_mem : ∀ x : criticalPoints 𝓘(ℝ, E) D.morseFunction, κ x ∈ cubicalChainModuleGrading
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2)
        (-(manifoldMorseIndex 𝓘(ℝ, E) D.morseFunction x : ℤ) - 1))
    (hκ : ∀ x : criticalPoints 𝓘(ℝ, E) D.morseFunction, cubicalChainModuleDifferential
        (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K (ZMod 2) (κ x) +
        rowFiniteSignedMap (R := ZMod 2)
          (A := loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) (ZMod 2))
          (𝒜 := cubicalChainGrading
            (MooreLoopSpace (contractibleLoops Y) (constContractibleLoop y₀)) (ZMod 2)) κ
          ((D.barraudCorneaCocycle.toRowFinite.map
            (loopChainMap (ZMod 2) constContractibleLoop rfl)).m x) =
      cubicalChainModuleLinearMap (ZMod 2) (MoorePathFrom.map constContractibleLoop rfl)
          (B.comparison x) -
        Finsupp.linearCombination
          (loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) (ZMod 2))
          N.comparison (ψ.ν x)) :
    ∃ n : ℕ, ∃ z, (homologyMap (D.isAdapted.dgMorseComplexRowFiniteDirectHom D.isMorse D.level_ne
      D.subset_closure_range_level D.evalMap_eq constContractibleLoop rfl ψ
      (fibrationLocalSystem (ZMod 2) (ContinuousMap.const Unit (constContractibleLoop y₀))
        (constContractibleLoop y₀))) (-(n : ℤ))).hom z = 0 ∧ z ≠ 0 :=
  -- The statement for fixed Morse data is about the cocycle of the fields of `D`. It is
  -- `D.barraudCorneaCocycle` by `barraudCorneaCocycle_def`, which holds by `rfl`. The type of `ψ`
  -- depends on the cocycle, so `rw` cannot be used, and the hypotheses are passed as they are.
  D.isAdapted
    |>.exists_ne_zero_homologyMap_dgMorseComplexRowFiniteDirectHom_constContractibleLoop_zmod_two
      D.isMorse D.subset_closure_range_level D.evalMap_eq D.level_ne hB N ψ hκ_mem hκ hY

/-! ### The Umkehr map of a closed manifold -/

namespace DGMorseDatum.MapDatum

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {Y₀ : Type*} [TopologicalSpace Y₀] {p₀ : C(M, Y₀)} {x₀ : Y₀}
  {Y : Type} [TopologicalSpace Y] {p₁ : C(M', Y)} {y₀ : Y}
  {D₀ : DGMorseDatum E p₀ x₀ (ZMod 2)} {D₁ : DGMorseDatum E' p₁ y₀ (ZMod 2)}
  {j : C(M, M')} {g : C(Y₀, Y)} {Hj : (g.comp p₀).Homotopy (p₁.comp j)}

/-- **Some class killed by the constant loops survives the Umkehr map**, over `ℤ/2`. Let `T` be a
map datum along a continuous map `j : M → M'` between closed manifolds of the same dimension, with
`p₁ : M' → Y` a weak homotopy equivalence. By `TauCeti.DGMorseDatum.pathConnectedSpace` it follows
that `Y` and `M'` are path connected. Suppose that `j` does not kill the mod 2 fundamental class `μ`
of `M`, that is, that it has nonzero mod 2 degree, and that `π₂(Y, y₀)` is nontrivial or squaring is
not onto some `π_{ℓ+3}(Y, y₀)`. Let `B` be a Brown model of `Y` whose cocycle is the Barraud–Cornea
cocycle of the opposite of `D₁`, and let `ψ` lift the inclusion `i : Y → 𝓛₀Y` of the constant loops
from this cocycle to the cocycle of a Brown model `N` of `𝓛₀Y`, up to the homotopy `κ` between the
comparison maps of `B` and `N`. Then, for the coefficients `i^* C_*(Ω𝓛₀Y)`, in some degree `-n` the
kernel of the direct map `i_*` along `ψ` is not contained in the kernel of the Umkehr map `j_!` of
`T`. -/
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
  have := D₁.pathConnectedSpace hp₁
  have := hp₁.pathConnectedSpace_iff.2 this
  -- The degree is the coefficient of the image of `μ` in the fundamental class of `M'`.
  obtain ⟨ν, hν⟩ := exists_isFundamentalClass_of_two_eq_zero (M := M') (Λ := ZMod 2) (by decide)
    hdim.symm
  obtain ⟨d, hd, -⟩ := hν.existsUnique_eq_smul hdim.symm _
  obtain ⟨n, z, hz, hz₀⟩ :=
    D₁.neg.exists_ne_zero_homologyMap_rowFiniteDirectHom_constContractibleLoop_zmod_two hY hB N ψ
      hκ_mem hκ
  have hd₀ : d ≠ 0 := by
    rintro rfl
    exact hj (hd.trans (zero_smul _ ν))
  -- If `j_!` killed `z`, then so would `j_* j_! = d · Id`, with `d ≠ 0`.
  exact ⟨n, fun hle ↦ smul_ne_zero hd₀ hz₀ (smul_eq_zero_of_homologyMap_comp_eq_smul_id _ _ _ _
      (T.homologyMap_umkehrHom_comp_directHom_eq_smul hg hp₁ hdim hμ hν hd _ _) (hle hz))⟩

end DGMorseDatum.MapDatum

/-! ### The Umkehr map of a sublevel -/

/-- **Some class killed by the constant loops survives the Umkehr map of a sublevel**, over
`ℤ/2`. Let `f₀` and `f₁` be Morse functions on closed connected manifolds `M` and `M'`, `j : M → M'`
a continuous map, and `u : S → M` a map from a closed manifold of the dimension `n` of `M'`, with
`f₀ ∘ u < b`. Suppose that `j ∘ u` is not zero on `H_n(-; ℤ/2)`, and that `π₂(M')` is nontrivial or
squaring is not onto some `π_{ℓ+3}(M')`. Then there are DG Morse data with these Morse functions and
a map datum `T` along `j` with the following property. Let `B` be a Brown model of `M'` whose
cocycle is the Barraud–Cornea cocycle of `-f₁`, that of the opposite datum, and let `ψ` lift the
inclusion `i : M' → 𝓛₀M'` of the constant loops from this cocycle to the cocycle of a Brown model
`N` of `𝓛₀M'`, up to the homotopy `κ` between the comparison maps of `B` and `N`. Then, for the
coefficients `i^* C_*(Ω𝓛₀M')`, in some degree `-n` the kernel of the direct map `i_*` along `ψ` is
not contained in the kernel of the Umkehr map `(j|_W)_!` of the restriction of `j` to
`W = {f₀ ≤ b}`. For every `N`, such `B`, `ψ` and `κ` exist by
`TauCeti.DGMorseDatum.exists_rowFiniteContinuationCocycle_map_homotopy`.

This holds for every real `b`, and the target of `(j|_W)_!` is the homology of the superlevel
complex of `-f₀` at `-b`. For a regular value `b`, `W` is a compact manifold with boundary, and the
target is the homology of `(W, ∂W)` with coefficients in `j^* i^* C_*(Ω𝓛₀M')`. -/
theorem IsMorse.exists_mapDatum_not_ker_directHom_le_ker_homologyMap_sublevelUmkehrHom_zmod_two
    {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {S : Type} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] [CompactSpace S]
    [T2Space S]
    {M : Type} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    {M' : Type} [TopologicalSpace M'] [ChartedSpace E'' M'] [IsManifold 𝓘(ℝ, E'') ∞ M']
    [CompactSpace M'] [T2Space M'] [ConnectedSpace M'] {f₀ : M → ℝ} {f₁ : M' → ℝ}
    (hf₀ : IsMorse 𝓘(ℝ, E') f₀) (hf₁ : IsMorse 𝓘(ℝ, E'') f₁)
    (hdim : finrank ℝ E = finrank ℝ E'') (u : C(S, M)) (j : C(M, M')) {b : ℝ}
    (hb : ∀ x, f₀ (u x) < b)
    (hju : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat (ZMod 2)) (finrank ℝ E)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom (j.comp u)) ≠ 0) (x₀ : M)
    (hM' : Nontrivial (π_ 2 M' (j x₀)) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) M' (j x₀) ↦ a ^ 2) :
    ∃ (D₀ : DGMorseDatum E' (.id M) x₀ (ZMod 2)) (D₁ : DGMorseDatum E'' (.id M') (j x₀) (ZMod 2))
      (T : D₀.MapDatum D₁ j j (.refl _)),
      D₀.morseFunction = f₀ ∧ D₁.morseFunction = f₁ ∧
      ∀ [DecidableEq (criticalPoints 𝓘(ℝ, E') D₀.morseFunction)]
        [DecidableEq (criticalPoints 𝓘(ℝ, E') (-D₀.morseFunction))]
        {K : Type*} {P : Type} {ind : P → ℤ}
        {B : BrownModel M' (j x₀) K (ZMod 2) (criticalPoints 𝓘(ℝ, E'') (-D₁.morseFunction))
          fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E'') (-D₁.morseFunction) x : ℤ)}
        (_ : B.cocycle = D₁.neg.barraudCorneaCocycle.toRowFinite)
        (N : BrownModel (contractibleLoops M') (constContractibleLoop (j x₀)) K (ZMod 2) P ind)
        (ψ : RowFiniteContinuationCocycle (D₁.neg.barraudCorneaCocycle.toRowFinite.map
          (loopChainMap (ZMod 2) constContractibleLoop rfl)) N.cocycle)
        {κ : criticalPoints 𝓘(ℝ, E'') (-D₁.morseFunction) → cubicalChainModule
          (MoorePathFrom (contractibleLoops M') (constContractibleLoop (j x₀))) K (ZMod 2)}
        (_ : ∀ x : criticalPoints 𝓘(ℝ, E'') (-D₁.morseFunction), κ x ∈ cubicalChainModuleGrading
          (MoorePathFrom (contractibleLoops M') (constContractibleLoop (j x₀))) K (ZMod 2)
            (-(manifoldMorseIndex 𝓘(ℝ, E'') (-D₁.morseFunction) x : ℤ) - 1))
        (_ : ∀ x : criticalPoints 𝓘(ℝ, E'') (-D₁.morseFunction), cubicalChainModuleDifferential
            (MoorePathFrom (contractibleLoops M') (constContractibleLoop (j x₀))) K (ZMod 2) (κ x) +
            rowFiniteSignedMap (R := ZMod 2)
              (A := loopChainAlgebra (contractibleLoops M') (constContractibleLoop (j x₀)) (ZMod 2))
              (𝒜 := cubicalChainGrading
                (MooreLoopSpace (contractibleLoops M') (constContractibleLoop (j x₀))) (ZMod 2)) κ
              ((D₁.neg.barraudCorneaCocycle.toRowFinite.map
                (loopChainMap (ZMod 2) constContractibleLoop rfl)).m x) =
          cubicalChainModuleLinearMap (ZMod 2) (MoorePathFrom.map constContractibleLoop rfl)
              (B.comparison x) -
            Finsupp.linearCombination
              (loopChainAlgebra (contractibleLoops M') (constContractibleLoop (j x₀)) (ZMod 2))
              N.comparison (ψ.ν x)),
        ∃ n : ℕ,
          ¬ LinearMap.ker (homologyMap (D₁.neg.isAdapted.dgMorseComplexRowFiniteDirectHom
              D₁.neg.isMorse D₁.neg.level_ne D₁.neg.subset_closure_range_level D₁.neg.evalMap_eq
              constContractibleLoop rfl ψ (fibrationLocalSystem (ZMod 2)
                (ContinuousMap.const Unit (constContractibleLoop (j x₀)))
                (constContractibleLoop (j x₀)))) (-(n : ℤ))).hom ≤
            LinearMap.ker (homologyMap ((T.sublevelUmkehrHom rfl b).app
              ((DGLocalSystem.pullback (ZMod 2) constContractibleLoop rfl).obj
                (fibrationLocalSystem (ZMod 2)
                  (ContinuousMap.const Unit (constContractibleLoop (j x₀)))
                  (constContractibleLoop (j x₀))))) (-(n : ℤ))).hom := by
  obtain ⟨D₀, D₁, T, h₀, h₁, hT⟩ :=
    hf₀.exists_mapDatum_homologyMap_sublevelUmkehrHom_injective_zmod_two hf₁ hdim u j hb hju x₀
  refine ⟨D₀, D₁, T, h₀, h₁, ?_⟩
  intro _ _ _ _ _ _ hB N ψ _ hκ_mem hκ
  have := D₁.pathConnectedSpace .id
  obtain ⟨n, z, hz, hz₀⟩ :=
    D₁.neg.exists_ne_zero_homologyMap_rowFiniteDirectHom_constContractibleLoop_zmod_two hM' hB N ψ
      hκ_mem hκ
  exact ⟨n, fun hle ↦ hz₀ ((injective_iff_map_eq_zero _).1 (hT _ _) z (hle hz))⟩

end TauCeti
