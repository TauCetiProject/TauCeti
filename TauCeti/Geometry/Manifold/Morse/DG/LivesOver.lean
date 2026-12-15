/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.LivesOver
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration

/-!
# Classes living over the fundamental class, read on the DG Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, `θ : M → Y` a map sending every critical point to one point `y₀`, and `Γ` a cell
chain system on the Latour cells. Suppose `hε`: the augmentation of the DG Morse complex with
loop-chain coefficients, formed from the cells of `Γ` evaluated into the Moore paths from `y₀`, is a
quasi-isomorphism onto `R`. This is a hypothesis on the chosen chain system, not a consequence of
the contractibility of the based path space. Under it the Barraud–Cornea cocycle with the evaluated
Latour cells is a Brown model at `y₀`
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`). Its fibration comparison is the Morse
fibration comparison

`Ψ : C_*(F'_{y₀}) ⊗ ⟨Crit f⟩ → C_*(Z')`

from the DG Morse complex with coefficients in the chains on the fibre of the Moore-path
replacement `Z'` of a map `p : Z → Y` (`TauCeti.IsAdaptedPseudoGradient.morseFibrationComparison`).

Let `Y` carry a CW structure whose `n`-skeleton is all of `Y`, with a single `n`-cell `j`, and
suppose that the critical points of `f` have index at most `n`, with a single critical point
`x_max` of index `n`, as for a Morse function on a closed `n`-manifold with a unique maximum. Then
the classes of the total space living over the fundamental class of the base
(`TauCeti.LivesOverFundamentalClass`, localized at the fibre over the centre of `j`) are read off
the DG Morse complex: for a cycle `u` of the DG Morse complex, the class of `Ψ u` lives over the
fundamental class exactly when the coefficient `u_{x_max}` of `u` at the maximum is not a boundary
of `C_*(F'_{y₀})`, and for a Hurewicz fibration `p` the same holds for the classes of `Z` itself.
This is the chain characterization of Barraud, Damian, Humilière and Oancea (Proposition 2.5) on
the DG Morse complex, for the DG local system of chains on the fibre (their Example 2.4). It is the
Morse case of the same statement for every Brown model
(`TauCeti.BrownModel.livesOverFundamentalClass_iff_notMem_range`), which compares the Morse model
with Brown's model of the CW structure.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `livesOverFundamentalClass_endpoint_iff_notMem_range_of_morseFibrationComparison`: the criterion
  for the classes of the Moore-path replacement `Z'`, for any map `p`.
* `livesOverFundamentalClass_iff_notMem_range_of_morseFibrationComparison`: the criterion for the
  classes of `Z`, for a Hurewicz fibration `p`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Example 2.4 and
  Proposition 2.5.
-/

public section

open Set Topology Topology.RelCWComplex
open scoped Manifold ContDiff

namespace TauCeti

namespace IsAdaptedPseudoGradient

open MooreReplacement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] [T2Space Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) {W : Set Y} [CWComplex W]
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  (hτ : ∀ (n : ℕ) (j : cell W n), Nonempty (MoorePathBetween Y y₀ (map n j 0)))
  {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)}

include hε hτ in
/-- **The chain characterization of classes living over the fundamental class, on the Moore-path
replacement, read on the DG Morse complex** (Barraud–Damian–Humilière–Oancea, Proposition 2.5, for
the chains on the fibre). Suppose `hε`, the hypothesis of
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`: the augmentation of the DG Morse complex with
loop-chain coefficients, formed from the evaluated Latour cells of `Γ`, is a quasi-isomorphism onto
`R`. Let `W ⊆ Y` be a CW complex whose `n`-skeleton is all of `Y`, with a single `n`-cell `j`, such
that Moore paths from `y₀` to the centres of its cells exist (`hτ`), and suppose that the critical
points of `f` have index at most `n`, with a single critical point `x_max` of index `n`. Let `u` be
a cycle of the DG Morse complex with coefficients in the chains on the fibre `F'_{y₀}` of a map
`p : Z → Y`, whose image under the Morse fibration comparison is a cubical `k`-cycle `z` of the
Moore-path replacement `Z'`. Then the singular class of `z` lives over the fundamental class at the
centre of `j`, for the end point map `Z' → Y`, exactly when the coefficient of `u` at `x_max` is not
a boundary of the chains on `F'_{y₀}`. -/
theorem livesOverFundamentalClass_endpoint_iff_notMem_range_of_morseFibrationComparison {n : ℕ}
    (hB : (skeletonLT W ((n + 1 : ℕ) : ℕ∞) : Set Y) = univ) [Subsingleton (cell W n)]
    (j : cell W n) (hind : ∀ x, ind x ≤ n) {xmax : criticalPoints 𝓘(ℝ, E) f} (hx : ind xmax = n)
    (hxu : ∀ x, ind x = n → x = xmax)
    {u : criticalPoints 𝓘(ℝ, E) f →₀ cubicalChainModule (Fiber p y₀) (MooreLoopSpace Y y₀) R}
    (hu : (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p y₀) (MooreLoopSpace Y y₀) R) u = 0) {k : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : hX.morseFibrationComparison h hf hc hdense hθ K Γ p u =
      cubicalChainModuleLof (MooreReplacement p) K R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z))) :
    LivesOverFundamentalClass (ModuleCat.of R R) (endpoint p) (map n j 0)
        ((singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
          ((((normalizedCubicalChainComplex R).obj
            (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) ↔
      u xmax ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p y₀) (MooreLoopSpace Y y₀) R) := by
  rw [← hX.fibrationComparison_morseBrownModel h hf hc hdense hθ K Γ hε] at hz
  rw [← hX.morseBrownModel_cocycle h hf hc hdense hθ K Γ hε] at hu
  exact BrownModel.livesOverFundamentalClass_endpoint_iff_notMem_range hτ
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε) hB j hind hx hxu hu z hz

include hε hτ in
/-- **The chain characterization of classes living over the fundamental class, read on the DG Morse
complex** (Barraud–Damian–Humilière–Oancea, Proposition 2.5, for the chains on the fibre). Suppose
`hε`, the hypothesis of `TauCeti.IsAdaptedPseudoGradient.morseBrownModel`: the augmentation of the
DG Morse complex with loop-chain coefficients, formed from the evaluated Latour cells of `Γ`, is a
quasi-isomorphism onto `R`. Let `p : Z → Y` be a Hurewicz fibration and `W ⊆ Y` a CW complex whose
`n`-skeleton is all of `Y`, with a single `n`-cell `j`, such that Moore paths from `y₀` to the
centres of its cells exist (`hτ`), and suppose that the critical points of `f` have index at most
`n`, with a single critical point `x_max` of index `n`. Let `u` be a cycle of the DG Morse complex
with coefficients in the chains on the fibre `F'_{y₀}` of the Moore-path replacement `Z'`, whose
image under the Morse fibration comparison is a cubical `k`-cycle `z` of `Z'`. A class `α ∈ Hₖ(Z)`
whose image under the inclusion `Z → Z'` is the singular class of `z` lives over the fundamental
class at the centre of `j` exactly when the coefficient of `u` at `x_max` is not a boundary of the
chains on `F'_{y₀}`, that is, when its class in the homology of the fibre is nonzero. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_morseFibrationComparison
    (hp : IsHurewiczFibration.{0} p) {n : ℕ}
    (hB : (skeletonLT W ((n + 1 : ℕ) : ℕ∞) : Set Y) = univ) [Subsingleton (cell W n)]
    (j : cell W n) (hind : ∀ x, ind x ≤ n) {xmax : criticalPoints 𝓘(ℝ, E) f} (hx : ind xmax = n)
    (hxu : ∀ x, ind x = n → x = xmax)
    {u : criticalPoints 𝓘(ℝ, E) f →₀ cubicalChainModule (Fiber p y₀) (MooreLoopSpace Y y₀) R}
    (hu : (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p y₀) (MooreLoopSpace Y y₀) R) u = 0) {k : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : hX.morseFibrationComparison h hf hc hdense hθ K Γ p u =
      cubicalChainModuleLof (MooreReplacement p) K R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z)))
    {α : ((TopCat.toSSet.obj (TopCat.of Z)).homology (ModuleCat.of R R) k : ModuleCat R)}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (incl p))) (ModuleCat.of R R) k).hom
        α =
      (singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
        ((((normalizedCubicalChainComplex R).obj
          (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) :
    LivesOverFundamentalClass (ModuleCat.of R R) p (map n j 0) α ↔
      u xmax ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p y₀) (MooreLoopSpace Y y₀) R) := by
  rw [← hX.fibrationComparison_morseBrownModel h hf hc hdense hθ K Γ hε] at hz
  rw [← hX.morseBrownModel_cocycle h hf hc hdense hθ K Γ hε] at hu
  exact (hX.morseBrownModel h hf hc hdense hθ K Γ hε).livesOverFundamentalClass_iff_notMem_range
    hτ hp hB j hind hx hxu hu z hz hα

end IsAdaptedPseudoGradient

end TauCeti
