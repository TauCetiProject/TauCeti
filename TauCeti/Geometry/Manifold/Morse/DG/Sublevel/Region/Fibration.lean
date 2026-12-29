/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.CochainMap
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.CellEvaluation
public import TauCeti.Topology.PathSpace.Moore.Replacement.Append.Pullback

/-!
# The fibration comparison of the DG Morse complex of a saturated region

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, `W` a region of `M` saturated for the sublevels of `f`, and `θ : W → Y` a map
sending the critical points in `W` to one point `y₀`. It need not extend to `M`, and it need not be
a homotopy equivalence. The coefficients of the DG Morse complex of `W`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionComplex`) are DG local systems on `(Y, y₀)`, for
instance the chains `C_*(F')` on the fibre over `y₀` of the Moore-path replacement `Z' → Y` of a map
`p : Z → Y` (`TauCeti.fibrationLocalSystem`). This file compares this complex with the chains on the
homotopy pullback of `θ` and `p`,

`W ×_Y Z' = {(w, (z, γ)) | γ a Moore path from p z to θ w}`

(`TauCeti.MooreReplacementPullback p θ`). Let `Γ` be a cell chain system on the Latour cells of `f`,
the compactified unstable manifolds. A point of the cell of a critical point `x` in `W`, a broken
half-trajectory from `x` to a point `w` of `W`, gives a Moore path `δ` from `y₀` to `θ w`
(`TauCeti.IsAdaptedPseudoGradient.regionCellEvaluation`), and appending it moves a point `(z, γ)` of
the fibre `F'` to the point `(w, (z, γ ⋆ δ))` of the homotopy pullback. The **fibration
comparison**

`C_*(F') ⊗ ⟨Crit f ∩ W⟩ ⟶ C_*(W ×_Y Z')`,  `σ ⊗ x ↦ append_*(σ × Γ(x))`

(`TauCeti.IsAdaptedPseudoGradient.regionFibrationComparison`) commutes with the differentials,
preserves the sublevels of `f`, and is natural in maps over `Y`. Read as a cochain map
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionFibrationHom`), it induces a map from the DG Morse
homology of `W` in degree `-n` with coefficients in `C_*(F')` to `H_n(W ×_Y Z')`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRegionFibrationHomologyMap`).

For `Z` a point mapping to `y₀`, the homotopy pullback is the pulled-back path fibration
`θ^*P_{y₀} Y`. When `θ` is the restriction of a map of `M` sending every critical point to `y₀`,
the comparison followed by the projection `W ×_Y Z' → Z'` is the fibration comparison of the DG
Morse complex of `M` (`TauCeti.IsAdaptedPseudoGradient.morseFibrationComparison`) on the critical
points in `W`. Over the whole of a closed manifold and for a weak homotopy equivalence `θ`, the
fibration theorem of Barraud, Damian, Humilière and Oancea says that the latter is a
quasi-isomorphism for chains representing the fundamental classes of the cells. The corresponding
statement for a union `W` of path components of a strict sublevel `{f < b}`, where `θ` is any map
sending the critical points in `W` to `y₀`, is proved in
`TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration.QuasiIso`.

Such regions occur for the finite-dimensional approximations of a free loop space `𝓛M`: the
broken geodesic through a tuple of points is defined on an energy sublevel of a power of `M` only.
The homotopy pullback is then the part over this approximation of a space over `𝓛M`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionFibrationComparison`: the comparison, on finitely supported coefficient vectors.
* `dgMorseRegionFibrationHom`: the comparison as a cochain map from the DG Morse complex of `W`.
* `dgMorseRegionFibrationHomologyMap`: the induced map from DG Morse homology to the homology of the
  homotopy pullback.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `regionFibrationComparison_coefficientDifferential`: the comparison commutes with the
  differentials.
* `regionFibrationComparison_mem_cubicalChainModuleSupportedIn`: it preserves sublevels.
* `cubicalChainModuleLinearMap_pullbackSnd_regionFibrationComparison`: when `θ` extends to `M`, it
  lifts the fibration comparison of `M`.
* `dgMorseRegionComplexFunctor_map_comp_dgMorseRegionFibrationHom`,
  `homologyMap_dgMorseRegionComplexFunctor_map_dgMorseRegionFibrationHomologyMap`: naturality in
  maps over `Y`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The comparison on coefficient vectors -/

section Comparison

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (h : hX.IsMorseSmale)
  {Y : Type u} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  {Z Z'' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'']

/-- **The fibration comparison of a saturated region** `W`, for a cell chain system `Γ` on the
Latour cells and a map `p : Z → Y`: the map `C_*(F'_{y₀}) ⊗ ⟨Crit f ∩ W⟩ → C_*(W ×_Y Z')` from the
DG Morse complex of `W` with coefficients in the DG local system `C_*(F'_{y₀})` of `p`, written on
finitely supported coefficient vectors, to the chains on the homotopy pullback of `θ` and `p`. A
coefficient `σ` at the critical point `x` goes to the push-forward, along appending paths from `y₀`,
of the cross product of `σ` with the chain of the Latour cell of `x`, evaluated into the
pulled-back path fibration. -/
def regionFibrationComparison (p : C(Z, Y)) :
    (criticalPointsIn 𝓘(ℝ, E) f W →₀
        cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) →ₗ[R]
      cubicalChainModule (MooreReplacementPullback p θ) K R :=
  coefficientPairing ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain
      (hX.regionCellEvaluation hf hdense hW hc h hθ) K)
    (MooreReplacementPullback.appendFromMap p θ y₀)

/-- The fibration comparison of a saturated region is the pairing of coefficient vectors with the
evaluated Latour cells along appending paths. -/
theorem regionFibrationComparison_def (p : C(Z, Y)) :
    hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p =
      coefficientPairing ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain
        (hX.regionCellEvaluation hf hdense hW hc h hθ) K)
        (MooreReplacementPullback.appendFromMap p θ y₀) :=
  (rfl)

/-- The comparison of a coefficient `σ` at a single critical point `x` appends the evaluated chain
of the Latour cell of `x` to `σ`. -/
@[simp]
theorem regionFibrationComparison_single (p : C(Z, Y)) (x : criticalPointsIn 𝓘(ℝ, E) f W)
    (σ : cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p (Finsupp.single x σ) =
      cubicalChainPairing (MooreLoopSpace Y y₀) K R (MooreReplacementPullback.appendFromMap p θ y₀)
        σ ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain
          (hX.regionCellEvaluation hf hdense hW hc h hθ) K x) :=
  coefficientPairing_single _ _ x σ

/-- **The fibration comparison of a saturated region commutes with the differentials**, the twisted
differential of the Barraud–Cornea cocycle of `W`, with coefficients in the DG local system of `p`,
and the boundary of chains on the homotopy pullback. -/
theorem regionFibrationComparison_coefficientDifferential (p : C(Z, Y))
    (u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p
        ((hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
            (MooreLoopSpace Y y₀) R) u) =
      cubicalChainModuleDifferential (MooreReplacementPullback p θ) K R
        (hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u) :=
  coefficientPairing_coefficientDifferential _
    (hX.linearCombination_evaluatedChain_regionCellEvaluation hf hdense hW hc h hθ K Γ)
    MooreReplacementPullback.appendFromMap_op_smul u

/-- **The fibration comparison of a saturated region preserves sublevels**: the Latour cell of `x`
lies in `{f ≤ f x}`, so a vector supported on the critical points in `{f ≤ b}` goes to a chain on
the part of the homotopy pullback over `{f ≤ b}`. -/
theorem regionFibrationComparison_mem_cubicalChainModuleSupportedIn (p : C(Z, Y)) {b : ℝ}
    {u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R}
    (hu : ∀ x ∈ u.support, f x ≤ b) :
    hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u ∈
      cubicalChainModuleSupportedIn K R
        {y : MooreReplacementPullback p θ | f y.fst ≤ b} := by
  refine coefficientPairing_mem_cubicalChainModuleSupportedIn
    (T := {y : MoorePathPullback θ y₀ | f y.point ≤ b}) (fun x y hy ↦ ?_) fun x hx ↦
      CellChainSystem.evaluatedChain_mem_cubicalChainModuleSupportedIn _ fun v ↦ ?_
  · rwa [mem_ofPred_eq, MooreReplacementPullback.fst_appendFromMap]
  · rw [mem_ofPred_eq, coe_point_regionCellEvaluation]
    exact (hX.value_fst_le_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 v.property)).trans (hu x hx)

/-- **Naturality of the fibration comparison of a saturated region in maps over `Y`.** Let
`g : Z → Z''` be a map over `Y`, from `p` to `p''`. The comparison of `p''` on the coefficients
pushed forward along the induced map of fibres is the push-forward, along the induced map of
homotopy pullbacks, of the comparison of `p`. -/
theorem regionFibrationComparison_mapRange {p : C(Z, Y)} {p'' : C(Z'', Y)} (g : C(Z, Z''))
    (hg : p''.comp g = p)
    (u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p'' (Finsupp.mapRange.linearMap
        (cubicalChainModuleLinearMap R (MooreReplacement.Fiber.map g hg)) u) =
      cubicalChainModuleLinearMap R (MooreReplacementPullback.mapOver θ g hg)
        (hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u) := by
  rw [regionFibrationComparison_def, regionFibrationComparison_def,
    coefficientPairing_mapRange_cubicalChainModuleLinearMap,
    cubicalChainModuleLinearMap_coefficientPairing,
    MooreReplacementPullback.mapOver_comp_appendFromMap]

/-- **Compatibility with the fibration comparison of the manifold.** Let `θ` be the restriction to
`W` of a map `θ'` of the whole manifold sending every critical point to `y₀`. Followed by the
projection of the homotopy pullback to the total space `Z'` of the Moore-path replacement of `p`,
the fibration comparison of `W` is the fibration comparison of the DG Morse complex of `M` on the
vectors supported on the critical points in `W`. -/
theorem cubicalChainModuleLinearMap_pullbackSnd_regionFibrationComparison {Z : Type u}
    [TopologicalSpace Z] {θ' : C(M, Y)} (hθ' : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ' x = y₀)
    (hθθ' : ∀ m : W, θ m = θ' m) (p : C(Z, Y))
    (u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    cubicalChainModuleLinearMap R (ContinuousMap.pullbackSnd θ (MooreReplacement.endpoint p))
        (hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u) =
      hX.morseFibrationComparison h hf hc hdense hθ' K Γ p (u.mapDomain Subtype.val) := by
  rw [regionFibrationComparison_def, cubicalChainModuleLinearMap_coefficientPairing,
    MooreReplacementPullback.pullbackSnd_comp_appendFromMap,
    ← coefficientPairing_cubicalChainModuleLinearMap_comp]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, hu, hv, Finsupp.mapDomain_add, map_add]
  | single x σ =>
    rw [Finsupp.mapDomain_single, coefficientPairing_single, morseFibrationComparison_single,
      Function.comp_apply, CellChainSystem.cubicalChainModuleLinearMap_evaluatedChain]
    refine congrArg _ ((cubicalChainModuleEquiv _ K R).injective ?_)
    rw [CellChainSystem.cubicalChainModuleEquiv_evaluatedChain,
      CellChainSystem.cubicalChainModuleEquiv_evaluatedChain, regionCellChainSystem_chain]
    exact congrArg (cubicalChainSumMap R · (Γ.chain x)) (ContinuousMap.ext fun v ↦
      hX.toMoorePathFrom_regionCellEvaluation hf hdense hW hc h hθ hθ' hθθ' x v)

end Comparison

/-! ### The comparison as a cochain map -/

section CochainMap

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (h : hX.IsMorseSmale)
  {Y : Type u} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  {Z Z'' : Type u} [TopologicalSpace Z] [TopologicalSpace Z'']

/-- **The fibration comparison of a saturated region as a cochain map**, from the DG Morse complex
of `W` with coefficients in the DG local system `C_*(F'_{y₀})` of a map `p : Z → Y` to the
normalized cubical chain complex of the homotopy pullback `W ×_Y Z'` of `θ` and `p`, reindexed as a
cochain complex in nonpositive degrees. -/
def dgMorseRegionFibrationHom (p : C(Z, Y)) :
    hX.dgMorseRegionComplex hf hdense hW hc hθ S (fibrationLocalSystem R p y₀) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacementPullback p θ))).extend
        ComplexShape.embeddingDownNat :=
  ((hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).twistedCochainComplexIsoToRowFinite
      (fibrationLocalSystem R p y₀).isDGRightModule).hom ≫
    coefficientPairingCochainMap (K := Unit) _
      ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain_mem)
      (hX.linearCombination_evaluatedChain_regionCellEvaluation hf hdense hW hc h hθ Unit Γ)
      (MooreReplacementPullback.appendFromMap_op_smul (p := p))

/-- The fibration comparison of a saturated region on complexes is the identification of the DG
Morse complex with the complex of finitely supported coefficient vectors, followed by the pairing
with the evaluated Latour cells. -/
theorem dgMorseRegionFibrationHom_def (p : C(Z, Y)) :
    hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p =
      ((hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).twistedCochainComplexIsoToRowFinite
          (fibrationLocalSystem R p y₀).isDGRightModule).hom ≫
        coefficientPairingCochainMap (K := Unit) _
          ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain_mem)
          (hX.linearCombination_evaluatedChain_regionCellEvaluation hf hdense hW hc h hθ Unit Γ)
          (MooreReplacementPullback.appendFromMap_op_smul (p := p)) :=
  (rfl)

/-- The cochain map `TauCeti.IsAdaptedPseudoGradient.dgMorseRegionFibrationHom` sends a coefficient
vector of total degree `-n`, a function on the critical points in `W`, to its image under
`TauCeti.IsAdaptedPseudoGradient.regionFibrationComparison`, a chain of dimension `n`. -/
theorem dgMorseRegionFibrationHom_f_apply (p : C(Z, Y)) {n : ℕ} {i : ℤ}
    (hi : ComplexShape.embeddingDownNat.f n = i)
    (x : (hX.dgMorseRegionComplex hf hdense hW hc hθ S (fibrationLocalSystem R p y₀)).X i) :
    cubicalChainModuleLof (MooreReplacementPullback p θ) Unit R n
      ((((normalizedCubicalChainComplex R).obj
        (TopCat.of (MooreReplacementPullback p θ))).extendXIso ComplexShape.embeddingDownNat hi).hom
          (((hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p).f i).hom x)) =
      hX.regionFibrationComparison hf hdense hW hc h hθ Unit Γ p
        ((Finsupp.linearEquivFunOnFinite R _ _).symm
          (twistedCochainComplexXEquiv
            (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).mem_graded
            (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).twisting
            (fibrationLocalSystem R p y₀).isDGRightModule i x)) := by
  rw [regionFibrationComparison_def]
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseRegionComplex`, which
  -- `rw` does not see through, so the two evaluations are composed as terms.
  exact (coefficientPairingCochainMap_f_apply _ _ _ _ hi _).trans (congrArg _
    (TwistingCocycle.coefficientCochainComplexXEquiv_twistedCochainComplexIsoToRowFinite_hom_f_apply
      _ _ i x))

/-- **Naturality of the fibration comparison of a saturated region in maps over `Y`**, on
complexes: for a map `l : Z → Z''` over `Y`, the morphism of DG Morse complexes induced by the
morphism of DG local systems of `l` corresponds to the map of homotopy pullbacks induced by `l`. -/
@[reassoc]
theorem dgMorseRegionComplexFunctor_map_comp_dgMorseRegionFibrationHom {p : C(Z, Y)}
    {q : C(Z'', Y)} (l : C(Z, Z'')) (hl : q.comp l = p) :
    (hX.dgMorseRegionComplexFunctor hf hdense hW hc hθ S).map (fibrationLocalSystemMap R l hl) ≫
        hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ q =
      hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          (MooreReplacementPullback.mapOver θ l hl))) ComplexShape.embeddingDownNat := by
  have hpair := coefficientCochainComplexMap_comp_coefficientPairingCochainMap_eq_comp_extendMap
    (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite
    ((hX.regionCellChainSystem hf hdense hW hc Γ).evaluatedChain_mem)
    (hX.linearCombination_evaluatedChain_regionCellEvaluation hf hdense hW hc h hθ Unit Γ)
    MooreReplacementPullback.appendFromMap_op_smul (MooreReplacement.Fiber.map l hl)
    (fibrationLocalSystemMap R l hl) (fibrationLocalSystemMap_apply R l hl)
    MooreReplacementPullback.appendFromMap_op_smul _
    (MooreReplacementPullback.mapOver_comp_appendFromMap l hl).symm
  -- The DG Morse complex is the twisted complex only up to unfolding `dgMorseRegionComplex`, so the
  -- two naturality squares are pasted as terms.
  exact (Category.assoc _ _ _).symm.trans <| (eq_whisker
    ((hX.regionBarraudCorneaCocycle hf hdense hW hc hθ
      S).twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap
        (fibrationLocalSystem R p y₀).isDGRightModule (fibrationLocalSystem R q y₀).isDGRightModule
        (fibrationLocalSystemMap R l hl)).symm _).trans <|
    (Category.assoc _ _ _).trans <| (whisker_eq _ hpair).trans (Category.assoc _ _ _).symm

/-- **The fibration comparison of a saturated region on homology**: the map from the DG Morse
homology of `W` in degree `-n`, with coefficients in the DG local system `C_*(F'_{y₀})` of a map
`p : Z → Y`, to the cubical singular homology `H_n(W ×_Y Z')` of the homotopy pullback of `θ` and
`p`. -/
def dgMorseRegionFibrationHomologyMap (p : C(Z, Y)) (n : ℕ) :
    (hX.dgMorseRegionComplex hf hdense hW hc hθ S (fibrationLocalSystem R p y₀)).homology (-n) ⟶
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of (MooreReplacementPullback p θ))).homology n :=
  homologyMap (hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p) (-n) ≫
    (((normalizedCubicalChainComplex R).obj
      (TopCat.of (MooreReplacementPullback p θ))).extendHomologyIso
        ComplexShape.embeddingDownNat rfl).hom

/-- The fibration comparison of a saturated region on homology is the map induced by the comparison
of complexes, followed by the identification of the homology of the reindexed chain complex. -/
theorem dgMorseRegionFibrationHomologyMap_def (p : C(Z, Y)) (n : ℕ) :
    hX.dgMorseRegionFibrationHomologyMap hf hdense hW hc h hθ Γ p n =
      homologyMap (hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p) (-n) ≫
        (((normalizedCubicalChainComplex R).obj
          (TopCat.of (MooreReplacementPullback p θ))).extendHomologyIso
            ComplexShape.embeddingDownNat rfl).hom :=
  (rfl)

/-- When the fibration comparison of a saturated region is a quasi-isomorphism, it is an isomorphism
on homology. -/
theorem isIso_dgMorseRegionFibrationHomologyMap_of_quasiIso {p : C(Z, Y)}
    (hq : QuasiIso (hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p)) (n : ℕ) :
    IsIso (hX.dgMorseRegionFibrationHomologyMap hf hdense hW hc h hθ Γ p n) := by
  rw [dgMorseRegionFibrationHomologyMap_def]
  infer_instance

/-- **Naturality of the fibration comparison of a saturated region in maps over `Y`**, on homology:
for a map `l : Z → Z''` over `Y`, the map of DG Morse homology induced by the morphism of DG local
systems of `l` corresponds to the map which `l` induces on the homology of the homotopy
pullbacks. -/
@[reassoc]
theorem homologyMap_dgMorseRegionComplexFunctor_map_dgMorseRegionFibrationHomologyMap {p : C(Z, Y)}
    {q : C(Z'', Y)} (l : C(Z, Z'')) (hl : q.comp l = p) (n : ℕ) :
    homologyMap ((hX.dgMorseRegionComplexFunctor hf hdense hW hc hθ S).map
        (fibrationLocalSystemMap R l hl)) (-n) ≫
        hX.dgMorseRegionFibrationHomologyMap hf hdense hW hc h hθ Γ q n =
      hX.dgMorseRegionFibrationHomologyMap hf hdense hW hc h hθ Γ p n ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (MooreReplacementPullback.mapOver θ l hl))) n := by
  have hnat := (homologyMap_comp _ _ _).symm.trans <| (congrArg (homologyMap · (-(n : ℤ)))
    (hX.dgMorseRegionComplexFunctor_map_comp_dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ l
      hl)).trans (homologyMap_comp _ _ _)
  rw [dgMorseRegionFibrationHomologyMap_def, dgMorseRegionFibrationHomologyMap_def, Category.assoc,
    ← extendHomologyIso_hom_naturality]
  -- The value of the functor at a DG local system is the DG Morse complex only up to unfolding, so
  -- the squares are pasted as terms.
  exact (Category.assoc _ _ _).symm.trans <| (eq_whisker hnat _).trans (Category.assoc _ _ _)

end CochainMap

end IsAdaptedPseudoGradient

end TauCeti
