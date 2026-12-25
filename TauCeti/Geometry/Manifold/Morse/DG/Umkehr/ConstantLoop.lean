/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.RowFinite
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.IntegralDegree
import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.ModTwoDegree

/-!
# A class killed by the constant loops that survives the Umkehr map

Let `φ : M → M'` be a map of degree `d` between closed manifolds of the same dimension, with `M'`
connected, and let `θ : M' → Y` be a map to a path-connected space that sends all critical points to
one point, through which the DG Morse complex of `M'` computes the homology of `Y` with DG
coefficients, for instance the map that collapses a tree through the critical points. Write
`i : Y → 𝓛₀Y` for the inclusion of the constant loops into the contractible free loops
(`TauCeti.constContractibleLoop`), and `𝓕 = C_*(Ω𝓛₀Y)` for the DG local system on `𝓛₀Y` of the
inclusion of a point. Two maps start from the DG Morse homology of `M'` with coefficients in
`i^* 𝓕`: the direct map of the constant loops, and the Umkehr map of `φ`,

`i_* : H(M'; i^* 𝓕) → H(𝓛₀Y; 𝓕)` and `φ_! : H(M'; i^* 𝓕) → H(M; φ^* i^* 𝓕)`.

This file proves that `ker i_* ⊄ ker φ_!` when the homotopy groups of `Y` are large enough compared
with `d`: there is a class which the constant loops kill and the Umkehr map does not.

Barraud, Damian, Humilière and Oancea use such classes to find closed characteristics on
hypersurfaces of cotangent bundles. Let a hypersurface of `T^*Q` bound a relatively compact domain
`U`, with projection `π_U : U → Q`, and let `u : S → U` be a map from a closed manifold such that
`π_U ∘ u` has nonzero degree. Their criterion asks for a class in the kernel of the constant loops
of `Q` outside the kernel of the Umkehr map `π_{U!}`. Since `(π_U ∘ u)_! = u_! ∘ π_{U!}`, a class
outside `ker (π_U ∘ u)_!` is outside `ker π_{U!}`. The results below give such a class for
`φ = π_U ∘ u : S → Q`; they do not treat the domain `U` or its Umkehr map.

**The proof** combines two facts.

* If the homotopy groups of `Y` detect the integer `d` (`TauCeti.HomotopyGroupsDetectDegree`), then
  `ker i_*` contains a class `z` with `d • z ≠ 0`
  (`TauCeti.BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop`). Over
  `ℤ/2` the kernel is nonzero if `π₂(Y)` is nontrivial or squaring is not onto some `π_{ℓ+3}(Y)`
  (`TauCeti.BrownModel.exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two`).
* The direct map after the Umkehr map is `φ_* φ_! = d · Id`, so `d` kills `ker φ_!`. In the
  namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`, this is
  `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuousDegree_smul` with
  the integral degree, and
  `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul` with the mod 2 degree.

**The hypothesis on homotopy groups.** For `d = ±1` it says that `Y` is not aspherical
(`TauCeti.homotopyGroupsDetectDegree_iff_not_isAspherical`), and for `d ≠ 0` it holds as soon as
some `π_{ℓ+2}(Y)` is not a torsion group
(`TauCeti.HomotopyGroupsDetectDegree.of_not_isMulTorsion`). Some condition is needed: for an
aspherical `Y` the direct map `i_*` is a quasi-isomorphism
(`TauCeti.BrownModel.quasiIso_directMap_constContractibleLoop`), so its kernel is zero.

**The direct map of the constant loops.** The space `𝓛₀Y` is not a manifold, so `i_*` is computed by
Brown models: it is `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexRowFiniteDirectHom` along a
continuation cocycle `ψ`, from the Barraud–Cornea cocycle of `M'` to the cocycle of a Brown model
`B'` of `𝓛₀Y`, that lifts `i` up to a homotopy `k`. The Barraud–Cornea cocycle must itself be the
cocycle of a Brown model `B` of `Y`, as `TauCeti.IsAdaptedPseudoGradient.morseBrownModel` provides
under its hypotheses. Then `B'`, `ψ` and `k` always exist, by `TauCeti.nonempty_brownModel` and
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `exists_not_ker_homologyMap_dgMorseComplexRowFiniteDirectHom_le_ker_homologyMap_umkehrHom`:
  over `ℤ`, for oriented closed manifolds, if the homotopy groups of `Y` detect the degree of `φ`,
  then `ker i_* ⊄ ker φ_!` in some degree.
* `exists_not_ker_homologyMap_dgMorseComplexRowFiniteDirectHom_le_ker_homologyMap_umkehrHom_zmod_two`:
  over `ℤ/2`, with no orientation, the same for a map of nonzero mod 2 degree if `π₂(Y)` is
  nontrivial or squaring is not onto some `π_{ℓ+3}(Y)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Propositions 5.11 and 5.13, and the proofs
  of Theorems 5.10 and 5.15.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
-/

public section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold Topology Topology.Homotopy

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

/-- If the direct map of a row-finite continuation cocycle `ψ` kills a class `z` with `r • z ≠ 0`,
then so does the direct map of `ψ` out of the DG Morse complex. -/
private theorem exists_homologyMap_dgMorseComplexRowFiniteDirectHom_eq_zero_and_smul_ne_zero
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ} (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {ι : Type} {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {Y₀ Y : Type} [TopologicalSpace Y₀] [TopologicalSpace Y] {θ : C(M, Y₀)} {x₀ : Y₀} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = x₀) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
    {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    {P : Type} {indP : P → ℤ}
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) P indP}
    (ψ : RowFiniteContinuationCocycle
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.map (loopChainMap R g hg)) m)
    (𝓕 : DGLocalSystem Y y₀ R) (r : R) (i : ℤ)
    (h : ∃ z, (homologyMap (ψ.directMap 𝓕) i).hom z = 0 ∧ r • z ≠ 0) :
    ∃ z, (homologyMap (hX.dgMorseComplexRowFiniteDirectHom hf hc hdense hθ g hg ψ 𝓕) i).hom z = 0 ∧
      r • z ≠ 0 := by
  obtain ⟨z, hz, hrz⟩ := h
  let I := (hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexIsoToRowFinite
    ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
  let e := (homologyMapIso I i).toLinearEquiv
  refine ⟨e.symm z, ?_, fun h0 ↦ hrz ?_⟩
  · have h1 : (homologyMap I.hom i ≫ homologyMap (ψ.directMap 𝓕) i).hom (e.symm z) = 0 := by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ← homologyMapIso_hom,
        ← Iso.toLinearEquiv_apply, e.apply_symm_apply]
      exact hz
    rw [homologyMap_dgMorseComplexRowFiniteDirectHom]
    -- The DG Morse complex is the twisted complex of `I` by definition (`dgMorseComplex_def`).
    exact h1
  · exact (e.symm.map_eq_zero_iff).1 ((e.symm.map_smul r z).trans h0)

/-- If `homologyMap (u ≫ v) n = r • 𝟙 _`, then `r` kills every class that `homologyMap u n`
kills. -/
private theorem smul_eq_zero_of_homologyMap_comp_eq_smul_id {R : Type*} [CommRing R]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat R) c}
    (u : K ⟶ L) (v : L ⟶ K) (r : R) (n : ι) (huv : homologyMap (u ≫ v) n = r • 𝟙 _)
    {z : K.homology n} (hz : (homologyMap u n).hom z = 0) : r • z = 0 := by
  have h := congrArg (fun w ↦ w.hom z) huv
  simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero,
    ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply] at h
  exact h.symm

namespace IsMorseSmaleMap

/-! ### The integral degree -/

section Integral

variable {ι : Type} [Countable ι] {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (h' : IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) φ)
  {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) ℤ}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) ℤ}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (Tm' : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₀)) (z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceSourceComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceTargetComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (K : Type)
  (Γ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := ℤ) (A := loopChainAlgebra Y y₀ ℤ)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) ℤ)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) ℤ)
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ ℤ)
          (pathFromChainAugmentationHom Y y₀ K ℤ ∘
            Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u =
        (loopChainAugmentation Y y₀ ℤ).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := ℤ) (A := loopChainAlgebra Y y₀ ℤ)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) ℤ)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) ℤ)
          ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ ℤ)
            (pathFromChainAugmentationHom Y y₀ K ℤ ∘
              Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u' +
          (loopChainAugmentation Y y₀ ℤ).bimoduleDifferential w' = w)
  {K' : Type*} {P : Type} {indP : P → ℤ}
  {B : BrownModel Y y₀ K' ℤ (criticalPoints 𝓘(ℝ, E') (-f₁))
    (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ))}
  (hB : B.cocycle = (hX₁.negBarraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
  (B' : BrownModel (contractibleLoops Y) (constContractibleLoop y₀) K' ℤ P indP)
  (ψ : RowFiniteContinuationCocycle
    ((hX₁.negBarraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.map
      (loopChainMap ℤ constContractibleLoop rfl)) B'.cocycle)
  {k : criticalPoints 𝓘(ℝ, E') (-f₁) →
    cubicalChainModule (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K' ℤ}
  (hk_mem : ∀ x : criticalPoints 𝓘(ℝ, E') (-f₁), k x ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K' ℤ
      (-(manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ) - 1))
  (hk : ∀ x : criticalPoints 𝓘(ℝ, E') (-f₁), cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K' ℤ (k x) +
      rowFiniteSignedMap (R := ℤ)
        (A := loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) ℤ)
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Y) (constContractibleLoop y₀)) ℤ) k
        (((hX₁.negBarraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.map
          (loopChainMap ℤ constContractibleLoop rfl)).m x) =
    cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
        (B.comparison x) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) ℤ) B'.comparison
        (ψ.ν x))
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
  (oM' : Manifold.Orientation 𝓘(ℝ, E') M' (Fin (finrank ℝ E')))
  (hdim : finrank ℝ E = finrank ℝ E')
  (hT : ∀ r : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E' →
    ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r),
      NormalizedCubicalChain.zeroEquiv _ ℤ (T.chain p r 0) v =
        (hX₀.fundamentalSign 𝔬₀ oM p * hX₁.fundamentalSign 𝔬₁ oM' r *
          (oM.reindex (finCongr hdim)).orientationSign oM' φ (v.val.1.val.1 : M) : ℤ))
  (hT' : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x = 0 →
    ∀ (w : criticalPoints 𝓘(ℝ, E') (-f₁))
      (v : (hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x w),
      NormalizedCubicalChain.zeroEquiv _ ℤ (T'.chain x w 0) v =
        ((𝔬₀.dual hX₀ hf₀ oM).augmentationSign x *
          (𝔬₁.dual hX₁ hf₁ oM').augmentationSign w : ℤ))
  (hΓ : ∀ w : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) w = 0 →
    NormalizedCubicalChain.augment _ ℤ (Γ.chain w 0) =
      ((𝔬₁.dual hX₁ hf₁ oM').augmentationSign w : ℤ))
  [ConnectedSpace M'] [PathConnectedSpace Y]

include h h' hT hT' hΓ Tm' K Γ hε hB hk_mem hk in
/-- **Some class killed by the constant loops survives the Umkehr map**, over `ℤ`. Let
`φ : M → M'` be a continuous map between closed manifolds of the same dimension, oriented by `oM`
and `oM'`, with `M'` connected, under the hypotheses of
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuousDegree_smul`, which
give `φ_* φ_! = deg(φ) · Id`. Let `M'` be mapped by `θ` to a path-connected space `Y` whose homotopy
groups detect the degree of `φ` (`TauCeti.HomotopyGroupsDetectDegree`). Take coefficients in the
pullback `i^* 𝓕` of `𝓕 = C_*(Ω𝓛₀Y)` along the constant loops `i : Y → 𝓛₀Y`. Let `ψ` lift `i`, up to
the homotopy `k`, to a continuation cocycle from the Barraud–Cornea cocycle of `-f₁`, the cocycle of
a Brown model `B` of `Y`, to that of a Brown model `B'` of `𝓛₀Y`. Then in some degree `-n` the
kernel of the direct map `i_*` along `ψ` is not contained in the kernel of `φ_!`. -/
theorem
    exists_not_ker_homologyMap_dgMorseComplexRowFiniteDirectHom_le_ker_homologyMap_umkehrHom
    (hY : HomotopyGroupsDetectDegree Y y₀
      (continuousDegree (oM.reindex (finCongr hdim)) oM' φ)) :
    ∃ n : ℕ,
      ¬ LinearMap.ker (homologyMap ((hX₁.neg hf₁).dgMorseComplexRowFiniteDirectHom hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) constContractibleLoop rfl ψ
          (fibrationLocalSystem ℤ (ContinuousMap.const Unit (constContractibleLoop y₀))
            (constContractibleLoop y₀))) (-(n : ℤ))).hom ≤
        LinearMap.ker (homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          ((DGLocalSystem.pullback ℤ constContractibleLoop rfl).obj
            (fibrationLocalSystem ℤ (ContinuousMap.const Unit (constContractibleLoop y₀))
              (constContractibleLoop y₀)))) (-(n : ℤ))).hom := by
  classical
  obtain ⟨n, z, hz, hrz⟩ : ∃ n : ℕ, ∃ z, (homologyMap (ψ.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop y₀)) (constContractibleLoop y₀)))
        (-(n : ℤ))).hom z = 0 ∧ continuousDegree (oM.reindex (finCongr hdim)) oM' φ • z ≠ 0 := by
    generalize (hX₁.negBarraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite = m at *
    subst hB
    exact BrownModel.exists_smul_ne_zero_homologyMap_directMap_constContractibleLoop Y y₀ hY B B' ψ
      hk_mem hk
  obtain ⟨z', hz', hrz'⟩ :=
    (hX₁.neg hf₁).exists_homologyMap_dgMorseComplexRowFiniteDirectHom_eq_zero_and_smul_ne_zero
      hf₁.neg _ _ _ _ _ ψ _ _ _
        ⟨z, hz, fun h0 ↦ hrz ((int_smul_eq_zsmul _ _ _).symm.trans h0)⟩
  -- If `φ_!` killed `z'`, then so would `φ_* φ_! = deg(φ) · Id`.
  exact ⟨n, fun hle ↦ hrz' (smul_eq_zero_of_homologyMap_comp_eq_smul_id _ _ _ _
    (homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuousDegree_smul h h₀
      h₁ hf₀ hf₁ h' hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε 𝔬₀ 𝔬₁ oM oM' hdim
      hT hT' hΓ ((DGLocalSystem.pullback ℤ constContractibleLoop rfl).obj
        (fibrationLocalSystem ℤ (ContinuousMap.const Unit (constContractibleLoop y₀))
          (constContractibleLoop y₀))) (-(n : ℤ)))
      (LinearMap.mem_ker.1 (hle (LinearMap.mem_ker.2 hz'))))⟩

end Integral

/-! ### The mod 2 degree -/

section ModTwo

variable {ι : Type} [Countable ι] {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (h' : IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) φ)
  {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) (ZMod 2)}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) (ZMod 2)}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (Tm' : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₀)) (z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceSourceComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceTargetComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (K : Type)
  (Γ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := ZMod 2) (A := loopChainAlgebra Y y₀ (ZMod 2))
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) (ZMod 2))
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) (ZMod 2))
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ (ZMod 2))
          (pathFromChainAugmentationHom Y y₀ K (ZMod 2) ∘
            Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u =
        (loopChainAugmentation Y y₀ (ZMod 2)).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := ZMod 2) (A := loopChainAlgebra Y y₀ (ZMod 2))
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) (ZMod 2))
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) (ZMod 2))
          ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ (ZMod 2))
            (pathFromChainAugmentationHom Y y₀ K (ZMod 2) ∘
              Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u' +
          (loopChainAugmentation Y y₀ (ZMod 2)).bimoduleDifferential w' = w)
  {K' : Type*} {P : Type} {indP : P → ℤ}
  {B : BrownModel Y y₀ K' (ZMod 2) (criticalPoints 𝓘(ℝ, E') (-f₁))
    (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ))}
  (hB : B.cocycle = (hX₁.negBarraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
  (B' : BrownModel (contractibleLoops Y) (constContractibleLoop y₀) K' (ZMod 2) P indP)
  (ψ : RowFiniteContinuationCocycle
    ((hX₁.negBarraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.map
      (loopChainMap (ZMod 2) constContractibleLoop rfl)) B'.cocycle)
  {k : criticalPoints 𝓘(ℝ, E') (-f₁) →
    cubicalChainModule (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K' (ZMod 2)}
  (hk_mem : ∀ x : criticalPoints 𝓘(ℝ, E') (-f₁), k x ∈ cubicalChainModuleGrading
    (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K' (ZMod 2)
      (-(manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ) - 1))
  (hk : ∀ x : criticalPoints 𝓘(ℝ, E') (-f₁), cubicalChainModuleDifferential
      (MoorePathFrom (contractibleLoops Y) (constContractibleLoop y₀)) K' (ZMod 2) (k x) +
      rowFiniteSignedMap (R := ZMod 2)
        (A := loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) (ZMod 2))
        (𝒜 := cubicalChainGrading
          (MooreLoopSpace (contractibleLoops Y) (constContractibleLoop y₀)) (ZMod 2)) k
        (((hX₁.negBarraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.map
          (loopChainMap (ZMod 2) constContractibleLoop rfl)).m x) =
    cubicalChainModuleLinearMap (ZMod 2) (MoorePathFrom.map constContractibleLoop rfl)
        (B.comparison x) -
      Finsupp.linearCombination
        (loopChainAlgebra (contractibleLoops Y) (constContractibleLoop y₀) (ZMod 2)) B'.comparison
        (ψ.ν x))
  (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x
        y)).cubicalChainComplex (ZMod 2)).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  (hT : T.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
  (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
      IsFundamentalClassRel (μT x y))
  {μT' : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)),
    ((TopPair.ofSubset (X := TopCat.of
        ((hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x y))
      ((hX₀.neg hf₀).morseContinuationSpaceBoundary φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x
        y)).cubicalChainComplex (ZMod 2)).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') (-f₁) y).toNat}
  (hT' : T'.IsRepresenting
    (N := fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      TopCat.of ((hX₀.neg hf₀).morseContinuationSpace φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁) x y))
    (fun x y ↦ (hX₀.neg hf₀).morseContinuationSpaceBoundary φ (hX₁.neg hf₁) hf₁.neg (-c₀) (-c₁)
      x y) μT')
  (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y : criticalPoints 𝓘(ℝ, E') (-f₁)),
    (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x →
      IsFundamentalClassRel (μT' x y))
  {μΓ : ∀ x : criticalPoints 𝓘(ℝ, E') (-f₁),
    ((TopPair.ofSubset (X := TopCat.of ((hX₁.neg hf₁).morseLatourCell (-c₁) x))
      ((hX₁.neg hf₁).morseLatourCellBoundary (-c₁) x)).cubicalChainComplex (ZMod 2)).homology
      (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ).toNat}
  (hμΓ : ∀ x : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x = 0 →
    IsFundamentalClassRel (μΓ x))
  (hΓ : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E') (-f₁) ↦
      TopCat.of ((hX₁.neg hf₁).morseLatourCell (-c₁) x))
    (fun x ↦ (hX₁.neg hf₁).morseLatourCellBoundary (-c₁) x) Γ μΓ)
  [ConnectedSpace M'] (hdim : finrank ℝ E = finrank ℝ E')
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) (finrank ℝ E) :
    ModuleCat (ZMod 2))} (hμ : IsFundamentalClass μ)
  {ν : ((TopCat.toSSet.obj (TopCat.of M')).homology (ModuleCat.of (ZMod 2) (ZMod 2)) (finrank ℝ E) :
    ModuleCat (ZMod 2))} (hν : IsFundamentalClass ν) {d : ZMod 2}
  (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat (ZMod 2)) (finrank ℝ E)).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom φ)).hom μ = d • ν)
  [PathConnectedSpace Y]

include h h' hφ hT hμT hT' hμT' hμΓ hΓ hdim hμ hν hd Tm' K Γ hε hB hk_mem hk in
/-- **Some class killed by the constant loops survives the Umkehr map**, over `ℤ/2`. Let
`φ : M → M'` be a map of class `C¹` between closed manifolds of the same dimension, with `M'`
connected, under the hypotheses of
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul`, which give
`φ_* φ_! = d · Id` for the mod 2 degree `d` of `φ`; no orientation is needed. Suppose that `d ≠ 0`
and that `M'` is mapped by `θ` to a path-connected space `Y` with `π₂(Y, y₀)` nontrivial, or with
squaring not onto some `π_{ℓ+3}(Y, y₀)`. Then, for the coefficients `i^* C_*(Ω𝓛₀Y)` and the lift `ψ`
of the constant loops `i : Y → 𝓛₀Y` of
`exists_not_ker_homologyMap_dgMorseComplexRowFiniteDirectHom_le_ker_homologyMap_umkehrHom`,
in some degree `-n` the kernel of the direct map `i_*` along `ψ` is not contained in the kernel of
`φ_!`. -/
theorem
  exists_not_ker_homologyMap_dgMorseComplexRowFiniteDirectHom_le_ker_homologyMap_umkehrHom_zmod_two
    (hd₀ : d ≠ 0) (hY : Nontrivial (π_ 2 Y y₀) ∨
      ∃ ℓ : ℕ, ¬ Function.Surjective fun a : π_ (ℓ + 3) Y y₀ ↦ a ^ 2) :
    ∃ n : ℕ,
      ¬ LinearMap.ker (homologyMap ((hX₁.neg hf₁).dgMorseComplexRowFiniteDirectHom hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) constContractibleLoop rfl ψ
          (fibrationLocalSystem (ZMod 2) (ContinuousMap.const Unit (constContractibleLoop y₀))
            (constContractibleLoop y₀))) (-(n : ℤ))).hom ≤
        LinearMap.ker (homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          ((DGLocalSystem.pullback (ZMod 2) constContractibleLoop rfl).obj
            (fibrationLocalSystem (ZMod 2) (ContinuousMap.const Unit (constContractibleLoop y₀))
              (constContractibleLoop y₀)))) (-(n : ℤ))).hom := by
  classical
  obtain ⟨n, z, hz, hz₀⟩ : ∃ n : ℕ, ∃ z, (homologyMap (ψ.directMap (fibrationLocalSystem (ZMod 2)
      (ContinuousMap.const Unit (constContractibleLoop y₀)) (constContractibleLoop y₀)))
        (-(n : ℤ))).hom z = 0 ∧ z ≠ 0 := by
    generalize (hX₁.negBarraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite = m at *
    subst hB
    exact BrownModel.exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two Y y₀ hY B
      B' ψ hk_mem hk
  obtain ⟨z', hz', hrz'⟩ :=
    (hX₁.neg hf₁).exists_homologyMap_dgMorseComplexRowFiniteDirectHom_eq_zero_and_smul_ne_zero
      hf₁.neg _ _ _ _ _ ψ _ d _ ⟨z, hz, smul_ne_zero hd₀ hz₀⟩
  -- If `φ_!` killed `z'`, then so would `φ_* φ_! = d · Id`.
  exact ⟨n, fun hle ↦ hrz' (smul_eq_zero_of_homologyMap_comp_eq_smul_id _ _ _ _
    (homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul h h₀ h₁ hf₀ hf₁ h' hφ
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε hT hμT hT' hμT' hμΓ hΓ hdim hμ hν
      hd ((DGLocalSystem.pullback (ZMod 2) constContractibleLoop rfl).obj
        (fibrationLocalSystem (ZMod 2) (ContinuousMap.const Unit (constContractibleLoop y₀))
          (constContractibleLoop y₀))) (-(n : ℤ)))
      (LinearMap.mem_ker.1 (hle (LinearMap.mem_ker.2 hz'))))⟩

end ModTwo

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
