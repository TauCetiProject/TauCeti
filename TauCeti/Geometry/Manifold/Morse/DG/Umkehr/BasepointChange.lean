/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Pullback
public import TauCeti.Geometry.Manifold.Morse.DG.Cochain.BasepointChange
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr
import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.MixedComp
import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Transpose
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftedConjugate
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BasepointChange.Augmentation
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Continuation
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Reversal
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing.Augmentation
import TauCeti.Geometry.Manifold.Morse.DG.Cochain.Augmentation

/-!
# The Umkehr maps of DG Morse homology are natural in the basepoint

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, with Morse–Smale pairs `(f₀, X₀)` and `(f₁, X₁)`. Let `θ₀ : M → Y₀` and `θ : M' → Y` be
collapse maps, sending the critical points to `x₀` and to `g x₀` for a map `g : Y₀ → Y`, with
`g ∘ θ₀` homotopic to `θ ∘ φ`, and such that `θ (φ x) = g x₀` at every critical point `x` of `f₀`
as well. For a DG local system `𝓕` on `Y` at `g x₀`, the Umkehr map `φ_!`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) goes from the DG Morse complex of `-f₁`
with coefficients in `𝓕` to the DG Morse complex of `-f₀` with coefficients in `g^* 𝓕`, shifted by
`n' - n`.

Let `θ₀'` and `θ'` be collapse maps onto other points `x₁` and `g x₁`, homotopic to `θ₀` and `θ`,
with `g ∘ θ₀'` homotopic to `θ' ∘ φ` and `θ' (φ x) = g x₁` at every critical point `x` of `f₀`.
This file proves that the square

```
C(-f₁; 𝓕)  ─────────────────────────────→  C(-f₀; g^* 𝓕)[n' - n]
     │                                             │
     ↓                                             ↓
C(-f₁; 𝓕 ⊗ C_*(P_{g x₀→g x₁} Y))  ──→  C(-f₀; g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} Y)))[n' - n]
```

commutes up to homotopy, where the horizontal maps are the Umkehr maps at the two basepoints, formed
with the same chain system `T` on the continuation spaces along `φ`, the vertical map on the left is
the change of basepoint of `-f₁` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexBasepointHom`), and
the one on the right is the change of basepoint of `-f₀` followed by the comparison
`g^* 𝓕 ⊗ C_*(P_{x₀→x₁} Y₀) → g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} Y))` of the coefficients
(`TauCeti.DGLocalSystem.changeBasepointPullbackHom`).

The statement holds over any commutative ring, when the Barraud–Cornea cocycle of `f₁` at `g x₀` is
the cocycle of a Brown model (`TauCeti.BrownModel`), such as
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. No compatibility is asked of the homotopies.

The Umkehr map is the conjugate of the cochain pullback `φ^*` by the Poincaré dualities, which
intertwine the changes of basepoint of the chains and of the cochains, so it suffices to compare the
two composites of cochain maps. They are continuation maps of continuation cocycles through
`C_*(P_{g x₀→g x₁} Y)`, out of the cochain cocycle of `f₁`. Reversing paths transposes them into
continuation cocycles through `C_*(P_{g x₁→g x₀} Y)` into the Barraud–Cornea cocycle of `f₁`. Into
the cocycle of a Brown model these are determined, up to homotopy, by the augmentations of their
entries, which on both sides are those of the `0`-dimensional chains of `T`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `nonempty_homotopy_dgMorseCochainComplexBasepointHom_comp_dgMorseCochainPullbackHom`: the cochain
  pullback commutes with changes of basepoint, up to homotopy.
* `homologyMap_dgMorseCochainComplexBasepointHom_comp_dgMorseCochainPullbackHom`: it commutes with
  changes of basepoint in cohomology.
* `nonempty_homotopy_dgMorseComplexBasepointHom_comp_dgMorseComplexUmkehrHom`: the Umkehr map
  commutes with changes of basepoint, up to homotopy.
* `homologyMap_dgMorseComplexBasepointHom_comp_shiftMap_dgMorseComplexUmkehrHom`: it commutes with
  changes of basepoint in homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7, 9 and 10.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246, for the
  twisting cocycles of a Brown model.
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

universe u v

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type u} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ Y : Type u} [TopologicalSpace Y₀] [TopologicalSpace Y] (g : C(Y₀, Y))
  {θ₀ θ₀' : C(M, Y₀)} {x₀ x₁ : Y₀} {θ θ' : C(M', Y)}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  (hθ₀' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀' x = x₁)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = g x₀)
  (hθφ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ' (φ x) = g x₁)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = g x₀)
  (hθ' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ' x = g x₁)
  (H : (g.comp θ₀).Homotopy (θ.comp φ)) (H' : (g.comp θ₀').Homotopy (θ'.comp φ))
  (K₀ : θ₀.Homotopy θ₀') (K : θ.Homotopy θ')
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm Tm' : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T₀ : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T₁ : (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁).MarkedHomotopy
    ((hX₁.neg hf₁).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- The two continuation cocycles whose continuation maps are, up to the identification of
pulled-back coefficients, the composites of the cochain pullback along `φ` with the changes of
basepoint are joined by a parametrized cocycle: their transposes are, by the Brown model of `f₁`. -/
private theorem nonempty_bimoduleParametrizedCocycle_morseDirectCochainCocycle {Z : Type*}
    (𝓜 : BrownModel Y (g x₀) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite) :
    Nonempty (BimoduleParametrizedCocycle
      ((hX₁.barraudCorneaCochainBasepointCocycle hf₁ hdense₁ hc₁ hθ hθ' K T₁).compContinuation
        (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀' hθφ' hθ' g
          rfl H' Tm' T))
      ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g rfl H
        Tm T).compBimodule
          ((hX₀.barraudCorneaCochainBasepointCocycle hf₀ hdense₀ hc₀ hθ₀ hθ₀' K₀
            T₀).mapPathChain g))) := by
  classical
  -- The transposes run from the cocycle of `f₀` at `g x₁` to the cocycle of `f₁` at `g x₀`.
  have hQ : ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀' hc₀ S₀).map
      (loopChainMap R g rfl)).IsTranspose (loopChainReversalLinearMap Y (g x₁) R)
        (hX₀.barraudCorneaCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀' g rfl) hc₀
          S₀) := by
    rw [map_loopChainMap_barraudCorneaCochainCocycle]
    exact hX₀.isTranspose_barraudCorneaCochainCocycle hf₀ hdense₀ _ hc₀ S₀
  refine BimoduleContinuationCocycle.nonempty_bimoduleParametrizedCocycle_of_transpose
    isReversal_pathChainReversal
    (hX₁.isTranspose_barraudCorneaCochainCocycle hf₁ hdense₁ hθ hc₁ S₁) hQ
    isReversal_pathChainReversal loopChainReversalLinearMap_loopChainReversalLinearMap
    loopChainReversalLinearMap_loopChainReversalLinearMap pathChainReversal_pathChainReversal
    (𝓜.nonempty_bimoduleParametrizedCocycle_of_forall_augmentation_eq h𝓜 _ _ fun x y _ _ ↦ ?_)
  rw [BimoduleContinuationCocycle.transpose_ν, BimoduleContinuationCocycle.transpose_ν,
    map_zsmul_unit, map_zsmul_unit]
  refine congrArg _ ?_
  refine (cubicalChainModuleAugmentation_pathChainReversal _).trans
    (Eq.trans ?_ (cubicalChainModuleAugmentation_pathChainReversal _).symm)
  rw [ContinuationCocycle.compBimodule_ν, BimoduleContinuationCocycle.compContinuation_ν]
  -- The entries lie in `pathChainBimodule`, whose carrier is the module of chains in which the
  -- lemmas on augmentations are stated, so these are applied as terms.
  refine (cubicalChainModuleAugmentation_sum_op_smul_of_augmentation_eq_one_apply _ _ y fun z ↦
    hX₁.cubicalChainModuleAugmentation_barraudCorneaCochainBasepointCocycle_ν hf₁ hdense₁ hc₁ hθ
      hθ' K T₁ h₁ y z).trans
    (Eq.trans ?_ (cubicalChainModuleAugmentation_sum_smul_of_augmentation_eq_one_apply _ _ x
      fun z ↦
        (BimoduleContinuationCocycle.cubicalChainModuleAugmentation_mapPathChain_ν _ g z x).trans
          (hX₀.cubicalChainModuleAugmentation_barraudCorneaCochainBasepointCocycle_ν hf₀
            hdense₀ hc₀ hθ₀ hθ₀' K₀ T₀ h₀ z x)).symm)
  rw [← loopChainAugmentation_def, ← loopChainAugmentation_def,
    loopChainAugmentation_morseDirectCochainCocycle_ν,
    loopChainAugmentation_morseDirectCochainCocycle_ν]

/-- **The cochain pullback is natural in the basepoint, up to homotopy.** Let `(f₀, X₀)` and
`(f₁, X₁)` be Morse–Smale pairs on `M` and `M'`. Let `θ₀, θ₀' : M → Y₀` be collapse maps onto `x₀`
and `x₁`, and `θ, θ' : M' → Y` collapse maps onto `g x₀` and `g x₁`, such that `θ (φ x) = g x₀` and
`θ' (φ x) = g x₁` at every critical point `x` of `f₀`, with homotopies `H` from `g ∘ θ₀` to `θ ∘ φ`,
`H'` from `g ∘ θ₀'` to `θ' ∘ φ`, `K₀` from `θ₀` to `θ₀'` and `K` from `θ` to `θ'`. Suppose that the
Barraud–Cornea cocycle of `f₁` for `θ` is the cocycle of a Brown model at `g x₀`. For a DG local
system `𝓕` on `Y` at `g x₀`, the change of basepoint of the DG Morse cochains of `f₁` followed by
the cochain pullback at `g x₁` is chain homotopic to the cochain pullback at `g x₀` followed by the
change of basepoint of the DG Morse cochains of `f₀` and by the comparison
`g^* 𝓕 ⊗ C_*(P_{x₀→x₁} Y₀) → g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} Y))` of the coefficients. The homotopies
`H`, `H'`, `K₀` and `K` need not be compatible, and the marked homotopies are arbitrary. -/
theorem nonempty_homotopy_dgMorseCochainComplexBasepointHom_comp_dgMorseCochainPullbackHom
    {Z : Type*}
    (𝓜 : BrownModel Y (g x₀) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
    (𝓕 : DGLocalSystem.{max u v} Y (g x₀) R) :
    Nonempty (Homotopy
      (hX₁.dgMorseCochainComplexBasepointHom hf₁ hdense₁ hc₁ hθ hθ' K T₁ 𝓕 ≫
        hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀' hθφ' hθ' g
          rfl H' Tm' T ((DGLocalSystem.basepointChange R (g x₀) (g x₁)).obj 𝓕))
      (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g rfl H
          Tm T 𝓕 ≫
        hX₀.dgMorseCochainComplexBasepointHom hf₀ hdense₀ hc₀ hθ₀ hθ₀' K₀ T₀
          ((DGLocalSystem.pullback R g rfl).obj 𝓕) ≫
        (hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀' hc₀ S₀).map
          (DGLocalSystem.changeBasepointPullbackHom g 𝓕))) := by
  obtain ⟨η⟩ := hX₀.nonempty_bimoduleParametrizedCocycle_morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ g hθ₀ hθ₀' hθφ hθφ' hθ hθ' H H' K₀ K Tm Tm' T₀ T₁ T 𝓜 h𝓜
  have h := η.homotopy 𝓕
  rw [BimoduleContinuationCocycle.continuationHom_compContinuation,
    ContinuationCocycle.continuationHom_compBimodule] at h
  rw [dgMorseCochainComplexBasepointHom_def, dgMorseCochainComplexBasepointHom_def,
    dgMorseCochainPullbackHom_def, dgMorseCochainPullbackHom_def]
  -- The composites of the goal meet at DG Morse cochain complexes, and those of `h` at the twisted
  -- complexes these unfold to, so they are matched in term mode.
  exact ⟨((Homotopy.ofEq (Category.assoc _ _ _).symm).trans (h.symm.compRight _)).trans
    (Homotopy.ofEq ((Category.assoc _ _ _).trans ((whisker_eq _
      ((hX₀.barraudCorneaCochainBasepointCocycle hf₀ hdense₀ hc₀ hθ₀ hθ₀' K₀
        T₀).continuationHom_mapPathChain_comp_twistedCochainComplexRestrictScalarsObjIso_inv
          g 𝓕)).trans
          (Category.assoc _ _ _).symm)))⟩

/-- **The cochain pullback is natural in the basepoint, in cohomology**: the form of
`nonempty_homotopy_dgMorseCochainComplexBasepointHom_comp_dgMorseCochainPullbackHom` on DG Morse
cohomology. -/
theorem homologyMap_dgMorseCochainComplexBasepointHom_comp_dgMorseCochainPullbackHom {Z : Type*}
    (𝓜 : BrownModel Y (g x₀) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
    (𝓕 : DGLocalSystem.{max u v} Y (g x₀) R) (n : ℤ) :
    homologyMap (hX₁.dgMorseCochainComplexBasepointHom hf₁ hdense₁ hc₁ hθ hθ' K T₁ 𝓕) n ≫
        homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀'
          hθφ' hθ' g rfl H' Tm' T
          ((DGLocalSystem.basepointChange R (g x₀) (g x₁)).obj 𝓕)) n =
      homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g rfl H Tm T 𝓕) n ≫
        homologyMap (hX₀.dgMorseCochainComplexBasepointHom hf₀ hdense₀ hc₀ hθ₀ hθ₀' K₀ T₀
          ((DGLocalSystem.pullback R g rfl).obj 𝓕)) n ≫
        homologyMap ((hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀' hc₀ S₀).map
          (DGLocalSystem.changeBasepointPullbackHom g 𝓕)) n := by
  obtain ⟨h⟩ :=
    hX₀.nonempty_homotopy_dgMorseCochainComplexBasepointHom_comp_dgMorseCochainPullbackHom
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ g hθ₀ hθ₀' hθφ hθφ' hθ hθ' H H' K₀ K Tm Tm' T₀ T₁ T
    𝓜 h𝓜 𝓕
  rw [← homologyMap_comp, h.homologyMap_eq, homologyMap_comp]
  -- The last two maps meet at the coefficients `(DGLocalSystem.basepointChange _ _ _).obj _`, which
  -- the source of `changeBasepointPullbackHom` writes as the `tensorBimoduleObj` it unfolds to, so
  -- `rw` does not see their composite and it is split in term mode.
  exact whisker_eq _ (homologyMap_comp _ _ n)

/-- **The Umkehr map is natural in the basepoint, up to homotopy.** Let `(f₀, X₀)` and `(f₁, X₁)` be
Morse–Smale pairs on the manifolds `M` and `M'`, of dimensions `n` and `n'`, with collapse maps
`θ₀, θ₀' : M → Y₀` onto `x₀` and `x₁`, and `θ, θ' : M' → Y` onto `g x₀` and `g x₁`, and homotopies
as in `nonempty_homotopy_dgMorseCochainComplexBasepointHom_comp_dgMorseCochainPullbackHom`. Suppose
that the Barraud–Cornea cocycle of `f₁` for `θ` is the cocycle of a Brown model at `g x₀`. For a DG
local system `𝓕` on `Y` at `g x₀`, the change of basepoint of `-f₁` followed by the Umkehr map `φ_!`
at `g x₁` is chain homotopic to the Umkehr map `φ_!` at `g x₀` followed by the shift by `n' - n` of
the change of basepoint of `-f₀` with coefficients in `g^* 𝓕` and of the comparison
`g^* 𝓕 ⊗ C_*(P_{x₀→x₁} Y₀) → g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} Y))` of the coefficients. -/
theorem nonempty_homotopy_dgMorseComplexBasepointHom_comp_dgMorseComplexUmkehrHom {Z : Type*}
    (𝓜 : BrownModel Y (g x₀) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
    (𝓕 : DGLocalSystem.{max u v} Y (g x₀) R) :
    Nonempty (Homotopy
      ((hX₁.neg hf₁).dgMorseComplexBasepointHom hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = g x₀))
          (fun x ↦ (hθ' (Set.equivOfEq criticalPoints_neg x) : θ' x = g x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁) K T₁ 𝓕 ≫
        hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀' hθφ' hθ' g
          rfl H' Tm' T ((DGLocalSystem.basepointChange R (g x₀) (g x₁)).obj 𝓕))
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g rfl H
          Tm T 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexBasepointHom hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀) K₀ T₀
            ((DGLocalSystem.pullback R g rfl).obj 𝓕) ≫
          ((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
              (DGLocalSystem.changeBasepointPullbackHom g 𝓕))⟦(Module.finrank ℝ E' : ℤ) -
                Module.finrank ℝ E⟧')) := by
  obtain ⟨h⟩ :=
    hX₀.nonempty_homotopy_dgMorseCochainComplexBasepointHom_comp_dgMorseCochainPullbackHom
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ g hθ₀ hθ₀' hθφ hθφ' hθ hθ' H H' K₀ K Tm Tm' T₀ T₁ T
    𝓜 h𝓜 𝓕
  rw [dgMorseComplexUmkehrHom_eq_shiftedConjugate, dgMorseComplexUmkehrHom_eq_shiftedConjugate]
  -- Poincaré duality of `M` intertwines the change of basepoint of `f₀` and the comparison of the
  -- coefficients with those of the cochains.
  have hsq := ((CommSq.mk (hX₀.dgMorsePoincareDualityIso_hom_comp_dgMorseCochainComplexBasepointHom
    hf₀ hdense₀ hc₀ hθ₀ hθ₀' K₀ T₀ ((DGLocalSystem.pullback R g rfl).obj 𝓕)).symm).horiz_comp
      (CommSq.mk (hX₀.dgMorsePoincareDualityIso_hom_naturality hf₀ hdense₀ hθ₀' hc₀ S₀
        (DGLocalSystem.changeBasepointPullbackHom g 𝓕)))).vert_inv.w
  exact ⟨(Homotopy.ofEq (Iso.comp_shiftedConjugate _ _ _ _ _ _
    (hX₁.dgMorsePoincareDualityIso_hom_comp_dgMorseCochainComplexBasepointHom hf₁ hdense₁ hc₁ hθ hθ'
      K T₁ 𝓕))).trans ((h.shiftedConjugate _ _).trans
        (Homotopy.ofEq (Iso.shiftedConjugate_comp_shift_map _ _ _ _ _ _
          ((eq_whisker (Functor.map_comp _ _ _) _).trans hsq)).symm))⟩

/-- **The Umkehr map on DG Morse homology is natural in the basepoint**: the form of
`nonempty_homotopy_dgMorseComplexBasepointHom_comp_dgMorseComplexUmkehrHom` on DG Morse homology,
where `φ_!` goes from degree `k` to degree `k' = k + n' - n`. -/
theorem homologyMap_dgMorseComplexBasepointHom_comp_shiftMap_dgMorseComplexUmkehrHom {Z : Type*}
    (𝓜 : BrownModel Y (g x₀) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
    (𝓕 : DGLocalSystem.{max u v} Y (g x₀) R) (k k' : ℤ)
    (hk : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + k = k') :
    homologyMap ((hX₁.neg hf₁).dgMorseComplexBasepointHom hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = g x₀))
          (fun x ↦ (hθ' (Set.equivOfEq criticalPoints_neg x) : θ' x = g x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁) K T₁ 𝓕) k ≫
        (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
          (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀' hθφ' hθ' g
            rfl H' Tm' T ((DGLocalSystem.basepointChange R (g x₀) (g x₁)).obj 𝓕)) k k' hk =
      (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
          (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g rfl
            H Tm T 𝓕) k k' hk ≫
        homologyMap ((hX₀.neg hf₀).dgMorseComplexBasepointHom hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀) K₀ T₀
          ((DGLocalSystem.pullback R g rfl).obj 𝓕)) k' ≫
        homologyMap (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            (DGLocalSystem.changeBasepointPullbackHom g 𝓕)) k' := by
  obtain ⟨h⟩ := hX₀.nonempty_homotopy_dgMorseComplexBasepointHom_comp_dgMorseComplexUmkehrHom
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ g hθ₀ hθ₀' hθφ hθφ' hθ hθ' H H' K₀ K Tm Tm' T₀ T₁ T
    𝓜 h𝓜 𝓕
  -- Homotopic maps into a shift induce the same map in homology.
  have hs {K L : CochainComplex (ModuleCat R) ℤ}
      {r r' : K ⟶ L⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧} (h : Homotopy r r') :
      (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap r k k' hk =
        (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap r' k k' hk := by
    rw [CochainComplex.homologyFunctor_shiftMap_eq, CochainComplex.homologyFunctor_shiftMap_eq,
      h.homologyMap_eq]
  -- The composites are split by the functoriality of `shiftMap`.
  have hS := hs h
  rw [Functor.shiftMap_comp', Functor.shiftMap_comp, CochainComplex.homologyFunctor_shift_map,
    CochainComplex.homologyFunctor_shift_map] at hS
  -- The last two maps meet at the coefficients `(DGLocalSystem.basepointChange _ _ _).obj _`, which
  -- the source of `changeBasepointPullbackHom` writes as the `tensorBimoduleObj` it unfolds to, so
  -- `rw` does not see their composite and it is split in term mode.
  exact hS.trans (whisker_eq _ (homologyMap_comp _ _ k'))

end IsAdaptedPseudoGradient

end TauCeti

end
