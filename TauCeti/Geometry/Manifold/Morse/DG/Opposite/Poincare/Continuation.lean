/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Continuation
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Duality

/-!
# Poincaré duality for DG Morse homology is natural under continuation

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M` of dimension `n`, with
Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to them, twisting chain systems `S₀` and `S₁`
on their trajectory spaces graded by the Morse index, and `T` a continuation chain system from
`S₀` to `S₁` on the continuation spaces along the identity of `M`. Chain-level Poincaré duality
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso`) identifies, for every DG local
system `𝓕`, the DG Morse complex of `-fᵢ` with the DG Morse cochain complex of `fᵢ` shifted by `n`:

`D_{fᵢ} : C_*(-fᵢ; 𝓕) ≅ C^{n - *}(fᵢ; 𝓕)`.

Reading `T` backwards gives a continuation chain system from `-f₁` to `-f₀`
(`TauCeti.IsAdaptedPseudoGradient.negMorseContinuationChainSystem`), hence a continuation map of DG
Morse complexes `C_*(-f₁; 𝓕) → C_*(-f₀; 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexContinuationHom`). On the cochain side, the
transposed continuation cocycle of `T` gives the cochain continuation map
`C^*(f₁; 𝓕) → C^*(f₀; 𝓕)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainContinuationHom`).
This file proves that Poincaré duality intertwines the two:

`D_{f₀} ∘ Ψ_{-f₁, -f₀} = Ψᵀ_{f₁, f₀}[n] ∘ D_{f₁}`,

on chains and on DG Morse homology and cohomology (the main results below, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

The entries of the continuation cocycle of the backward reading are the transposed entries of the
continuation cocycle of `T`, read through the reversal of loops, which are the entries of the
cochain continuation cocycle. Both duality isomorphisms are the identity of the coefficients up to
the same sign `(-1)^(n k)` in degree `k`, so the square commutes on the nose.

This is the naturality of Poincaré duality under continuation maps of Barraud, Damian, Humilière
and Oancea. It compares the duality isomorphisms on DG Morse homology for two choices of Morse
data on `M`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseContinuationCocycle_negMorseContinuationChainSystem_ν`: the continuation cocycle of the
  backward reading of `T` is the transposed continuation cocycle of `T`, read through the reversal
  of loops.
* `dgMorseComplexContinuationHom_comp_dgMorsePoincareDualityIso_hom`: chain-level Poincaré duality
  intertwines the continuation map from `-f₁` to `-f₀` with the cochain continuation map from `f₁`
  to `f₀`.
* `homologyMap_dgMorseComplexContinuationHom_comp_dgMorsePoincareDualityHomologyIso_hom`: the same
  square on DG Morse homology and cohomology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 9.
-/

public section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*} [Countable ι]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ x = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (.id M) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The continuation cocycle of `-f` graded by the Morse index.** The entry from `x` to `y` of
the continuation cocycle of `negMorseContinuationChainSystem T`, the continuation chain system from
`-f₁` to `-f₀` read backwards off `T`, is the entry from `x` to `y` of the transposed continuation
cocycle of `T`, carried from the graded opposite of `C_*(Ω_{y₀} Y)` to `C_*(Ω_{y₀} Y)` by the
reversal of loops. -/
theorem morseContinuationCocycle_negMorseContinuationChainSystem_ν
    (x : criticalPoints 𝓘(ℝ, E) (-f₁)) (y : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    ((hX₁.neg hf₁).morseContinuationCocycle (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
        hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) (θ.comp (.id M))
        (fun _ ↦ rfl) (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T)).ν x y =
      loopChainOpReversal Y y₀ R
        ((ContinuationCocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
          (hX₀.morseContinuationCocycle (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
            (θ.comp (.id M)) (fun _ ↦ rfl) T)).ν
          (equivOfEq criticalPoints_neg x) (equivOfEq criticalPoints_neg y)) := by
  -- Both cocycles have the push-forwards of the chains as entries, whatever map equal to `θ` their
  -- source Barraud–Cornea cocycle is evaluated through; this reduces the claim to the one for the
  -- backward reading graded by minus the Morse index. The hypotheses on the critical points of
  -- `-f₀` and `-f₁` are those on the critical points of `f₀` and `f₁` only up to unfolding
  -- `Set.equivOfEq`, so the steps are chained as terms rather than rewrites.
  refine ((hX₁.neg hf₁).morseContinuationCocycle_ν (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
    (h₀.neg hf₀) hf₁.neg hf₀.neg _ _ _ _ _ _ _ (fun _ ↦ rfl) _ x y).trans ?_
  refine (congrArg _ (congrFun₂ (hX₀.negMorseContinuationChainSystem_chain hX₁ hf₀ hf₁ hc₀ hc₁ T)
    x y)).trans ?_
  refine ((hX₁.neg hf₁).morseContinuationCocycle_ν (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
    (h₀.neg hf₀) hf₁.neg hf₀.neg _ _ _ _ _ _ θ (fun _ ↦ rfl) _ x y).symm.trans ?_
  refine (morseContinuationCocycle_negContinuationChainSystem_ν hX₀ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ _ _ hθ₀ hθ₁ _ _ (fun _ ↦ rfl) T x y).trans ?_
  rw [ContinuationCocycle.transpose_ν, ContinuationCocycle.transpose_ν,
    hX₀.morseContinuationCocycle_ν (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ θ
      (fun _ ↦ rfl) T,
    hX₀.morseContinuationCocycle_ν (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
      (θ.comp (.id M)) (fun _ ↦ rfl) T]

/-- **Poincaré duality is natural under continuation.** For a continuation chain system `T` from
`S₀` to `S₁` along the identity of `M` and a DG local system `𝓕`, chain-level Poincaré duality
intertwines the continuation map of DG Morse complexes from `-f₁` to `-f₀` of the backward reading
`negMorseContinuationChainSystem T` with the shift by the dimension `n` of `M` of the cochain
continuation map of `T` from `f₁` to `f₀`. -/
@[reassoc]
theorem dgMorseComplexContinuationHom_comp_dgMorsePoincareDualityIso_hom
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀)
        hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T) 𝓕 ≫
      (hX₀.dgMorsePoincareDualityIso hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕).hom =
    (hX₁.dgMorsePoincareDualityIso hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕).hom ≫
      (hX₀.dgMorseCochainContinuationHom (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
        T 𝓕)⟦(Module.finrank ℝ E : ℤ)⟧' := by
  classical
  rw [(hX₁.neg hf₁).dgMorseComplexContinuationHom_def (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
    (h₀.neg hf₀) hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
    (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
    (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
    (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
    (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T) 𝓕]
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  -- Both sides are read on the underlying families on the critical points of `f₀`: the duality
  -- isomorphisms are the identity of the coefficients times `(-1)^(n k)`, and the continuation
  -- maps act through the entries of their cocycles. The components of the composites are the
  -- composites of the components by definition, and so is the component of the shifted map
  -- (`CochainComplex.shiftFunctor_map_f'`), so each side is computed in term mode.
  refine (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E)).injective
    (Subtype.ext (((hX₀.twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hf₀
      hdense₀ hθ₀ hc₀ S₀ 𝓕 k _).trans ?_).trans
      (hX₀.twistedCochainComplexXEquiv_dgMorseCochainContinuationHom_f (.id M) hX₁ h₀ h₁ hf₀ hf₁
        hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 _ _).symm))
  refine (congrArg (fun F ↦ ((Module.finrank ℝ E : ℤ) * k).negOnePow •
    (F ∘ (Set.equivOfEq criticalPoints_neg).symm))
    (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule k g)).trans
    (Eq.trans ?_ (congrArg (fun F x ↦ ∑ z, MulOpposite.op ((hX₀.morseContinuationCochainCocycle
      (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T).ν z x) • F z)
      (hX₁.twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hf₁ hdense₁ hθ₁ hc₁
        S₁ 𝓕 k g)).symm)
  funext x
  simp only [Function.comp_apply, Pi.smul_apply, continuationMap_apply, Finset.smul_sum]
  -- The sum over the critical points of `-f₁` is the sum over those of `f₁`, the same points.
  refine Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun z ↦ ?_
  rw [morseContinuationCocycle_negMorseContinuationChainSystem_ν hX₀ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ₁ T, hX₀.morseContinuationCochainCocycle_ν (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T]
  simp only [ContinuationCocycle.transpose_ν, map_zsmul_unit, loopChainOpReversal_op,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact smul_comm _ _ _

/-- **Poincaré duality on homology is natural under continuation.** For a continuation chain system
`T` from `S₀` to `S₁` along the identity of `M`, `dgMorsePoincareDualityHomologyIso` intertwines the
map that the continuation map from `-f₁` to `-f₀` of the backward reading of `T` induces on DG Morse
homology in degree `k` with the map that the cochain continuation map of `T` induces on DG Morse
cohomology in degree `n + k`. -/
@[reassoc]
theorem homologyMap_dgMorseComplexContinuationHom_comp_dgMorsePoincareDualityHomologyIso_hom
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyMap ((hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M)
        (hX₀.neg hf₀) (h₁.neg hf₁) (h₀.neg hf₀) hf₁.neg hf₀.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M x) = y₀))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ T) 𝓕) k ≫
      (hX₀.dgMorsePoincareDualityHomologyIso hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 k).hom =
    (hX₁.dgMorsePoincareDualityHomologyIso hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 k).hom ≫
      HomologicalComplex.homologyMap (hX₀.dgMorseCochainContinuationHom (.id M) hX₁ h₀ h₁ hf₀ hf₁
        hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕) (Module.finrank ℝ E + k) := by
  rw [dgMorsePoincareDualityHomologyIso_hom, dgMorsePoincareDualityHomologyIso_hom]
  refine (HomologicalComplex.homologyMap_comp_assoc _ _ _ _).symm.trans ?_
  rw [dgMorseComplexContinuationHom_comp_dgMorsePoincareDualityIso_hom hX₀ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕]
  refine (HomologicalComplex.homologyMap_comp_assoc _ _ _ _).trans
    ((whisker_eq _ ?_).trans (Category.assoc _ _ _).symm)
  exact CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app _
    (hX₀.dgMorseCochainContinuationHom (.id M) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T
      𝓕) _ k _ rfl

end IsAdaptedPseudoGradient

end TauCeti
