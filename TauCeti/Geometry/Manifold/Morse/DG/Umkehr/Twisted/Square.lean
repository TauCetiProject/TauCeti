/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Continuation.RankOneTwist
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Square
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Twisted

/-!
# Continuation naturality of twisted Umkehr maps

Let `φ : M → M'` be a map between compact boundaryless manifolds of dimensions `n` and `n'`, not
assumed orientable. Let `f₀`, `f₁` be Morse functions on `M` and `f₂`, `f₃` Morse functions on `M'`,
with Morse–Smale adapted pseudo-gradients and chain systems `S₀`, `S₁`, `S₂`, `S₃` on their
trajectory spaces, and let `g : (Y₀, x₀) → (Y, y₀)` be a based map of the target spaces of the
collapse maps. For rank-one local systems `L₀` and `N` on `Y₀` and `L₁` on `Y` with
`N ⊗ L₀ = g^* L₁`, the twisted Umkehr map
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedUmkehrHom`) for `f_i` and `f_j` is

`φ_! : C(-f_j, S_j twisted by L₁; 𝓕) ⟶ C(-f_i, S_i twisted by L₀; g^* 𝓕 ⊗ N)⟦n' - n⟧`.

This file shows that in DG Morse homology it commutes with the continuation maps for changes of the
Morse functions of `M` and of `M'`. These are the continuation maps
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexNegTwistedContinuationHom` between the twisted
backward chain systems. For the orientation local systems, `L₀ = o_M`, `L₁ = o_{M'}` and
`N = o_M ⊗ g^* o_{M'}`, so the results apply to
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexOrientationUmkehrHom`.

For continuation chain systems `T`, `T'` and `T''` along `φ` from `S₀` to `S₂`, from `S₁` to `S₃`
and from `S₀` to `S₃`, and `C`, `C'` along the identities from `S₀` to `S₁` and from `S₂` to `S₃`:

* the twisted Umkehr map built from `T''` is the continuation map of `C'`, twisted by `L₁`, followed
  by the twisted Umkehr map built from `T`;
* the twisted Umkehr map built from `T''` is the twisted Umkehr map built from `T'` followed by the
  shift of the continuation map of `C`, twisted by `L₀`, with coefficients in `g^* 𝓕 ⊗ N`;
* hence the square `Ψ_{C'} ≫ φ_!^T = φ_!^{T'} ≫ Ψ_C⟦n' - n⟧` commutes, as soon as some `T''` exists.

A twisted Umkehr map with coefficients in `𝓕` is the untwisted one with coefficients in `𝓕 ⊗ L₁`,
between isomorphisms which move the twists between the chain systems and the coefficients. These
isomorphisms commute with the continuation maps, so each triangle follows from the untwisted one
with coefficients in `𝓕 ⊗ L₁`. The reduction takes the untwisted equality in homology as its only
hypothesis. The untwisted triangles of `TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Square` then give
the twisted ones under the same hypotheses: the DG Morse complexes with coefficients in the loop
chains are Brown models, and the continuation chain systems satisfy a degree-zero condition at the
minima. These hypotheses concern the untwisted chain systems only.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`, from the untwisted equalities in homology:

* `homologyMap_dgMorseComplexTwistedUmkehrHom_eq_negTwistedContinuationHom_comp`: continuation on
  the target.
* `homologyMap_dgMorseComplexTwistedUmkehrHom_eq_comp_negTwistedContinuationHom`: continuation on
  the source.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, over any coefficient ring:

* `homologyMap_dgMorseComplexTwistedUmkehrHom_eq_negTwistedContinuationHom_comp_of_augment_eq`,
  `homologyMap_dgMorseComplexTwistedUmkehrHom_eq_comp_negTwistedContinuationHom_of_augment_eq`: the
  two triangles for Brown models.
* `homologyMap_negTwistedContinuationHom_comp_dgMorseComplexTwistedUmkehrHom_of_augment_eq`: the
  twisted Umkehr maps commute with the continuation maps.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 9 and 10.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§2.3 and 2.4.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### From untwisted to twisted continuation naturality -/

section Transfer

universe u v

/-- Morphisms of complexes with the same map in homology still have the same map in homology after
composing them with fixed morphisms on both sides. -/
private theorem homologyMap_comp_comp_congr {R : Type*} [Ring R]
    {K₁ K₂ K₃ K₄ : CochainComplex (ModuleCat R) ℤ} (a : K₁ ⟶ K₂) {p q : K₂ ⟶ K₃} (b : K₃ ⟶ K₄)
    {k : ℤ} (h : homologyMap p k = homologyMap q k) :
    homologyMap (a ≫ p ≫ b) k = homologyMap (a ≫ q ≫ b) k := by
  simp only [homologyMap_comp, h]

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ f₁ : M → ℝ} {f₂ f₃ : M' → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₂ X₃ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃) {φ : C(M, M')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E') f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E') f₃) {c₀ c₁ c₂ c₃ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₂), c₂ i ≠ f₂ x)
  (hc₃ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₃), c₃ i ≠ f₃ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₂, Ioo (f₂ y) (f₂ x) ⊆ closure (range c₂))
  (hdense₃ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₃, Ioo (f₃ y) (f₃ x) ⊆ closure (range c₃))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E') f₂, θ x = y₀)
  (hθ₃ : ∀ x : criticalPoints 𝓘(ℝ, E') f₃, θ x = y₀)
  (hθφ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθφ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ (φ x) = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H H' H'' : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E') f₂)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₃)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {S₂ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₂ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₂ x : ℤ)) (hX₂.morseBrokenTrajectorySpaceComp hc₂) R}
  {S₃ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₃ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₃ x : ℤ)) (hX₃.morseBrokenTrajectorySpaceComp hc₃) R}
  (Tm₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (Tm₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₂) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₂ hf₂ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₂) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₂ hf₂ hc₂ x y z) S₀ S₂)
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₁) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₁.morseContinuationSpaceSourceComp φ hX₃ hf₃ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₁) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₁.morseContinuationSpaceTargetComp φ hX₃ hf₃ hc₃ x y z) S₁ S₃)
  (T'' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₃ hf₃ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₃ hf₃ hc₃ x y z) S₀ S₃)
  (C : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (C' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E') f₂) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₂.morseContinuationSpaceSourceComp (ContinuousMap.id M') hX₃ hf₃ hc₂ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E') f₂) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₂.morseContinuationSpaceTargetComp (ContinuousMap.id M') hX₃ hf₃ hc₃ x y z) S₂ S₃)
  {L₀ N : RankOneLocalSystem Y₀ x₀ R} {L₁ : RankOneLocalSystem Y y₀ R}
  (hN : N * L₀ = RankOneLocalSystem.pullback g hg L₁)

/-- **Continuation on the target for twisted Umkehr maps, from the untwisted one.** Let
`N ⊗ L₀ = g^* L₁`. If, in degree `k` of DG Morse homology, the Umkehr map from `-f₃` to `-f₀` built
from `T''` is the continuation map of the backward reading of `C'` followed by the Umkehr map from
`-f₂` to `-f₀` built from `T`, with coefficients in `𝓕 ⊗ L₁`, then the same holds for the Umkehr
maps twisted by `L₀`, `L₁` and `N` and the continuation map twisted by `L₁`, with coefficients in
`𝓕`. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_eq_negTwistedContinuationHom_comp
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₂))]
    [Fintype (criticalPoints 𝓘(ℝ, E') (-f₃))] (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (h : homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₃ h₀ h₃ hf₀ hf₃ hc₀ hc₃ hdense₀ hdense₃
          hθ₀ hθφ₀ hθ₃ g hg H'' Tm₀ T'' (L₁.tensor.obj 𝓕)) k =
      homologyMap ((hX₃.neg hf₃).dgMorseComplexContinuationHom (.id M') (hX₂.neg hf₂) (h₃.neg hf₃)
          (h₂.neg hf₂) hf₃.neg hf₂.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₃)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₂)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₃
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₃) y) ((-f₃) x) ⊆ closure (range (-c₃))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₂
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₂) y) ((-f₂) x) ⊆ closure (range (-c₂))))
          (fun x ↦ (hθ₃ (Set.equivOfEq criticalPoints_neg x) : θ (ContinuousMap.id M' x) = y₀))
          (fun x ↦ (hθ₂ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (hX₂.negMorseContinuationChainSystem hX₃ hf₂ hf₃ hc₂ hc₃ C')
          (L₁.tensor.obj 𝓕) ≫
        hX₀.dgMorseComplexUmkehrHom φ hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
          hθ₀ hθφ₀ hθ₂ g hg H Tm₀ T (L₁.tensor.obj 𝓕)) k) :
    homologyMap (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₃ h₀ h₃ hf₀ hf₃ hc₀ hc₃ hdense₀ hdense₃
          hθ₀ hθφ₀ hθ₃ g hg H'' Tm₀ T'' hN 𝓕) k =
      homologyMap (hX₂.dgMorseComplexNegTwistedContinuationHom hX₃ h₂ h₃ hf₂ hf₃ hc₂ hc₃ hdense₂
          hdense₃ hθ₂ hθ₃ L₁ C' 𝓕 ≫
        hX₀.dgMorseComplexTwistedUmkehrHom φ hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
          hθ₀ hθφ₀ hθ₂ g hg H Tm₀ T hN 𝓕) k := by
  rw [dgMorseComplexTwistedUmkehrHom_def, dgMorseComplexTwistedUmkehrHom_def]
  refine (homologyMap_comp_comp_congr _ _ h).trans (congrArg (fun f ↦ homologyMap f k) ?_)
  -- The middle objects of the composites agree only up to unfolding the coefficient functors, so
  -- the squares are pasted by lemmas applied as terms.
  exact ((whisker_eq _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
    ((eq_whisker (hX₂.dgMorseComplexNegTwistedContinuationHom_comp_dgMorseComplexTensorIso_inv hX₃
      h₂ h₃ hf₂ hf₃ hc₂ hc₃ hdense₂ hdense₃ hθ₂ hθ₃ L₁ C' 𝓕) _).symm.trans (Category.assoc _ _ _))

/-- **Continuation on the source for twisted Umkehr maps, from the untwisted one.** Let
`N ⊗ L₀ = g^* L₁`. If, in degree `k` of DG Morse homology, the Umkehr map from `-f₃` to `-f₀` built
from `T''` is the Umkehr map from `-f₃` to `-f₁` built from `T'` followed by the continuation map of
the backward reading of `C`, with coefficients in `𝓕 ⊗ L₁` and in `g^*(𝓕 ⊗ L₁)`, then the same holds
for the Umkehr maps twisted by `L₀`, `L₁` and `N` and the continuation map twisted by `L₀`, with
coefficients in `𝓕` and in `g^* 𝓕 ⊗ N`. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_eq_comp_negTwistedContinuationHom
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E') (-f₃))] (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (h : homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₃ h₀ h₃ hf₀ hf₃ hc₀ hc₃ hdense₀ hdense₃
          hθ₀ hθφ₀ hθ₃ g hg H'' Tm₀ T'' (L₁.tensor.obj 𝓕)) k =
      homologyMap (hX₁.dgMorseComplexUmkehrHom φ hX₃ h₁ h₃ hf₁ hf₃ hc₁ hc₃ hdense₁ hdense₃
          hθ₁ hθφ₁ hθ₃ g hg H' Tm₁ T' (L₁.tensor.obj 𝓕) ≫
        ((hX₁.neg hf₁).dgMorseComplexContinuationHom (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
          (h₀.neg hf₀) hf₁.neg hf₀.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₁ (Set.equivOfEq criticalPoints_neg x) : θ₀ (ContinuousMap.id M x) = x₀))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (hX₀.negMorseContinuationChainSystem hX₁ hf₀ hf₁ hc₀ hc₁ C)
          ((DGLocalSystem.pullback R g hg).obj (L₁.tensor.obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧') k) :
    homologyMap (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₃ h₀ h₃ hf₀ hf₃ hc₀ hc₃ hdense₀ hdense₃
          hθ₀ hθφ₀ hθ₃ g hg H'' Tm₀ T'' hN 𝓕) k =
      homologyMap (hX₁.dgMorseComplexTwistedUmkehrHom φ hX₃ h₁ h₃ hf₁ hf₃ hc₁ hc₃ hdense₁ hdense₃
          hθ₁ hθφ₁ hθ₃ g hg H' Tm₁ T' hN 𝓕 ≫
        (hX₀.dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ L₀ C
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧') k := by
  rw [dgMorseComplexTwistedUmkehrHom_def, dgMorseComplexTwistedUmkehrHom_def]
  refine (homologyMap_comp_comp_congr _ _ h).trans (congrArg (fun f ↦ homologyMap f k) ?_)
  -- The middle objects of the composites agree only up to unfolding the coefficient functors, so
  -- the squares are pasted by lemmas applied as terms.
  refine Eq.trans (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ ?_)))
    ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm
  refine (Functor.map_comp _ _ _).symm.trans ((congrArg (CategoryTheory.Functor.map _) ?_).trans
    (Functor.map_comp _ _ _))
  -- Move the continuation map past the identification `g^*(𝓕 ⊗ L₁) ≅ (g^* 𝓕 ⊗ N) ⊗ L₀` of
  -- coefficients, by naturality, and then past the one moving `L₀` to the chain systems.
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (whisker_eq _
    (hX₀.dgMorseComplexTensorIso_hom_comp_dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁
      hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ L₀ C _))).symm
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker
    ((hX₁.neg hf₁).dgMorseComplexContinuationHom_naturality (.id M) (hX₀.neg hf₀) (h₁.neg hf₁)
      (h₀.neg hf₀) hf₁.neg hf₀.neg _ _ _ _ _ _ _
      ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app 𝓕)).symm _).trans
        (Category.assoc _ _ _))

end Transfer

/-! ### Continuation naturality over any ring -/

namespace IsMorseSmale

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ f₁ : M → ℝ} {f₂ f₃ : M' → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₂ X₃ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃} {φ : C(M, M')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E') f₂)
  (hf₃ : IsMorse 𝓘(ℝ, E') f₃) {c₀ c₁ c₂ c₃ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₁), c₁ i ≠ f₁ x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₂), c₂ i ≠ f₂ x)
  (hc₃ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₃), c₃ i ≠ f₃ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₂, Ioo (f₂ y) (f₂ x) ⊆ closure (range c₂))
  (hdense₃ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₃, Ioo (f₃ y) (f₃ x) ⊆ closure (range c₃))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E') f₂, θ x = y₀)
  (hθ₃ : ∀ x : criticalPoints 𝓘(ℝ, E') f₃, θ x = y₀)
  (hθφ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθφ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, θ (φ x) = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H H' H'' : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E') f₂)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₃)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {S₂ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₂ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₂ x : ℤ)) (hX₂.morseBrokenTrajectorySpaceComp hc₂) R}
  {S₃ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₃ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₃ x : ℤ)) (hX₃.morseBrokenTrajectorySpaceComp hc₃) R}
  (Tm₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (Tm₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₂) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₂ hf₂ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₂) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₂ hf₂ hc₂ x y z) S₀ S₂)
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₁) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₁.morseContinuationSpaceSourceComp φ hX₃ hf₃ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₁) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₁.morseContinuationSpaceTargetComp φ hX₃ hf₃ hc₃ x y z) S₁ S₃)
  (T'' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₃ hf₃ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₃ hf₃ hc₃ x y z) S₀ S₃)
  (C : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E) f₁) ↦
      hX₀.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (C' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E') f₂) (z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₂.morseContinuationSpaceSourceComp (ContinuousMap.id M') hX₃ hf₃ hc₂ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E') f₂) (y z : criticalPoints 𝓘(ℝ, E') f₃) ↦
      hX₂.morseContinuationSpaceTargetComp (ContinuousMap.id M') hX₃ hf₃ hc₃ x y z) S₂ S₃)
  (K : Type) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
  (Γ₂ : CellChainSystem (hX₂.morseLatourCellComp hc₂) S₂)
  (Γ₃ : CellChainSystem (hX₃.morseLatourCellComp hc₃) S₃)
  (hε₀ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
        (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
          (pathFromChainAugmentationHom Y₀ x₀ K R ∘
            Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u =
        (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
          (hX₀.barraudCorneaCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
            (pathFromChainAugmentationHom Y₀ x₀ K R ∘
              Γ₀.evaluatedChain (hX₀.morseCellEvaluation h₀ hf₀ hc₀ hdense₀ hθ₀) K) u' +
          (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w' = w)
  (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
        (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
          (pathFromChainAugmentationHom Y₀ x₀ K R ∘
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ₁) K) u =
        (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
          (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
            (pathFromChainAugmentationHom Y₀ x₀ K R ∘
              Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ₁) K) u' +
          (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w' = w)
  (hε₂ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  (hε₃ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₃.barraudCorneaCocycle hf₃ hdense₃ hθ₃ hc₃ S₃).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₃.evaluatedChain (hX₃.morseCellEvaluation h₃ hf₃ hc₃ hdense₃ hθ₃) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₃.barraudCorneaCocycle hf₃ hdense₃ hθ₃ hc₃ S₃).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₃.evaluatedChain (hX₃.morseCellEvaluation h₃ hf₃ hc₃ hdense₃ hθ₃) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  {L₀ N : RankOneLocalSystem Y₀ x₀ R} {L₁ : RankOneLocalSystem Y y₀ R}
  (hN : N * L₀ = RankOneLocalSystem.pullback g hg L₁)

include K Γ₀ Γ₂ Γ₃ hε₀ hε₂ hε₃ in
/-- **The twisted Umkehr map is natural under continuation on the target, over any ring.** Let
`N ⊗ L₀ = g^* L₁`, let `T` and `T''` be continuation chain systems along `φ` from `S₀` to `S₂` and
from `S₀` to `S₃`, and `C'` one along the identity of `M'` from `S₂` to `S₃`. Suppose that the DG
Morse complexes of `f₀`, `f₂` and `f₃` with coefficients in the loop chains are Brown models,
through the cell chain systems `Γ₀`, `Γ₂` and `Γ₃` on the Latour cells, and that `T`, `T''` and `C'`
satisfy the degree-zero condition `ε(Γ(x)) = ∑ r, ε(T(x, r)) ε(Γ'(r))` at the critical points `x` of
index `0` of their source. Then, in every degree of DG Morse homology, the twisted Umkehr map from
`-f₃` to `-f₀` built from `T''` is the continuation map from `-f₃` to `-f₂` of the backward reading
of `C'`, twisted by `L₁`, followed by the twisted Umkehr map from `-f₂` to `-f₀` built from `T`. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_eq_negTwistedContinuationHom_comp_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₂))]
    [Fintype (criticalPoints 𝓘(ℝ, E') (-f₃))]
    (hnormT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnormT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormC' : ∀ x : criticalPoints 𝓘(ℝ, E') f₂, manifoldMorseIndex 𝓘(ℝ, E') f₂ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₂.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₃ h₀ h₃ hf₀ hf₃ hc₀ hc₃ hdense₀ hdense₃
          hθ₀ hθφ₀ hθ₃ g hg H'' Tm₀ T'' hN 𝓕) k =
      homologyMap (hX₂.dgMorseComplexNegTwistedContinuationHom hX₃ h₂ h₃ hf₂ hf₃ hc₂ hc₃ hdense₂
          hdense₃ hθ₂ hθ₃ L₁ C' 𝓕 ≫
        hX₀.dgMorseComplexTwistedUmkehrHom φ hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
          hθ₀ hθφ₀ hθ₂ g hg H Tm₀ T hN 𝓕) k :=
  homologyMap_dgMorseComplexTwistedUmkehrHom_eq_negTwistedContinuationHom_comp hX₀ hX₂ hX₃ h₀ h₂ h₃
    hf₀ hf₂ hf₃ hc₀ hc₂ hc₃ hdense₀ hdense₂ hdense₃ hθ₀ hθ₂ hθ₃ hθφ₀ g hg H H'' Tm₀ T T'' C' hN 𝓕 k
    (homologyMap_dgMorseComplexUmkehrHom_eq_dgMorseComplexContinuationHom_comp_of_augment_eq h₀ h₂
      h₃ hf₀ hf₂ hf₃ hc₀ hc₂ hc₃ hdense₀ hdense₂ hdense₃ hθ₀ hθ₂ hθ₃ hθφ₀ g hg H H'' Tm₀ T T'' C' K
      Γ₀ Γ₂ Γ₃ hε₀ hε₂ hε₃ hnormT hnormT'' hnormC' (L₁.tensor.obj 𝓕) k)

include K Γ₀ Γ₁ Γ₃ hε₀ hε₁ hε₃ in
/-- **The twisted Umkehr map is natural under continuation on the source, over any ring.** Let
`N ⊗ L₀ = g^* L₁`, let `T'` and `T''` be continuation chain systems along `φ` from `S₁` to `S₃` and
from `S₀` to `S₃`, and `C` one along the identity of `M` from `S₀` to `S₁`. Suppose that the DG
Morse complexes of `f₀`, `f₁` and `f₃` with coefficients in the loop chains are Brown models,
through the cell chain systems `Γ₀`, `Γ₁` and `Γ₃` on the Latour cells, and that `T'`, `T''` and `C`
satisfy the degree-zero condition at the critical points of index `0` of their source. Then, in
every degree of DG Morse homology, the twisted Umkehr map from `-f₃` to `-f₀` built from `T''` is
the twisted Umkehr map from `-f₃` to `-f₁` built from `T'` followed by the continuation map from
`-f₁` to `-f₀` of the backward reading of `C`, twisted by `L₀`, with coefficients in `g^* 𝓕 ⊗ N` and
shifted by `dim M' - dim M`. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_eq_comp_negTwistedContinuationHom_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E') (-f₃))]
    (hnormT' : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₃ h₀ h₃ hf₀ hf₃ hc₀ hc₃ hdense₀ hdense₃
          hθ₀ hθφ₀ hθ₃ g hg H'' Tm₀ T'' hN 𝓕) k =
      homologyMap (hX₁.dgMorseComplexTwistedUmkehrHom φ hX₃ h₁ h₃ hf₁ hf₃ hc₁ hc₃ hdense₁ hdense₃
          hθ₁ hθφ₁ hθ₃ g hg H' Tm₁ T' hN 𝓕 ≫
        (hX₀.dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ L₀ C
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧') k :=
  homologyMap_dgMorseComplexTwistedUmkehrHom_eq_comp_negTwistedContinuationHom hX₀ hX₁ hX₃ h₀ h₁ h₃
    hf₀ hf₁ hf₃ hc₀ hc₁ hc₃ hdense₀ hdense₁ hdense₃ hθ₀ hθ₁ hθ₃ hθφ₀ hθφ₁ g hg H' H'' Tm₀ Tm₁ T' T''
    C hN 𝓕 k
    (homologyMap_dgMorseComplexUmkehrHom_eq_comp_dgMorseComplexContinuationHom_of_augment_eq h₀ h₁
      h₃ hf₀ hf₁ hf₃ hc₀ hc₁ hc₃ hdense₀ hdense₁ hdense₃ hθ₀ hθ₁ hθ₃ hθφ₀ hθφ₁ g hg H' H'' Tm₀ Tm₁
      T' T'' C K Γ₀ Γ₁ Γ₃ hε₀ hε₁ hε₃ hnormT' hnormT'' hnormC (L₁.tensor.obj 𝓕) k)

include K Γ₀ Γ₁ Γ₂ Γ₃ hε₀ hε₁ hε₂ hε₃ T'' in
/-- **Twisted Umkehr maps commute with continuation maps, over any ring.** Let `N ⊗ L₀ = g^* L₁`,
let `T` and `T'` be continuation chain systems along `φ` from `S₀` to `S₂` and from `S₁` to `S₃`,
and `C` and `C'` ones along the identities of `M` and `M'` from `S₀` to `S₁` and from `S₂` to `S₃`.
Suppose that some continuation chain system `T''` along `φ` from `S₀` to `S₃` exists, that the DG
Morse complexes of `f₀`, `f₁`, `f₂` and `f₃` with coefficients in the loop chains are Brown models,
through the cell chain systems `Γ₀`, `Γ₁`, `Γ₂` and `Γ₃` on the Latour cells, and that `T`, `T'`,
`T''`, `C` and `C'` satisfy the degree-zero condition at the critical points of index `0` of their
source. Then, in every degree of DG Morse homology, the continuation map from `-f₃` to `-f₂`
twisted by `L₁` followed by the twisted Umkehr map from `-f₂` to `-f₀` is the twisted Umkehr map
from `-f₃` to `-f₁` followed by the continuation map from `-f₁` to `-f₀` twisted by `L₀`, with
coefficients in `g^* 𝓕 ⊗ N` and shifted by `dim M' - dim M`. -/
theorem homologyMap_negTwistedContinuationHom_comp_dgMorseComplexTwistedUmkehrHom_of_augment_eq
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E') (-f₂))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₃))]
    (hnormT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnormT' : ∀ x : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (hnormC : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnormC' : ∀ x : criticalPoints 𝓘(ℝ, E') f₂, manifoldMorseIndex 𝓘(ℝ, E') f₂ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₂.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (C'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₃.chain r 0))
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₂.dgMorseComplexNegTwistedContinuationHom hX₃ h₂ h₃ hf₂ hf₃ hc₂ hc₃ hdense₂
          hdense₃ hθ₂ hθ₃ L₁ C' 𝓕 ≫
        hX₀.dgMorseComplexTwistedUmkehrHom φ hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
          hθ₀ hθφ₀ hθ₂ g hg H Tm₀ T hN 𝓕) k =
      homologyMap (hX₁.dgMorseComplexTwistedUmkehrHom φ hX₃ h₁ h₃ hf₁ hf₃ hc₁ hc₃ hdense₁ hdense₃
          hθ₁ hθφ₁ hθ₃ g hg H' Tm₁ T' hN 𝓕 ≫
        (hX₀.dgMorseComplexNegTwistedContinuationHom hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
          hdense₁ hθ₀ hθ₁ L₀ C
          (N.tensor.obj ((DGLocalSystem.pullback R g hg).obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧') k :=
  (homologyMap_dgMorseComplexTwistedUmkehrHom_eq_negTwistedContinuationHom_comp_of_augment_eq h₀ h₂
    h₃ hf₀ hf₂ hf₃ hc₀ hc₂ hc₃ hdense₀ hdense₂ hdense₃ hθ₀ hθ₂ hθ₃ hθφ₀ g hg H H Tm₀ T T'' C' K Γ₀
    Γ₂ Γ₃ hε₀ hε₂ hε₃ hN hnormT hnormT'' hnormC' 𝓕 k).symm.trans
    (homologyMap_dgMorseComplexTwistedUmkehrHom_eq_comp_negTwistedContinuationHom_of_augment_eq h₀
      h₁ h₃ hf₀ hf₁ hf₃ hc₀ hc₁ hc₃ hdense₀ hdense₁ hdense₃ hθ₀ hθ₁ hθ₃ hθφ₀ hθφ₁ g hg H' H Tm₀ Tm₁
      T' T'' C K Γ₀ Γ₁ Γ₃ hε₀ hε₁ hε₃ hN hnormT' hnormT'' hnormC 𝓕 k)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
