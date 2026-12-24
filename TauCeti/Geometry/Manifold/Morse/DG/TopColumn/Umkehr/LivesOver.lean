/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Umkehr.Representing

/-!
# Classes living over the fundamental class through the DG Morse shriek map

Let `φ : M → M'` be a Morse–Smale map between compact boundaryless manifolds of dimensions `n` and
`n'`, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients, and `T` a
continuation chain system along `φ` representing classes `μ` of the continuation spaces. The DG
Morse Umkehr map `φ_! : H_*(M'; 𝓕) → H_{* + n - n'}(M; g^* 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) runs from the DG Morse complex of `-f₁`
to that of `-f₀`. When `M` is a point it is the shriek map `i_!` of the inclusion of a point, and
Barraud, Damian, Humilière and Oancea say that a class `α` of `M'` *lives over the fundamental
class* when `i_! α ≠ 0` (their Definition 2.3). On the DG Morse complex, `i_! α` vanishes exactly
when the component of `α` at the maximum `z_max` of `-f₁`, a minimum of `f₁`, vanishes
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`,
their Proposition 2.5). This file draws the consequences of that characterization which the
source states for fibrations.

* **The top column** (the source's Proposition 2.6). When `z_max` is the only minimum of `f₁`, the
  component at the maximum detects the top column `E^∞_{n',*}` of the index spectral sequence, so
  `i_! α = 0` exactly when `α` vanishes on the top column
  (`IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_indexToTopColumnEInfty_eq_zero`).
* **The top class with classical coefficients.** With coefficients in a local system concentrated
  in degree zero, the component at a unique maximum is injective in the top degree `n'`, and the
  Umkehr map preserves the vanishing of the component at the maximum, so `φ_!` is injective on
  the top-degree DG Morse homology `H_{n'}(M'; L)`
  (`IsMorseSmaleMap.injective_shiftMap_dgMorseComplexUmkehrHom_classical`). For the inclusion of a
  point this recovers the ordinary top class: a nonzero class of degree `n'` lives over the
  fundamental class.
* **Push-forward along a morphism of coefficients** (the source's Corollary 2.13). For a morphism
  `ψ : 𝓕 ⟶ 𝓖` of DG local systems, such as the one induced on the chains of the fibres by a map of
  fibrations over `M'`, the image `ψ_* α` lives over the fundamental class exactly when `ψ` keeps
  the component of `α` at the maximum nonzero
  (`IsMorseSmaleMap.shiftMap_dgMorseComplexUmkehrHom_homologyMap_eq_zero_iff`). The naturality of
  the Umkehr map in the coefficients, `φ_! ∘ ψ_* = (g^* ψ)_* ∘ φ_!`, is
  `TauCeti.IsAdaptedPseudoGradient.shiftMap_dgMorseComplexUmkehrHom_naturality`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_indexToTopColumnEInfty_eq_zero`: for the inclusion
  of a point and a unique minimum of `f₁`, the shriek map vanishes on a class exactly when the
  class vanishes on the top column of the index spectral sequence.
* `injective_shiftMap_dgMorseComplexUmkehrHom_classical`: with classical coefficients and a unique
  minimum of `f₁`, the Umkehr map is injective on DG Morse homology of top degree.
* `shiftMap_dgMorseComplexUmkehrHom_homologyMap_eq_zero_iff`: for the inclusion of a point, the
  shriek map vanishes on the image of a class under a morphism `ψ` of DG local systems exactly
  when `ψ` kills the component of the class at the maximum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Propositions 2.5,
  2.6 and 2.12, Corollary 2.13).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9 and 10.
-/

public section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type u} [Countable ι]

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

namespace IsMorseSmaleMap

variable (h : IsMorseSmaleMap hX₀ hX₁ φ)

/-! ### The top column and push-forward along a morphism of coefficients -/

section TopColumn

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type u} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝓕 : DGLocalSystem Y y₀ R)
  {xmax : criticalPoints 𝓘(ℝ, E) (-f₀)}
  (hxmax : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) xmax = finrank ℝ E)
  {zmax : criticalPoints 𝓘(ℝ, E') (-f₁)}
  (hzmax : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) zmax = finrank ℝ E')
  {μ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}

include h hxmax hzmax in
/-- **Living over the fundamental class is detected by the top column** (the Morse form of
Barraud–Damian–Humilière–Oancea, Proposition 2.6). Let `x_max` be the only critical point of `-f₀`,
so that the Umkehr map along the Morse–Smale map `φ` is the shriek map `i_!` of the inclusion of a
point, and let `z_max` be the only minimum of `f₁`, the critical point of `-f₁` of top index. For a
continuation chain system `T` representing classes `μ`, with `μ` fundamental on the continuation
space from `x_max` to `z_max`, `i_! α` vanishes exactly when `α` vanishes on the top column
`E^∞_{n',*}` of the index spectral sequence of the DG Morse complex of `-f₁`. -/
theorem shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_indexToTopColumnEInfty_eq_zero
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (huniq : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁),
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z = zmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).homology k) :
    ((homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α = 0 ↔
      (((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).indexToTopColumnEInfty 𝓕.differential
        𝓕.isDGRightModule
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := -f₁) x) k).hom α = 0 :=
  (h.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
      hθ g hg H Tm T 𝓕 hxmax hzmax hall hT hμ hφ α).trans
    ((hX₁.neg hf₁).indexToTopColumnEInfty_eq_zero_iff_dgMorseMaxComponent_eq_zero hf₁.neg _ _
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ 𝓕 hzmax huniq α).symm

include h hxmax hzmax in
/-- **The shriek map of a point on the image under a morphism of coefficients** (the Morse form
of Barraud–Damian–Humilière–Oancea, Corollary 2.13). Let `x_max` be the only critical point of
`-f₀`, so that the Umkehr map along the Morse–Smale map `φ` is the shriek map `i_!` of the
inclusion of a point, and let `z_max` be a critical point of `-f₁` of top index, a minimum of
`f₁`, whose stable manifold contains `φ x_max`. For a continuation chain system `T` representing
classes `μ`, with `μ` fundamental on the continuation space from `x_max` to `z_max`, and a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems, `i_!` vanishes on the image `ψ_* α` of a class exactly when `ψ`
kills the component of `α` at the maximum `z_max`: `ψ_* α` lives over the fundamental class of
`M'` exactly when `ψ` keeps that component nonzero. -/
theorem shiftMap_dgMorseComplexUmkehrHom_homologyMap_eq_zero_iff {𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).homology k) :
    ((homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓖) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom
        ((homologyMap (((hX₁.neg hf₁).dgMorseComplexFunctor hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).map ψ) k).hom α) = 0 ↔
      DGRightModuleHom.cohomologyMap ψ ((hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax k α) = 0 :=
  (h.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
      g hg H Tm T 𝓖 hxmax hzmax hall hT hμ hφ _).trans
    (Submodule.coe_eq_zero.symm.trans (Eq.congr_left
      ((hX₁.neg hf₁).coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap hf₁.neg _ _
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ 𝓕 hzmax ψ α)))

end TopColumn

/-! ### The top degree with classical coefficients -/

section Classical

universe w

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : TopCat.{u}} {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (L : LocalCoefficientSystem.{u, u, w} R Y)
  {xmax : criticalPoints 𝓘(ℝ, E) (-f₀)}
  (hxmax : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) xmax = finrank ℝ E)
  {zmax : criticalPoints 𝓘(ℝ, E') (-f₁)}
  (hzmax : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) zmax = finrank ℝ E')
  {μ : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}

include h hxmax hzmax in
/-- **With classical coefficients the Umkehr map is injective in the top degree.** Let `L` be a
local system on `Y`, read at `y₀` as a DG local system concentrated in degree zero, and let
`z_max` be the only minimum of `f₁`, the critical point of `-f₁` of top index `n'`. Let `x_max` be
a minimum of `f₀` with `φ x_max` in the stable manifold of `z_max`, and `T` a continuation chain
system representing classes `μ`, with `μ` fundamental on the continuation space from `x_max` to
`z_max`. Then the Umkehr map `φ_!` along the Morse–Smale map `φ` is injective on the DG Morse
homology `H_{n'}(M'; L)` of top degree. For the inclusion of a point, every nonzero class of top
degree lives over the fundamental class of `M'`. -/
theorem injective_shiftMap_dgMorseComplexUmkehrHom_classical
    (huniq : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁),
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z = zmax)
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μ)
    (hμ : IsFundamentalClassRel
      (μ (Set.equivOfEq criticalPoints_neg xmax) (Set.equivOfEq criticalPoints_neg zmax)))
    (hφ : φ xmax ∈ hX₁.flow.stableSet zmax) {k : ℤ} (hk : k + finrank ℝ E' = 0) :
    Function.Injective ((homologyFunctor _ _ 0).shiftMap
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T (classicalDGLocalSystem y₀ L)) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
        (add_comm _ _)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun α hα ↦ ?_
  -- The image has zero component at the maximum `x_max`, so `α` has zero component at `z_max`.
  have hm := (h.dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff h₀ h₁ hf₀ hf₁ hc₀
    hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T _ hxmax hzmax hT hμ hφ α).1
      (by rw [hα, map_zero])
  exact (injective_iff_map_eq_zero _).1 ((hX₁.neg hf₁).injective_dgMorseMaxComponent_classical
    hf₁.neg _ _ (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ L hzmax huniq hk) α hm

end Classical

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
