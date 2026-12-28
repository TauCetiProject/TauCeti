/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.RankOneTwist
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn
import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor

/-!
# The component at the maximum and rank-one twists

Let `f` be a Morse function on a compact manifold of dimension `n`, and `L` a local system of rank
one on the space `Y` whose Moore loops carry the Barraud–Cornea cocycle. The DG Morse complex with
coefficients in `𝓕 ⊗ L` is isomorphic to the one with coefficients in `𝓕` built on the chain
system twisted by `L` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTensorIso`). Both have a
component at a critical point `x_max` of index `n`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`), with values in `H(𝓕 ⊗ L)` and in `H(𝓕)`.

The module `𝓕 ⊗ L` is `𝓕` with its action restricted along the automorphism of the loop chains
given by `L`, so the two targets have the same underlying cohomology. This file shows that the
isomorphism of complexes respects the components under this identification. Hence the component
at the maximum with coefficients in `𝓕 ⊗ L` vanishes on a class, or is bijective in a degree,
exactly when the component for the twisted chain system does. Twisting the chain system by `L` and
the coefficients by an inverse `L'` of `L` therefore preserves bijectivity.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_hom`,
  `coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_inv`: the components at the maximum
  correspond under the isomorphism of complexes.
* `dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_inv_eq_zero_iff`: they vanish on
  corresponding classes.
* `bijective_dgMorseMaxComponent_tensor_iff`: they are bijective in the same degrees.
* `bijective_dgMorseMaxComponent_rankOneTwist_tensor_iff`: twisting the chain system by `L` and the
  coefficients by the inverse of `L` preserves bijectivity.
* `injective_dgMorseMaxComponent_tensor_iff`,
  `injective_dgMorseMaxComponent_rankOneTwist_tensor_iff` and
  `exists_dgMorseMaxComponent_tensor_eq_iff`,
  `exists_dgMorseMaxComponent_rankOneTwist_tensor_eq_iff`: the same for injectivity and for the
  classes of the coefficients which are components at the maximum.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Proposition 2.5).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 12.
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (L : RankOneLocalSystem Y y₀ R) (𝓕 : DGLocalSystem Y y₀ R)
  {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = finrank ℝ E)

/-- **The component at the maximum with coefficients in `𝓕 ⊗ L`.** The isomorphism from the DG
Morse complex with coefficients in `𝓕 ⊗ L` to the one of the chain system twisted by `L`, with
coefficients in `𝓕`, carries the component at the maximum to the component at the maximum, under
the identification of the cohomology of `𝓕 ⊗ L` with that of `𝓕`. -/
theorem coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_hom {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc S (L.tensor.obj 𝓕)).homology k) :
    (hX.dgMorseMaxComponent hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕 hmax k
        ((homologyMap (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).hom k).hom α) :
        𝓕.isDGRightModule.Cohomology) =
      DGRightModuleCat.restrictScalarsCohomologyEquiv L.twist 𝓕
        (hX.dgMorseMaxComponent hf hdense hθ hc S (L.tensor.obj 𝓕) hmax k α) := by
  obtain ⟨a, ha, rfl⟩ := (hX.dgMorseComplex hf hdense hθ hc S
    (L.tensor.obj 𝓕)).exists_homologyπ_moduleCatCyclesMk_eq (k + 1) (by simp) α
  rw [homologyMap_homologyπ_moduleCatCyclesMk, coe_dgMorseMaxComponent_homologyπ,
    coe_dgMorseMaxComponent_homologyπ, DGRightModuleCat.restrictScalarsCohomologyEquiv_mk]
  congr 1
  refine Subtype.ext ?_
  exact congrFun (hX.twistedCochainComplexXEquiv_dgMorseComplexTensorIso_hom_f_apply hf hdense hθ hc
    S L 𝓕 k a) xmax

/-- The inverse of the isomorphism from the DG Morse complex with coefficients in `𝓕 ⊗ L` to the one
of the chain system twisted by `L` also respects the components at the maximum. -/
theorem coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_inv {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕).homology k) :
    DGRightModuleCat.restrictScalarsCohomologyEquiv L.twist 𝓕
        (hX.dgMorseMaxComponent hf hdense hθ hc S (L.tensor.obj 𝓕) hmax k
          ((homologyMap (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).inv k).hom α)) =
      hX.dgMorseMaxComponent hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕 hmax k α := by
  rw [← coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_hom,
    ← ModuleCat.comp_apply, ← homologyMap_comp, Iso.inv_hom_id, homologyMap_id, ModuleCat.id_apply]

/-- A class for the chain system twisted by `L` and the corresponding class with coefficients in
`𝓕 ⊗ L` have vanishing component at the maximum simultaneously. -/
theorem dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_inv_eq_zero_iff {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕).homology k) :
    hX.dgMorseMaxComponent hf hdense hθ hc S (L.tensor.obj 𝓕) hmax k
        ((homologyMap (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).inv k).hom α) = 0 ↔
      hX.dgMorseMaxComponent hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕 hmax k α =
        0 := by
  rw [← Submodule.coe_eq_zero,
    ← (DGRightModuleCat.restrictScalarsCohomologyEquiv L.twist 𝓕).map_eq_zero_iff,
    coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_inv, Submodule.coe_eq_zero]

/-- The square of the components at the maximum and of the identifications of the homology and of
the coefficients, in a single degree. -/
private theorem dgMorseMaxComponent_comp_homologyMapIso_dgMorseComplexTensorIso (k : ℤ) :
    hX.dgMorseMaxComponent hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕 hmax k ∘
        (homologyMapIso (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕) k).toLinearEquiv =
      DGRightModuleCat.restrictScalarsCohomologyGradingEquiv L.twist 𝓕 (k + finrank ℝ E) ∘
        hX.dgMorseMaxComponent hf hdense hθ hc S (L.tensor.obj 𝓕) hmax k :=
  funext fun α ↦ Subtype.ext
    ((hX.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_hom hf hdense hθ hc S L 𝓕
      hmax α).trans (DGRightModuleCat.coe_restrictScalarsCohomologyGradingEquiv_apply ..).symm)

/-- The component at the maximum is injective in degree `k` with coefficients in `𝓕 ⊗ L` exactly
when it is with coefficients in `𝓕` for the chain system twisted by `L`. -/
theorem injective_dgMorseMaxComponent_tensor_iff (k : ℤ) :
    Function.Injective (hX.dgMorseMaxComponent hf hdense hθ hc S (L.tensor.obj 𝓕) hmax k) ↔
      Function.Injective (hX.dgMorseMaxComponent hf hdense hθ hc
        (hX.rankOneTwist hf hdense hθ hc L S) 𝓕 hmax k) := by
  rw [← (DGRightModuleCat.restrictScalarsCohomologyGradingEquiv L.twist 𝓕
      (k + finrank ℝ E)).injective.of_comp_iff,
    ← dgMorseMaxComponent_comp_homologyMapIso_dgMorseComplexTensorIso]
  exact EquivLike.injective_comp (homologyMapIso
    (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕) k).toLinearEquiv _

/-- The component at the maximum is bijective in degree `k` with coefficients in `𝓕 ⊗ L` exactly
when it is with coefficients in `𝓕` for the chain system twisted by `L`. -/
theorem bijective_dgMorseMaxComponent_tensor_iff (k : ℤ) :
    Function.Bijective (hX.dgMorseMaxComponent hf hdense hθ hc S (L.tensor.obj 𝓕) hmax k) ↔
      Function.Bijective (hX.dgMorseMaxComponent hf hdense hθ hc
        (hX.rankOneTwist hf hdense hθ hc L S) 𝓕 hmax k) := by
  rw [← (DGRightModuleCat.restrictScalarsCohomologyGradingEquiv L.twist 𝓕
      (k + finrank ℝ E)).bijective.of_comp_iff',
    ← dgMorseMaxComponent_comp_homologyMapIso_dgMorseComplexTensorIso,
    (homologyMapIso (hX.dgMorseComplexTensorIso hf hdense hθ hc S L
      𝓕) k).toLinearEquiv.bijective.of_comp_iff]

/-- The classes in the cohomology of `𝓕 ⊗ L` which are components at the maximum of a class of
degree `k`, for coefficients in `𝓕 ⊗ L`, correspond to those which are for coefficients in `𝓕` and
the chain system twisted by `L`. -/
theorem exists_dgMorseMaxComponent_tensor_eq_iff (k : ℤ) (u : 𝓕.isDGRightModule.Cohomology) :
    (∃ α, DGRightModuleCat.restrictScalarsCohomologyEquiv L.twist 𝓕
        (hX.dgMorseMaxComponent hf hdense hθ hc S (L.tensor.obj 𝓕) hmax k α) = u) ↔
      ∃ α, (hX.dgMorseMaxComponent hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) 𝓕 hmax
        k α : 𝓕.isDGRightModule.Cohomology) = u :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨_, (hX.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_hom hf hdense
      hθ hc S L 𝓕 hmax α).trans hα⟩,
    fun ⟨α, hα⟩ ↦ ⟨_, (hX.coe_dgMorseMaxComponent_homologyMap_dgMorseComplexTensorIso_inv hf hdense
      hθ hc S L 𝓕 hmax α).trans hα⟩⟩

/-- **Inverse twists cancel in the component at the maximum.** If `L' * L = 1`, the component at the
maximum for the chain system twisted by `L`, with coefficients in `𝓕 ⊗ L'`, is bijective in degree
`k` exactly when it is for the untwisted chain system with coefficients in `𝓕`. -/
theorem bijective_dgMorseMaxComponent_rankOneTwist_tensor_iff {L' : RankOneLocalSystem Y y₀ R}
    (hL : L' * L = 1) (k : ℤ) :
    Function.Bijective (hX.dgMorseMaxComponent hf hdense hθ hc
        (hX.rankOneTwist hf hdense hθ hc L S) (L'.tensor.obj 𝓕) hmax k) ↔
      Function.Bijective (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k) := by
  rw [bijective_dgMorseMaxComponent_tensor_iff, rankOneTwist_rankOneTwist, hL, rankOneTwist_one]

/-- If `L' * L = 1`, the component at the maximum for the chain system twisted by `L`, with
coefficients in `𝓕 ⊗ L'`, is injective in degree `k` exactly when it is for the untwisted chain
system with coefficients in `𝓕`. -/
theorem injective_dgMorseMaxComponent_rankOneTwist_tensor_iff {L' : RankOneLocalSystem Y y₀ R}
    (hL : L' * L = 1) (k : ℤ) :
    Function.Injective (hX.dgMorseMaxComponent hf hdense hθ hc
        (hX.rankOneTwist hf hdense hθ hc L S) (L'.tensor.obj 𝓕) hmax k) ↔
      Function.Injective (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k) := by
  rw [injective_dgMorseMaxComponent_tensor_iff, rankOneTwist_rankOneTwist, hL, rankOneTwist_one]

/-- If `L' * L = 1`, the classes which are components at the maximum for the chain system twisted by
`L`, with coefficients in `𝓕 ⊗ L'`, correspond to those which are for the untwisted chain system
with coefficients in `𝓕`. -/
theorem exists_dgMorseMaxComponent_rankOneTwist_tensor_eq_iff {L' : RankOneLocalSystem Y y₀ R}
    (hL : L' * L = 1) (k : ℤ) (u : 𝓕.isDGRightModule.Cohomology) :
    (∃ α, DGRightModuleCat.restrictScalarsCohomologyEquiv L'.twist 𝓕
        (hX.dgMorseMaxComponent hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S)
          (L'.tensor.obj 𝓕) hmax k α) = u) ↔
      ∃ α, (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α :
        𝓕.isDGRightModule.Cohomology) = u := by
  rw [exists_dgMorseMaxComponent_tensor_eq_iff, rankOneTwist_rankOneTwist, hL, rankOneTwist_one]

end IsAdaptedPseudoGradient

end TauCeti
