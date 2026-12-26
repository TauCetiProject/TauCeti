/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Twisted

/-!
# The direct map after the Umkehr map of an orientation-true map

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of the same dimension
`n`, not assumed orientable. The map is **orientation-true** when `φ^* o_{M'} ≅ o_M` for the
orientation local systems. Then the twisted Umkehr map
`φ_! : H_*(M'; 𝓕) → H_*(M; φ^* 𝓕 ⊗ o_M ⊗ φ^* o_{M'})` lands in homology with coefficients in
`φ^* 𝓕`, the source of the direct map `φ_* : H_*(M; φ^* 𝓕) → H_*(M'; 𝓕)`, and the composite
`φ_* φ_!` is multiplication by a scalar. Barraud, Damian, Humilière and Oancea prove
`φ_* φ_! = deg φ · Id` for maps to a connected manifold under transversality hypotheses (their
Proposition 10.6.1); degrees of orientation-true maps go back to Olum. This file proves that
`φ_* φ_!` is a scalar on DG Morse complexes without orientability, for a Morse function `f₀` on `M`
and a Morse function `f₁` on `M'`.

As in `TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Twisted`, the local systems are read through
collapse maps `θ₀ : M → Y₀` and `θ : M' → Y` with a based map `g : Y₀ → Y`, and the only property of
the orientation local systems used is the relation between them: `L₀` and `L₁` are rank-one local
systems on `Y₀` and `Y` with `L₀ = g^* L₁`.

* **The Umkehr map.** The twisted Umkehr map for the trivial factor `N = 1` is a map from the DG
  Morse complex of `-f₁` with coefficients in `𝓕` to that of `-f₀` with coefficients in `g^* 𝓕`, for
  the backward chain systems twisted by `L₁` and `L₀`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexOrientationTrueUmkehrHom`). By
  `TauCeti.IsAdaptedPseudoGradient.zeroEquiv_gauge_negMorseRankOneTwist_orientation_chain`, for
  `L₁ = o_{M'}` and `L₀ = o_M`, read through collapse maps homotopic to the identity, these chain
  systems count the trajectories of `-f₁` and `-f₀` with their signs, up to a gauge transformation,
  when those of `f₁` and `f₀` do.
* **It is a continuation map.** In equal dimensions its continuation cocycle is the twist by `L₁` of
  that of the untwisted Umkehr map
  (`TauCeti.IsAdaptedPseudoGradient.morseOrientationTrueUmkehrCocycle`).
* **Counting with holonomy.** The augmentation of an entry of this cocycle counts the rigid
  configurations of `φ` from `x` to `z` weighted by the inverse of the holonomy of `L₁`
  (`TauCeti.IsAdaptedPseudoGradient.morseHolonomyCount`). For `L₁ = o_{M'}` the weights are the
  signs by which the orientation of `M'` is transported along the configurations.
* **`φ_* φ_! = r · Id`.** Suppose that the DG Morse complex of `-f₁` for the twisted chain system is
  a Brown model, through a cell chain system `Γ` on the Latour cells. The composite `φ_* φ_!` is the
  continuation map of a continuation cocycle of this model to itself, and such a cocycle is a
  multiple of the identity up to homotopy. The scalar `r` is the unique solution of
  `∑ w, (∑ x, n(x, z) ε(T'(x, w))) ε(Γ(w)) = r ε(Γ(z))` at the critical points `z` of index `0` of
  `-f₁`, the maxima of `f₁`, where `n(x, z)` are the counts with holonomy and `T'` is the
  continuation chain system of `φ_*`. It does not depend on `𝓕`.

For trivial `L₁` the counts are the augmentations of the `0`-chains of `T`
(`TauCeti.IsAdaptedPseudoGradient.morseHolonomyCount_one`), and the condition is that of the
untwisted statement in `TauCeti.Geometry.Manifold.Morse.DG.Umkehr.DirectMap`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexOrientationTrueUmkehrHom`: the Umkehr map of an orientation-true map.
* `morseOrientationTrueUmkehrCocycle`: its continuation cocycle in equal dimensions.
* `morseHolonomyCount`: the count of configurations weighted by the holonomy of a local system.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexOrientationTrueUmkehrHom_naturality`: the Umkehr map is natural in the
  coefficients.
* `dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom`: in equal dimensions
  `φ_* φ_!` is a single continuation map.
* `loopChainAugmentation_twist_morseDirectCochainCocycle_ν`: the augmentations of the twisted
  entries are the counts with holonomy.
* `existsUnique_sum_morseHolonomyCount_eq_mul`: the scalar `r` exists and is unique.
* `exists_forall_nonempty_homotopy_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_smul_id`:
  `φ_* φ_!` is chain homotopic to `r · Id`, with one `r` for all coefficients.
* `homologyMap_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`:
  `φ_* φ_! = r · Id` in DG Morse homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9, 10
  (Proposition 10.6.1) and 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§2.3 and 2.4.
* P. Olum, *Mappings of manifolds and the notion of degree*, Ann. of Math. (2) 58 (1953), 458–480.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v w

section Umkehr

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

section Cocycle

variable {ι : Type*} [Countable ι] (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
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
  {L₀ : RankOneLocalSystem Y₀ x₀ R} {L₁ : RankOneLocalSystem Y y₀ R}
  (hL : L₀ = RankOneLocalSystem.pullback g hg L₁)

/-! ### The Umkehr map of an orientation-true map -/

/-- **The Umkehr map of an orientation-true map.** Let `L₀` and `L₁` be rank-one local systems on
the source and the target with `L₀ = g^* L₁`. For the orientation local systems this says that `φ`
is orientation-true, `o_M ≅ φ^* o_{M'}`. The map runs from the DG Morse complex of `-f₁` with
coefficients in `𝓕`, for the backward chain system of `S₁` twisted by `L₁`, to the DG Morse complex
of `-f₀` with coefficients in the pullback `g^* 𝓕`, for the backward chain system of `S₀` twisted by
`L₀`, shifted by `n' - n`. It is the twisted Umkehr map (`dgMorseComplexTwistedUmkehrHom`) for the
trivial factor `N = 1`, with `g^* 𝓕 ⊗ 1` read as `g^* 𝓕`. -/
noncomputable def dgMorseComplexOrientationTrueUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)
        ((DGLocalSystem.pullback R g hg).obj 𝓕))⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧ :=
  hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm T ((one_mul L₀).trans hL) 𝓕 ≫
    (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
      (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
        (RankOneLocalSystem.tensorOneIso.hom.app
          ((DGLocalSystem.pullback R g hg).obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧'

/-- The Umkehr map of an orientation-true map is the twisted Umkehr map for `N = 1` followed by the
map induced by `g^* 𝓕 ⊗ 1 ≅ g^* 𝓕`. -/
theorem dgMorseComplexOrientationTrueUmkehrHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hL 𝓕 =
      hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
          H Tm T ((one_mul L₀).trans hL) 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
          (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
            (RankOneLocalSystem.tensorOneIso.hom.app
              ((DGLocalSystem.pullback R g hg).obj 𝓕)))⟦(Module.finrank ℝ E' : ℤ) -
                Module.finrank ℝ E⟧' :=
  (rfl)

/-- **The Umkehr map of an orientation-true map on the underlying families.** In degree `k` it sends
a family `a` on the critical points of `-f₁` to `x ↦ ± Σ_z a z · Φ^{L₁}(νᵀ z x)`, with the sign of
the untwisted Umkehr map and the entries of the cochain continuation cocycle `νᵀ`
(`morseDirectCochainCocycle`) twisted by `L₁`. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexOrientationTrueUmkehrHom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (a : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁) 𝓕).X k)
    (x : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕
        ((twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
          (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
          (((hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
            hθ₀ hθφ hθ g hg H Tm T hL 𝓕).f k).hom a)).val x) =
      (((Module.finrank ℝ E' : ℤ) * k).negOnePow *
          ((Module.finrank ℝ E : ℤ) * (k + ((Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E))).negOnePow) •
        ∑ z, MulOpposite.op (L₁.twist ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
            hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z (Set.equivOfEq criticalPoints_neg x))) •
          (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k a :
            criticalPoints 𝓘(ℝ, E') (-f₁) → 𝓕) ((Set.equivOfEq criticalPoints_neg).symm z) := by
  -- The last factor is induced by `tensorOneIso`, the identity of the underlying elements.
  refine Eq.trans ?_ (hX₀.twistedCochainComplexXEquiv_dgMorseComplexTwistedUmkehrHom_f_apply φ hX₁
    h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T ((one_mul L₀).trans hL) 𝓕 k a x)
  set a₁ := ((hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
    hθ g hg H Tm T ((one_mul L₀).trans hL) 𝓕).f k).hom a
  have h := ((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg _ _ _
    (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀
      L₀ S₀)).twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _
        (RankOneLocalSystem.tensorOneIso.hom.app ((DGLocalSystem.pullback R g hg).obj 𝓕))
          (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)) a₁
  refine (congrArg _ (congrFun h x)).trans (congrArg _ ?_)
  exact RankOneLocalSystem.tensorOneIso_hom_app_apply _ _

/-- **The Umkehr map of an orientation-true map is natural in the coefficients**: for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the morphisms of DG Morse complexes
induced by `ψ` on the source and by `g^* ψ` on the target. -/
@[reassoc]
theorem dgMorseComplexOrientationTrueUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    ((hX₁.neg hf₁).dgMorseComplexFunctor hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁)).map ψ ≫
      hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hL 𝓖 =
    hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hL 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
          ((DGLocalSystem.pullback R g hg).map ψ))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' := by
  rw [dgMorseComplexOrientationTrueUmkehrHom_def, dgMorseComplexOrientationTrueUmkehrHom_def]
  -- The square of the twisted Umkehr map is pasted with that of `tensorOneIso`. The middle objects
  -- agree only up to unfolding the coefficient functors, so `CommSq.horiz_comp` is used.
  exact (CommSq.horiz_comp
    (CommSq.mk (hX₀.dgMorseComplexTwistedUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T ((one_mul L₀).trans hL) ψ).symm)
    ((shiftFunctor _ ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)).map_commSq
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map_commSq
          (CommSq.mk (RankOneLocalSystem.tensorOneIso.hom.naturality
            ((DGLocalSystem.pullback R g hg).map ψ)).symm)))).w.symm

/-! ### The continuation cocycle in equal dimensions -/

omit [Countable ι] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
include hL in
/-- **The Barraud–Cornea cocycle of the backward chain system of `S₀` twisted by `L₀ = g^* L₁`**,
for `g ∘ θ₀`, is the twist by `L₁` of the Barraud–Cornea cocycle of the backward chain system. -/
theorem barraudCorneaCocycle_comp_negMorseRankOneTwist :
    (hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (θ := g.comp θ₀) (fun x ↦ comp_apply_criticalPoints_eq hθ₀ g hg
          (Set.equivOfEq criticalPoints_neg x))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) =
      L₁.twistCocycle ((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (θ := g.comp θ₀) (fun x ↦ comp_apply_criticalPoints_eq hθ₀ g hg
          (Set.equivOfEq criticalPoints_neg x))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)) := by
  subst hL
  exact (hX₀.neg hf₀).barraudCorneaCocycle_comp_rankOneTwist_pullback hf₀.neg _ _ _
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) g hg L₁

/-- **The continuation cocycle of the Umkehr map of an orientation-true map in equal dimensions**:
the twist by `L₁` of the continuation cocycle `morseUmkehrCocycle` of the untwisted Umkehr map. It
runs from the Barraud–Cornea cocycle of the twisted backward chain system of `S₁` for `θ` to that of
the twisted backward chain system of `S₀` for `g ∘ θ₀`. -/
noncomputable def morseOrientationTrueUmkehrCocycle
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') :
    ContinuationCocycle
      ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁))
      ((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (θ := g.comp θ₀) (fun x ↦ comp_apply_criticalPoints_eq hθ₀ g hg
          (Set.equivOfEq criticalPoints_neg x))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)) :=
  let ν := (hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
    T hn).map L₁.twist
  { ν := ν.ν
    mem_graded := ν.mem_graded
    continuation := by
      rw [barraudCorneaCocycle_comp_negMorseRankOneTwist hX₀ hf₀ hc₀ hdense₀ hθ₀ g hg hL,
        barraudCorneaCocycle_negMorseRankOneTwist hX₁ hf₁ hdense₁ hθ hc₁ L₁ S₁]
      exact ν.continuation }

/-- The entries of `morseOrientationTrueUmkehrCocycle` are those of the cochain continuation cocycle
along `φ`, twisted by `L₁`. -/
@[simp]
theorem morseOrientationTrueUmkehrCocycle_ν (hn : Module.finrank ℝ E = Module.finrank ℝ E')
    (z : criticalPoints 𝓘(ℝ, E') (-f₁)) (x : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    (hX₀.morseOrientationTrueUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T hL hn).ν z x =
      L₁.twist ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T).ν (Set.equivOfEq criticalPoints_neg z)
          (Set.equivOfEq criticalPoints_neg x)) := by
  simp only [morseOrientationTrueUmkehrCocycle, ContinuationCocycle.map_ν, morseUmkehrCocycle_ν]

/-- **The Umkehr map of an orientation-true map in equal dimensions is a continuation map.**
Followed by the identification of the shift by `dim M' - dim M = 0` with the identity and by the
isomorphism with pulled-back coefficients (`dgMorseComplexPullbackIso`), it is the continuation map
of `morseOrientationTrueUmkehrCocycle`. -/
@[reassoc]
theorem dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexPullbackIso_hom
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hL 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _ ≫
      ((hX₀.neg hf₀).dgMorseComplexPullbackIso hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀)) g hg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀) 𝓕).hom =
      (hX₀.morseOrientationTrueUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
        g hg H Tm T hL hn).continuationHom 𝓕.isDGRightModule := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  refine (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k).injective (Subtype.ext ?_)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine ((hX₀.neg hf₀).twistedCochainComplexXEquiv_dgMorseComplexPullbackIso_hom_f hf₀.neg _ _ g hg
    _ _ 𝓕 k _).trans ?_
  -- The component of the identification of the shift by `0` is `XIsoOfEq` only after unfolding
  -- `CochainComplex.shiftFunctorObjXIso`, so the two rewrites are up to that unfolding.
  erw [CochainComplex.shiftFunctorZero'_hom_app_f,
    twistedCochainComplexXEquiv_XIsoOfEq_hom_apply]
  -- In equal dimensions the signs of the two Poincaré dualities cancel.
  have hsign : ((Module.finrank ℝ E' : ℤ) * k).negOnePow *
      ((Module.finrank ℝ E : ℤ) *
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))).negOnePow = 1 := by
    rw [hn, sub_self, add_zero]
    exact Int.units_mul_self _
  funext x
  refine (hX₀.twistedCochainComplexXEquiv_dgMorseComplexOrientationTrueUmkehrHom_f_apply φ hX₁ h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hL 𝓕 k a x).trans ?_
  rw [hsign, one_smul]
  refine Eq.trans ?_ (congrFun (ContinuationCocycle.continuationHom_f_apply _
    𝓕.isDGRightModule k a) x).symm
  simp only [continuationMap_apply]
  refine (Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun z ↦ ?_).symm
  rw [Equiv.symm_apply_apply, morseOrientationTrueUmkehrCocycle_ν]

variable
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  (Tm' : (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀).MarkedHomotopy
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
    (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)
    (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁))

/-- **The direct map after the Umkehr map of an orientation-true map is a continuation map.** For
manifolds of the same dimension, the Umkehr map built from `T`, followed by the identification of
the shift by `dim M' - dim M = 0` with the identity and by the direct map of `-f₀` and `-f₁` along
`φ` built from a continuation chain system `T'` between the twisted backward chain systems, is the
continuation map of the composite of `morseOrientationTrueUmkehrCocycle` with the continuation
cocycle of that direct map. -/
theorem dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hL 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _ ≫
      (hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
        hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T' 𝓕 =
      ((hX₀.morseOrientationTrueUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
        g hg H Tm T hL hn).comp (loopChain_isDGAlgebra Y y₀ R)
        ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm'
            T')).continuationHom 𝓕.isDGRightModule := by
  -- The objects are stated partly through `dgMorseComplex`, so the squares are pasted as terms.
  refine (whisker_eq _ (whisker_eq _ ((hX₀.neg hf₀).dgMorseComplexDirectHom_eq_comp_continuationHom
    φ (hX₁.neg hf₁) _ _ _ _ _ _ _ _ _ _ _ g hg H Tm' T' 𝓕))).trans ?_
  refine (hX₀.dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexPullbackIso_hom_assoc φ hX₁
    h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hL hn 𝓕 _).trans ?_
  exact (ContinuationCocycle.continuationHom_comp _ _ 𝓕.isDGRightModule).symm

end Cocycle

/-! ### Counting configurations with holonomy -/

section Count

variable {ι : Type*} [Countable ι] (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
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

/-- **The count of the configurations from `x` to `z` with holonomy in `L`.** A rigid configuration
`u` of the continuation space of `φ` from `x` to `z` counts with its coefficient in the `0`-chain of
`T` times the inverse of the holonomy of `L` along the loop of `u`, and the sum is divided by the
holonomy of `L` along the track of `x` under the homotopy `H` from `g ∘ θ₀` to `θ ∘ φ`. For
`L = o_{M'}` the holonomies are signs, recording the transport of the orientation of `M'`. -/
noncomputable def morseHolonomyCount (L : RankOneLocalSystem Y y₀ R)
    (x : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) : R :=
  ((L.ρ (H.mooreTrackLoop (comp_apply_criticalPoints_eq hθ₀ g hg x) (hθφ x)))⁻¹ : Rˣ) *
    (NormalizedCubicalChain.zeroEquiv _ R (T.chain x z 0)).sum fun u r ↦
      r * ((L.ρ (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
        x z u))⁻¹ : Rˣ)

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The count with holonomy, written out over the `0`-chain of `T`. -/
theorem morseHolonomyCount_def (L : RankOneLocalSystem Y y₀ R)
    (x : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T L x z =
      ((L.ρ (H.mooreTrackLoop (comp_apply_criticalPoints_eq hθ₀ g hg x) (hθφ x)))⁻¹ : Rˣ) *
        (NormalizedCubicalChain.zeroEquiv _ R (T.chain x z 0)).sum fun u r ↦
          r * ((L.ρ (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
            hθφ hθ x z u))⁻¹ : Rˣ) :=
  (rfl)

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- For the trivial local system the count is the augmentation of the `0`-chain of `T`. -/
@[simp]
theorem morseHolonomyCount_one (x : criticalPoints 𝓘(ℝ, E) f₀)
    (z : criticalPoints 𝓘(ℝ, E') f₁) :
    hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T 1 x z =
      NormalizedCubicalChain.augment _ R (T.chain x z 0) := by
  simp [morseHolonomyCount, NormalizedCubicalChain.augment_eq_sum_zeroEquiv]

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] in
/-- The count vanishes where the chain of `T` has no `0`-dimensional part. -/
theorem morseHolonomyCount_eq_zero_of_chain_eq_zero (L : RankOneLocalSystem Y y₀ R)
    {x : criticalPoints 𝓘(ℝ, E) f₀} {z : criticalPoints 𝓘(ℝ, E') f₁} (hT : T.chain x z 0 = 0) :
    hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T L x z =
      0 := by
  rw [morseHolonomyCount, hT, map_zero, Finsupp.sum_zero_index, mul_zero]

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] in
/-- **The entries of the continuation cocycle of the direct map, counted with holonomy.** The
augmentation of the twist by `L` of the entry from `x` to `z` is the holonomy of `L` along the track
of `x` under `H` times the sum over the configurations `u` from `x` to `z` of their coefficients in
the `0`-chain of `T` times the holonomy of `L` along `u`. For trivial `L` this is the augmentation
of the entry of the continuation cocycle along `φ` (`loopChainAugmentation_morseDirectCocycle_ν`).
-/
theorem loopChainAugmentation_twist_morseDirectCocycle_ν (L : RankOneLocalSystem Y y₀ R)
    (x : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) :
    loopChainAugmentation Y y₀ R (L.twist ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν x z)) =
      (L.ρ (H.mooreTrackLoop (comp_apply_criticalPoints_eq hθ₀ g hg x) (hθφ x)) : R) *
        (NormalizedCubicalChain.zeroEquiv _ R (T.chain x z 0)).sum fun u r ↦
          r * (L.ρ (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ
            hθ x z u) : R) := by
  rw [morseDirectCocycle_ν, map_sum, map_sum]
  refine (Finset.sum_eq_single x (fun y _ hy ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ x) h)).trans ?_
  · -- Off the diagonal the entry of the collapse cocycle vanishes or has nonzero degree.
    rw [map_mul, map_mul]
    refine mul_eq_zero_of_left ?_ _
    rcases le_or_gt (manifoldMorseIndex 𝓘(ℝ, E) f₀ x) (manifoldMorseIndex 𝓘(ℝ, E) f₀ y) with
      hxy | hxy
    · rw [hX₀.barraudCorneaCollapseCocycle_ν_eq_zero_of_le hf₀ hdense₀ _ hθφ hc₀ H h₀ Tm hxy
        hy.symm, map_zero, map_zero]
    · rw [RankOneLocalSystem.loopChainAugmentation_twist, loopChainToGroupAlgebra_eq_zero_of_mem
        (by omega) ((hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ _ hθφ hc₀ H Tm).mem_graded x y),
        map_zero]
  · rw [map_mul, map_mul, morseContinuationCocycle_ν,
      RankOneLocalSystem.loopChainAugmentation_twist_cubicalChainSumMap,
      RankOneLocalSystem.loopChainAugmentation_twist,
      hX₀.loopChainToGroupAlgebra_barraudCorneaCollapseCocycle_ν_self hf₀ hdense₀ _ hθφ hc₀ H Tm x]
    simp

omit [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] in
/-- **The entries of the cochain continuation cocycle, counted with holonomy.** The augmentation of
the twist by `L` of the entry from `z` to `x` is `morseHolonomyCount`: the loops are reversed, which
inverts the holonomies, and the sign of the transposition is `+1` in degree zero. -/
theorem loopChainAugmentation_twist_morseDirectCochainCocycle_ν (L : RankOneLocalSystem Y y₀ R)
    (z : criticalPoints 𝓘(ℝ, E') f₁) (x : criticalPoints 𝓘(ℝ, E) f₀) :
    loopChainAugmentation Y y₀ R (L.twist ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z x)) =
      hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T L x
        z := by
  rw [morseDirectCochainCocycle_ν, map_zsmul_unit, map_zsmul_unit,
    RankOneLocalSystem.loopChainAugmentation_twist_unop_loopChainReversal,
    loopChainAugmentation_twist_morseDirectCocycle_ν]
  by_cases hi : (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) = manifoldMorseIndex 𝓘(ℝ, E') f₁ z
  · rw [hi, sub_self, InternalGrading.quadraticExponent_zero, Int.negOnePow_zero, one_smul]
    simp [morseHolonomyCount]
  · -- Off degree zero the chain of `T` has no `0`-dimensional part.
    have h0 : T.chain x z 0 = 0 := by
      rcases (mem_cubicalChainGrading_iff _ _).1 (T.mem_graded x z) with h | ⟨n, y, hny, h⟩
      · rw [h, DirectSum.zero_apply]
      · rw [← h]
        exact DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; omega)
    rw [hX₀.morseHolonomyCount_eq_zero_of_chain_eq_zero φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθφ hθ g hg H T L h0, h0, map_zero, Finsupp.sum_zero_index, mul_zero, smul_zero]

end Count

/-! ### The composite is multiplication by a scalar -/

section Scalar

-- The rigidity of continuation cocycles out of Brown models takes the base `Y`, the coefficients
-- `R` and the generators, the critical points of `-f₁` in `M'`, in one universe, and the
-- augmentations of the entries of continuation cocycles take `ι` in it too.
variable {ι : Type u} [Countable ι] (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M'))
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type u} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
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
  {L₀ : RankOneLocalSystem Y₀ x₀ R} {L₁ : RankOneLocalSystem Y y₀ R}
  (hL : L₀ = RankOneLocalSystem.pullback g hg L₁)
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  (Tm' : (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀).MarkedHomotopy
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
    (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)
    (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁))

/-- The augmentations of the entries of the composite of `morseOrientationTrueUmkehrCocycle` with
the continuation cocycle of the direct map: configurations of `T` counted with holonomy, followed by
the `0`-chains of `T'`. -/
private theorem loopChainAugmentation_morseOrientationTrueUmkehrCocycle_comp_ν
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (z w : criticalPoints 𝓘(ℝ, E') (-f₁)) :
    loopChainAugmentation Y y₀ R
        (((hX₀.morseOrientationTrueUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm T hL hn).comp (loopChain_isDGAlgebra Y y₀ R)
        ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T')).ν z w) =
      ∑ x, hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T L₁
          (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) *
        NormalizedCubicalChain.augment _ R (T'.chain x w 0) := by
  -- The chains are stated at the points of `f₀` and `f₁`, so the factors are matched as terms.
  refine (congrArg _ (ContinuationCocycle.comp_ν_apply _ _ _ z w)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun x _ ↦ (map_mul _ _ _).trans ?_))
  refine congrArg₂ (· * ·) ?_
    (((hX₀.neg hf₀).loopChainAugmentation_morseDirectCocycle_ν φ (hX₁.neg hf₁) _ _ _ _ _ _ _ _
      _ _ _ g hg H Tm' T' x w).trans (loopChainAugmentation_morseContinuationCocycle_ν ..))
  rw [morseOrientationTrueUmkehrCocycle_ν, loopChainAugmentation_twist_morseDirectCochainCocycle_ν]

variable (K : Type*)
  (Γ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁))
    (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁)).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseRankOneTwist hf₁ hdense₁ hθ hc₁ L₁ S₁)).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

include K Γ hε in
/-- **The direct map after the Umkehr map of an orientation-true map is homotopic to a multiple of
the identity.** For manifolds of the same dimension, not assumed orientable, let the DG Morse
complex of `-f₁` for the twisted backward chain system, with coefficients in the loop chains, be a
Brown model, through a cell chain system `Γ` on its Latour cells. Let `n(x, z)` be the count of the
configurations of `T` with holonomy in `L₁` (`morseHolonomyCount`), and suppose that at every
critical point `z` of index `0` of `-f₁`, `∑ w, (∑ x, n(x, z) ε(T'(x, w))) ε(Γ(w)) = r ε(Γ(z))`.
Then, for every DG local system `𝓕`, the Umkehr map `φ_!` built from `T`, followed by the direct map
`φ_*` built from `T'`, is chain homotopic to multiplication by `r`. Exactly one `r` satisfies the
condition (`existsUnique_sum_morseHolonomyCount_eq_mul`). -/
theorem
  nonempty_homotopy_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (r : R)
    (hr : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, (∑ x, hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
            H T L₁ (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) *
            NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0))
    (𝓕 : DGLocalSystem.{w} Y y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hL 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _ ≫
      (hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
        hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T' 𝓕)
      (r • 𝟙 _)) := by
  classical
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_smul_refl_of_augment_eq (h₁.neg hf₁) hf₁.neg
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ _ K Γ hε
    ((hX₀.morseOrientationTrueUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
      hg H Tm T hL hn).comp (loopChain_isDGAlgebra Y y₀ R)
        ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T')) r
    fun z hz ↦ Eq.trans (Finset.sum_congr rfl fun w _ ↦ congrArg (· * _)
      (loopChainAugmentation_morseOrientationTrueUmkehrCocycle_comp_ν hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hL Tm' T' hn z w)) (hr z (by exact_mod_cast hz))
  rw [hX₀.dgMorseComplexOrientationTrueUmkehrHom_comp_dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hL Tm' T' hn 𝓕]
  -- The DG Morse complex is the twisted complex of its Barraud–Cornea cocycle
  -- (`dgMorseComplex_def`), so `r • 𝟙` of the latter is that of the former.
  exact ⟨(η.homotopy 𝓕.isDGRightModule).symm.trans
    (Homotopy.ofEq ((ContinuationCocycle.continuationHom_smul _ _ _).trans
      (congrArg (r • ·) (ContinuationCocycle.continuationHom_refl _))))⟩

include K Γ hε in
/-- **The direct map after the Umkehr map of an orientation-true map is a multiple of the
identity**: `φ_* φ_! = r · Id` in every degree of DG Morse homology, under the hypotheses of
`nonempty_homotopy_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq`. -/
theorem homologyMap_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (r : R)
    (hr : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, (∑ x, hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
            H T L₁ (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) *
            NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0))
    (𝓕 : DGLocalSystem.{w} Y y₀ R) (k : ℤ) :
    homologyMap
      (hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hL 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _ ≫
      (hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
        hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T' 𝓕) k =
      r • 𝟙 _ := by
  obtain ⟨h⟩ :=
    nonempty_homotopy_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
      hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hL Tm' T' K Γ hε hn r
      hr 𝓕
  rw [h.homologyMap_eq, homologyMap_smul, homologyMap_id]

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
include hL hε in
/-- **The scalar of `φ_* φ_!` for an orientation-true map exists and is unique.** Under the
hypotheses of
`nonempty_homotopy_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq`,
there is exactly one `r` with `∑ w, (∑ x, n(x, z) ε(T'(x, w))) ε(Γ(w)) = r ε(Γ(z))` at every
critical point `z` of index `0` of `-f₁`. So the counts at a single maximum `z` of `f₁` with
`ε(Γ(z)) = 1` determine it. -/
theorem existsUnique_sum_morseHolonomyCount_eq_mul
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') :
    ∃! r : R, ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, (∑ x, hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
            H T L₁ (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) *
            NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0) := by
  classical
  -- The counts do not involve the marked homotopies, so any two may be used.
  obtain ⟨Tm⟩ := TwistingChainSystem.nonempty_markedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀) S₀
    (hX₀.morseBrokenTrajectorySpaceComp_assoc hc₀)
  obtain ⟨Tm'⟩ := TwistingChainSystem.nonempty_markedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀))
    (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)
    ((hX₀.neg hf₀).morseBrokenTrajectorySpaceComp_assoc
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀))
  have h := existsUnique_sum_augment_eq_mul (h₁.neg hf₁) hf₁.neg
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ _ K Γ hε (fun _ ↦ Int.natCast_nonneg _)
    ((hX₀.morseOrientationTrueUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
      hg H Tm T hL hn).comp (loopChain_isDGAlgebra Y y₀ R)
        ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg hf₁.neg
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T'))
  simpa only [loopChainAugmentation_morseOrientationTrueUmkehrCocycle_comp_ν, Nat.cast_eq_zero]
    using h

include K Γ hε in
/-- **For an orientation-true map in equal dimensions, `φ_* φ_!` is multiplication by a scalar.** If
the DG Morse complex of `-f₁` for the twisted backward chain system, with coefficients in the loop
chains, is a Brown model, there is one scalar `r` such that, for every DG local system `𝓕`, the
Umkehr map `φ_!` followed by the direct map `φ_*` is chain homotopic to multiplication by `r`. The
scalar is computed by `existsUnique_sum_morseHolonomyCount_eq_mul`. -/
theorem
  exists_forall_nonempty_homotopy_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_smul_id
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') :
    ∃ r : R, ∀ 𝓕 : DGLocalSystem.{w} Y y₀ R, Nonempty (Homotopy
      (hX₀.dgMorseComplexOrientationTrueUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hL 𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _ ≫
      (hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
        hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T' 𝓕)
      (r • 𝟙 _)) := by
  obtain ⟨r, hr, -⟩ := hX₀.existsUnique_sum_morseHolonomyCount_eq_mul φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
    hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T hL T' K Γ hε hn
  exact ⟨r,
    nonempty_homotopy_orientationTrueUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
      hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hL Tm' T' K Γ hε hn r
      hr⟩

end Scalar

end Umkehr

end IsAdaptedPseudoGradient

end TauCeti
