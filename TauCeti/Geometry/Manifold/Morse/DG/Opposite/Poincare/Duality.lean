/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Invertible
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Geometry.Manifold.Morse.DG.Cochain
public import TauCeti.Geometry.Manifold.Morse.DG.Coefficients
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite

/-!
# Chain-level Poincaré duality for DG Morse homology

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
pseudo-gradient adapted to `f`, and `S` a twisting chain system on the trajectory spaces of `X`,
graded by the Morse index of `f`. Reading `S` backwards gives a twisting chain system
`negMorseTwistingChainSystem S` on the trajectory spaces of `-X`, graded by the Morse index
`n - ind` of `-f` (`TauCeti.IsAdaptedPseudoGradient.negMorseTwistingChainSystem`).

This file proves that, for every DG local system `𝓕` on `(Y, y₀)`, the DG Morse complex of `-f`
built from this chain system is the DG Morse cochain complex of `f` built from `S`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainComplex`), shifted by `n`:

`C_*(-f; 𝓕) ≅ C^{n - *}(f; 𝓕)`

(`TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso`). This is the chain-level Poincaré
duality of Barraud, Damian, Humilière and Oancea for DG Morse homology: a critical point `x` of
Morse index `k` for `f` has Morse index `n - k` for `-f`, the trajectories of `-X` out of `x` are
those of `X` into `x` read backwards, and the Barraud–Cornea cocycle of the reversed chain system
is the transpose of that of `S`, read through the reversal of loops
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negTwistingChainSystem_m`), which is the
Barraud–Cornea cochain cocycle of `S`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainCocycle`).

The isomorphism is the identity of the coefficients up to the sign `(-1)^(n k)` in degree `k`,
read on the critical points of `f`, which are those of `-f`
(`twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply` and
`twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_inv_f_apply`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). It is natural in the DG local system
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso_hom_naturality`). On homology it
identifies the DG Morse homology of `-f` with the DG Morse cohomology of `f`
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityHomologyIso`): with the cohomological
indexing of `CochainComplex`, the homology of the DG Morse complex in degree `k`, which is DG Morse
homology in degree `-k`, is the cohomology of the DG Morse cochain complex in degree `n + k`, again
naturally in the DG local system
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityHomologyIso_hom_naturality`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso`: the DG Morse complex of `-f` is the
  DG Morse cochain complex of `f` shifted by the dimension.
* `TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityHomologyIso`: the resulting isomorphism
  between DG Morse homology of `-f` and DG Morse cohomology of `f`.

## Main results

* `twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply` and
  `twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_inv_f_apply`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the isomorphism and its inverse on coefficients.
* `TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negMorseTwistingChainSystem_m`: the entries
  of the Barraud–Cornea cocycle of `-f` are those of the Barraud–Cornea cochain cocycle of `f`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso_hom_naturality`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso_inv_naturality` and
  `TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityHomologyIso_hom_naturality`: the
  isomorphisms are natural in the DG local system.
* `TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityHomologyIso_hom` and
  `TauCeti.IsAdaptedPseudoGradient.homologyπ_dgMorsePoincareDualityHomologyIso_hom`: the
  isomorphism on homology, and on homology classes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 9.
-/

public section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The Barraud–Cornea cocycle of `-f` is the Barraud–Cornea cochain cocycle of `f`.** The entry
from `x` to `y` of the Barraud–Cornea cocycle of the backward reading
`negMorseTwistingChainSystem S`, graded by the Morse index of `-f`, is the entry from `x` to `y` of
the Barraud–Cornea cochain cocycle of `S`, at the same points. -/
theorem barraudCorneaCocycle_negMorseTwistingChainSystem_m (x y : criticalPoints 𝓘(ℝ, E) (-f)) :
    ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)).m
        x y =
      (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m (Set.equivOfEq criticalPoints_neg x)
        (Set.equivOfEq criticalPoints_neg y) := by
  rw [hX.barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S,
    TwistingCocycle.regrade_m, hX.barraudCorneaCocycle_negTwistingChainSystem_m hf hdense hθ hc S,
    barraudCorneaCochainCocycle_def, TwistingCocycle.map_m]

/-- **Chain-level Poincaré duality for DG Morse homology.** For a twisting chain system `S` on the
trajectory spaces of `X`, graded by the Morse index of `f`, and a DG local system `𝓕`, the DG Morse
complex of `-f` of the backward reading `negMorseTwistingChainSystem S` is isomorphic to the DG
Morse cochain complex of `f` of `S`, shifted by the dimension `n` of `M`. In degree `k` the
isomorphism is the identity of the coefficients times `(-1)^(n k)`
(`twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply`). -/
noncomputable def dgMorsePoincareDualityIso (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.neg hf).dgMorseComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S) 𝓕 ≅
      (hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕)⟦(Module.finrank ℝ E : ℤ)⟧ := by
  classical
  exact hX.dgMorseComplexNegIso hf hdense hθ hc S 𝓕 ≪≫
    (shiftFunctor (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)).mapIso
      (TwistingCocycle.twistedCochainComplexIsoOfEquiv
        (mQ := hX.barraudCorneaCochainCocycle hf hdense hθ hc S) (Set.equivOfEq criticalPoints_neg)
        (fun _ ↦ rfl)
        (fun x y ↦ by
          rw [barraudCorneaCochainCocycle_def, TwistingCocycle.map_m,
            hX.barraudCorneaCocycle_negTwistingChainSystem_m hf hdense hθ hc S x y])
        𝓕.isDGRightModule)

/-- **The components of Poincaré duality.** In degree `k`, `dgMorsePoincareDualityIso` sends a
family `g` on the critical points of `-f` to the family `(-1)^(n k) • g` on the critical points of
`f`, the same points, in degree `k + n` of the DG Morse cochain complex. -/
theorem twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((hX.neg hf).dgMorseComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        𝓕).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E)
        (((hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).hom.f k).hom g) :
          criticalPoints 𝓘(ℝ, E) f → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k g :
          criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) ∘ (Set.equivOfEq criticalPoints_neg).symm) := by
  classical
  rw [dgMorsePoincareDualityIso, Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  dsimp only [Functor.mapIso]
  rw [CochainComplex.shiftFunctor_map_f']
  refine (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply
    _ _ _ _ _ _).trans ?_
  rw [twistedCochainComplexXEquiv_dgMorseComplexNegIso_hom_f_apply, Pi.smul_comp]

/-- **The inverse components of Poincaré duality.** In degree `k`, the inverse of
`dgMorsePoincareDualityIso` sends a family `g` on the critical points of `f`, in degree `k + n` of
the DG Morse cochain complex, to the family `(-1)^(n k) • g` on the critical points of `-f`. -/
theorem twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_inv_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕)⟦(Module.finrank ℝ E : ℤ)⟧).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k
        (((hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).inv.f k).hom g) :
          criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E) g :
          criticalPoints 𝓘(ℝ, E) f → 𝓕) ∘ Set.equivOfEq criticalPoints_neg) := by
  classical
  rw [dgMorsePoincareDualityIso, Iso.trans_inv, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, twistedCochainComplexXEquiv_dgMorseComplexNegIso_inv_f_apply]
  dsimp only [Functor.mapIso]
  rw [CochainComplex.shiftFunctor_map_f']
  exact congrArg _
    (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_inv_f_apply
      _ _ _ _ _ _)

/-- **Poincaré duality is natural in the coefficients.** For a morphism `φ : 𝓕 ⟶ 𝓖` of DG local
systems, `dgMorsePoincareDualityIso` commutes with the action of `φ` on the DG Morse complexes of
`-f` and on the shifted DG Morse cochain complexes of `f`. -/
@[reassoc]
theorem dgMorsePoincareDualityIso_hom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (φ : 𝓕 ⟶ 𝓖) :
    ((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).map φ ≫
        (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓖).hom =
      (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).hom ≫
        ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map φ)⟦(Module.finrank ℝ E : ℤ)⟧' := by
  -- The hypotheses of the complex of `-f` are given explicitly: the stated types of the first two
  -- agree with the expected ones only up to unfolding `Set.equivOfEq`, so `rw` cannot infer them.
  rw [(hX.neg hf).dgMorseComplexFunctor_map hf.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
      (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
      (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S) φ,
    dgMorseCochainComplexFunctor_map]
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  -- Both sides are compared on the underlying families on the critical points of `f`. The middle
  -- objects of the two composites are the objects of the two functors, while the components of
  -- `dgMorsePoincareDualityIso` are stated on `dgMorseComplex` and `dgMorseCochainComplex`. These
  -- agree only up to unfolding the functors (`dgMorseComplexFunctor_obj`,
  -- `dgMorseCochainComplexFunctor_obj`), so `rw` and `simp` cannot split the composites with
  -- `HomologicalComplex.comp_f`. Each side is instead computed in term mode, its second factor
  -- first, by the component lemmas of `dgMorsePoincareDualityIso` and of the morphisms of twisted
  -- complexes `TwistingCocycle.twistedCochainComplexMap`.
  refine (twistedCochainComplexXEquiv _ _ 𝓖.isDGRightModule (k + Module.finrank ℝ E)).injective
    (Subtype.ext (((hX.twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hf hdense
      hθ hc S 𝓖 k _).trans ?_).trans
      (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _ _ φ _
        _).symm))
  refine Eq.trans ?_ (congrArg (φ ∘ ·)
    (hX.twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hf hdense hθ hc S 𝓕 k
      g)).symm
  refine (congrArg (fun F ↦ ((Module.finrank ℝ E : ℤ) * k).negOnePow •
    (F ∘ (Set.equivOfEq criticalPoints_neg).symm))
    (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _ _ φ k
      g)).trans ?_
  funext x
  simp only [Function.comp_apply, Pi.smul_apply, Units.smul_def, map_zsmul]

/-- **The inverse of Poincaré duality is natural in the coefficients.** For a morphism
`φ : 𝓕 ⟶ 𝓖` of DG local systems, the inverse of `dgMorsePoincareDualityIso` commutes with the action
of `φ` on the shifted DG Morse cochain complexes of `f` and on the DG Morse complexes of `-f`. -/
@[reassoc]
theorem dgMorsePoincareDualityIso_inv_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (φ : 𝓕 ⟶ 𝓖) :
    ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map φ)⟦(Module.finrank ℝ E : ℤ)⟧' ≫
        (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓖).inv =
      (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).inv ≫
        ((hX.neg hf).dgMorseComplexFunctor hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseTwistingChainSystem hf hc S)).map φ :=
  -- As in `dgMorsePoincareDualityIso_hom_naturality`, the stated hypotheses of the complex of `-f`
  -- agree with the expected ones only up to unfolding `Set.equivOfEq`, so `rw` cannot rewrite the
  -- goal; the `hom` square is transported through the two inverses in term mode.
  (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq _).2 (hX.dgMorsePoincareDualityIso_hom_naturality hf hdense hθ hc S φ).symm))

/-- **Poincaré duality for DG Morse homology.** The homology in degree `k` of the DG Morse complex
of `-f` of `negMorseTwistingChainSystem S`, with coefficients in `𝓕`, is the cohomology in degree
`n + k` of the DG Morse cochain complex of `f` of `S`, for `n` the dimension of `M`. With the
cohomological indexing of `CochainComplex`, this identifies DG Morse homology of `-f` in degree
`-k` with DG Morse cohomology of `f` in degree `n + k`. -/
noncomputable def dgMorsePoincareDualityHomologyIso (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    ((hX.neg hf).dgMorseComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        𝓕).homology k ≅
      (hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕).homology (Module.finrank ℝ E + k) :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
      (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕) ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftIso
      (Module.finrank ℝ E : ℤ) k _ rfl).app _

/-- Poincaré duality on homology is the map that `dgMorsePoincareDualityIso` induces on homology in
degree `k`, followed by the identification of the homology of the shifted DG Morse cochain complex
in degree `k` with its homology in degree `n + k`. -/
theorem dgMorsePoincareDualityHomologyIso_hom (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    (hX.dgMorsePoincareDualityHomologyIso hf hdense hθ hc S 𝓕 k).hom =
      HomologicalComplex.homologyMap (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).hom k ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftIso
          (Module.finrank ℝ E : ℤ) k _ rfl).hom.app
          (hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕) := by
  rw [dgMorsePoincareDualityHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map]

/-- **Poincaré duality on homology classes.** `dgMorsePoincareDualityHomologyIso` sends the class of
a cycle in degree `k` of the DG Morse complex of `-f` to the class of its image under
`dgMorsePoincareDualityIso`, read as a cycle in degree `n + k` of the DG Morse cochain complex of
`f` (`CochainComplex.shiftCyclesIso`). -/
@[reassoc (attr := simp)]
theorem homologyπ_dgMorsePoincareDualityHomologyIso_hom (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyπ _ k ≫
        (hX.dgMorsePoincareDualityHomologyIso hf hdense hθ hc S 𝓕 k).hom =
      HomologicalComplex.cyclesMap (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).hom k ≫
        ((hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕).shiftCyclesIso (Module.finrank ℝ E) k _
          rfl).hom ≫
        HomologicalComplex.homologyπ _ (Module.finrank ℝ E + k) := by
  rw [dgMorsePoincareDualityHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyπ_naturality_assoc,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app]

/-- **Poincaré duality on homology is natural in the coefficients.** For a morphism `φ : 𝓕 ⟶ 𝓖`
of DG local systems, `dgMorsePoincareDualityHomologyIso` commutes with the maps that `φ` induces on
the DG Morse homology of `-f` and on the DG Morse cohomology of `f`. -/
@[reassoc]
theorem dgMorsePoincareDualityHomologyIso_hom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (φ : 𝓕 ⟶ 𝓖) (k : ℤ) :
    HomologicalComplex.homologyMap (((hX.neg hf).dgMorseComplexFunctor hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).map φ) k ≫
        (hX.dgMorsePoincareDualityHomologyIso hf hdense hθ hc S 𝓖 k).hom =
      (hX.dgMorsePoincareDualityHomologyIso hf hdense hθ hc S 𝓕 k).hom ≫
        HomologicalComplex.homologyMap ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map φ)
          (Module.finrank ℝ E + k) := by
  simp only [dgMorsePoincareDualityHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map]
  -- The two composites pass through the DG Morse complexes and the DG Morse cochain complexes,
  -- while the maps induced by `φ` and the naturality of `shiftIso` are stated at the objects of
  -- the two functors. These agree only up to unfolding the functors (`dgMorseComplexFunctor_obj`,
  -- `dgMorseCochainComplexFunctor_obj`), which `rw` and `simp` do not see inside the implicit
  -- objects of a composite, so the composites are merged and split in term mode.
  refine (HomologicalComplex.homologyMap_comp_assoc _ _ _ _).symm.trans ?_
  rw [dgMorsePoincareDualityIso_hom_naturality]
  refine (HomologicalComplex.homologyMap_comp_assoc _ _ _ _).trans
    ((whisker_eq _ ?_).trans (Category.assoc _ _ _).symm)
  exact CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app _
    ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map φ) _ k _ rfl

end IsAdaptedPseudoGradient

end TauCeti
