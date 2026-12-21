/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# The direct map after the Umkehr map in equal dimensions

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of the same dimension
`n`, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients and twisting
chain systems `S₀` and `S₁`. The Umkehr map `φ_! : H_*(M'; 𝓕) → H_*(M; g^* 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`), built from a continuation chain system
`T` along `φ`, runs from the DG Morse complex of `-f₁` to that of `-f₀`, and a continuation chain
system `T'` along `φ` between the backward readings of `S₀` and `S₁` gives the direct map
`φ_* : H_*(M; g^* 𝓕) → H_*(M'; 𝓕)` between the same complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`). Barraud, Damian, Humilière and Oancea
prove `φ_* φ_! = d · Id` for a map `φ` of degree `d` (their Proposition 10.6.1). This file reduces
that identity to the chains of `T`, `T'` and of the Latour cells of `-f₁` at the critical points of
index `0` of `-f₁`, the maxima of `f₁`.

* **The Umkehr map is a continuation map.** In equal dimensions the signs of the two Poincaré
  dualities cancel, and the gradings of `-f₀` and `-f₁` are those of the Barraud–Cornea cochain
  cocycles moved by the same `n`. So the entries of the cochain continuation cocycle along `φ`,
  read at the critical points of `-f₁` and `-f₀`, form a continuation cocycle between the
  Barraud–Cornea cocycles of `-f₁` and `-f₀`
  (`TauCeti.IsAdaptedPseudoGradient.morseUmkehrCocycle`, a `TauCeti.ContinuationCocycle.reindex` of
  the cochain continuation cocycle), whose continuation map is the Umkehr map,
  after the identification of the shift by `n - n` with the identity and of the pulled-back
  coefficients
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom_comp_dgMorseComplexPullbackIso_hom`).
* **`φ_* φ_!` is a single continuation map**, that of the composite of this cocycle with the
  continuation cocycle of the direct map, a continuation cocycle from the Barraud–Cornea cocycle of
  `-f₁` to itself
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom`).
* **Brown-model rigidity.** When the DG Morse complex of a Morse function with coefficients in the
  loop chains is a Brown model, through a cell chain system `Γ` on its Latour cells, a continuation
  cocycle from its Barraud–Cornea cocycle to itself is determined up to a parametrized cocycle by
  its augmentations at the critical points of index `0`: if they multiply the augmentations of the
  chains of `Γ` by `r`, it is joined to `r` times the identity cocycle
  (`TauCeti.IsAdaptedPseudoGradient.nonempty_parametrizedCocycle_smul_refl_of_augment_eq`). Applied
  to `-f₁` and the composite cocycle, this joins the composite to `r` times the identity, in the
  namespace `TauCeti.IsAdaptedPseudoGradient`:
  `nonempty_parametrizedCocycle_morseUmkehrCocycle_comp_morseDirectCocycle_smul_refl_of_augment_eq`.
  When the composite multiplies those augmentations by `r`, `φ_* φ_!` is chain homotopic to
  multiplication by `r` for every DG local system, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`:
  `nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq`.
* **`φ_* φ_! = r · Id`.** The augmentations of the entries of the Umkehr cocycle are those of the
  `0`-chains of `T` (`TauCeti.IsAdaptedPseudoGradient.loopChainAugmentation_morseUmkehrCocycle_ν`),
  and those of the direct cocycle are those of the `0`-chains of `T'`. So if, at every critical
  point `z` of index `0` of `-f₁`, `∑ w, (∑ x, ε(T(x, z)) ε(T'(x, w))) ε(Γ(w)) = r ε(Γ(z))`, then
  `φ_* φ_!` is multiplication by `r` in every degree of DG Morse homology, over any coefficient
  ring (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
  `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`).

Only the critical points `x` of index `0` of `-f₀`, the maxima of `f₀`, contribute to that
condition, since the other `0`-chains vanish. Identifying `r` with the degree of `φ` from the
Morse–Smale counts of the configurations between the maxima is not done here.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseUmkehrCocycle`: the continuation cocycle of the Umkehr map in equal dimensions.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexUmkehrHom_comp_dgMorseComplexPullbackIso_hom`: the Umkehr map in equal
  dimensions is the continuation map of `morseUmkehrCocycle`.
* `dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom`: the direct map after the Umkehr map is
  the continuation map of a single continuation cocycle.
* `nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq`:
  when the composite cocycle multiplies the augmentations at the critical points of index `0` by
  `r`, the direct map after the Umkehr map is chain homotopic to multiplication by `r`.
* `nonempty_parametrizedCocycle_morseUmkehrCocycle_comp_morseDirectCocycle_smul_refl_of_augment_eq`:
  under the condition on augmentations, the composite cocycle is joined to `r` times the identity
  cocycle.
* `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq`: under
  the condition on augmentations, `φ_* φ_! = r · Id` in DG Morse homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 7, 9 and 10
  (Proposition 10.6.1).
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

section Umkehr

/-! ### The composite as one continuation map -/

section Cocycle

variable {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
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

/-- **The continuation cocycle of the Umkehr map in equal dimensions.** For manifolds `M` and `M'`
of the same dimension, the entries of the cochain continuation cocycle along `φ`
(`morseDirectCochainCocycle`), read at the critical points of `-f₁` and `-f₀`, which are those of
`f₁` and `f₀`, form a continuation cocycle from the Barraud–Cornea cocycle of `-f₁` of the backward
reading of `S₁` for `θ` to that of `-f₀` of the backward reading of `S₀` for `g ∘ θ₀`. Its
continuation map is the Umkehr map, after the isomorphism with pulled-back coefficients. -/
noncomputable def morseUmkehrCocycle (hn : Module.finrank ℝ E = Module.finrank ℝ E') :
    ContinuationCocycle
      ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
      ((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (θ := g.comp θ₀) (fun x ↦ comp_apply_criticalPoints_eq hθ₀ g hg
          (Set.equivOfEq criticalPoints_neg x))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)) :=
  (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
    T).reindex (Set.equivOfEq criticalPoints_neg) (Set.equivOfEq criticalPoints_neg)
    (Module.finrank ℝ E')
    (fun x ↦ hf₁.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank x)
    (fun x ↦ hn ▸ hf₀.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank x)
    (fun x x' ↦ hX₁.barraudCorneaCocycle_negMorseTwistingChainSystem_m hf₁ hdense₁ hθ hc₁ S₁ x x')
    (fun x x' ↦ by
      rw [map_loopChainMap_barraudCorneaCochainCocycle]
      exact hX₀.barraudCorneaCocycle_negMorseTwistingChainSystem_m hf₀ hdense₀
        (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀ x x')

/-- The entries of `morseUmkehrCocycle` are those of the cochain continuation cocycle along `φ`, at
the same points. -/
@[simp]
theorem morseUmkehrCocycle_ν (hn : Module.finrank ℝ E = Module.finrank ℝ E')
    (z : criticalPoints 𝓘(ℝ, E') (-f₁)) (x : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    (hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        hn).ν z x =
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg x) :=
  ContinuationCocycle.reindex_ν ..

/-- **The Umkehr map in equal dimensions is a continuation map.** For manifolds of the same
dimension, the Umkehr map along `φ`, followed by the identification of the shift by
`dim M' - dim M = 0` with the identity and by the isomorphism with pulled-back coefficients
(`dgMorseComplexPullbackIso`), is the continuation map of `morseUmkehrCocycle`. -/
@[reassoc]
theorem dgMorseComplexUmkehrHom_comp_dgMorseComplexPullbackIso_hom
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _ ≫
      ((hX₀.neg hf₀).dgMorseComplexPullbackIso hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀)) g hg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) 𝓕).hom =
      (hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        hn).continuationHom 𝓕.isDGRightModule := by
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
  rw [twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply]
  simp only [hsign, one_smul]
  funext x
  refine Eq.trans ?_ (congrFun (ContinuationCocycle.continuationHom_f_apply _
    𝓕.isDGRightModule k a) x).symm
  simp only [LinearEquiv.apply_symm_apply, continuationMap_apply]
  refine (Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun z ↦ ?_).symm
  rw [Equiv.symm_apply_apply, morseUmkehrCocycle_ν]

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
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

/-- **The direct map after the Umkehr map is a continuation map.** For manifolds of the same
dimension, the Umkehr map along `φ` built from `T`, followed by the identification of the shift by
`dim M' - dim M = 0` with the identity and by the direct map of `-f₀` and `-f₁` along `φ` built
from a continuation chain system `T'` between the backward readings, is the continuation map of
the composite of `morseUmkehrCocycle` with the continuation cocycle of that direct map. -/
theorem dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 ≫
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
      ((hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        hn).comp (loopChain_isDGAlgebra Y y₀ R)
        ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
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
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm'
          T')).continuationHom 𝓕.isDGRightModule := by
  -- The direct map is the isomorphism with pulled-back coefficients followed by the continuation
  -- map of its cocycle, and the objects are stated partly through `dgMorseComplex`, so the
  -- squares are pasted as terms.
  refine (whisker_eq _ (whisker_eq _ ((hX₀.neg hf₀).dgMorseComplexDirectHom_eq_comp_continuationHom
    φ (hX₁.neg hf₁) _ _ _ _ _ _ _ _ _ _ _ g hg H Tm' T' 𝓕))).trans ?_
  refine (hX₀.dgMorseComplexUmkehrHom_comp_dgMorseComplexPullbackIso_hom_assoc φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hn 𝓕 _).trans ?_
  exact (ContinuationCocycle.continuationHom_comp _ _ 𝓕.isDGRightModule).symm

end Cocycle

/-! ### The composite is multiplication by a scalar -/

section Scalar

-- The rigidity of continuation cocycles out of Brown models takes the base `Y`, the coefficients
-- `R` and the generators, the critical points of `-f₁` in `M'`, in one universe.
variable {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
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

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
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

variable (K : Type*)
  (Γ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u = 0 →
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
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u' = u ∧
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
/-- **The direct map after the Umkehr map is homotopic to multiplication by a scalar.** For
manifolds of the same dimension, let the DG Morse complex of `-f₁` with coefficients in the loop
chains be a Brown model, through a cell chain system `Γ` on its Latour cells, and suppose that at
every critical point `z` of index `0` of `-f₁` the composite of `morseUmkehrCocycle` with the
continuation cocycle of the direct map of `-f₀` and `-f₁` multiplies the augmentation of the chain
of the Latour cell of `z` by `r`: `∑ w, ε(λ z w) ε(Γ(w)) = r ε(Γ(z))`. Then, for every DG local
system `𝓕`, the Umkehr map `φ_!` followed by the direct map `φ_*` is chain homotopic to
multiplication by `r`. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (r : R)
    (hnorm : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, loopChainAugmentation Y y₀ R
          (((hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
            T hn).comp (loopChain_isDGAlgebra Y y₀ R)
            ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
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
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm'
              T')).ν z w) * NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0))
    (𝓕 : DGLocalSystem Y y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T 𝓕 ≫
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
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ _ K Γ hε _ r fun z hz ↦
      hnorm z (by exact_mod_cast hz)
  -- The DG Morse complex is the twisted complex of its Barraud–Cornea cocycle
  -- (`dgMorseComplex_def`), so `r • 𝟙` is `r` times the continuation map of the identity cocycle.
  exact ⟨(Homotopy.ofEq (hX₀.dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' hn 𝓕)).trans
    ((η.homotopy 𝓕.isDGRightModule).symm.trans (Homotopy.ofEq
      ((ContinuationCocycle.continuationHom_smul _ _ _).trans
        (congrArg (r • ·) (ContinuationCocycle.continuationHom_refl _)))))⟩

end Scalar

/-! ### The condition on augmentations at the maxima -/

section Augmentation

-- The augmentations of the entries of continuation cocycles are computed with the levels `ι` in
-- the universe of the manifolds, the base and the coefficients.
variable {ι : Type u} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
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

/-- **The augmentations of the entries of the Umkehr cocycle** are those of the `0`-dimensional
parts of the chains of `T`: the entry from `z` to `x` is, up to a sign, the reversal of an entry of
the direct cocycle along `φ`, the reversal of loops preserves augmentations, and the sign is `+1`
on the entries of degree zero, the only ones with nonzero augmentation. -/
theorem loopChainAugmentation_morseUmkehrCocycle_ν (hn : Module.finrank ℝ E = Module.finrank ℝ E')
    (z : criticalPoints 𝓘(ℝ, E') (-f₁)) (x : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    loopChainAugmentation Y y₀ R
        ((hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          hn).ν z x) =
      NormalizedCubicalChain.augment _ R
        (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) := by
  rw [morseUmkehrCocycle_ν, morseDirectCochainCocycle_ν, map_zsmul_unit,
    loopChainAugmentation_unop_loopChainReversal, loopChainAugmentation_morseDirectCocycle_ν,
    loopChainAugmentation_morseContinuationCocycle_ν]
  by_cases hi : (manifoldMorseIndex 𝓘(ℝ, E) f₀ (Set.equivOfEq criticalPoints_neg x) : ℤ) =
      manifoldMorseIndex 𝓘(ℝ, E') f₁ (Set.equivOfEq criticalPoints_neg z)
  · rw [hi, sub_self, InternalGrading.quadraticExponent_zero, Int.negOnePow_zero, one_smul]
  · -- Off degree zero the chain of `T` has no `0`-dimensional part.
    have h0 : T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0 =
        0 := by
      rcases (mem_cubicalChainGrading_iff _ _).1 (T.mem_graded (Set.equivOfEq criticalPoints_neg x)
        (Set.equivOfEq criticalPoints_neg z)) with h | ⟨n, y, hny, h⟩
      · rw [h, DirectSum.zero_apply]
      · rw [← h]
        exact DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; omega)
    rw [h0, map_zero, smul_zero]

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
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

variable (K : Type*)
  (Γ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u = 0 →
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
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u' = u ∧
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
/-- **The composite cocycle is joined to a multiple of the identity.** If the DG Morse complex of
`-f₁` with coefficients in the loop chains is a Brown model, through a cell chain system `Γ` on its
Latour cells, and the composite of `morseUmkehrCocycle` with the continuation cocycle of the direct
map of `-f₀` and `-f₁` multiplies the augmentations at the critical points of index `0` of `-f₁` by
`r`, in the form `hr` on the chains of `T`, `T'` and `Γ`, then that composite is joined by a
parametrized cocycle to `r` times the identity continuation cocycle. -/
theorem
  nonempty_parametrizedCocycle_morseUmkehrCocycle_comp_morseDirectCocycle_smul_refl_of_augment_eq
    [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))] (hn : Module.finrank ℝ E = Module.finrank ℝ E')
    (r : R)
    (hr : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, (∑ x, NormalizedCubicalChain.augment _ R
          (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
            NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0)) :
    Nonempty (ParametrizedCocycle
      ((hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        hn).comp (loopChain_isDGAlgebra Y y₀ R)
        ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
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
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T'))
      (r • ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)))) := by
  refine nonempty_parametrizedCocycle_smul_refl_of_augment_eq (h₁.neg hf₁) hf₁.neg
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁) _ _ K Γ hε _ r fun z hz ↦ ?_
  -- The entries of the composite are sums of products of entries of the two cocycles, and the
  -- chains are stated at the points of `f₀` and `f₁`, so the factors are matched as terms.
  refine Eq.trans (Finset.sum_congr rfl fun w _ ↦ congrArg (· * _) ?_) (hr z (by exact_mod_cast hz))
  refine (congrArg _ (ContinuationCocycle.comp_ν_apply _ _ _ z w)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun x _ ↦ (map_mul _ _ _).trans ?_))
  exact congrArg₂ (· * ·)
    (hX₀.loopChainAugmentation_morseUmkehrCocycle_ν φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθφ hθ g hg H Tm T hn z x)
    (((hX₀.neg hf₀).loopChainAugmentation_morseDirectCocycle_ν φ (hX₁.neg hf₁) _ _ _ _ _ _ _ _
      _ _ _ g hg H Tm' T' x w).trans (loopChainAugmentation_morseContinuationCocycle_ν ..))

include K Γ hε in
/-- **The direct map after the Umkehr map is a multiple of the identity, over any ring.** For
manifolds of the same dimension, let the DG Morse complex of `-f₁` with coefficients in the loop
chains be a Brown model, through a cell chain system `Γ` on its Latour cells, and suppose that the
chains of `T`, `T'` and `Γ` satisfy, at every critical point `z` of index `0` of `-f₁`,
`∑ w, (∑ x, ε(T(x, z)) ε(T'(x, w))) ε(Γ(w)) = r ε(Γ(z))`. Then in every degree of DG Morse homology
the Umkehr map `φ_!` built from `T`, followed by the direct map `φ_*` of `-f₀` and `-f₁` built from
`T'`, is multiplication by `r`: `φ_* φ_! = r · Id`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (r : R)
    (hr : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, (∑ x, NormalizedCubicalChain.augment _ R
          (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
            NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
          NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0))
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T 𝓕 ≫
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
  classical
  obtain ⟨η⟩ :=
    nonempty_parametrizedCocycle_morseUmkehrCocycle_comp_morseDirectCocycle_smul_refl_of_augment_eq
      hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε hn r hr
  refine (congrArg (homologyMap · k) (hX₀.dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom φ
    hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' hn 𝓕)).trans ?_
  refine ((η.homotopy 𝓕.isDGRightModule).homologyMap_eq k).symm.trans ?_
  rw [ContinuationCocycle.continuationHom_smul, ContinuationCocycle.continuationHom_refl,
    homologyMap_smul, homologyMap_id]
  -- The DG Morse complex is the twisted complex of its Barraud–Cornea cocycle
  -- (`dgMorseComplex_def`).
  rfl

end Augmentation

end Umkehr

end IsAdaptedPseudoGradient

end TauCeti
