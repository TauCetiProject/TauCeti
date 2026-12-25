/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.ShiftedConjugate
public import TauCeti.CategoryTheory.Shift.Conjugate
public import TauCeti.Geometry.Manifold.Morse.DG.Identity
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Duality

/-!
# The Umkehr map of DG Morse complexes

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, `f₀` and `f₁` Morse functions on `M` and `M'` with Morse–Smale adapted pseudo-gradients, and
`S₀`, `S₁` twisting chain systems on their trajectory spaces. Barraud, Damian, Humilière and Oancea
define the Umkehr (shriek) map of DG Morse homology as the conjugate of the cochain pullback by
Poincaré duality,

`φ_! = D_M⁻¹ ∘ φ^* ∘ D_{M'} : H_k(M'; 𝓕) → H_{k + n - n'}(M; φ^* 𝓕)`.

This file constructs it at the chain level. The chain-level Poincaré duality
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso`) identifies the DG Morse complex of
`-f₁` of the backward chain system `negMorseTwistingChainSystem S₁` with the DG Morse cochain
complex of `f₁`, shifted by `n'`, and likewise for `f₀` with the shift `n`. Between them sits the
cochain pullback `φ^* : C^*(f₁; 𝓕) → C^*(f₀; g^* 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`). The composite is the **DG Morse
Umkehr map**

`φ_! : C(-f₁; 𝓕) ⟶ C(-f₀; g^* 𝓕)⟦n' - n⟧`

(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`). With the cohomological indexing of
`CochainComplex`, degree `k` goes to degree `k + n' - n`; since DG Morse homology in degree `j` is
the cohomology in degree `-j`, this is the degree shift `j ↦ j + n - n'` of the Umkehr map. On the
underlying families it sends `a` to `x ↦ ± Σ_z a z · νᵀ z x`, the right action of the entries of
the cochain continuation cocycle, with the sign `(-1)^(n' k + n (k + n' - n))` of the two dualities
(`twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply`). Over a ring in which `2 = 0`, such
as `𝔽₂`, the sign disappears.

The Umkehr map inherits the properties of the cochain pullback:

* it is natural in the DG local system (`dgMorseComplexUmkehrHom_naturality`);
* two continuation chain systems along `φ`, joined by a parametrized chain system, give chain
  homotopic Umkehr maps (`dgMorseComplexUmkehrHomHomotopy`), hence the same map on DG Morse homology
  (`homologyMap_dgMorseComplexUmkehrHom_eq`);
* along the identity of `M`, for a continuation chain system whose diagonal chains have unit
  augmentation, it is a quasi-isomorphism (`IsMorseSmale.quasiIso_dgMorseComplexUmkehrHom_id`): in
  DG Morse homology `id_!` is an isomorphism. That it is the identity map is a stronger statement,
  proved over any coefficient ring in
  `IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq`
  under the hypotheses of the identity law of direct maps,
  `IsMorseSmale.homologyMap_dgMorseComplexDirectMap_id_of_augment_eq`: the DG Morse complex with
  coefficients in the loop chains is a Brown model, through a cell chain system on the Latour cells,
  and the chains at the minima satisfy a condition on augmentations. That condition holds over a
  ring whose only unit is `1`, as `ZMod 2`, for chains of fundamental classes
  (`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id`), and over any ring, `ℤ` included, for
  continuation chain systems signed by an orientation of the unstable manifolds
  (`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id_of_pairSign`);
* under the same condition on augmentations, along a composite `ψ ∘ φ` it is `φ_! ∘ ψ_!` in DG
  Morse homology, read through `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕`
  (`IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_comp_of_augment_eq`);
* when the cocycle of `f₁` is that of a Brown model, it commutes with changes of basepoint
  (`homologyMap_dgMorseComplexBasepointHom_comp_shiftMap_dgMorseComplexUmkehrHom`).

Its versions for pairs `(M, {f₀ ≤ a}) → (M', {f₁ ≤ b})` are constructed in
`TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Relative`.

The Morse function on each side is the negative of the one whose cochains are pulled back, and its
chain system is the backward reading of a chain system of that function, because this is the form
in which the chain-level Poincaré duality is stated.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexUmkehrHom`: the Umkehr map `φ_! = D_M⁻¹ ∘ φ^* ∘ D_{M'}` of DG Morse complexes.
* `dgMorseComplexUmkehrHomHomotopy`: the chain homotopy between the Umkehr maps of two continuation
  chain systems joined by a parametrized chain system.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexUmkehrHom_eq_shiftedConjugate`: the Umkehr map is the shifted conjugate
  (`CategoryTheory.Iso.shiftedConjugate`) of the cochain pullback by the Poincaré dualities.
* `twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply`: the Umkehr map on the underlying
  families.
* `dgMorseComplexUmkehrHom_naturality`: the Umkehr map is natural in the coefficients.
* `shiftMap_dgMorseComplexUmkehrHom_naturality`: so is the Umkehr map on DG Morse homology.
* `homologyMap_dgMorseComplexUmkehrHom_eq`: the Umkehr map on DG Morse homology does not depend on
  the continuation chain system.
* `IsMorseSmale.quasiIso_dgMorseComplexUmkehrHom_id`: the Umkehr map along the identity is a
  quasi-isomorphism.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9 and 10.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Proposition 2.12).
-/

public section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

section Umkehr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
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

/-- **The Umkehr map of DG Morse complexes** along `φ : M → M'`, for manifolds of dimensions `n`
and `n'`: the composite `D_M⁻¹ ∘ φ^* ∘ D_{M'}` of the chain-level Poincaré duality of `M'`
(`dgMorsePoincareDualityIso`), the cochain pullback along `φ` shifted by `n'`
(`dgMorseCochainPullbackHom`), and the inverse of the chain-level Poincaré duality of `M`, shifted
by `n' - n`. It runs from the DG Morse complex of `-f₁` of `negMorseTwistingChainSystem S₁` with
coefficients in `𝓕` to the DG Morse complex of `-f₀` of `negMorseTwistingChainSystem S₀` with
coefficients in the pullback `g^* 𝓕`, shifted by `n' - n`. -/
noncomputable def dgMorseComplexUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
        ((DGLocalSystem.pullback R g hg).obj 𝓕))⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧ :=
  (hX₁.dgMorsePoincareDualityIso hf₁ hdense₁ hθ hc₁ S₁ 𝓕).hom ≫
    (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T 𝓕)⟦(Module.finrank ℝ E' : ℤ)⟧' ≫
    (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)
      ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (Module.finrank ℝ E' : ℤ)
      (add_sub_cancel _ _)).hom.app _ ≫
    (hX₀.dgMorsePoincareDualityIso hf₀ hdense₀ hθ₀ hc₀ S₀
      ((DGLocalSystem.pullback R g hg).obj 𝓕)).inv⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧'

/-- The Umkehr map is the composite of the chain-level Poincaré duality of `M'`, the shifted cochain
pullback along `φ`, and the shifted inverse of the chain-level Poincaré duality of `M`. -/
theorem dgMorseComplexUmkehrHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 =
      (hX₁.dgMorsePoincareDualityIso hf₁ hdense₁ hθ hc₁ S₁ 𝓕).hom ≫
        (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕)⟦(Module.finrank ℝ E' : ℤ)⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (Module.finrank ℝ E' : ℤ)
          (add_sub_cancel _ _)).hom.app _ ≫
        (hX₀.dgMorsePoincareDualityIso hf₀ hdense₀ hθ₀ hc₀ S₀
          ((DGLocalSystem.pullback R g hg).obj 𝓕)).inv⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' :=
  (rfl)

/-- The Umkehr map is the shifted conjugate (`CategoryTheory.Iso.shiftedConjugate`) of the cochain
pullback along `φ` by the chain-level Poincaré dualities of `M'` and `M`. -/
theorem dgMorseComplexUmkehrHom_eq_shiftedConjugate (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 =
      Iso.shiftedConjugate (hX₁.dgMorsePoincareDualityIso hf₁ hdense₁ hθ hc₁ S₁ 𝓕)
        (hX₀.dgMorsePoincareDualityIso hf₀ hdense₀ hθ₀ hc₀ S₀
          ((DGLocalSystem.pullback R g hg).obj 𝓕))
        (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕) := by
  rw [dgMorseComplexUmkehrHom_def, Iso.shiftedConjugate_def]

/-- **The Umkehr map on the underlying families.** In degree `k`, the Umkehr map sends a family `a`
on the critical points of `-f₁` to the family on the critical points of `-f₀`, in degree
`k + n' - n`, whose value at `x` is `Σ_z a z · νᵀ z x`, the right action of the entries of the
cochain continuation cocycle `νᵀ` (`morseDirectCochainCocycle`) read in the pulled-back
coefficients, times the sign `(-1)^(n' k) (-1)^(n (k + n' - n))` of the two Poincaré dualities.
The critical points of `-f₀` and `-f₁` are those of `f₀` and `f₁`. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply (𝓕 : DGLocalSystem Y y₀ R)
    (k : ℤ)
    (a : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).X k) :
    (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
        (((hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕).f k).hom a) :
          criticalPoints 𝓘(ℝ, E) (-f₀) → (DGLocalSystem.pullback R g hg).obj 𝓕) =
      (((Module.finrank ℝ E' : ℤ) * k).negOnePow *
          ((Module.finrank ℝ E : ℤ) * (k + ((Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E))).negOnePow) • fun x ↦
        (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm
          (∑ z, MulOpposite.op ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
              hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z (Set.equivOfEq criticalPoints_neg x)) •
            (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k a :
              criticalPoints 𝓘(ℝ, E') (-f₁) → 𝓕) ((Set.equivOfEq criticalPoints_neg).symm z)) := by
  rw [dgMorseComplexUmkehrHom_eq_shiftedConjugate]
  -- The DG Morse complexes unfold to twisted complexes only at default transparency.
  exact TwistingCocycle.twistedCochainComplexXEquiv_shiftedConjugate_f_apply _ _ _
    (Set.equivOfEq criticalPoints_neg).symm (Set.equivOfEq criticalPoints_neg) _
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm.toLinearMap
    (hX₁.twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hf₁ hdense₁ hθ hc₁ S₁ 𝓕)
    (hX₀.twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_inv_f_apply hf₀ hdense₀ hθ₀ hc₀ S₀ _)
    (hX₀.twistedCochainComplexXEquiv_dgMorseCochainPullbackHom_f φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕) k a

/-- **The Umkehr map is natural in the coefficients**: for a morphism `ψ : 𝓕 ⟶ 𝓖` of DG local
systems on `(Y, y₀)`, the Umkehr map commutes with the morphism of DG Morse complexes of `-f₁`
induced by `ψ` on the source and with the shifted morphism of DG Morse complexes of `-f₀` induced by
its pullback `g^* ψ` on the target. -/
@[reassoc]
theorem dgMorseComplexUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    ((hX₁.neg hf₁).dgMorseComplexFunctor hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).map ψ ≫
      hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓖 =
    hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 ≫
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
          ((DGLocalSystem.pullback R g hg).map ψ))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' := by
  rw [dgMorseComplexUmkehrHom_def, dgMorseComplexUmkehrHom_def]
  -- The goal pastes four naturality squares: the Poincaré duality of `M'`, the shifted cochain
  -- pullback, the shift-composition isomorphism and the shifted inverse Poincaré duality of `M`.
  -- The middle objects of the composites are the objects of the coefficient functors on one side
  -- and the DG Morse complexes on the other; they agree only up to unfolding the functors and
  -- `Set.equivOfEq`, so the goal is not type-correct at the transparency of `rw` and `simp`, and
  -- the squares are pasted with `CommSq.horiz_comp` instead.
  exact (CommSq.horiz_comp
    (CommSq.mk (hX₁.dgMorsePoincareDualityIso_hom_naturality hf₁ hdense₁ hθ hc₁ S₁ ψ).symm)
    (CommSq.horiz_comp ((shiftFunctor _ (Module.finrank ℝ E' : ℤ)).map_commSq
      (CommSq.mk (hX₀.dgMorseCochainPullbackHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
        hdense₁ hθ₀ hθφ hθ g hg H Tm T ψ).symm))
    (CommSq.horiz_comp (CommSq.mk ((shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
        (Module.finrank ℝ E : ℤ) ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
        (Module.finrank ℝ E' : ℤ) (add_sub_cancel _ _)).hom.naturality _).symm)
      ((shiftFunctor _ ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)).map_commSq
        (CommSq.mk (hX₀.dgMorsePoincareDualityIso_inv_naturality hf₀ hdense₀ hθ₀ hc₀ S₀
          ((DGLocalSystem.pullback R g hg).map ψ)).symm))))).w.symm

/-- **The Umkehr map on DG Morse homology is natural in the coefficients**: for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, the Umkehr map `φ_!` read on DG Morse homology, from
degree `k` to degree `k' = k + n' - n`, commutes with the map induced by `ψ` on the DG Morse
homology of `-f₁` and with the map induced by its pullback `g^* ψ` on that of `-f₀`:
`φ_! ∘ ψ_* = (g^* ψ)_* ∘ φ_!`. For the inclusion of a point and the morphism of DG local systems of
chains on the fibres induced by a map of fibrations, this is the Morse form of (the DG Morse input
to) the naturality of the shriek map under maps of fibrations (Barraud–Damian–Humilière–Oancea,
Proposition 2.12). -/
@[reassoc]
theorem shiftMap_dgMorseComplexUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖)
    (k k' : ℤ) (hk : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + k = k') :
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) k).map
        (((hX₁.neg hf₁).dgMorseComplexFunctor hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).map ψ) ≫
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓖) k k' hk =
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕) k k' hk ≫
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) k').map
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullback R g hg).map ψ)) :=
  (Functor.shiftMap_comp' _ _ _ _ _ _).symm.trans
    ((congrArg (fun u ↦ (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ)
      0).shiftMap u k k' hk) (hX₀.dgMorseComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T ψ)).trans (Functor.shiftMap_comp _ _ _ _ _ _))

/-! ### Independence of the continuation chain system -/

section Homotopy

variable {T} {T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 1 x y) T T')

/-- **The Umkehr map along `φ` does not depend on the continuation chain system, up to chain
homotopy.** Two continuation chain systems `T` and `T'` along `φ`, joined by a parametrized chain
system `η` on the constant homotopy at `φ`, give chain homotopic Umkehr maps: the chain homotopy
between their cochain pullbacks (`dgMorseCochainPullbackHomHomotopy`), shifted by `n'` and
conjugated by the two Poincaré dualities. -/
noncomputable def dgMorseComplexUmkehrHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T' 𝓕)
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓕) :=
  (((hX₀.dgMorseCochainPullbackHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
    hθ g hg H Tm η 𝓕).shift (Module.finrank ℝ E' : ℤ)).compRight
      ((shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (Module.finrank ℝ E' : ℤ)
        (add_sub_cancel _ _)).hom.app _ ≫
      (hX₀.dgMorsePoincareDualityIso hf₀ hdense₀ hθ₀ hc₀ S₀
        ((DGLocalSystem.pullback R g hg).obj 𝓕)).inv⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧')).compLeft
    (hX₁.dgMorsePoincareDualityIso hf₁ hdense₁ hθ hc₁ S₁ 𝓕).hom

include η in
/-- **The Umkehr map along `φ` on DG Morse homology does not depend on the continuation chain
system**: two continuation chain systems along `φ`, joined by a parametrized chain system on the
constant homotopy at `φ`, induce the same map in every degree. -/
theorem homologyMap_dgMorseComplexUmkehrHom_eq (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T' 𝓕) k =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕) k :=
  (hX₀.dgMorseComplexUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
    hg H Tm η 𝓕).homologyMap_eq k

end Homotopy

end Umkehr

/-! ### The Umkehr map along the identity -/

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c₀ c₁ : ι → ℝ} (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₀ i ≠ f x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  {Y : Type v} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc₀ x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc₁ x y z) S₀ S₁)
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₀ x = x₀) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (H : (g.comp θ₀).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S₀.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense₀ hc₀))

/-- **The Umkehr map along the identity is a quasi-isomorphism.** For a continuation chain system
`T` on the continuation spaces along the identity of `M` whose diagonal chains have unit
augmentation, the Umkehr map `id_!` of DG Morse complexes, for any based map `g` and homotopy `H`
from `g ∘ θ₀` to `θ` comparing the collapse maps, is a quasi-isomorphism for every DG local system
`𝓕` on `(Y, y₀)`: in DG Morse homology, `id_!` is an isomorphism. -/
theorem quasiIso_dgMorseComplexUmkehrHom_id
    (hT : ∀ p, IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseComplexUmkehrHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθ hθ g hg H Tm T 𝓕) := by
  have := h.quasiIso_dgMorseCochainPullbackHom_id hf hc₀ hc₁ hdense₀ hdense₁ hθ T hθ₀ g hg H Tm
    hT 𝓕
  rw [dgMorseComplexUmkehrHom_def (hθφ := hθ)]
  infer_instance

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
