/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Composition
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Twisted

/-!
# The composition law of twisted Umkehr maps

Let `φ : M → M'` and `ψ : M' → M''` be maps between compact boundaryless manifolds of dimensions
`n`, `n'` and `n''`, not assumed orientable, with based maps `g : (Y₀, x₀) → (Y, y₀)` and
`g' : (Y, y₀) → (Y₂, z₀)` of the target spaces of the collapse maps. For rank-one local systems
`L₀`, `L₁` and `L₂` on `Y₀`, `Y` and `Y₂`, and `N` and `N'` with `N ⊗ L₀ = g^* L₁` and
`N' ⊗ L₁ = g'^* L₂`, the twisted Umkehr maps
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedUmkehrHom`) are

`ψ_! : H(M''; 𝓕) → H(M'; g'^* 𝓕 ⊗ N')` and `φ_! : H(M'; 𝓖) → H(M; g^* 𝓖 ⊗ N)`,

up to shifts. For `𝓖 = g'^* 𝓕 ⊗ N'` the composite has coefficients in `g^*(g'^* 𝓕 ⊗ N') ⊗ N`, which
is `(g' ∘ g)^* 𝓕 ⊗ N''` for `N'' = N ⊗ g^* N'`
(`TauCeti.RankOneLocalSystem.pullbackCompTensorIso`). Since `N'' ⊗ L₀ = (g' ∘ g)^* L₂`, there is a
twisted Umkehr map `(ψ ∘ φ)_!` with these coefficients, and this file proves
`(ψ ∘ φ)_! = φ_! ∘ ψ_!`.

For the orientation local systems, `N = o_M ⊗ g^* o_{M'}` and `N' = o_{M'} ⊗ g'^* o_{M''}`, and
`N'' = o_M ⊗ (g' ∘ g)^* o_{M''}` (`TauCeti.RankOneLocalSystem.orientation_mul_pullback_comp`). So
the results apply to the Umkehr maps twisted by the orientation local systems
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexOrientationUmkehrHom`) of `φ`, `ψ` and `ψ ∘ φ`.

A twisted Umkehr map with coefficients in `𝓕` is the untwisted one with coefficients in `𝓕 ⊗ L`,
between isomorphisms which move the twist from the chain system to the coefficients. In the
composite the two isomorphisms for `L₁` cancel. The naturality of `φ_!` in the coefficients and the
compatibility of these identifications with composites
(`TauCeti.RankOneLocalSystem.tensorPullbackMulIso_hom_app_comp_map_pullbackCompTensorIso`) then
reduce the law to the untwisted one with coefficients in `𝓕 ⊗ L₂`. This reduction
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedUmkehrHomCompHomotopy`) takes any chain
homotopy for the untwisted law, so each of the forms of that law in
`TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Composition` has a twisted form.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedUmkehrHomCompHomotopy`: the chain homotopy
  from `(ψ ∘ φ)_!` to `φ_! ∘ ψ_!` for the twisted Umkehr maps, from one for the untwisted Umkehr
  maps with coefficients in `𝓕 ⊗ L₂`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`, over any coefficient ring:

* `nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augment_eq`,
  `homologyMap_dgMorseComplexTwistedUmkehrHom_comp_of_augment_eq`: `(ψ ∘ φ)_! = φ_! ∘ ψ_!` for the
  twisted Umkehr maps, up to chain homotopy and in homology.
* `nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augmentationSign`,
  `homologyMap_dgMorseComplexTwistedUmkehrHom_comp_of_augmentationSign`: the same, up to chain
  homotopy and in homology, for continuation chain systems signed at the minima.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9, 10 and 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§2.3 and 2.4.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

section Category

variable {C : Type*} [Category C] {A : Type*} [AddCommGroup A] [HasShift C A]

/-- The first endpoint of the transported homotopy, in any category with a shift. -/
private theorem comp_shift_comp_shiftFunctorAdd'_eq {a b c : A} (h : a + b = c)
    {X₂ Y₂ P Q P' Q' Z' : C} (e : X₂ ⟶ Y₂) (u : Y₂ ⟶ P⟦c⟧) (t : P ⟶ Q) (j : Q ⟶ Q')
    (k : Q' ⟶ Z') (α : P ⟶ P') (s : P' ⟶ Z') (w : t ≫ j ≫ k = α ≫ s) :
    (e ≫ u ≫ (t ≫ j)⟦c⟧') ≫ k⟦c⟧' ≫ (shiftFunctorAdd' C a b c h).hom.app Z' =
      e ≫ (u ≫ α⟦c⟧' ≫ (shiftFunctorAdd' C a b c h).hom.app P') ≫ s⟦a⟧'⟦b⟧' := by
  have := (shiftFunctorAdd' C a b c h).hom.naturality s
  dsimp at this
  simp only [Category.assoc, ← this, ← Functor.map_comp_assoc, w]

/-- The second endpoint of the transported homotopy, in any category with a shift: the isomorphism
`j` in the middle cancels against its inverse. -/
private theorem comp_shift_comp_shift_eq {a b : A}
    {X₂ Y₂ P P' X₁ W W' Z : C} (e : X₂ ⟶ Y₂) (u : Y₂ ⟶ P⟦b⟧) (t : P ⟶ P') (j : P' ≅ X₁)
    (v' : P' ⟶ W'⟦a⟧) (s : W' ⟶ Z) (v : P ⟶ W⟦a⟧) (β : W ⟶ W') (w : t ≫ v' = v ≫ β⟦a⟧') :
    (e ≫ u ≫ (t ≫ j.hom)⟦b⟧') ≫ (j.inv ≫ v' ≫ s⟦a⟧')⟦b⟧' =
      e ≫ (u ≫ v⟦b⟧') ≫ (β ≫ s)⟦a⟧'⟦b⟧' := by
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc, reassoc_of% w]

/-- A square of coefficients under a functor, followed by a morphism. -/
private theorem map_comp_map_comp_eq {D : Type*} [Category D] (F : D ⥤ C) {P Q P₁ P₂ W : D} {Z : C}
    {p : P ⟶ Q} {q : Q ⟶ W} {r : P ⟶ P₁} {s : P₁ ⟶ P₂} {t : P₂ ⟶ W} (j : F.obj W ⟶ Z)
    (w : p ≫ q = r ≫ s ≫ t) :
    F.map p ≫ F.map q ≫ j = F.map r ≫ F.map s ≫ F.map t ≫ j := by
  simp only [← F.map_comp_assoc, w]

end Category

namespace IsAdaptedPseudoGradient

section Transfer

universe u v

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {M'' : Type u} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M'']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {f₂ : M'' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {X₂ : (x : M'') → TangentSpace 𝓘(ℝ, E'') x}
  {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) {φ : C(M, M')} {ψ : C(M', M'')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hf₂ : IsMorse 𝓘(ℝ, E'') f₂)
  {c₀ c₁ c₂ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E'') f₂), c₂ i ≠ f₂ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E'') f₂, Ioo (f₂ y) (f₂ x) ⊆ closure (range c₂))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {Y₂ : Type v} [TopologicalSpace Y₂] {θ₂ : C(M'', Y₂)} {z₀ : Y₂}
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, θ₂ x = z₀)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθψ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ₂ (ψ x) = z₀)
  (hθψφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₂ (ψ.comp φ x) = z₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (g' : C(Y, Y₂)) (hg' : g' y₀ = z₀)
  (H : (g.comp θ₀).Homotopy (θ.comp φ)) (H' : (g'.comp θ).Homotopy (θ₂.comp ψ))
  (H'' : ((g'.comp g).comp θ₀).Homotopy (θ₂.comp (ψ.comp φ)))
  {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E'') f₂)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
  [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {S₂ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦
    (manifoldMorseIndex 𝓘(ℝ, E'') f₂ x : ℤ)) (hX₂.morseBrokenTrajectorySpaceComp hc₂) R}
  (Tm₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (Tm₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E') f₁) (z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₁.morseContinuationSpaceSourceComp ψ hX₂ hf₂ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₁.morseContinuationSpaceTargetComp ψ hX₂ hf₂ hc₂ x y z) S₁ S₂)
  (T'' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₀.morseContinuationSpaceSourceComp (ψ.comp φ) hX₂ hf₂ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₀.morseContinuationSpaceTargetComp (ψ.comp φ) hX₂ hf₂ hc₂ x y z) S₀ S₂)
  {L₀ N N'' : RankOneLocalSystem Y₀ x₀ R} {L₁ N' : RankOneLocalSystem Y y₀ R}
  {L₂ : RankOneLocalSystem Y₂ z₀ R} (hN : N * L₀ = RankOneLocalSystem.pullback g hg L₁)
  (hN' : N' * L₁ = RankOneLocalSystem.pullback g' hg' L₂)
  (hN'' : N'' = N * RankOneLocalSystem.pullback g hg N')

/-- **The composition law of twisted Umkehr maps, from the untwisted one.** Let `N ⊗ L₀ = g^* L₁`,
`N' ⊗ L₁ = g'^* L₂` and `N'' = N ⊗ g^* N'`, so that `N'' ⊗ L₀ = (g' ∘ g)^* L₂`. A chain homotopy `h`
from the Umkehr map `(ψ ∘ φ)_!` to `φ_! ∘ ψ_!` with coefficients in `𝓕 ⊗ L₂` gives one from the
Umkehr map `(ψ ∘ φ)_!` twisted by `L₀`, `L₂` and `N''` to the composite of the Umkehr map `ψ_!`
twisted by `L₁`, `L₂` and `N'` and the shifted Umkehr map `φ_!` twisted by `L₀`, `L₁` and `N`, with
coefficients in `𝓕` and in `g'^* 𝓕 ⊗ N'`. The two sides are compared through the identification
`(g' ∘ g)^* 𝓕 ⊗ N'' ≅ g^*(g'^* 𝓕 ⊗ N') ⊗ N` of
`TauCeti.RankOneLocalSystem.pullbackCompTensorIso` and that of the shift by `n'' - n` with the shift
by `n' - n` and then by `n'' - n'`. -/
noncomputable def dgMorseComplexTwistedUmkehrHomCompHomotopy (𝓕 : DGLocalSystem Y₂ z₀ R)
    (h : Homotopy
      (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂
          (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' (L₂.tensor.obj 𝓕) ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app
              (L₂.tensor.obj 𝓕)))⟦(Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _)
      (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H'
          Tm₁ T' (L₂.tensor.obj 𝓕) ≫
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T ((DGLocalSystem.pullback R g' hg').obj
            (L₂.tensor.obj 𝓕)))⟦(Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E'⟧')) :
    Homotopy
      (hX₀.dgMorseComplexTwistedUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀
          hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
          (RankOneLocalSystem.mul_eq_pullback_comp g' g hg' hg hN hN' hN'') 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
            ((RankOneLocalSystem.pullbackCompTensorIso g' g hg' hg hN'').hom.app 𝓕))⟦
              (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _)
      (hX₁.dgMorseComplexTwistedUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g'
          hg' H' Tm₁ T' hN' 𝓕 ≫
        (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm₀ T hN (N'.tensor.obj ((DGLocalSystem.pullback R g' hg').obj 𝓕)))⟦
            (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E'⟧') := by
  refine h.compLeftRightOfEq
    ((hX₂.neg hf₂).dgMorseComplexTensorIso hf₂.neg _ _ _
      (hX₂.negMorseTwistingChainSystem hf₂ hc₂ S₂) L₂ 𝓕).inv
    ((((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
          ((DGLocalSystem.pullback R g hg).map
            ((RankOneLocalSystem.tensorPullbackMulIso g' hg' hN').hom.app 𝓕)) ≫
      ((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
          ((RankOneLocalSystem.tensorPullbackMulIso g hg hN).hom.app
            (N'.tensor.obj ((DGLocalSystem.pullback R g' hg').obj 𝓕))) ≫
      ((hX₀.neg hf₀).dgMorseComplexTensorIso hf₀.neg _ _ _
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀ _).hom)⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧'⟦(Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E'⟧') ?_ ?_
  -- The middle objects of the composites agree only up to unfolding the coefficient functors, so
  -- the squares are pasted by lemmas applied as terms.
  · rw [dgMorseComplexTwistedUmkehrHom_def]
    refine comp_shift_comp_shiftFunctorAdd'_eq _ _ _ _ _ _ _ _ ?_
    refine (whisker_eq _ ((hX₀.neg hf₀).dgMorseComplexTensorIso_hom_naturality hf₀.neg _ _ _
      (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀
      ((RankOneLocalSystem.pullbackCompTensorIso g' g hg' hg hN'').hom.app 𝓕)).symm).trans ?_
    exact map_comp_map_comp_eq _ _
      (RankOneLocalSystem.tensorPullbackMulIso_hom_app_comp_map_pullbackCompTensorIso g' g hg' hg
        hN hN' hN'' 𝓕)
  · rw [dgMorseComplexTwistedUmkehrHom_def, dgMorseComplexTwistedUmkehrHom_def]
    exact comp_shift_comp_shift_eq _ _ _ _ _ _ _ _
      (hX₀.dgMorseComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
        g hg H Tm₀ T ((RankOneLocalSystem.tensorPullbackMulIso g' hg' hN').hom.app 𝓕))

end Transfer

namespace IsMorseSmale

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M'']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {f₂ : M'' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {X₂ : (x : M'') → TangentSpace 𝓘(ℝ, E'') x}
  {ι : Type} [Countable ι]
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {φ : C(M, M')} {ψ : C(M', M'')}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hf₂ : IsMorse 𝓘(ℝ, E'') f₂)
  {c₀ c₁ c₂ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E'') f₂), c₂ i ≠ f₂ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E'') f₂, Ioo (f₂ y) (f₂ x) ⊆ closure (range c₂))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {Y₂ : Type} [TopologicalSpace Y₂] {θ₂ : C(M'', Y₂)} {z₀ : Y₂}
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, θ₂ x = z₀)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθψ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ₂ (ψ x) = z₀)
  (hθψφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₂ (ψ.comp φ x) = z₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (g' : C(Y, Y₂)) (hg' : g' y₀ = z₀)
  (H : (g.comp θ₀).Homotopy (θ.comp φ)) (H' : (g'.comp θ).Homotopy (θ₂.comp ψ))
  (H'' : ((g'.comp g).comp θ₀).Homotopy (θ₂.comp (ψ.comp φ)))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E'') f₂)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
  [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)] [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  {S₂ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦
    (manifoldMorseIndex 𝓘(ℝ, E'') f₂ x : ℤ)) (hX₂.morseBrokenTrajectorySpaceComp hc₂) R}
  (Tm₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (Tm₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E') f₁) (z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₁.morseContinuationSpaceSourceComp ψ hX₂ hf₂ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₁.morseContinuationSpaceTargetComp ψ hX₂ hf₂ hc₂ x y z) S₁ S₂)
  (T'' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₀.morseContinuationSpaceSourceComp (ψ.comp φ) hX₂ hf₂ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E'') f₂) ↦
      hX₀.morseContinuationSpaceTargetComp (ψ.comp φ) hX₂ hf₂ hc₂ x y z) S₀ S₂)
  (K : Type) (Γ₀ : CellChainSystem (hX₀.morseLatourCellComp hc₀) S₀)
  (Γ₁ : CellChainSystem (hX₁.morseLatourCellComp hc₁) S₁)
  (Γ₂ : CellChainSystem (hX₂.morseLatourCellComp hc₂) S₂)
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
  (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₁.evaluatedChain (hX₁.morseCellEvaluation h₁ hf₁ hc₁ hdense₁ hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
  (hε₂ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₂ z₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R)
        (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R)
          (pathFromChainAugmentationHom Y₂ z₀ K R ∘
            Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u =
        (loopChainAugmentation Y₂ z₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₂ z₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R)
          (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R)
            (pathFromChainAugmentationHom Y₂ z₀ K R ∘
              Γ₂.evaluatedChain (hX₂.morseCellEvaluation h₂ hf₂ hc₂ hdense₂ hθ₂) K) u' +
          (loopChainAugmentation Y₂ z₀ R).bimoduleDifferential w' = w)
  {L₀ N N'' : RankOneLocalSystem Y₀ x₀ R} {L₁ N' : RankOneLocalSystem Y y₀ R}
  {L₂ : RankOneLocalSystem Y₂ z₀ R} (hN : N * L₀ = RankOneLocalSystem.pullback g hg L₁)
  (hN' : N' * L₁ = RankOneLocalSystem.pullback g' hg' L₂)
  (hN'' : N'' = N * RankOneLocalSystem.pullback g hg N')

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The twisted Umkehr map along a composite is homotopic to the composite of the twisted Umkehr
maps, over any ring.** Let the DG Morse complexes of `f₀`, `f₁` and `f₂` with coefficients in the
loop chains be Brown models, through cell chain systems `Γ₀`, `Γ₁` and `Γ₂` on the Latour cells, and
suppose that for each of the continuation chain systems `T`, `T'` and `T''` along `φ`, `ψ` and
`ψ ∘ φ`, at every critical point `x` of index `0` of the source, the chain of the Latour cell of `x`
has the augmentation `∑ r, ε(T(x, r)) ε(Γ(r))`. Let `N ⊗ L₀ = g^* L₁`, `N' ⊗ L₁ = g'^* L₂` and
`N'' = N ⊗ g^* N'`. Then, up to chain homotopy, the twisted Umkehr map `(ψ ∘ φ)_!` is `ψ_!` followed
by the shifted `φ_!`, through the identifications of coefficients
`(g' ∘ g)^* 𝓕 ⊗ N'' ≅ g^*(g'^* 𝓕 ⊗ N') ⊗ N` and of shifts. -/
theorem nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexTwistedUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀
          hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
          (RankOneLocalSystem.mul_eq_pullback_comp g' g hg' hg hN hN' hN'') 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
            ((RankOneLocalSystem.pullbackCompTensorIso g' g hg' hg hN'').hom.app 𝓕))⟦
              (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _)
      (hX₁.dgMorseComplexTwistedUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g'
          hg' H' Tm₁ T' hN' 𝓕 ≫
        (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm₀ T hN (N'.tensor.obj ((DGLocalSystem.pullback R g' hg').obj 𝓕)))⟦
            (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E'⟧')) :=
  (nonempty_homotopy_dgMorseComplexUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁
      hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀
      Γ₁ Γ₂ hε₀ hε₁ hε₂ hnorm hnorm' hnorm'' (L₂.tensor.obj 𝓕)).map
    (dgMorseComplexTwistedUmkehrHomCompHomotopy hX₀ hX₁ hX₂ h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
      hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' hN hN'
      hN'' 𝓕)

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The composition law of twisted Umkehr maps, over any ring.** Under the hypotheses of
`nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augment_eq`, in every degree of DG Morse
homology the twisted Umkehr maps satisfy `(ψ ∘ φ)_! = φ_! ∘ ψ_!`, through the identifications of
coefficients `(g' ∘ g)^* 𝓕 ⊗ N'' ≅ g^*(g'^* 𝓕 ⊗ N') ⊗ N` and of shifts. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_comp_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain r 0))
    (hnorm' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T'.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (hnorm'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T''.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ₂.chain r 0))
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexTwistedUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀
        hdense₂ hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
        (RankOneLocalSystem.mul_eq_pullback_comp g' g hg' hg hN hN' hN'') 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
          ((RankOneLocalSystem.pullbackCompTensorIso g' g hg' hg hN'').hom.app 𝓕))⟦
            (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E⟧' ≫
      (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _) k =
    homologyMap (hX₁.dgMorseComplexTwistedUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ
        hθψ hθ₂ g' hg' H' Tm₁ T' hN' 𝓕 ≫
      (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm₀ T hN (N'.tensor.obj ((DGLocalSystem.pullback R g' hg').obj 𝓕)))⟦
          (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E'⟧') k :=
  (nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁
    hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀
    Γ₁ Γ₂ hε₀ hε₁ hε₂ hN hN' hN'' hnorm hnorm' hnorm'' 𝓕).some.homologyMap_eq k

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The twisted Umkehr map along a composite is homotopic to the composite of the twisted Umkehr
maps, for continuation chain systems signed at the minima, over any ring.** Let the DG Morse
complexes of `f₀`, `f₁` and `f₂` with coefficients in the loop chains be Brown models, through cell
chain systems whose chains at the critical points of index `0` have the augmentation signs of the
orientations `𝔬₀`, `𝔬₁` and `𝔬₂` of the unstable manifolds as augmentations. Let the `0`-chains of
the continuation chain systems along the Morse–Smale maps `φ`, `ψ` and `ψ ∘ φ` from the critical
points of index `0` give every configuration the product of the augmentation signs of its ends. Then
the conclusion of `nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augment_eq` holds: up to
chain homotopy, `(ψ ∘ φ)_! = φ_! ∘ ψ_!` for the twisted Umkehr maps. None of the manifolds is
assumed orientable. -/
theorem nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augmentationSign
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hT' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E'') f₂) (v : hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T'.chain x y 0) v =
          (𝔬₁.augmentationSign x * 𝔬₂.augmentationSign y : ℤ))
    (hT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E'') f₂)
        (v : hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T''.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₂.augmentationSign y : ℤ))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (hΓ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₂.chain x 0) = (𝔬₂.augmentationSign x : R))
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexTwistedUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀
          hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
          (RankOneLocalSystem.mul_eq_pullback_comp g' g hg' hg hN hN' hN'') 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
            ((RankOneLocalSystem.pullbackCompTensorIso g' g hg' hg hN'').hom.app 𝓕))⟦
              (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _)
      (hX₁.dgMorseComplexTwistedUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g'
          hg' H' Tm₁ T' hN' 𝓕 ≫
        (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm₀ T hN (N'.tensor.obj ((DGLocalSystem.pullback R g' hg').obj 𝓕)))⟦
            (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E'⟧')) :=
  nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augment_eq h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀
    hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K
    Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ hN hN' hN''
    (fun _ hx ↦ hφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₁ hf₀ T 𝔬₀ 𝔬₁ hT Γ₀ Γ₁
      hΓ₀ hΓ₁ hx)
    (fun _ hx ↦ hψ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₁ h₂ hf₁ T' 𝔬₁ 𝔬₂ hT' Γ₁ Γ₂
      hΓ₁ hΓ₂ hx)
    (fun _ hx ↦ hψφ.augment_chain_eq_sum_augment_mul_of_augmentationSign h₀ h₂ hf₀ T'' 𝔬₀ 𝔬₂ hT''
      Γ₀ Γ₂ hΓ₀ hΓ₂ hx) 𝓕

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The composition law of twisted Umkehr maps, for continuation chain systems signed at the
minima, over any ring.** Let the DG Morse complexes of `f₀`, `f₁` and `f₂` with coefficients in the
loop chains be Brown models, through cell chain systems whose chains at the critical points of index
`0` have the augmentation signs of the orientations `𝔬₀`, `𝔬₁` and `𝔬₂` of the unstable manifolds as
augmentations. Let the `0`-chains of the continuation chain systems along the Morse–Smale maps `φ`,
`ψ` and `ψ ∘ φ` from the critical points of index `0` give every configuration the product of the
augmentation signs of its ends. Then `(ψ ∘ φ)_! = φ_! ∘ ψ_!` for the twisted Umkehr maps, in every
degree of DG Morse homology. The orientations are of the unstable manifolds, which are contractible,
so none of the manifolds is assumed orientable. For `L₀ = o_M`, `L₁ = o_{M'}` and
`L₂ = o_{M''}` over `ℤ` this is the integral composition law of
`dgMorseComplexOrientationUmkehrHom`, between maps
`H(M''; 𝓕) → H(M; g^*(g'^* 𝓕 ⊗ (o_{M'} ⊗ g'^* o_{M''})) ⊗ (o_M ⊗ g^* o_{M'}))` up to shifts, with
`hN''` given by `TauCeti.RankOneLocalSystem.orientation_mul_pullback_comp`. -/
theorem homologyMap_dgMorseComplexTwistedUmkehrHom_comp_of_augmentationSign
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E') f₁) (v : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₁.augmentationSign y : ℤ))
    (hT' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E'') f₂) (v : hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T'.chain x y 0) v =
          (𝔬₁.augmentationSign x * 𝔬₂.augmentationSign y : ℤ))
    (hT'' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      ∀ (y : criticalPoints 𝓘(ℝ, E'') f₂)
        (v : hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y),
        NormalizedCubicalChain.zeroEquiv _ R (T''.chain x y 0) v =
          (𝔬₀.augmentationSign x * 𝔬₂.augmentationSign y : ℤ))
    (hΓ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) = (𝔬₀.augmentationSign x : R))
    (hΓ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₁.chain x 0) = (𝔬₁.augmentationSign x : R))
    (hΓ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₂.chain x 0) = (𝔬₂.augmentationSign x : R))
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexTwistedUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀
        hdense₂ hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T''
        (RankOneLocalSystem.mul_eq_pullback_comp g' g hg' hg hN hN' hN'') 𝓕 ≫
      (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀ hc₀ L₀ S₀)).map
          ((RankOneLocalSystem.pullbackCompTensorIso g' g hg' hg hN'').hom.app 𝓕))⟦
            (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E⟧' ≫
      (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
        ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E) (by abel)).hom.app _) k =
    homologyMap (hX₁.dgMorseComplexTwistedUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ
        hθψ hθ₂ g' hg' H' Tm₁ T' hN' 𝓕 ≫
      (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm₀ T hN (N'.tensor.obj ((DGLocalSystem.pullback R g' hg').obj 𝓕)))⟦
          (Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E'⟧') k :=
  (nonempty_homotopy_dgMorseComplexTwistedUmkehrHom_comp_of_augmentationSign h₀ h₁ h₂ hf₀ hf₁ hf₂
    hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T'
    T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ hN hN' hN'' 𝔬₀ 𝔬₁ 𝔬₂ hφ hψ hψφ hT hT' hT'' hΓ₀ hΓ₁ hΓ₂
    𝓕).some.homologyMap_eq k

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
