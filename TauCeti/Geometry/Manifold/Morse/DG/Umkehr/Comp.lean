/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.TwistedPullback
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap.TotalSpace
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# The composition law of DG Morse cochain pullbacks and Umkehr maps

Let `φ : M → M'` and `ψ : M' → M''` be Morse–Smale maps between compact boundaryless manifolds
carrying Morse functions `f₀`, `f₁`, `f₂` with Morse–Smale adapted pseudo-gradients, whose
trajectories are evaluated into the Moore loops of `(Y₀, x₀)`, `(Y, y₀)` and `(Y₂, z₀)`, and let
`g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)` be based maps. Continuation chain systems
along `φ`, `ψ` and `ψ ∘ φ` give the cochain pullbacks of DG Morse cochain complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`) and, conjugating by the chain-level
Poincaré duality, the Umkehr maps of DG Morse complexes
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) of Barraud, Damian, Humilière and
Oancea. This file proves their composition law, `(ψ ∘ φ)^* = φ^* ∘ ψ^*` and
`(ψ ∘ φ)_! = φ_! ∘ ψ_!`, read through the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackComp`, up to chain homotopy and in (co)homology. Together with the
identity law `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_dgMorseComplexUmkehrHom_id`,
this is the functoriality of the Umkehr maps in DG Morse homology, under the hypotheses below.

The hypotheses are those of the composition law of the DG Morse direct maps
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.homologyMap_dgMorseComplexDirectMap_comp`): the
coefficient ring has `1` as its only unit, as `ZMod 2` does; the continuation chain systems
represent fundamental classes of the continuation spaces; and each DG Morse complex with
coefficients in the loop chains is a Brown model, through a cell chain system on the Latour cells
representing classes fundamental at the minima.

As for the identity law, an equality of direct maps in homology does not suffice: the cochain
pullback is the continuation map of the transpose of the direct cocycle, and transposition acts on
cocycles, not on maps. The direct cocycles of `φ`, `ψ` and `ψ ∘ φ` lift `g`, `g'` and `g' ∘ g`
between the Morse Brown models, so the lift of `g' ∘ g` is joined to the composite of the other two
by a parametrized cocycle
(`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq`), which on the
finitely many critical points is a parametrized cocycle of finite cocycles. Transposition reverses
composition (`TauCeti.ContinuationCocycle.transpose_comp`), so its transpose, carried back by the
reversal of loops, joins the cochain direct cocycle of `ψ ∘ φ` to the composite of those of `ψ` and
of `φ`, the latter pushed forward along `C_*(Ωg')`. Its homotopy joins `(ψ ∘ φ)^*` to `φ^* ∘ ψ^*`
once the continuation maps of the composite are split
(`TauCeti.ContinuationCocycle.continuationHom_comp`) and the pulled-back coefficients are compared
(`TauCeti.ContinuationCocycle.continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv`
and its form for the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕`, in
`TauCeti.AlgebraicTopology.DGLocalSystem.TwistedPullback`). Conjugating by the chain-level Poincaré
dualities, whose naturality in the coefficients moves the identification of coefficients past the
duality of `M`, gives the Umkehr maps.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `nonempty_homotopy_dgMorseCochainPullbackHom_comp`, `homologyMap_dgMorseCochainPullbackHom_comp`:
  the cochain pullback along a composite is the composite of the cochain pullbacks, up to chain
  homotopy and in cohomology.
* `nonempty_homotopy_dgMorseComplexUmkehrHom_comp`, `homologyMap_dgMorseComplexUmkehrHom_comp`: the
  Umkehr map along a composite is the composite of the Umkehr maps, up to chain homotopy and in
  homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 7, 9 and 10.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### Brown models given up to an equation of cocycles -/

section BrownModel

variable {Y₀ Y Y₂ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y] [TopologicalSpace Y₂]
  {x₀ : Y₀} {y₀ : Y} {z₀ : Y₂} {K R : Type} [CommRing R] {P Q W : Type} {ind : P → ℤ}
  {indQ : Q → ℤ} {indW : W → ℤ}

/-- Continuation cocycles between Brown models which lift `g`, `g'` and `g' ∘ g`, in the sense that
they preserve the augmentations of the generators of index zero, give a parametrized cocycle from
the lift of `g' ∘ g` to a continuation cocycle with the rows of the composite of the lifts. The
cocycles of the Brown models are given up to equations `𝓜ᵢ.cocycle = mᵢ`. -/
private theorem exists_rowFiniteParametrizedCocycle_comp_of_cocycle_eq
    (𝓜₀ : BrownModel Y₀ x₀ K R P ind) (𝓜₁ : BrownModel Y y₀ K R Q indQ)
    (𝓜₂ : BrownModel Y₂ z₀ K R W indW)
    {m₀ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y₀ x₀ R)
      (cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R) P ind}
    {m₁ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) Q indQ}
    {m₂ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra Y₂ z₀ R)
      (cubicalChainGrading (MooreLoopSpace Y₂ z₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y₂ z₀) R) W indW}
    (hm₀ : 𝓜₀.cocycle = m₀) (hm₁ : 𝓜₁.cocycle = m₁) (hm₂ : 𝓜₂.cocycle = m₂)
    {g : C(Y₀, Y)} {hg : g x₀ = y₀} {g' : C(Y, Y₂)} {hg' : g' y₀ = z₀}
    (ν : RowFiniteContinuationCocycle (m₀.map (loopChainMap R g hg)) m₁)
    (ν' : RowFiniteContinuationCocycle (m₁.map (loopChainMap R g' hg')) m₂)
    (ν'' : RowFiniteContinuationCocycle
      (m₀.map (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']))) m₂)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (𝓜₀.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y y₀ R) 𝓜₁.comparison (ν.ν x)))
    (hε' : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (𝓜₁.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom Y₂ z₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R) 𝓜₂.comparison (ν'.ν y)))
    (hε'' : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (𝓜₀.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom Y₂ z₀) K R
          (Finsupp.linearCombination (loopChainAlgebra Y₂ z₀ R) 𝓜₂.comparison (ν''.ν x))) :
    ∃ μ : RowFiniteContinuationCocycle
        (m₀.map (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']))) m₂,
      μ.ν = ((ν.map (loopChainMap R g' hg')).comp ν' (loopChain_isDGAlgebra Y₂ z₀ R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν'' μ) := by
  subst hm₀ hm₁ hm₂
  exact 𝓜₀.exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq 𝓜₁ 𝓜₂ ν ν' ν'' hε hε' hε''

end BrownModel

section Shift

/-- **Conjugating a homotopy by isomorphisms into shifted complexes.** Let `Dᵢ : Nᵢ ≅ Cᵢ⟦dᵢ⟧` be
isomorphisms, `P : C₂ → C₀` and `c : C₀ → C₀'` with a homotopy from `P ≫ c` to `Pψ ≫ Pφ` through
`C₁`, and `n : N₀ → N₀'` matching `c` under `D₀` and `D₀'`. Then the conjugate
`D₀⁻¹ ∘ P ∘ D₂` followed by `n` is homotopic to the composite of the conjugates `D₁⁻¹ ∘ Pψ ∘ D₂` and
`D₀'⁻¹ ∘ Pφ ∘ D₁`, all read through the identifications `X⟦a⟧⟦b⟧ ≅ X⟦a + b⟧` of the shifts. This is
the form in which the Umkehr maps are conjugates of the cochain pullbacks by Poincaré duality. -/
private theorem nonempty_homotopy_comp_shiftFunctorAdd'_inv_app {V : Type*} [Category V]
    [Preadditive V] (d₀ d₁ d₂ : ℤ)
    {N₂ N₁ N₀ N₀' C₂ C₁ C₀ C₀' : CochainComplex V ℤ}
    (D₂ : N₂ ≅ C₂⟦d₂⟧) (D₁ : N₁ ≅ C₁⟦d₁⟧) (D₀ : N₀ ≅ C₀⟦d₀⟧) (D₀' : N₀' ≅ C₀'⟦d₀⟧)
    (P : C₂ ⟶ C₀) (c : C₀ ⟶ C₀') (Pψ : C₂ ⟶ C₁) (Pφ : C₁ ⟶ C₀') (n : N₀ ⟶ N₀')
    (hn : n ≫ D₀'.hom = D₀.hom ≫ c⟦d₀⟧') (hP : Homotopy (P ≫ c) (Pψ ≫ Pφ)) :
    Nonempty (Homotopy
      ((D₂.hom ≫ P⟦d₂⟧' ≫ (shiftFunctorAdd' (CochainComplex V ℤ) d₀ (d₂ - d₀) d₂
          (add_sub_cancel _ _)).hom.app C₀ ≫ D₀.inv⟦d₂ - d₀⟧') ≫ n⟦d₂ - d₀⟧')
      ((D₂.hom ≫ Pψ⟦d₂⟧' ≫ (shiftFunctorAdd' (CochainComplex V ℤ) d₁ (d₂ - d₁) d₂
          (add_sub_cancel _ _)).hom.app C₁ ≫ D₁.inv⟦d₂ - d₁⟧') ≫
        (D₁.hom ≫ Pφ⟦d₁⟧' ≫ (shiftFunctorAdd' (CochainComplex V ℤ) d₀ (d₁ - d₀) d₁
          (add_sub_cancel _ _)).hom.app C₀' ≫ D₀'.inv⟦d₁ - d₀⟧')⟦d₂ - d₁⟧' ≫
        (shiftFunctorAdd' (CochainComplex V ℤ) (d₁ - d₀) (d₂ - d₁) (d₂ - d₀)
          (sub_add_sub_cancel' _ _ _)).inv.app N₀')) := by
  have hn' : D₀.inv ≫ n = c⟦d₀⟧' ≫ D₀'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have eL : (D₂.hom ≫ P⟦d₂⟧' ≫ (shiftFunctorAdd' (CochainComplex V ℤ) d₀ (d₂ - d₀) d₂
          (add_sub_cancel _ _)).hom.app C₀ ≫ D₀.inv⟦d₂ - d₀⟧') ≫ n⟦d₂ - d₀⟧' =
      D₂.hom ≫ (P ≫ c)⟦d₂⟧' ≫ (shiftFunctorAdd' (CochainComplex V ℤ) d₀ (d₂ - d₀) d₂
          (add_sub_cancel _ _)).hom.app C₀' ≫ D₀'.inv⟦d₂ - d₀⟧' := by
    have hnat := (shiftFunctorAdd' (CochainComplex V ℤ) d₀ (d₂ - d₀) d₂
      (add_sub_cancel _ _)).hom.naturality c
    simp only [Functor.comp_map] at hnat
    rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, hn', Functor.map_comp,
      ← reassoc_of% hnat, Functor.map_comp, Category.assoc]
  have eR : (D₂.hom ≫ Pψ⟦d₂⟧' ≫ (shiftFunctorAdd' (CochainComplex V ℤ) d₁ (d₂ - d₁) d₂
          (add_sub_cancel _ _)).hom.app C₁ ≫ D₁.inv⟦d₂ - d₁⟧') ≫
        (D₁.hom ≫ Pφ⟦d₁⟧' ≫ (shiftFunctorAdd' (CochainComplex V ℤ) d₀ (d₁ - d₀) d₁
          (add_sub_cancel _ _)).hom.app C₀' ≫ D₀'.inv⟦d₁ - d₀⟧')⟦d₂ - d₁⟧' ≫
        (shiftFunctorAdd' (CochainComplex V ℤ) (d₁ - d₀) (d₂ - d₁) (d₂ - d₀)
          (sub_add_sub_cancel' _ _ _)).inv.app N₀' =
      D₂.hom ≫ (Pψ ≫ Pφ)⟦d₂⟧' ≫ (shiftFunctorAdd' (CochainComplex V ℤ) d₀ (d₂ - d₀) d₂
          (add_sub_cancel _ _)).hom.app C₀' ≫ D₀'.inv⟦d₂ - d₀⟧' := by
    have hnat₁ := (shiftFunctorAdd' (CochainComplex V ℤ) d₁ (d₂ - d₁) d₂
      (add_sub_cancel _ _)).hom.naturality Pφ
    have hnat₂ := (shiftFunctorAdd' (CochainComplex V ℤ) (d₁ - d₀) (d₂ - d₁) (d₂ - d₀)
      (sub_add_sub_cancel' _ _ _)).inv.naturality D₀'.inv
    simp only [Functor.comp_map] at hnat₁ hnat₂
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (shiftFunctor (CochainComplex V ℤ) (d₂ - d₁)) D₁.inv D₁.hom,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, ← reassoc_of% hnat₁, hnat₂,
      reassoc_of% (shiftFunctorAdd'_assoc_hom_app d₀ (d₁ - d₀) (d₂ - d₁) d₁ (d₂ - d₀) d₂
        (add_sub_cancel _ _) (sub_add_sub_cancel' _ _ _) (by abel) C₀'),
      Iso.hom_inv_id_app_assoc]
  exact ⟨(Homotopy.ofEq eL).trans ((((hP.shift d₂).compRight _).compLeft _).trans
    (Homotopy.ofEq eR.symm))⟩

end Shift

namespace IsMorseSmale

section Comp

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
  {μT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat}
  {μT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y)).cubicalChainComplex R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E'') f₂ y).toNat}
  {μT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
    ((TopPair.ofSubset
      (X := TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y)).cubicalChainComplex
        R).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E'') f₂ y).toNat}
  {μ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀,
    ((TopPair.ofSubset (X := TopCat.of (hX₀.morseLatourCell c₀ x))
      (hX₀.morseLatourCellBoundary c₀ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ).toNat}
  {μ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁,
    ((TopPair.ofSubset (X := TopCat.of (hX₁.morseLatourCell c₁ x))
      (hX₁.morseLatourCellBoundary c₁ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ).toNat}
  {μ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂,
    ((TopPair.ofSubset (X := TopCat.of (hX₂.morseLatourCell c₂ x))
      (hX₂.morseLatourCellBoundary c₂ x)).cubicalChainComplex R).homology
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ x : ℤ).toNat}

/-- The composite of the continuation cocycles of the direct maps along `φ`, `g` and along `ψ`,
`g'`, from the Barraud–Cornea cocycle of `S₀` for `(g' ∘ g) ∘ θ₀` to that of `S₂` for `θ₂`: the
first is pushed forward along `C_*(Ωg')`, and the Kronecker continuation cocycles between the
propositionally equal cocycles `C_*(Ωg') ∘ m(g ∘ θ₀) = m(g' ∘ g ∘ θ₀)` and
`C_*(Ωg') ∘ m(θ) = m(g' ∘ θ)` (`map_loopChainMap_barraudCorneaCocycle`) are inserted. -/
private noncomputable def morseDirectCocycleComp :
    ContinuationCocycle
      (hX₀.barraudCorneaCocycle hf₀ hdense₀ (θ := (g'.comp g).comp θ₀)
        (comp_apply_criticalPoints_eq hθ₀ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']))
        hc₀ S₀)
      (hX₂.barraudCorneaCocycle hf₂ hdense₂ hθ₂ hc₂ S₂) :=
  (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y₂ z₀ R).map_one_eq_zero
    (hX₀.map_loopChainMap_barraudCorneaCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg)
      g' hg' hc₀ S₀).symm).comp (loopChain_isDGAlgebra Y₂ z₀ R)
    (((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀
      T).map (loopChainMap R g' hg')).comp (loopChain_isDGAlgebra Y₂ z₀ R)
      ((ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y₂ z₀ R).map_one_eq_zero
        (hX₁.map_loopChainMap_barraudCorneaCocycle hf₁ hdense₁ hθ g' hg' hc₁ S₁)).comp
          (loopChain_isDGAlgebra Y₂ z₀ R)
        (hX₁.morseDirectCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H'
          Tm₁ T')))

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- The direct cocycle of `ψ ∘ φ` is joined by a parametrized cocycle to the composite of the
direct cocycles of `φ` and `ψ`, under the hypotheses of the composition law of direct maps. -/
private theorem nonempty_parametrizedCocycle_morseDirectCocycle_comp [Subsingleton Rˣ]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
        IsFundamentalClassRel (μT' x y))
    (hT'' : T''.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
    (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT'' x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      IsFundamentalClassRel (μ₂ x))
    (hΓ₂ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
      (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂) :
    Nonempty (ParametrizedCocycle
      (hX₀.morseDirectCocycle (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂
        (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'')
      (morseDirectCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂
        hθφ hθψ g hg g' hg' H H' Tm₀ Tm₁ T T')) := by
  obtain ⟨μ, hμ, ⟨η⟩⟩ := exists_rowFiniteParametrizedCocycle_comp_of_cocycle_eq
    (hX₀.morseBrownModel h₀ hf₀ hc₀ hdense₀ hθ₀ K Γ₀ hε₀)
    (hX₁.morseBrownModel h₁ hf₁ hc₁ hdense₁ hθ K Γ₁ hε₁)
    (hX₂.morseBrownModel h₂ hf₂ hc₂ hdense₂ hθ₂ K Γ₂ hε₂)
    (morseBrownModel_cocycle ..) (morseBrownModel_cocycle ..) (morseBrownModel_cocycle ..)
    (hX₀.rowFiniteMorseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm₀ T)
    (hX₁.rowFiniteMorseDirectCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg'
      H' Tm₁ T')
    (hX₀.rowFiniteMorseDirectCocycle (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ
      hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'')
    (hφ.augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm₀ T K Γ₀ Γ₁ hε₀ hε₁ hT hμT hμ₀ hΓ₀ hμ₁ hΓ₁)
    (hψ.augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle h₁ h₂ hf₁ hf₂ hc₁
      hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H' Tm₁ T' K Γ₁ Γ₂ hε₁ hε₂ hT' hμT' hμ₁ hΓ₁ hμ₂ hΓ₂)
    (hψφ.augmentation_morseBrownModel_comparison_eq_rowFiniteMorseDirectCocycle h₀ h₂ hf₀ hf₂ hc₀
      hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H''
      Tm₀ T'' K Γ₀ Γ₂ hε₀ hε₂ hT'' hμT'' hμ₀ hΓ₀ hμ₂ hΓ₂)
  refine ⟨ParametrizedCocycle.ofRowFinite η (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_)⟩
  · rw [RowFiniteTwistingCocycle.map_m, Finsupp.mapRange_apply, TwistingCocycle.toRowFinite_m,
      ← TwistingCocycle.map_m, hX₀.map_loopChainMap_barraudCorneaCocycle]
  · simp
  · exact rowFiniteMorseDirectCocycle_ν ..
  · rw [hμ]
    rw [RowFiniteContinuationCocycle.comp_ν, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    -- The matrices of the Kronecker cocycles are read as matrices, not through `Matrix.of`.
    have hof {m n α : Type} (A : Matrix m n α) : Matrix.of A = A := rfl
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      RowFiniteContinuationCocycle.map_ν_apply, rowFiniteMorseDirectCocycle_ν,
      morseDirectCocycleComp, ContinuationCocycle.comp_ν, ContinuationCocycle.ofEq_ν, hof,
      Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ContinuationCocycle.map_ν]


/-- The transpose of a Kronecker continuation cocycle between equal cocycles, carried back by the
reversal of loops, is the identity matrix. -/
private theorem loopChainOpReversal_transpose_ofEq_ν {Z : Type} [TopologicalSpace Z] {w₀ : Z}
    {P : Type} [Fintype P] [DecidableEq P] {ind : P → ℤ}
    {m m' : TwistingCocycle (R := R) (A := loopChainAlgebra Z w₀ R)
      (cubicalChainGrading (MooreLoopSpace Z w₀) R)
      (cubicalChainDifferential (MooreLoopSpace Z w₀) R) P ind} (hm : m = m') :
    (((ContinuationCocycle.ofEq (loopChain_isDGAlgebra Z w₀ R).map_one_eq_zero hm).transpose
      (G := cubicalChainInternalGrading (MooreLoopSpace Z w₀) R)).map
        (loopChainOpReversal Z w₀ R)).ν = (1 : Matrix P P (loopChainAlgebra Z w₀ R)) := by
  funext y x
  rw [ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν, ContinuationCocycle.ofEq_ν,
    map_zsmul_unit, loopChainOpReversal_op, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy, Matrix.one_apply_ne' hxy]

/-- The composite of the cochain continuation cocycles of the direct maps along `ψ`, `g'` and along
`φ`, `g`, from the Barraud–Cornea cochain cocycle of `S₂` for `θ₂` to the image of that of `S₀` for
`θ₀` under `C_*(Ω(g' ∘ g))`: the second is pushed forward along `C_*(Ωg')`, followed by the
Kronecker continuation cocycle between the propositionally equal images of the cochain cocycle of
`S₀` along `C_*(Ωg)` then `C_*(Ωg')` and along `C_*(Ω(g' ∘ g))`. -/
private noncomputable def morseDirectCochainCocycleComp :
    ContinuationCocycle (hX₂.barraudCorneaCochainCocycle hf₂ hdense₂ hθ₂ hc₂ S₂)
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map
        (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']))) :=
  ((hX₁.morseDirectCochainCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H'
      Tm₁ T').comp (loopChain_isDGAlgebra Y₂ z₀ R)
    ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm₀ T).map (loopChainMap R g' hg'))).comp (loopChain_isDGAlgebra Y₂ z₀ R)
    (ContinuationCocycle.ofEq (loopChain_isDGAlgebra Y₂ z₀ R).map_one_eq_zero
      (by rw [TwistingCocycle.map_map, loopChainMap_comp]))

/-- The transpose of the composite of the direct cocycles, carried back by the reversal of loops,
has the entries of the composite of the cochain direct cocycles. -/
private theorem morseDirectCocycleComp_transpose_map_ν :
    (((morseDirectCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂
      hθφ hθψ g hg g' hg' H H' Tm₀ Tm₁ T T').transpose
        (G := cubicalChainInternalGrading (MooreLoopSpace Y₂ z₀) R)).map
          (loopChainOpReversal Y₂ z₀ R)).ν =
      (morseDirectCochainCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ
        hθ₂ hθφ hθψ g hg g' hg' H H' Tm₀ Tm₁ T T').ν := by
  -- The entries of the transposed direct cocycle along `φ`, pushed forward along `C_*(Ωg')`.
  have hφ : ((((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
      H Tm₀ T).map (loopChainMap R g' hg')).transpose
        (G := cubicalChainInternalGrading (MooreLoopSpace Y₂ z₀) R)).map
          (loopChainOpReversal Y₂ z₀ R)).ν =
      ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm₀ T).map (loopChainMap R g' hg')).ν := by
    funext y x
    rw [ContinuationCocycle.map_ν, ContinuationCocycle.map_ν, morseDirectCochainCocycle_ν,
      ContinuationCocycle.transpose_ν, ContinuationCocycle.map_ν, map_zsmul_unit, map_zsmul_unit,
      loopChainOpReversal_op, loopChainReversal_loopChainMap, GradedOpposite.unop_op]
  rw [morseDirectCocycleComp, ContinuationCocycle.transpose_comp,
    ContinuationCocycle.transpose_comp, ContinuationCocycle.transpose_comp,
    ContinuationCocycle.map_comp, ContinuationCocycle.map_comp, ContinuationCocycle.map_comp,
    ContinuationCocycle.comp_ν, ContinuationCocycle.comp_ν, ContinuationCocycle.comp_ν,
    loopChainOpReversal_transpose_ofEq_ν, loopChainOpReversal_transpose_ofEq_ν, hφ,
    morseDirectCochainCocycleComp, ContinuationCocycle.comp_ν, ContinuationCocycle.comp_ν,
    ContinuationCocycle.ofEq_ν]
  -- The matrices are read as matrices, not through `Matrix.of`.
  have hof {m n α : Type} (A : Matrix m n α) : Matrix.of A = A := rfl
  simp only [hof, Matrix.mul_one]
  congr 1
  ext z y
  rw [Matrix.of_apply, Matrix.of_apply, ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν,
    map_zsmul_unit,
    loopChainOpReversal_op, morseDirectCochainCocycle_ν]


/-- A parametrized cocycle from the direct cocycle of `ψ ∘ φ` to the composite of the direct
cocycles, transposed and carried back by the reversal of loops: a parametrized cocycle from the
cochain direct cocycle of `ψ ∘ φ` to the composite of the cochain direct cocycles. -/
private noncomputable def morseDirectCochainParametrizedCocycleComp
    (η : ParametrizedCocycle
      (hX₀.morseDirectCocycle (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂
        (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'')
      (morseDirectCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂
        hθφ hθψ g hg g' hg' H H' Tm₀ Tm₁ T T')) :
    ParametrizedCocycle
      (hX₀.morseDirectCochainCocycle (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ
        hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'')
      (morseDirectCochainCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ
        hθ₂ hθφ hθψ g hg g' hg' H H' Tm₀ Tm₁ T T') :=
  let η' := (η.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y₂ z₀) R)).map
    (loopChainOpReversal Y₂ z₀ R)
  { h := η'.h
    mem_graded := η'.mem_graded
    parametrized := fun z x ↦ by
      have h' := η'.parametrized z x
      rw [congrFun₂ (morseDirectCocycleComp_transpose_map_ν h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
        hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ g hg g' hg' H H' Tm₀ Tm₁ T T') z x] at h'
      -- The entries of both cocycles are read through the transposed Barraud–Cornea cocycles; the
      -- cochain cocycles occur in the types of the continuation cocycles, which `rw` cannot
      -- rewrite, so the entries are rewritten by `simp only`.
      simp only [ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν, TwistingCocycle.map_m,
        TwistingCocycle.transpose_m, map_neg, map_zsmul_unit, loopChainOpReversal_op] at h'
      simp only [map_loopChainMap_barraudCorneaCochainCocycle, barraudCorneaCochainCocycle_m,
        morseDirectCochainCocycle_ν]
      exact h' }

open ContinuationCocycle in
include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse cochain pullback along a composite is homotopic to the composite of the cochain
pullbacks.** Over a coefficient ring whose only unit is `1`, such as `ZMod 2`, let the DG Morse
complexes of `f₀`, `f₁` and `f₂` with coefficients in the loop chains be Brown models, through cell
chain systems on the Latour cells which represent classes fundamental at the minima, and let the
continuation chain systems `T`, `T'` and `T''` along the Morse–Smale maps `φ`, `ψ` and `ψ ∘ φ`
represent fundamental classes of the continuation spaces. Then, for based maps
`g : (Y₀, x₀) → (Y, y₀)` and `g' : (Y, y₀) → (Y₂, z₀)` and any homotopies comparing the collapse
maps, the cochain pullback `(ψ ∘ φ)^* : C^*(M''; 𝓕) → C^*(M; (g' ∘ g)^* 𝓕)` along `ψ ∘ φ` and
`g' ∘ g`, followed by the morphism induced by the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackComp`, is chain homotopic to the cochain pullback `ψ^*` along `ψ`
and `g'` followed by the cochain pullback `φ^*` along `φ` and `g` with coefficients in
`g'^* 𝓕`. -/
theorem nonempty_homotopy_dgMorseCochainPullbackHom_comp [Subsingleton Rˣ]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
        IsFundamentalClassRel (μT' x y))
    (hT'' : T''.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
    (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT'' x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      IsFundamentalClassRel (μ₂ x))
    (hΓ₂ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
      (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂)
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseCochainPullbackHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ
          hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
        (hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
          ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))
      (hX₁.dgMorseCochainPullbackHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg'
          H' Tm₁ T' 𝓕 ≫
        hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕))) := by
  obtain ⟨η⟩ := nonempty_parametrizedCocycle_morseDirectCocycle_comp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁
    hc₂ hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀
    Γ₁ Γ₂ hε₀ hε₁ hε₂ hφ hψ hψφ hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂
  rw [dgMorseCochainPullbackHom_def, dgMorseCochainPullbackHom_def, dgMorseCochainPullbackHom_def,
    dgMorseCochainComplexFunctor_map]
  refine ⟨(Homotopy.ofEq (Category.assoc _ _ _)).trans
    ((((morseDirectCochainParametrizedCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀
    hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' η).homotopy
      𝓕.isDGRightModule).compRight _).symm.trans (Homotopy.ofEq ?_))⟩
  -- The objects of the goal are stated through `dgMorseCochainComplex`, those of the lemmas through
  -- the twisted complexes it unfolds to, so `rw` cannot rewrite in the goal, and the equation is
  -- proved for the twisted complexes first.
  have key : (morseDirectCochainCocycleComp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁
      hdense₂ hθ₀ hθ hθ₂ hθφ hθψ g hg g' hg' H H' Tm₀ Tm₁ T T').continuationHom
        𝓕.isDGRightModule ≫
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
        S₀).twistedCochainComplexRestrictScalarsObjIso
          (loopChainMap R (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg'])) 𝓕).inv ≫
      (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twistedCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕) =
      ((hX₁.morseDirectCochainCocycle ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg'
          H' Tm₁ T').continuationHom 𝓕.isDGRightModule ≫
        ((hX₁.barraudCorneaCochainCocycle hf₁ hdense₁ hθ hc₁
          S₁).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g' hg') 𝓕).inv) ≫
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T).continuationHom ((DGLocalSystem.pullback R g' hg').obj 𝓕).isDGRightModule ≫
        ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
          S₀).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg)
            ((DGLocalSystem.pullback R g' hg').obj 𝓕)).inv := by
    rw [morseDirectCochainCocycleComp, ContinuationCocycle.continuationHom_comp,
      ContinuationCocycle.continuationHom_comp, Category.assoc, Category.assoc,
      continuationHom_ofEq_comp_twistedCochainComplexRestrictScalarsObjIso_inv_pullbackComp,
      ContinuationCocycle.continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv_assoc,
      Category.assoc]
  exact key

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse cochain pullback along a composite is the composite of the cochain pullbacks, in
cohomology.** Under the hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_comp`, in every
degree of DG Morse cohomology, the cochain pullback along `ψ ∘ φ` and `g' ∘ g`, followed by the map
induced by the identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of
`TauCeti.DGLocalSystem.pullbackComp`, is the cochain pullback along `ψ` and `g'` followed by the
cochain pullback along `φ` and `g` with coefficients in `g'^* 𝓕`. -/
theorem homologyMap_dgMorseCochainPullbackHom_comp [Subsingleton Rˣ]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
        IsFundamentalClassRel (μT' x y))
    (hT'' : T''.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
    (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT'' x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      IsFundamentalClassRel (μ₂ x))
    (hΓ₂ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
      (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂)
    (𝓕 : DGLocalSystem Y₂ z₀ R) (n : ℤ) :
    homologyMap (hX₀.dgMorseCochainPullbackHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
        hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕) n ≫
      homologyMap ((hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕)) n =
    homologyMap (hX₁.dgMorseCochainPullbackHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ
        hθ₂ g' hg' H' Tm₁ T' 𝓕) n ≫
      homologyMap (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕)) n := by
  obtain ⟨h⟩ := nonempty_homotopy_dgMorseCochainPullbackHom_comp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
    hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁
    Γ₂ hε₀ hε₁ hε₂ hφ hψ hψφ hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂ 𝓕
  -- As in `nonempty_homotopy_dgMorseCochainPullbackHom_comp`, the objects of the two sides are
  -- stated through different but equal complexes, so the equations are pasted as terms.
  exact (homologyMap_comp _ _ n).symm.trans ((h.homologyMap_eq n).trans (homologyMap_comp _ _ n))

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse Umkehr map along a composite is homotopic to the composite of the Umkehr maps.**
Under the hypotheses of `nonempty_homotopy_dgMorseCochainPullbackHom_comp`, for closed manifolds
`M`, `M'` and `M''` of dimensions `n`, `n'` and `n''`, the Umkehr map
`(ψ ∘ φ)_! : C(-f₂; 𝓕) → C(-f₀; (g' ∘ g)^* 𝓕)⟦n'' - n⟧`, followed by the morphism induced by the
identification `(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`, is chain
homotopic to the Umkehr map `ψ_!` followed by the shifted Umkehr map `φ_!` with coefficients in
`g'^* 𝓕`, read through the identification of the iterated shift `⟦n' - n⟧⟦n'' - n'⟧` with the
shift `⟦n'' - n⟧`. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_comp [Subsingleton Rˣ]
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
        IsFundamentalClassRel (μT' x y))
    (hT'' : T''.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
    (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT'' x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      IsFundamentalClassRel (μ₂ x))
    (hΓ₂ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
      (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂)
    (𝓕 : DGLocalSystem Y₂ z₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂ hθ₀ hθψφ hθ₂
          (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
              Module.finrank ℝ E⟧')
      (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ hθ₂ g' hg' H'
          Tm₁ T' 𝓕 ≫
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
            Module.finrank ℝ E'⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E)
          (sub_add_sub_cancel' _ _ _)).inv.app _)) := by
  obtain ⟨hP⟩ := nonempty_homotopy_dgMorseCochainPullbackHom_comp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂
    hdense₀ hdense₁ hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁
    Γ₂ hε₀ hε₁ hε₂ hφ hψ hψφ hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂ 𝓕
  rw [dgMorseComplexUmkehrHom_def, dgMorseComplexUmkehrHom_def, dgMorseComplexUmkehrHom_def]
  exact nonempty_homotopy_comp_shiftFunctorAdd'_inv_app _ _ _ _ _ _ _ _ _ _ _ _
    (hX₀.dgMorsePoincareDualityIso_hom_naturality hf₀ hdense₀ hθ₀ hc₀ S₀
      ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕)) hP

include K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂ in
/-- **The DG Morse Umkehr map along a composite is the composite of the Umkehr maps, in
homology.** Under the hypotheses of `nonempty_homotopy_dgMorseComplexUmkehrHom_comp`, in every
degree of DG Morse homology, `(ψ ∘ φ)_!` followed by the map induced by the identification
`(g' ∘ g)^* 𝓕 ≅ g^* g'^* 𝓕` is `ψ_!` followed by `φ_!`, read through the identification of the
iterated shift with the shift by `dim M'' - dim M`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp [Subsingleton Rˣ]
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))] [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))]
    [Fintype (criticalPoints 𝓘(ℝ, E'') (-f₂))]
    (hφ : IsMorseSmaleMap hX₀ hX₁ φ) (hψ : IsMorseSmaleMap hX₁ hX₂ ψ)
    (hψφ : IsMorseSmaleMap hX₀ hX₂ (ψ.comp φ))
    (hT : T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) μT)
    (hμT : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      (manifoldMorseIndex 𝓘(ℝ, E') f₁ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT x y))
    (hT' : T'.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₁.morseContinuationSpace ψ hX₂ hf₂ c₁ c₂ x y))
      (fun x y ↦ hX₁.morseContinuationSpaceBoundary ψ hX₂ hf₂ c₁ c₂ x y) μT')
    (hμT' : ∀ (x : criticalPoints 𝓘(ℝ, E') f₁) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ x →
        IsFundamentalClassRel (μT' x y))
    (hT'' : T''.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂) ↦
        TopCat.of (hX₀.morseContinuationSpace (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary (ψ.comp φ) hX₂ hf₂ c₀ c₂ x y) μT'')
    (hμT'' : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E'') f₂),
      (manifoldMorseIndex 𝓘(ℝ, E'') f₂ y : ℤ) ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ x →
        IsFundamentalClassRel (μT'' x y))
    (hμ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 →
      IsFundamentalClassRel (μ₀ x))
    (hΓ₀ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦ TopCat.of (hX₀.morseLatourCell c₀ x))
      (fun x ↦ hX₀.morseLatourCellBoundary c₀ x) Γ₀ μ₀)
    (hμ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, manifoldMorseIndex 𝓘(ℝ, E') f₁ x = 0 →
      IsFundamentalClassRel (μ₁ x))
    (hΓ₁ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦ TopCat.of (hX₁.morseLatourCell c₁ x))
      (fun x ↦ hX₁.morseLatourCellBoundary c₁ x) Γ₁ μ₁)
    (hμ₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, manifoldMorseIndex 𝓘(ℝ, E'') f₂ x = 0 →
      IsFundamentalClassRel (μ₂ x))
    (hΓ₂ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E'') f₂ ↦ TopCat.of (hX₂.morseLatourCell c₂ x))
      (fun x ↦ hX₂.morseLatourCellBoundary c₂ x) Γ₂ μ₂)
    (𝓕 : DGLocalSystem Y₂ z₀ R) (k : ℤ) :
    homologyMap (hX₀.dgMorseComplexUmkehrHom (ψ.comp φ) hX₂ h₀ h₂ hf₀ hf₂ hc₀ hc₂ hdense₀ hdense₂
          hθ₀ hθψφ hθ₂ (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) H'' Tm₀ T'' 𝓕 ≫
        (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).map
            ((DGLocalSystem.pullbackComp R g' g hg' hg).hom.app 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
              Module.finrank ℝ E⟧') k =
      homologyMap (hX₁.dgMorseComplexUmkehrHom ψ hX₂ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hdense₁ hdense₂ hθ hθψ
          hθ₂ g' hg' H' Tm₁ T' 𝓕 ≫
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm₀ T ((DGLocalSystem.pullback R g' hg').obj 𝓕))⟦(Module.finrank ℝ E'' : ℤ) -
            Module.finrank ℝ E'⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat R) ℤ)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E')
          ((Module.finrank ℝ E'' : ℤ) - Module.finrank ℝ E)
          (sub_add_sub_cancel' _ _ _)).inv.app _) k :=
  (nonempty_homotopy_dgMorseComplexUmkehrHom_comp h₀ h₁ h₂ hf₀ hf₁ hf₂ hc₀ hc₁ hc₂ hdense₀ hdense₁
    hdense₂ hθ₀ hθ hθ₂ hθφ hθψ hθψφ g hg g' hg' H H' H'' Tm₀ Tm₁ T T' T'' K Γ₀ Γ₁ Γ₂ hε₀ hε₁ hε₂
    hφ hψ hψφ hT hμT hT' hμT' hT'' hμT'' hμ₀ hΓ₀ hμ₁ hΓ₁ hμ₂ hΓ₂ 𝓕).some.homologyMap_eq k

end Comp

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
