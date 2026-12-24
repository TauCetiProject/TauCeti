/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.BasepointChange.Naturality
public import TauCeti.Geometry.Manifold.Morse.DG.DirectMap
import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.MixedComp
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BasepointChange.Augmentation
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing.Augmentation
import TauCeti.Geometry.Manifold.Morse.DG.Continuation.Augmentation

/-!
# The direct maps of DG Morse homology are natural in the basepoint

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds with Morse–Smale pairs
`(f₀, X₀)` and `(f₁, X₁)`. Let `θ₀ : M → Y₀` and `θ : M' → Y` be collapse maps, sending the critical
points to `x₀` and to `g x₀` for a map `g : Y₀ → Y`, with `g ∘ θ₀` homotopic to `θ ∘ φ`, and such
that `θ (φ x) = g x₀` at every critical point `x` of `f₀` as well. For a DG local system `𝓕` on `Y`
at `g x₀`, the direct map (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`) goes from the
DG Morse complex of `f₀` with coefficients in `g^* 𝓕` to the DG Morse complex of `f₁` with
coefficients in `𝓕`.

Let `θ₀'` and `θ'` be collapse maps onto other points `x₁` and `g x₁`, homotopic to `θ₀` and `θ`,
with `g ∘ θ₀'` homotopic to `θ' ∘ φ` and `θ' (φ x) = g x₁` at every critical point `x` of `f₀`.
The change of basepoint (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexBasepointHom`) compares the
DG Morse complexes for the two choices, with coefficients changed by the chains on the Moore paths.
This file proves that the square

```
H(f₀; g^* 𝓕)  ─────────────────────────────→  H(f₁; 𝓕)
     │                                             │
     ↓                                             ↓
H(f₀; g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} Y)))  ────→  H(f₁; 𝓕 ⊗ C_*(P_{g x₀→g x₁} Y))
```

commutes, where the horizontal maps are the direct maps at the two basepoints, formed with the same
chain system `T` on the continuation spaces along `φ`, the vertical map on the right is the change
of basepoint of `f₁`, and the one on the left is the change of basepoint of `f₀` followed by the
comparison `g^* 𝓕 ⊗ C_*(P_{x₀→x₁} Y₀) → g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} Y))` of the coefficients
(`TauCeti.DGLocalSystem.changeBasepointPullbackHom`).

The statement holds over any commutative ring, when the Barraud–Cornea cocycle of `f₁` at `g x₁` is
the cocycle of a Brown model (`TauCeti.BrownModel`), such as
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. No compatibility is asked of the homotopies, and
the marked homotopies of the twisting chain systems used in the four maps may differ. Both
composites are continuation maps of continuation cocycles through `C_*(P_{g x₀→g x₁} Y)`, and into
the cocycle of a Brown model these are determined, up to homotopy, by the augmentations of their
entries. On both sides these are the augmentations of the `0`-dimensional chains of `T`, which count
the points of the continuation spaces when `T` is given by fundamental chains.

## Main results

* `homologyMap_dgMorseComplexDirectHom_comp_dgMorseComplexBasepointHom`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the direct map commutes with changes of basepoint in homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 7 and 9.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.1.
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

universe u v

section Augmentation

variable {Y : Type u} [TopologicalSpace Y] {a b : Y} {R : Type u} [CommRing R] {Q : Type*}
  [Fintype Q] [DecidableEq Q]

/-- If the augmentations of the path chains `σ z` are the entries of a column of the identity
matrix, the augmentation of `Σ_z u z • σ z` is that of one coefficient. -/
private theorem augmentation_sum_smul (u : Q → loopChainAlgebra Y a R)
    (σ : Q → cubicalChainModule (MoorePathBetween Y a b) (MooreLoopSpace Y b) R) (y : Q)
    (hσ : ∀ z, cubicalChainModuleAugmentation (MoorePathBetween Y a b) (MooreLoopSpace Y b) R
      (σ z) = (1 : Matrix Q Q R) z y) :
    cubicalChainModuleAugmentation (MoorePathBetween Y a b) (MooreLoopSpace Y b) R
      (∑ z, u z • σ z) = loopChainAugmentation Y a R (u y) := by
  simp only [map_sum, cubicalChainModuleAugmentation_smul, hσ]
  simp [Matrix.one_apply, loopChainAugmentation_def]

/-- If the augmentations of the path chains `σ z` are the entries of a row of the identity matrix,
the augmentation of `Σ_z σ z • u z` is that of one coefficient. -/
private theorem augmentation_sum_op_smul (u : Q → loopChainAlgebra Y b R)
    (σ : Q → cubicalChainModule (MoorePathBetween Y a b) (MooreLoopSpace Y b) R) (x : Q)
    (hσ : ∀ z, cubicalChainModuleAugmentation (MoorePathBetween Y a b) (MooreLoopSpace Y b) R
      (σ z) = (1 : Matrix Q Q R) x z) :
    cubicalChainModuleAugmentation (MoorePathBetween Y a b) (MooreLoopSpace Y b) R
      (∑ z, MulOpposite.op (u z) • σ z) = loopChainAugmentation Y b R (u x) := by
  simp only [map_sum, cubicalChainModuleAugmentation_op_smul, hσ]
  simp [Matrix.one_apply, loopChainAugmentation_def]

end Augmentation

/-- If a square `i ≫ b' = b ≫ m ≫ i'` commutes, and `d ≫ e` and `b' ≫ d'` agree in homology, then
so do `(i ≫ d) ≫ e` and `b ≫ m ≫ i' ≫ d'`. -/
private theorem homologyMap_comp_eq_of_square {S : Type u} [Ring S]
    {A A' B C C' D F : CochainComplex (ModuleCat.{v} S) ℤ} {i : A ⟶ A'} {d : A' ⟶ B} {e : B ⟶ F}
    {b : A ⟶ C} {m : C ⟶ C'} {i' : C' ⟶ D} {d' : D ⟶ F} {b' : A' ⟶ D}
    (hsq : i ≫ b' = b ≫ m ≫ i') {n : ℤ}
    (h : homologyMap (d ≫ e) n = homologyMap (b' ≫ d') n) :
    homologyMap (i ≫ d) n ≫ homologyMap e n =
      homologyMap b n ≫ homologyMap m n ≫ homologyMap (i' ≫ d') n := by
  simp only [← homologyMap_comp, Category.assoc]
  rw [homologyMap_comp, h, ← homologyMap_comp, reassoc_of% hsq]

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type u} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ Y : Type u} [TopologicalSpace Y₀] [TopologicalSpace Y] (g : C(Y₀, Y))
  {θ₀ θ₀' : C(M, Y₀)} {x₀ x₁ : Y₀} {θ θ' : C(M', Y)}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  (hθ₀' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀' x = x₁)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = g x₀)
  (hθφ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ' (φ x) = g x₁)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = g x₀)
  (hθ' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ' x = g x₁)
  (H : (g.comp θ₀).Homotopy (θ.comp φ)) (H' : (g.comp θ₀').Homotopy (θ'.comp φ))
  (K₀ : θ₀.Homotopy θ₀') (K : θ.Homotopy θ')
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm Tm' T₀ : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T₁ : S₁.MarkedHomotopy
    (hX₁.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁ hdense₁ hc₁))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The direct map is natural in the basepoint.** Let `(f₀, X₀)` and `(f₁, X₁)` be Morse–Smale
pairs on `M` and `M'`. Let `θ₀, θ₀' : M → Y₀` be collapse maps onto `x₀` and `x₁`, and
`θ, θ' : M' → Y` collapse maps onto `g x₀` and `g x₁`, such that `θ (φ x) = g x₀` and
`θ' (φ x) = g x₁` at every critical point `x` of `f₀`, with homotopies `H` from `g ∘ θ₀` to `θ ∘ φ`,
`H'` from `g ∘ θ₀'` to `θ' ∘ φ`, `K₀` from `θ₀` to `θ₀'` and `K` from `θ` to `θ'`. Suppose that the
Barraud–Cornea cocycle of `f₁` for `θ'` is the cocycle of a Brown model at `g x₁`. For a DG local
system `𝓕` on `Y` at `g x₀`, the direct map at `g x₀` followed by the change of basepoint of `f₁`
is, in homology, the change of basepoint of `f₀` with coefficients in `g^* 𝓕`, followed by the
comparison `g^* 𝓕 ⊗ C_*(P_{x₀→x₁} Y₀) → g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} Y))` of the coefficients and by
the direct map at `g x₁`. The two direct maps are formed with the same continuation chain system
`T`. The homotopies `H`, `H'`, `K₀` and `K` need not be compatible, and the marked homotopies `Tm`,
`Tm'`, `T₀` and `T₁` are arbitrary. -/
theorem homologyMap_dgMorseComplexDirectHom_comp_dgMorseComplexBasepointHom {Z : Type*}
    (𝓜 : BrownModel Y (g x₁) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ' hc₁ S₁).toRowFinite)
    (𝓕 : DGLocalSystem.{max u v} Y (g x₀) R) (n : ℤ) :
    homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g rfl H Tm T 𝓕) n ≫
        homologyMap (hX₁.dgMorseComplexBasepointHom hf₁ hdense₁ hθ hθ' hc₁ K T₁ 𝓕) n =
      homologyMap (hX₀.dgMorseComplexBasepointHom hf₀ hdense₀ hθ₀ hθ₀' hc₀ K₀ T₀
          ((DGLocalSystem.pullback R g rfl).obj 𝓕)) n ≫
        homologyMap ((hX₀.dgMorseComplexFunctor hf₀ hdense₀ hθ₀' hc₀ S₀).map
          (DGLocalSystem.changeBasepointPullbackHom g 𝓕)) n ≫
        homologyMap (hX₀.dgMorseComplexDirectHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀'
          hθφ' hθ' g rfl H' Tm' T
          ((DGLocalSystem.basepointChange R (g x₀) (g x₁)).obj 𝓕)) n := by
  -- The change of basepoint for `g ∘ θ₀`, through the homotopy `g ∘ K₀`.
  let K₀' : (g.comp θ₀).Homotopy (g.comp θ₀') := (ContinuousMap.Homotopy.refl g).comp K₀
  have hK (p) : K₀' p = g (K₀ p) := rfl
  let D := hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g rfl H
    Tm T
  let D' := hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀' hθφ' hθ' g rfl
    H' Tm' T
  let β₁ := hX₁.barraudCorneaBasepointCocycle hf₁ hdense₁ hθ hθ' hc₁ K T₁
  let β₀ := hX₀.barraudCorneaBasepointCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g rfl)
    (comp_apply_criticalPoints_eq hθ₀' g rfl) hc₀ K₀' T₀
  have huniq : homologyMap ((D.compBimodule β₁).continuationHom 𝓕) n =
      homologyMap ((β₀.compContinuation D').continuationHom 𝓕) n :=
    𝓜.homologyMap_continuationHom_eq_of_forall_augmentation_eq h𝓜 _ _ (fun x y _ _ ↦ by
      rw [ContinuationCocycle.compBimodule_ν, BimoduleContinuationCocycle.compContinuation_ν]
      -- The entries lie in `pathChainBimodule`, whose carrier is the module of chains in which the
      -- two lemmas on augmentations are stated, so these are applied as terms.
      refine (augmentation_sum_smul _ _ y fun z ↦
        hX₁.augmentation_barraudCorneaBasepointCocycle_ν hf₁ hdense₁ hθ hθ' hc₁ K T₁ h₁ z y).trans
        (Eq.trans ?_ (augmentation_sum_op_smul _ _ x fun z ↦
          hX₀.augmentation_barraudCorneaBasepointCocycle_ν hf₀ hdense₀ _ _ hc₀ K₀' T₀ h₀ x z).symm)
      rw [loopChainAugmentation_morseDirectCocycle_ν, loopChainAugmentation_morseDirectCocycle_ν,
        loopChainAugmentation_morseContinuationCocycle_ν,
        loopChainAugmentation_morseContinuationCocycle_ν]) 𝓕 n
  have hsq := hX₀.dgMorseComplexPullbackIso_hom_comp_dgMorseComplexBasepointHom hf₀ hdense₀ hθ₀
    hθ₀' hc₀ K₀ T₀ g hK 𝓕
  rw [dgMorseComplexBasepointHom_def] at hsq
  rw [dgMorseComplexDirectHom_eq_comp_continuationHom,
    dgMorseComplexDirectHom_eq_comp_continuationHom, dgMorseComplexBasepointHom_def (hX := hX₁)]
  rw [ContinuationCocycle.continuationHom_compBimodule,
    BimoduleContinuationCocycle.continuationHom_compContinuation] at huniq
  exact homologyMap_comp_eq_of_square hsq huniq

end IsAdaptedPseudoGradient

end TauCeti
