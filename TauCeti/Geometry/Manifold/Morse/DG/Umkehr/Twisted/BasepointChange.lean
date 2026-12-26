/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Orientation.BasepointChange
public import TauCeti.Geometry.Manifold.Morse.DG.BasepointChange.RankOneTwist
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Twisted
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.BasepointChange
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.Geometry.Manifold.Morse.DG.BasepointChange.Naturality

/-!
# The twisted Umkehr maps of DG Morse homology are natural in the basepoint

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, with Morse–Smale pairs `(f₀, X₀)` and `(f₁, X₁)`. Let `θ₀ : M → Y₀` and `θ : M' → Y` be
collapse maps, sending the critical points to `x₀` and to `g x₀` for a map `g : Y₀ → Y`, with
`g ∘ θ₀` homotopic to `θ ∘ φ`, and such that `θ (φ x) = g x₀` at every critical point `x` of `f₀`
as well. Let `L₀` and `N` be rank-one local systems at
`x₀` and `L₁` one at `g x₀`, with `N ⊗ L₀ = g^* L₁`. The Umkehr map twisted by these local systems
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedUmkehrHom`) goes from the DG Morse complex
of `-f₁` with coefficients in `𝓕`, for the chain system twisted by `L₁`, to the DG Morse complex of
`-f₀` with coefficients in `g^* 𝓕 ⊗ N`, for the chain system twisted by `L₀`, shifted by `n' - n`.

Let `θ₀'` and `θ'` be collapse maps onto other points `x₁` and `g x₁`, homotopic to `θ₀` and `θ`,
with `g ∘ θ₀'` homotopic to `θ' ∘ φ` and `θ' (φ x) = g x₁` at every critical point `x` of `f₀`. A
Moore path `δ` from `x₀` to `x₁` moves `L₀` and `N` to local systems `L₀'` and `N'` at `x₁`, and its
image `g ∘ δ` moves `L₁` to `L₁'` at `g x₁` (`TauCeti.RankOneLocalSystem.changeBasepoint`), and
`N' ⊗ L₀' = g^* L₁'`. Write `P₀` for the paths from `x₀` to `x₁` in `Y₀` and `P` for the paths from
`g x₀` to `g x₁` in `Y`. This file proves that the square

```
C(-f₁; 𝓕)               ──→  C(-f₀; g^* 𝓕 ⊗ N)[n' - n]
     │                                   │
     ↓                                   ↓
C(-f₁; 𝓕 ⊗ C_*(P))      ──→  C(-f₀; g^* (𝓕 ⊗ C_*(P)) ⊗ N')[n' - n]
```

commutes up to homotopy. The horizontal maps are the twisted Umkehr maps at the two basepoints, and
the vertical map on the left is the twisted change of basepoint of `-f₁`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTwistedBasepointHom`). The one on the right is the
twisted change of basepoint of `-f₀`, followed by the comparison of the coefficients

`(g^* 𝓕 ⊗ N) ⊗ C_*(P₀) → (g^* 𝓕 ⊗ C_*(P₀)) ⊗ N' → g^* (𝓕 ⊗ C_*(P)) ⊗ N'`,

which scales the paths by the holonomy of `N` relative to `δ` and pushes them forward along `g`.

As for the untwisted maps, the statement holds over any commutative ring, when the Barraud–Cornea
cocycle of `f₁` at `g x₀` is the cocycle of a Brown model (`TauCeti.BrownModel`), and no
compatibility is asked between the four homotopies above. No relation is asked between the path `δ`
and these homotopies either: replacing `δ` by another path does not change the moved local systems
(`TauCeti.RankOneLocalSystem.changeBasepoint_eq`).

The orientation local systems of the manifolds are moved to the orientation local systems at the new
basepoints (`TauCeti.RankOneLocalSystem.changeBasepoint_orientation`). So the Umkehr maps twisted by
the orientation local systems are natural in the basepoint, for manifolds that need not be
orientable.

The twisted Umkehr map is the untwisted one with coefficients in `𝓕 ⊗ L₁`, with the twists moved
between the chain systems and the coefficients. So the square is the untwisted square of
`TauCeti.Geometry.Manifold.Morse.DG.Umkehr.BasepointChange` for `𝓕 ⊗ L₁`, pasted with naturality
squares and with the compatibility of the comparisons of the coefficients
(`TauCeti.RankOneLocalSystem.changeBasepointPullbackHom_comp_tensorBasepointChangeIso`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `nonempty_homotopy_dgMorseComplexTwistedBasepointHom_comp_dgMorseComplexTwistedUmkehrHom`: the
  twisted Umkehr map commutes with changes of basepoint, up to homotopy.
* `homologyMap_dgMorseComplexTwistedBasepointHom_comp_shiftMap_dgMorseComplexTwistedUmkehrHom`: it
  commutes with changes of basepoint in homology.
* `nonempty_homotopy_dgMorseComplexTwistedBasepointHom_comp_dgMorseComplexOrientationUmkehrHom`: the
  case of the orientation local systems.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 9, 10 and 12.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§2.3 and 2.4.
-/

public section

noncomputable section

open CategoryTheory Set HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

universe u v

/-- The formal part of the naturality of the twisted Umkehr maps in the basepoint. Let the square of
`U` and `U'` along `b` and `b₀ ≫ κ` commute up to homotopy. Conjugate the horizontal maps `U` and
`U''` by isomorphisms, composed with `μ` and `μ'`, to `u` and `u''`, and the vertical maps likewise
to `t` and `t₀`. If `U'` is natural for `β`, if `b₀` is natural for `μ`, and if the two ways from
`D₁` to `V` agree, then the conjugate square commutes up to homotopy. -/
private theorem nonempty_homotopy_of_conjugate {R : Type*} [Ring R] {n : ℤ}
    {A A' B C C' D D₁ G P P' Q V V' W W' Z : CochainComplex (ModuleCat R) ℤ}
    {τ : A ≅ A'} {τ' : C ≅ C'} {σ : P ≅ P'} {σ' : V ≅ V'} {ζ : W ≅ W'}
    {b : A ⟶ B} {β : B ⟶ C} {U : A ⟶ D⟦n⟧} {U' : B ⟶ Z⟦n⟧} {U'' : C ⟶ G⟦n⟧} {μ : D ⟶ P}
    {b₀ : D ⟶ D₁} {κ : D₁ ⟶ Z} {b₀' : P ⟶ Q} {bμ : D₁ ⟶ Q} {β₀ : Q ⟶ W} {γ : Z ⟶ G} {μ' : G ⟶ V}
    {ψ : W ⟶ V} {ψ' : W' ⟶ V'} {t : A' ⟶ C'} {t₀ : P' ⟶ W'} {u : A' ⟶ P'⟦n⟧} {u'' : C' ⟶ V'⟦n⟧}
    (ht : t = τ.inv ≫ b ≫ β ≫ τ'.hom) (hu'' : u'' = τ'.inv ≫ U'' ≫ (μ' ≫ σ'.hom)⟦n⟧')
    (hu : u = τ.inv ≫ U ≫ (μ ≫ σ.hom)⟦n⟧') (ht₀ : t₀ = σ.inv ≫ b₀' ≫ β₀ ≫ ζ.hom)
    (h : Homotopy (b ≫ U') (U ≫ (b₀ ≫ κ)⟦n⟧')) (hU : β ≫ U'' = U' ≫ γ⟦n⟧')
    (hμ : μ ≫ b₀' = b₀ ≫ bμ) (hκ : κ ≫ γ ≫ μ' = bμ ≫ β₀ ≫ ψ)
    (hψ : ψ ≫ σ'.hom = ζ.hom ≫ ψ') :
    Nonempty (Homotopy (t ≫ u'') (u ≫ (t₀ ≫ ψ')⟦n⟧')) := by
  subst ht hu'' hu ht₀
  have e₁ : (τ.inv ≫ b ≫ β ≫ τ'.hom) ≫ τ'.inv ≫ U'' ≫ (μ' ≫ σ'.hom)⟦n⟧' =
      τ.inv ≫ (b ≫ U') ≫ (γ ≫ μ' ≫ σ'.hom)⟦n⟧' := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hU, Functor.map_comp]
  have e₂ : (b₀ ≫ κ) ≫ γ ≫ μ' ≫ σ'.hom =
      (μ ≫ σ.hom) ≫ (σ.inv ≫ b₀' ≫ β₀ ≫ ζ.hom) ≫ ψ' := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hμ, reassoc_of% hκ, hψ]
  refine ⟨(Homotopy.ofEq e₁).trans (((h.compRight _).compLeft _).trans (Homotopy.ofEq ?_))⟩
  rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, e₂, Functor.map_comp]

namespace IsAdaptedPseudoGradient

section Twisted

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
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm Tm' : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T₀ : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T₁ : (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁).MarkedHomotopy
    ((hX₁.neg hf₁).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (δ : MoorePathBetween Y₀ x₀ x₁) {L₀ N : RankOneLocalSystem Y₀ x₀ R}
  {L₁ : RankOneLocalSystem Y (g x₀) R} {L₀' N' : RankOneLocalSystem Y₀ x₁ R}
  {L₁' : RankOneLocalSystem Y (g x₁) R}
  (hL₀ : RankOneLocalSystem.changeBasepoint R δ L₀ = L₀')
  (hN₀ : RankOneLocalSystem.changeBasepoint R δ N = N')
  (hL₁ : RankOneLocalSystem.changeBasepoint R (MoorePathBetween.map g δ) L₁ = L₁')
  (hN : N * L₀ = RankOneLocalSystem.pullback g rfl L₁)

/-- **The twisted Umkehr map is natural in the basepoint, up to homotopy.** Let `(f₀, X₀)` and
`(f₁, X₁)` be Morse–Smale pairs on the manifolds `M` and `M'`, of dimensions `n` and `n'`, with
collapse maps `θ₀, θ₀' : M → Y₀` onto `x₀` and `x₁`, and `θ, θ' : M' → Y` onto `g x₀` and `g x₁`,
such that `θ (φ x) = g x₀` and `θ' (φ x) = g x₁` at every critical point `x` of `f₀`, and homotopies
`H : g ∘ θ₀ ≃ θ ∘ φ`, `H' : g ∘ θ₀' ≃ θ' ∘ φ`, `K₀ : θ₀ ≃ θ₀'` and `K : θ ≃ θ'` as in
`nonempty_homotopy_dgMorseComplexBasepointHom_comp_dgMorseComplexUmkehrHom`. Suppose that the
Barraud–Cornea cocycle of `f₁` for `θ` is the cocycle of a Brown model at `g x₀`. Let
`N ⊗ L₀ = g^* L₁` for local systems of rank one, moved along a Moore path `δ` from `x₀` to `x₁` and
its image `g ∘ δ` to `N'`, `L₀'` and `L₁'`. For a DG local system `𝓕` on `Y` at `g x₀`, the twisted
change of basepoint of `-f₁` followed by the twisted Umkehr map at `g x₁` is chain homotopic to the
twisted Umkehr map at `g x₀` followed by the shift by `n' - n` of the twisted change of basepoint of
`-f₀` with coefficients in `g^* 𝓕 ⊗ N` and of the comparison
`(g^* 𝓕 ⊗ N) ⊗ C_*(P_{x₀→x₁} Y₀) → g^* (𝓕 ⊗ C_*(P_{g x₀→g x₁} Y)) ⊗ N'` of the coefficients. -/
theorem nonempty_homotopy_dgMorseComplexTwistedBasepointHom_comp_dgMorseComplexTwistedUmkehrHom
    {Z : Type*}
    (𝓜 : BrownModel Y (g x₀) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
    (𝓕 : DGLocalSystem.{max u v} Y (g x₀) R) :
    Nonempty (Homotopy
      ((hX₁.neg hf₁).dgMorseComplexTwistedBasepointHom hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = g x₀))
          (fun x ↦ (hθ' (Set.equivOfEq criticalPoints_neg x) : θ' x = g x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁) K T₁ (MoorePathBetween.map g δ) hL₁ 𝓕 ≫
        hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀'
          hθφ' hθ' g rfl H' Tm' T
          (RankOneLocalSystem.mul_eq_pullback_of_changeBasepoint g δ hL₀ hN₀ hL₁ hN)
          ((DGLocalSystem.basepointChange R (g x₀) (g x₁)).obj 𝓕))
      (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g rfl H Tm T hN 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexTwistedBasepointHom hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀) K₀ T₀ δ hL₀
          (N.tensor.obj ((DGLocalSystem.pullback R g rfl).obj 𝓕)) ≫
          ((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀' hc₀ L₀' S₀)).map
            ((RankOneLocalSystem.tensorBasepointChangeIso δ N hN₀).hom.app
                ((DGLocalSystem.pullback R g rfl).obj 𝓕) ≫
              N'.tensor.map (DGLocalSystem.changeBasepointPullbackHom g 𝓕)))⟦
            (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧')) := by
  obtain ⟨h⟩ := hX₀.nonempty_homotopy_dgMorseComplexBasepointHom_comp_dgMorseComplexUmkehrHom
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ g hθ₀ hθ₀' hθφ hθφ' hθ hθ' H H' K₀ K Tm Tm' T₀ T₁ T
    𝓜 h𝓜 (L₁.tensor.obj 𝓕)
  -- The untwisted square `h` for `𝓕 ⊗ L₁` is conjugated by the four unfoldings `_def` of the
  -- twisted maps (in the order: left vertical, upper and lower horizontal, right vertical map), and
  -- pasted with the naturality squares of the Umkehr map at `g x₁` and of the change of basepoint
  -- of `-f₀`, with the compatibility of the comparisons of coefficients, and with the naturality
  -- of the isomorphism moving the twist by `L₀'`. These squares meet at objects which agree only
  -- after unfolding: `(DGLocalSystem.basepointChange _ _ _).obj _` against the `tensorBimoduleObj`
  -- it is, and `dgMorseComplexFunctor.obj` against `dgMorseComplex`. So they are pasted by
  -- unification in `nonempty_homotopy_of_conjugate`, which `rw` could not do.
  exact nonempty_homotopy_of_conjugate
    ((hX₁.neg hf₁).dgMorseComplexTwistedBasepointHom_def hf₁.neg _ _ _ _ K T₁ _ hL₁ 𝓕)
    (hX₀.dgMorseComplexTwistedUmkehrHom_def φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀' hθφ'
      hθ' g rfl H' Tm' T _ _)
    (hX₀.dgMorseComplexTwistedUmkehrHom_def φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
      rfl H Tm T hN 𝓕)
    ((hX₀.neg hf₀).dgMorseComplexTwistedBasepointHom_def hf₀.neg _ _ _ _ K₀ T₀ δ hL₀ _) h
    (hX₀.dgMorseComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀' hθφ'
      hθ' g rfl H' Tm' T
      ((RankOneLocalSystem.tensorBasepointChangeIso (MoorePathBetween.map g δ) L₁ hL₁).hom.app 𝓕))
    ((hX₀.neg hf₀).dgMorseComplexBasepointHom_naturality hf₀.neg _ _ _ _ K₀ T₀
      ((RankOneLocalSystem.tensorPullbackMulIso g rfl hN).hom.app 𝓕))
    (Functor.map_comp_map_comp_map_eq _
      (RankOneLocalSystem.changeBasepointPullbackHom_comp_tensorBasepointChangeIso g δ hL₀ hN₀ hL₁
        hN 𝓕))
    ((hX₀.neg hf₀).dgMorseComplexTensorIso_hom_naturality hf₀.neg _ _ _
      (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) L₀' _)

/-- **The twisted Umkehr map on DG Morse homology is natural in the basepoint**: the form of
`nonempty_homotopy_dgMorseComplexTwistedBasepointHom_comp_dgMorseComplexTwistedUmkehrHom` on DG
Morse homology, where the twisted Umkehr map goes from degree `k` to degree `k' = k + n' - n`. -/
theorem homologyMap_dgMorseComplexTwistedBasepointHom_comp_shiftMap_dgMorseComplexTwistedUmkehrHom
    {Z : Type*}
    (𝓜 : BrownModel Y (g x₀) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
    (𝓕 : DGLocalSystem.{max u v} Y (g x₀) R) (k k' : ℤ)
    (hk : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + k = k') :
    homologyMap ((hX₁.neg hf₁).dgMorseComplexTwistedBasepointHom hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = g x₀))
          (fun x ↦ (hθ' (Set.equivOfEq criticalPoints_neg x) : θ' x = g x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁) K T₁ (MoorePathBetween.map g δ) hL₁ 𝓕) k ≫
        (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
          (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀'
          hθφ' hθ' g rfl H' Tm' T
          (RankOneLocalSystem.mul_eq_pullback_of_changeBasepoint g δ hL₀ hN₀ hL₁ hN)
          ((DGLocalSystem.basepointChange R (g x₀) (g x₁)).obj 𝓕)) k k' hk =
      (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
          (hX₀.dgMorseComplexTwistedUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g rfl H Tm T hN 𝓕) k k' hk ≫
        homologyMap ((hX₀.neg hf₀).dgMorseComplexTwistedBasepointHom hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀) K₀ T₀ δ hL₀
          (N.tensor.obj ((DGLocalSystem.pullback R g rfl).obj 𝓕))) k' ≫
        homologyMap (((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀' hc₀ L₀' S₀)).map
            ((RankOneLocalSystem.tensorBasepointChangeIso δ N hN₀).hom.app
                ((DGLocalSystem.pullback R g rfl).obj 𝓕) ≫
              N'.tensor.map (DGLocalSystem.changeBasepointPullbackHom g 𝓕))) k' := by
  obtain ⟨h⟩ :=
    hX₀.nonempty_homotopy_dgMorseComplexTwistedBasepointHom_comp_dgMorseComplexTwistedUmkehrHom
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ g hθ₀ hθ₀' hθφ hθφ' hθ hθ' H H' K₀ K Tm Tm' T₀ T₁ T
    δ hL₀ hN₀ hL₁ hN 𝓜 h𝓜 𝓕
  -- The last two maps meet at a DG Morse complex on one side and at a value of
  -- `dgMorseComplexFunctor` on the other, so their composite is split in term mode.
  exact (CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_homotopy h k k' hk).trans
    (whisker_eq _ (homologyMap_comp _ _ k'))

end Twisted

section Orientation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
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
  (g : C(M, M')) {θ₀ θ₀' : C(M, M)} {x₀ x₁ : M} {θ θ' : C(M', M')}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  (hθ₀' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀' x = x₁)
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = g x₀)
  (hθφ' : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ' (φ x) = g x₁)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = g x₀)
  (hθ' : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ' x = g x₁)
  (H : (g.comp θ₀).Homotopy (θ.comp φ)) (H' : (g.comp θ₀').Homotopy (θ'.comp φ))
  (K₀ : θ₀.Homotopy θ₀') (K : θ.Homotopy θ')
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm Tm' : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T₀ : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T₁ : (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁).MarkedHomotopy
    ((hX₁.neg hf₁).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₁.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (δ : MoorePathBetween M x₀ x₁) {d d' : ℕ} (hd : Module.finrank ℝ E = d)
  (hd' : Module.finrank ℝ E' = d')

/-- **The Umkehr map twisted by the orientation local systems is natural in the basepoint, up to
homotopy.** This is
`nonempty_homotopy_dgMorseComplexTwistedBasepointHom_comp_dgMorseComplexTwistedUmkehrHom` for the
orientation local systems `L₀ = o_M` and `L₁ = o_{M'}` and the relative one `N = o_M ⊗ g^* o_{M'}`,
which are moved along `δ` and `g ∘ δ` to the orientation local systems at the new basepoints. The
manifolds need not be orientable. -/
theorem nonempty_homotopy_dgMorseComplexTwistedBasepointHom_comp_dgMorseComplexOrientationUmkehrHom
    {Z : Type*}
    (𝓜 : BrownModel M' (g x₀) Z R (criticalPoints 𝓘(ℝ, E') f₁)
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)))
    (h𝓜 : 𝓜.cocycle = (hX₁.barraudCorneaCocycle hf₁ hdense₁ hθ hc₁ S₁).toRowFinite)
    (𝓕 : DGLocalSystem.{max u v} M' (g x₀) R) :
    Nonempty (Homotopy
      ((hX₁.neg hf₁).dgMorseComplexTwistedBasepointHom hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = g x₀))
          (fun x ↦ (hθ' (Set.equivOfEq criticalPoints_neg x) : θ' x = g x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁) K T₁ (MoorePathBetween.map g δ)
          (RankOneLocalSystem.changeBasepoint_orientation hd' (MoorePathBetween.map g δ)) 𝓕 ≫
        hX₀.dgMorseComplexOrientationUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀' hθφ' hθ' g rfl H' Tm' T hd hd'
          ((DGLocalSystem.basepointChange R (g x₀) (g x₁)).obj 𝓕))
      (hX₀.dgMorseComplexOrientationUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g rfl H Tm T hd hd' 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexTwistedBasepointHom hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀) K₀ T₀ δ
          (RankOneLocalSystem.changeBasepoint_orientation hd δ)
          ((RankOneLocalSystem.orientation R hd x₀ *
            RankOneLocalSystem.pullback g rfl
              (RankOneLocalSystem.orientation R hd' (g x₀))).tensor.obj
                ((DGLocalSystem.pullback R g rfl).obj 𝓕)) ≫
          ((hX₀.neg hf₀).dgMorseComplexFunctor hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀' (Set.equivOfEq criticalPoints_neg x) : θ₀' x = x₁))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseRankOneTwist hf₀ hdense₀ hθ₀' hc₀
              (RankOneLocalSystem.orientation R hd x₁) S₀)).map
            ((RankOneLocalSystem.tensorBasepointChangeIso δ _
              (RankOneLocalSystem.changeBasepoint_orientation_mul_pullback hd hd' δ g)).hom.app
                ((DGLocalSystem.pullback R g rfl).obj 𝓕) ≫
              (RankOneLocalSystem.orientation R hd x₁ *
                RankOneLocalSystem.pullback g rfl
                  (RankOneLocalSystem.orientation R hd' (g x₁))).tensor.map
                    (DGLocalSystem.changeBasepointPullbackHom g 𝓕)))⟦
            (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧')) :=
  hX₀.nonempty_homotopy_dgMorseComplexTwistedBasepointHom_comp_dgMorseComplexTwistedUmkehrHom
    φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ g hθ₀ hθ₀' hθφ hθφ' hθ hθ' H H' K₀ K Tm Tm' T₀ T₁ T
    δ (RankOneLocalSystem.changeBasepoint_orientation hd δ)
    (RankOneLocalSystem.changeBasepoint_orientation_mul_pullback hd hd' δ g)
    (RankOneLocalSystem.changeBasepoint_orientation hd' (MoorePathBetween.map g δ)) _ 𝓜 h𝓜 𝓕

end Orientation

end IsAdaptedPseudoGradient

end TauCeti

end
