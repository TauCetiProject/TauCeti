/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftedConjugate
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Pullback.Naturality
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Relative

/-!
# Naturality and invariance of the Umkehr maps of sublevel pairs

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'` which maps the sublevel `W = {f₀ ≤ a}` of a Morse function on `M` into the sublevel
`W' = {f₁ ≤ b}` of a Morse function on `M'`. Conjugating the cochain pullbacks of the pairs by the
Poincaré–Lefschetz dualities gives the chain-level forms of the Umkehr maps

* `φ_! : H_k(W', ∂W'; 𝓕) → H_{k + n - n'}(W, ∂W; g^* 𝓕)`, the relative Umkehr map of the sublevels
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexUmkehrHom`);
* `φ_! : H_k({f₁ ≥ b}; 𝓕) → H_{k + n - n'}({f₀ ≥ a}; g^* 𝓕)`, the Umkehr map of the superlevels
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplexUmkehrHom`).

This file proves for them the two laws that the Umkehr map of `φ` itself satisfies
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom_naturality`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHomHomotopy`).

**Naturality in the coefficients.** For a morphism `ψ : 𝓕 ⟶ 𝓖` of DG local systems, both maps
commute with the morphisms induced by `ψ` on the source and by its pullback `g^* ψ` on the target.
The cochain pullbacks of pairs are natural
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainPullbackHom_naturality`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainPullbackHom_naturality`), and so are the
Poincaré–Lefschetz dualities
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRestrictPoincareLefschetzIso_hom_naturality`). When `ψ` is
the morphism between the DG local systems of chains on the fibres induced by a map of fibrations,
this is the DG Morse input to the naturality of shriek maps under maps of fibrations. The morphism
that `ψ` induces on the complex of the critical points on one side of a level is written as the
morphism `TauCeti.TwistingCocycle.twistedCochainComplexMap` of twisted complexes of the restricted
Barraud–Cornea cocycle.

**Independence of the continuation chain system.** Two continuation chain systems along `φ`, joined
by a parametrized chain system on the constant homotopy at `φ`, give chain homotopic Umkehr maps of
pairs, hence the same maps on homology.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSublevelComplexUmkehrHomHomotopy`, `dgMorseSuperlevelComplexUmkehrHomHomotopy`: the
  chain homotopies between the Umkehr maps of pairs of two continuation chain systems.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSublevelComplexUmkehrHom_naturality`,
  `dgMorseSuperlevelComplexUmkehrHom_naturality`: the Umkehr maps of pairs are natural in the
  coefficients.
* `shiftMap_dgMorseStrictSublevelComplexUmkehrHom_naturality`,
  `shiftMap_dgMorseSuperlevelComplexUmkehrHom_naturality`: so are the maps on homology.
* `homologyMap_dgMorseStrictSublevelComplexUmkehrHom_eq`,
  `homologyMap_dgMorseSuperlevelComplexUmkehrHom_eq`: on homology they do not depend on the
  continuation chain system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 (complexes of manifolds with
  boundary) and Chapters 9 and 10 (Poincaré duality and shriek maps).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Proposition 2.12).
-/

public section

noncomputable section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

section Relative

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
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b})

/-! ### Naturality in the coefficients -/

/-- **The Umkehr map of the superlevels is natural in the coefficients**: for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the morphism that `ψ` induces on the
strict sublevel DG Morse complexes of `-f₁` at `-b` and with the shifted morphism that its pullback
`g^* ψ` induces on those of `-f₀` at `-a`. -/
@[reassoc]
theorem dgMorseStrictSublevelComplexUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).restrict
      {x | (-f₁) x < -b}
      (TwistingCocycle.mul_eq_zero_of_forall_eq_zero _
        ((hX₁.neg hf₁).barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
          (-b)))).twistedCochainComplexMap
        𝓕.isDGRightModule 𝓖.isDGRightModule ψ ≫
      hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓖 =
    hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕 ≫
      ((((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).restrict
        {x | (-f₀) x < -a}
        (TwistingCocycle.mul_eq_zero_of_forall_eq_zero _
          ((hX₀.neg hf₀).barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
            (-a)))).twistedCochainComplexMap
          ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
          ((DGLocalSystem.pullback R g hg).obj 𝓖).isDGRightModule
          ((DGLocalSystem.pullback R g hg).map ψ))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' := by
  rw [dgMorseStrictSublevelComplexUmkehrHom_eq_shiftedConjugate,
    dgMorseStrictSublevelComplexUmkehrHom_eq_shiftedConjugate]
  -- The three squares agree on their common objects only up to unfolding: `ψ` acts between
  -- `twistedCochainComplex`es, while the Umkehr maps start and end at
  -- `dgMorseStrictSublevelComplex`es; the square of the cochain pullbacks is between objects of
  -- `dgMorseStrictSuperlevelCochainComplexFunctor`, while the dualities end at shifts of
  -- `dgMorseStrictSuperlevelCochainComplex`. `rw` does not unfold these to match the
  -- composites, so the squares are passed as terms to `exact`.
  exact Iso.comp_shiftedConjugate_eq_shiftedConjugate_comp_shift_map _ _ _ _
    (hX₁.dgMorseStrictSublevelPoincareLefschetzIso_hom_naturality hf₁ hdense₁ hθ hc₁ S₁ b ψ).symm
    (hX₀.dgMorseStrictSublevelPoincareLefschetzIso_hom_naturality hf₀ hdense₀ hθ₀ hc₀ S₀ a
      ((DGLocalSystem.pullback R g hg).map ψ)).symm
    (hX₀.dgMorseStrictSuperlevelCochainPullbackHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ ψ)

/-- **The Umkehr map of the superlevels on homology is natural in the coefficients**: for a
morphism `ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, the map read from degree `k` to degree
`k' = k + n' - n` commutes with the maps that `ψ` and its pullback `g^* ψ` induce on homology. -/
@[reassoc]
theorem shiftMap_dgMorseStrictSublevelComplexUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) (k k' : ℤ) (hk : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + k = k') :
    HomologicalComplex.homologyMap
        ((((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).restrict
          {x | (-f₁) x < -b}
          (TwistingCocycle.mul_eq_zero_of_forall_eq_zero _
            ((hX₁.neg hf₁).barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf₁.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
              (-b)))).twistedCochainComplexMap
            𝓕.isDGRightModule 𝓖.isDGRightModule ψ) k ≫
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓖) k k' hk =
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k k' hk ≫
      HomologicalComplex.homologyMap
        ((((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).restrict
          {x | (-f₀) x < -a}
          (TwistingCocycle.mul_eq_zero_of_forall_eq_zero _
            ((hX₀.neg hf₀).barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf₀.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
              (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
              (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
              (-a)))).twistedCochainComplexMap
            ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
            ((DGLocalSystem.pullback R g hg).obj 𝓖).isDGRightModule
            ((DGLocalSystem.pullback R g hg).map ψ)) k' :=
  CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_comm
    (hX₀.dgMorseStrictSublevelComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ ψ) k k' hk

/-- **The relative Umkehr map of the sublevels is natural in the coefficients**: for a morphism
`ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, it commutes with the morphism that `ψ` induces on the
superlevel DG Morse complexes of `-f₁` at `-b` and with the shifted morphism that its pullback
`g^* ψ` induces on those of `-f₀` at `-a`. -/
@[reassoc]
theorem dgMorseSuperlevelComplexUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).restrict
      {x | -b ≤ (-f₁) x}
      (TwistingCocycle.mul_eq_zero_of_forall_eq_zero' _
        ((hX₁.neg hf₁).barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
          (-b)))).twistedCochainComplexMap
        𝓕.isDGRightModule 𝓖.isDGRightModule ψ ≫
      hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓖 =
    hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕 ≫
      ((((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).restrict
        {x | -a ≤ (-f₀) x}
        (TwistingCocycle.mul_eq_zero_of_forall_eq_zero' _
          ((hX₀.neg hf₀).barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
            (-a)))).twistedCochainComplexMap
          ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
          ((DGLocalSystem.pullback R g hg).obj 𝓖).isDGRightModule
          ((DGLocalSystem.pullback R g hg).map ψ))⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' := by
  rw [dgMorseSuperlevelComplexUmkehrHom_eq_shiftedConjugate,
    dgMorseSuperlevelComplexUmkehrHom_eq_shiftedConjugate]
  -- The three squares agree on their common objects only up to unfolding: `ψ` acts between
  -- `twistedCochainComplex`es, while the Umkehr maps start and end at
  -- `dgMorseSuperlevelComplex`es; the square of the cochain pullbacks is between objects of
  -- `dgMorseSublevelCochainComplexFunctor`, while the dualities end at shifts of
  -- `dgMorseSublevelCochainComplex`. `rw` does not unfold these to match the
  -- composites, so the squares are passed as terms to `exact`.
  exact Iso.comp_shiftedConjugate_eq_shiftedConjugate_comp_shift_map _ _ _ _
    (hX₁.dgMorseSuperlevelPoincareLefschetzIso_hom_naturality hf₁ hdense₁ hθ hc₁ S₁ b ψ).symm
    (hX₀.dgMorseSuperlevelPoincareLefschetzIso_hom_naturality hf₀ hdense₀ hθ₀ hc₀ S₀ a
      ((DGLocalSystem.pullback R g hg).map ψ)).symm
    (hX₀.dgMorseSublevelCochainPullbackHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ ψ)

/-- **The relative Umkehr map of the sublevels on homology is natural in the coefficients**: for a
morphism `ψ : 𝓕 ⟶ 𝓖` of DG local systems on `(Y, y₀)`, the map read from degree `k` to degree
`k' = k + n' - n` commutes with the maps that `ψ` and its pullback `g^* ψ` induce on homology. -/
@[reassoc]
theorem shiftMap_dgMorseSuperlevelComplexUmkehrHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) (k k' : ℤ) (hk : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + k = k') :
    HomologicalComplex.homologyMap
        ((((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).restrict
          {x | -b ≤ (-f₁) x}
          (TwistingCocycle.mul_eq_zero_of_forall_eq_zero' _
            ((hX₁.neg hf₁).barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₁.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
              (-b)))).twistedCochainComplexMap
            𝓕.isDGRightModule 𝓖.isDGRightModule ψ) k ≫
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓖) k k' hk =
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k k' hk ≫
      HomologicalComplex.homologyMap
        ((((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).restrict
          {x | -a ≤ (-f₀) x}
          (TwistingCocycle.mul_eq_zero_of_forall_eq_zero' _
            ((hX₀.neg hf₀).barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf₀.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
              (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
              (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
              (-a)))).twistedCochainComplexMap
            ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
            ((DGLocalSystem.pullback R g hg).obj 𝓖).isDGRightModule
            ((DGLocalSystem.pullback R g hg).map ψ)) k' :=
  CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_comm
    (hX₀.dgMorseSuperlevelComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ ψ) k k' hk

/-! ### Independence of the continuation chain system -/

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

/-- **The Umkehr map of the superlevels does not depend on the continuation chain system, up to
chain homotopy.** Two continuation chain systems `T` and `T'` along `φ`, joined by a parametrized
chain system `η` on the constant homotopy at `φ`, give chain homotopic maps: the homotopy between
their cochain pullbacks relative to the sublevels
(`dgMorseStrictSuperlevelCochainPullbackHomHomotopy`), conjugated by the Poincaré–Lefschetz
dualities. -/
def dgMorseStrictSublevelComplexUmkehrHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕)
      (hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) :=
  ((Homotopy.ofEq (hX₀.dgMorseStrictSublevelComplexUmkehrHom_eq_shiftedConjugate φ hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕)).trans
    (Homotopy.shiftedConjugate _ _ (hX₀.dgMorseStrictSuperlevelCochainPullbackHomHomotopy φ hX₁ h₀
      h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η 𝓕))).trans
    (Homotopy.ofEq (hX₀.dgMorseStrictSublevelComplexUmkehrHom_eq_shiftedConjugate φ hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm)

include η in
/-- **The Umkehr map of the superlevels on homology does not depend on the continuation chain
system**: two continuation chain systems along `φ`, joined by a parametrized chain system on the
constant homotopy at `φ`, induce the same map in every degree. -/
theorem homologyMap_dgMorseStrictSublevelComplexUmkehrHom_eq (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕) k =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k :=
  (hX₀.dgMorseStrictSublevelComplexUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm hφ η 𝓕).homologyMap_eq k

/-- **The relative Umkehr map of the sublevels does not depend on the continuation chain system, up
to chain homotopy.** Two continuation chain systems `T` and `T'` along `φ`, joined by a parametrized
chain system `η` on the constant homotopy at `φ`, give chain homotopic maps: the homotopy between
their cochain pullbacks of the sublevels (`dgMorseSublevelCochainPullbackHomHomotopy`), conjugated
by the Poincaré–Lefschetz dualities. -/
def dgMorseSuperlevelComplexUmkehrHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕)
      (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) :=
  ((Homotopy.ofEq (hX₀.dgMorseSuperlevelComplexUmkehrHom_eq_shiftedConjugate φ hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕)).trans
    (Homotopy.shiftedConjugate _ _ (hX₀.dgMorseSublevelCochainPullbackHomHomotopy φ hX₁ h₀
      h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm hφ η 𝓕))).trans
    (Homotopy.ofEq (hX₀.dgMorseSuperlevelComplexUmkehrHom_eq_shiftedConjugate φ hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm)

include η in
/-- **The relative Umkehr map of the sublevels on homology does not depend on the continuation
chain system**: two continuation chain systems along `φ`, joined by a parametrized chain system on
the constant homotopy at `φ`, induce the same map in every degree. -/
theorem homologyMap_dgMorseSuperlevelComplexUmkehrHom_eq (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hφ 𝓕) k =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k :=
  (hX₀.dgMorseSuperlevelComplexUmkehrHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm hφ η 𝓕).homologyMap_eq k

end Relative

end IsAdaptedPseudoGradient

end TauCeti
