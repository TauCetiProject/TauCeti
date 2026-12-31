/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Relative

/-!
# The Umkehr map of the restriction to a sublevel

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, `f₀` and `f₁` Morse functions on `M` and `M'` with Morse–Smale adapted pseudo-gradients, and
`a` a real number. For a regular value `a`, the sublevel `W = {f₀ ≤ a}` is a compact manifold with
boundary, and the restriction `φ|_W : W → M'` has an Umkehr map
`(φ|_W)_! : H_k(M'; 𝓕) → H_{k + n - n'}(W, ∂W; g^* 𝓕)`, the conjugate of the pullback
`H^*(M') → H^*(W)` by Poincaré duality on `M'` and Poincaré–Lefschetz duality on `W`. This file
constructs it on DG Morse complexes, as the DG Morse Umkehr map of `φ`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) followed by the projection
`H_*(M) → H_*(M, {f₀ ≥ a}) ≅ H_*(W, ∂W)`.

As for closed manifolds, the chains are those of `-f₁` and `-f₀`, so the relative chains of `W` are
the superlevel complex of `-f₀` at `-a`, spanned by the critical points of `f₀` at or below `a`.
When `φ` maps `W` into a sublevel `W'` of `f₁`, the map factors through the relative Umkehr map from
the pair of `W'` to the pair of `W` of `TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Relative`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexSublevelUmkehrHom`: the Umkehr map of the
  restriction of `φ` to the sublevel of `f₀` at `a`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexSublevelUmkehrHom_eq_comp_dgMorseSuperlevelComplexUmkehrHom`: the factorisation
  through the pair of a sublevel of `f₁`.
* `twistedCochainComplexXEquiv_dgMorseComplexSublevelUmkehrHom_f_apply`: the map on the underlying
  families.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 (complexes of manifolds with
  boundary) and Chapters 9 and 10 (Poincaré duality and shriek maps).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5.
-/

public section

noncomputable section

open Set CategoryTheory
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
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]

/-- **The Umkehr map of the restriction of `φ : M → M'` to the sublevel `W = {f₀ ≤ a}`**: the Umkehr
map along `φ` followed by the shifted projection of the DG Morse complex of `-f₀` onto its
superlevel complex at `-a`, spanned by the critical points of `f₀` at or below `a`. For a regular
value `a` this is the chain-level form of
`(φ|_W)_! : H_k(M'; 𝓕) → H_{k + n - n'}(W, ∂W; g^* 𝓕)`. -/
def dgMorseComplexSublevelUmkehrHom (a : ℝ) (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseSuperlevelComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)
        ((DGLocalSystem.pullback R g hg).obj 𝓕))⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧ :=
  hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 ≫
    ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)
        ((DGLocalSystem.pullback R g hg).obj 𝓕)).g⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧'

/-- The Umkehr map of the restriction to a sublevel is the Umkehr map followed by the shifted
projection onto the superlevel complex of `-f₀`. -/
theorem dgMorseComplexSublevelUmkehrHom_def (a : ℝ) (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexSublevelUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T a 𝓕 =
      hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (-a)
            ((DGLocalSystem.pullback R g hg).obj 𝓕)).g⟦(Module.finrank ℝ E' : ℤ) -
              Module.finrank ℝ E⟧' :=
  (rfl)

/-- If `φ` maps `{f₀ ≤ a}` into `{f₁ ≤ b}`, the Umkehr map of the restriction of `φ` to
`W = {f₀ ≤ a}` factors through the pair of `W' = {f₁ ≤ b}`: it is the projection onto the superlevel
complex of `-f₁` at `-b` followed by the relative Umkehr map of the sublevels, on homology
`H_k(M') → H_k(M', {f₁ ≥ b}) ≅ H_k(W', ∂W') → H_{k + n - n'}(W, ∂W)`. -/
theorem dgMorseComplexSublevelUmkehrHom_eq_comp_dgMorseSuperlevelComplexUmkehrHom
    [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))]
    {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b}) (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexSublevelUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T a 𝓕 =
      ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) (-b) 𝓕).g ≫
        hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕 :=
  (hX₀.dgMorseStrictSublevelShortComplex_g_comp_dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm

/-- **The Umkehr map of the restriction to a sublevel on the underlying families.** In degree `k` it
sends a family `u` on the critical points of `-f₁` to the family on the critical points of `f₀` at
or below `a` whose value at `x` is `Σ_z u z · νᵀ z x`, the right action of the entries of the
cochain continuation cocycle `νᵀ` (`morseDirectCochainCocycle`), read in the pulled-back
coefficients, times the sign `(-1)^(n' k) (-1)^(n (k + n' - n))` of the two Poincaré dualities. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexSublevelUmkehrHom_f_apply (a : ℝ)
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (u : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕).X k)
    (x : {x : criticalPoints 𝓘(ℝ, E) (-f₀) | -a ≤ (-f₀) x}) :
    (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
        (((hX₀.dgMorseComplexSublevelUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
            hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T a 𝓕).f k).hom u) :
          {x : criticalPoints 𝓘(ℝ, E) (-f₀) | -a ≤ (-f₀) x} →
            (DGLocalSystem.pullback R g hg).obj 𝓕) x =
      (((Module.finrank ℝ E' : ℤ) * k).negOnePow *
          ((Module.finrank ℝ E : ℤ) * (k + ((Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E))).negOnePow) •
        (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm
          (∑ z, MulOpposite.op ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
              hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z (Set.equivOfEq criticalPoints_neg x)) •
            (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u :
              criticalPoints 𝓘(ℝ, E') (-f₁) → 𝓕) ((Set.equivOfEq criticalPoints_neg).symm z)) := by
  rw [dgMorseComplexSublevelUmkehrHom_def]
  -- In degree `k` the composite is the component of the Umkehr map in degree `k` followed by that
  -- of the projection in degree `k + (n' - n)`: this is `HomologicalComplex.comp_f`,
  -- `ModuleCat.hom_comp` and `CochainComplex.shiftFunctor_map_f'`, all definitional. They are used
  -- by unfolding, since the proofs on `-f₀` in the statement are type-correct only after unfolding
  -- `Set.equivOfEq`, and `rw` and `simp` do not rewrite under them.
  -- The projection restricts a family to the critical points of `f₀` at or below `a`.
  refine ((hX₀.neg hf₀).twistedCochainComplexXEquiv_dgMorseStrictSublevelShortComplex_g_f_apply
    hf₀.neg _ _ _ _ (-a) ((DGLocalSystem.pullback R g hg).obj 𝓕)
    (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)) _ x).trans ?_
  exact congrFun (hX₀.twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 k u) x

end IsAdaptedPseudoGradient

end TauCeti
