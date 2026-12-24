/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence.ShortExact
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Lefschetz
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Pullback
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# The Umkehr maps of sublevel pairs in DG Morse homology

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, `f₀` and `f₁` Morse functions on `M` and `M'` with Morse–Smale adapted pseudo-gradients, and
`a`, `b` real numbers such that `φ` maps the sublevel `{f₀ ≤ a}` into the sublevel `{f₁ ≤ b}`. For
regular values `W = {f₀ ≤ a}` and `W' = {f₁ ≤ b}` are compact manifolds with boundary, and so are
the superlevels `V = {f₀ ≥ a}` and `V' = {f₁ ≥ b}`. The map `φ` need not map `∂W` into `∂W'`, nor
`V` into `V'`: it pulls cohomology of `W'` back to `W`, and cohomology of `M'` relative to `W'` back
to `M` relative to `W`. Conjugated by the Poincaré–Lefschetz dualities
`H_k(W, ∂W) ≅ H^{n-k}(W)` and `H_k(V) ≅ H^{n-k}(V, ∂V) ≅ H^{n-k}(M, W)`, these pullbacks become the
**Umkehr maps of the pairs**

* `φ_! : H_k(W', ∂W'; 𝓕) → H_{k + n - n'}(W, ∂W; g^* 𝓕)`;
* `φ_! : H_k(V'; 𝓕) → H_{k + n - n'}(V; g^* 𝓕)`.

This file constructs both on the DG Morse models, for DG local systems `𝓕`, next to the Umkehr map
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom` of the closed manifolds, and proves that
the three commute with the maps of the pair sequences. Every statement here is about the specified
DG Morse complexes and their homology. The geometric readings above, and the ones in the
docstrings below, are only the intended interpretation: identifying these DG Morse complexes with
the homology of the pairs needs, besides regularity of the levels, twisting and continuation chain
systems representing the trajectory and continuation spaces with orientations compatible with the
dualities (automatic in characteristic two), and in general the dualities are twisted by the
orientation local systems. That comparison, and the twisted versions, are not treated here.

**The maps.** As for closed manifolds, the chain side carries the negatives `-f₁` and `-f₀` and the
backward readings of the twisting chain systems. The critical points of `-f₁` below `-b`, those of
`f₁` above `b`, span the strict sublevel DG Morse complex of `-f₁`, the chains of `V'`; the others
span its superlevel complex, the chains of `W'` relative to `∂W'`. The chain-level
Poincaré–Lefschetz dualities identify them with the strict superlevel and the sublevel DG Morse
cochain complexes of `f₁`, shifted by `n'`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelPoincareLefschetzIso`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelPoincareLefschetzIso`). The Umkehr maps are the
shifted conjugates (`CategoryTheory.Iso.shiftedConjugate`) by these dualities of the two cochain
pullbacks of pairs. On the underlying families both are given by the formula for closed manifolds,
`u ↦ ± Σ_z u z · νᵀ z x`, with the sum over the critical points on the given side of `b`.

**The pair sequences.** The Umkehr map above the levels is the restriction of the Umkehr map of the
closed manifolds, and the Umkehr map of the sublevels relative to their boundaries is induced by it
on the quotients. So the three form a morphism from the short exact sequence of the strict sublevel
of `-f₁` at `-b` to that of `-f₀` at `-a` shifted by `n' - n`. The connecting map of a short exact
sequence of cochain complexes shifted by `m` is `(-1)^m` times that of the sequence
(`CategoryTheory.ShortComplex.ShortExact.δ_map_shiftFunctor_comp_shiftIso_hom_app`), so on DG Morse
homology the Umkehr maps commute with the connecting maps up to the sign `(-1)^(n' - n)`.

**The identity.** Along the identity of `M` with equal levels, for a continuation chain system whose
diagonal chains have unit augmentation, both Umkehr maps are quasi-isomorphisms, like that of the
closed manifold.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSublevelComplexUmkehrHom`: the Umkehr map above the levels.
* `dgMorseSuperlevelComplexUmkehrHom`: the Umkehr map of the sublevels relative to their boundaries.
* `dgMorseStrictSublevelShortComplexUmkehrHom`: the morphism of short exact sequences which they
  form with the Umkehr map of the closed manifolds.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexUmkehrHom_f_apply`,
  `twistedCochainComplexXEquiv_dgMorseSuperlevelComplexUmkehrHom_f_apply`: the two maps on the
  underlying families.
* `dgMorseStrictSublevelShortComplex_f_comp_dgMorseComplexUmkehrHom`,
  `dgMorseStrictSublevelShortComplex_g_comp_dgMorseSuperlevelComplexUmkehrHom`: they commute with
  the inclusions and the projections of the pair sequences.
* `δ_comp_shiftMap_dgMorseStrictSublevelComplexUmkehrHom`: on DG Morse homology they commute with
  the connecting maps up to the sign `(-1)^(n' - n)`.
* `IsMorseSmale.quasiIso_dgMorseStrictSublevelComplexUmkehrHom_id`,
  `IsMorseSmale.quasiIso_dgMorseSuperlevelComplexUmkehrHom_id`: along the identity, with equal
  levels, they are quasi-isomorphisms when the diagonal continuation chains at the relevant critical
  points have unit augmentation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 (complexes of manifolds with
  boundary) and Chapters 9 and 10 (duality and Umkehr maps).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4.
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
  {a b : ℝ} (hφ : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b})

/-- **The Umkehr map above the levels.** If `φ` maps `{f₀ ≤ a}` into `{f₁ ≤ b}`, the shifted
conjugate of the cochain pullback relative to the sublevels
(`dgMorseStrictSuperlevelCochainPullbackHom`) by the Poincaré–Lefschetz dualities above `b` and
above `a` (`dgMorseStrictSublevelPoincareLefschetzIso`). It runs from the strict sublevel DG Morse
complex of `-f₁` at `-b`, on the critical points with `f₁ > b`, to that of `-f₀` at `-a`, on the
critical points with `f₀ > a`, shifted by `n' - n`. For regular values this is the chain-level form
of `H_k({f₁ ≥ b}; 𝓕) → H_{k + n - n'}({f₀ ≥ a}; g^* 𝓕)`, under the comparison with geometric
homology described in the module docstring. -/
noncomputable def dgMorseStrictSublevelComplexUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseStrictSublevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        (-b) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseStrictSublevelComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
        (-a) ((DGLocalSystem.pullback R g hg).obj 𝓕))⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧ :=
  Iso.shiftedConjugate (hX₁.dgMorseStrictSublevelPoincareLefschetzIso hf₁ hdense₁ hθ hc₁ S₁ b 𝓕)
    (hX₀.dgMorseStrictSublevelPoincareLefschetzIso hf₀ hdense₀ hθ₀ hc₀ S₀ a
      ((DGLocalSystem.pullback R g hg).obj 𝓕))
    (hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
      hθφ hθ g hg H Tm T hφ 𝓕)

/-- The Umkehr map `dgMorseStrictSublevelComplexUmkehrHom` is the shifted conjugate
(`CategoryTheory.Iso.shiftedConjugate`) of the cochain pullback
`dgMorseStrictSuperlevelCochainPullbackHom` by the Poincaré–Lefschetz dualities of `M'` and `M`. -/
theorem dgMorseStrictSublevelComplexUmkehrHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
        g hg H Tm T hφ 𝓕 =
      Iso.shiftedConjugate (hX₁.dgMorseStrictSublevelPoincareLefschetzIso hf₁ hdense₁ hθ hc₁ S₁ b 𝓕)
        (hX₀.dgMorseStrictSublevelPoincareLefschetzIso hf₀ hdense₀ hθ₀ hc₀ S₀ a
          ((DGLocalSystem.pullback R g hg).obj 𝓕))
        (hX₀.dgMorseStrictSuperlevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
          hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) :=
  (rfl)

/-- **The Umkehr map of the sublevels relative to their boundaries.** If `φ` maps `{f₀ ≤ a}` into
`{f₁ ≤ b}`, the shifted conjugate of the cochain pullback of the sublevels
(`dgMorseSublevelCochainPullbackHom`) by the Poincaré–Lefschetz dualities below `b` and below `a`
(`dgMorseSuperlevelPoincareLefschetzIso`). It runs from the superlevel DG Morse complex of `-f₁` at
`-b`, on the critical points with `f₁ ≤ b`, to that of `-f₀` at `-a`, on the critical points with
`f₀ ≤ a`, shifted by `n' - n`. For regular values this is the chain-level form of
`H_k({f₁ ≤ b}, f₁⁻¹(b); 𝓕) → H_{k + n - n'}({f₀ ≤ a}, f₀⁻¹(a); g^* 𝓕)`, under the comparison with
geometric homology described in the module docstring. -/
noncomputable def dgMorseSuperlevelComplexUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        (-b) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseSuperlevelComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
        (-a) ((DGLocalSystem.pullback R g hg).obj 𝓕))⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧ :=
  Iso.shiftedConjugate (hX₁.dgMorseSuperlevelPoincareLefschetzIso hf₁ hdense₁ hθ hc₁ S₁ b 𝓕)
    (hX₀.dgMorseSuperlevelPoincareLefschetzIso hf₀ hdense₀ hθ₀ hc₀ S₀ a
      ((DGLocalSystem.pullback R g hg).obj 𝓕))
    (hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
      hg H Tm T hφ 𝓕)

/-- The Umkehr map `dgMorseSuperlevelComplexUmkehrHom` is the shifted conjugate
(`CategoryTheory.Iso.shiftedConjugate`) of the cochain pullback
`dgMorseSublevelCochainPullbackHom` by the Poincaré–Lefschetz dualities of `M'` and `M`. -/
theorem dgMorseSuperlevelComplexUmkehrHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T hφ 𝓕 =
      Iso.shiftedConjugate (hX₁.dgMorseSuperlevelPoincareLefschetzIso hf₁ hdense₁ hθ hc₁ S₁ b 𝓕)
        (hX₀.dgMorseSuperlevelPoincareLefschetzIso hf₀ hdense₀ hθ₀ hc₀ S₀ a
          ((DGLocalSystem.pullback R g hg).obj 𝓕))
        (hX₀.dgMorseSublevelCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm T hφ 𝓕) :=
  (rfl)

/-- **The Umkehr map above the levels on the underlying families.** In degree `k`, it sends a family
`u` on the critical points of `f₁` above `b` to the family on the critical points of `f₀` above `a`,
in degree `k + n' - n`, whose value at `x` is `Σ_z u z · νᵀ z x`, the sum over the critical points
`z` of `f₁` above `b` of the right action of the entries of the cochain continuation cocycle `νᵀ`
(`morseDirectCochainCocycle`) read in the pulled-back coefficients, times the sign
`(-1)^(n' k) (-1)^(n (k + n' - n))` of the two dualities. The critical points of `f₀` above `a` are
those of `-f₀` below `-a`, and likewise for `f₁`. -/
theorem twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexUmkehrHom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (u : ((hX₁.neg hf₁).dgMorseStrictSublevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        (-b) 𝓕).X k) :
    (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
        (((hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm T hφ 𝓕).f k).hom u) :
          {x : criticalPoints 𝓘(ℝ, E) (-f₀) | (-f₀) x < -a} →
            (DGLocalSystem.pullback R g hg).obj 𝓕) =
      (((Module.finrank ℝ E' : ℤ) * k).negOnePow *
          ((Module.finrank ℝ E : ℤ) * (k + ((Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E))).negOnePow) •
        fun x : {x : criticalPoints 𝓘(ℝ, E) (-f₀) | (-f₀) x < -a} ↦
          (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm
            (∑ z : {z : criticalPoints 𝓘(ℝ, E') f₁ | b < f₁ z},
              MulOpposite.op ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
                hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z (Set.equivOfEq criticalPoints_neg x)) •
              (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u :
                {z : criticalPoints 𝓘(ℝ, E') (-f₁) | (-f₁) z < -b} → 𝓕)
                (((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_lt_neg_iff).symm
                  z)) := by
  rw [dgMorseStrictSublevelComplexUmkehrHom_def]
  -- The complexes unfold to twisted complexes only at default transparency, and the points of the
  -- two index sets are matched by the identity on the underlying points.
  exact TwistingCocycle.twistedCochainComplexXEquiv_shiftedConjugate_f_apply _ _ _
    ((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_lt_neg_iff).symm
    ((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_lt_neg_iff) _
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm.toLinearMap
    (hX₁.twistedCochainComplexXEquiv_dgMorseStrictSublevelPoincareLefschetzIso_hom_f_apply hf₁
      hdense₁ hθ hc₁ S₁ b 𝓕)
    (hX₀.twistedCochainComplexXEquiv_dgMorseStrictSublevelPoincareLefschetzIso_inv_f_apply
      hf₀ hdense₀ hθ₀ hc₀ S₀ a _)
    (hX₀.twistedCochainComplexXEquiv_dgMorseStrictSuperlevelCochainPullbackHom_f φ hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k u

/-- **The Umkehr map of the sublevels relative to their boundaries on the underlying families.** In
degree `k`, it sends a family `u` on the critical points of `f₁` at or below `b` to the family on
the critical points of `f₀` at or below `a`, in degree `k + n' - n`, whose value at `x` is
`Σ_z u z · νᵀ z x`, the sum over the critical points `z` of `f₁` at or below `b`, times the sign
`(-1)^(n' k) (-1)^(n (k + n' - n))` of the two dualities, as for the Umkehr map above the levels
(`twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexUmkehrHom_f_apply`). -/
theorem twistedCochainComplexXEquiv_dgMorseSuperlevelComplexUmkehrHom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (u : ((hX₁.neg hf₁).dgMorseSuperlevelComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        (-b) 𝓕).X k) :
    (twistedCochainComplexXEquiv _ _ ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
        (k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E))
        (((hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm T hφ 𝓕).f k).hom u) :
          {x : criticalPoints 𝓘(ℝ, E) (-f₀) | -a ≤ (-f₀) x} →
            (DGLocalSystem.pullback R g hg).obj 𝓕) =
      (((Module.finrank ℝ E' : ℤ) * k).negOnePow *
          ((Module.finrank ℝ E : ℤ) * (k + ((Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E))).negOnePow) •
        fun x : {x : criticalPoints 𝓘(ℝ, E) (-f₀) | -a ≤ (-f₀) x} ↦
          (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm
            (∑ z : {z : criticalPoints 𝓘(ℝ, E') f₁ | f₁ z ≤ b},
              MulOpposite.op ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
                hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z (Set.equivOfEq criticalPoints_neg x)) •
              (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u :
                {z : criticalPoints 𝓘(ℝ, E') (-f₁) | -b ≤ (-f₁) z} → 𝓕)
                (((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff).symm
                  z)) := by
  rw [dgMorseSuperlevelComplexUmkehrHom_def]
  -- The complexes unfold to twisted complexes only at default transparency, and the points of the
  -- two index sets are matched by the identity on the underlying points.
  exact TwistingCocycle.twistedCochainComplexXEquiv_shiftedConjugate_f_apply _ _ _
    ((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff).symm
    ((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff) _
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm.toLinearMap
    (hX₁.twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_hom_f_apply hf₁ hdense₁
      hθ hc₁ S₁ b 𝓕)
    (hX₀.twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_inv_f_apply hf₀
      hdense₀ hθ₀ hc₀ S₀ a _)
    (hX₀.twistedCochainComplexXEquiv_dgMorseSublevelCochainPullbackHom_f φ hX₁ h₀ h₁ hf₀
      hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕) k u

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] [DecidableEq (criticalPoints 𝓘(ℝ, E') (-f₁))]

/-- **The Umkehr map above the levels is the restriction of the Umkehr map**: the inclusion of the
strict sublevel DG Morse complex of `-f₁` at `-b` followed by the Umkehr map of DG Morse complexes
(`dgMorseComplexUmkehrHom`) is the Umkehr map above the levels followed by the shifted inclusion of
the strict sublevel DG Morse complex of `-f₀` at `-a`. -/
@[reassoc]
theorem dgMorseStrictSublevelShortComplex_f_comp_dgMorseComplexUmkehrHom
    (𝓕 : DGLocalSystem Y y₀ R) :
    ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        (-b) 𝓕).f ≫
        hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T 𝓕 =
      hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
          hθ g hg H Tm T hφ 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
        (-a) ((DGLocalSystem.pullback R g hg).obj 𝓕)).f⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧' := by
  classical
  rw [dgMorseComplexUmkehrHom_eq_shiftedConjugate, dgMorseStrictSublevelComplexUmkehrHom_def]
  exact Iso.comp_shiftedConjugate_eq_shiftedConjugate_comp_shift_map _ _ _ _
    (hX₁.dgMorseStrictSublevelPoincareLefschetzIso_hom_comp_f hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).symm
    (hX₀.dgMorseStrictSublevelPoincareLefschetzIso_hom_comp_f hf₀ hdense₀ hθ₀ hc₀ S₀ a _).symm
    (hX₀.dgMorseStrictSuperlevelCochainShortComplex_f_comp_dgMorseCochainPullbackHom φ hX₁ h₀ h₁
      hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕)

/-- **The Umkehr map of the sublevels relative to their boundaries is induced by the Umkehr map**:
the projection of the DG Morse complex of `-f₁` onto its superlevel complex at `-b` followed by the
Umkehr map of the sublevels relative to their boundaries is the Umkehr map of DG Morse complexes
(`dgMorseComplexUmkehrHom`) followed by the shifted projection of the DG Morse complex of `-f₀` onto
its superlevel complex at `-a`. -/
@[reassoc]
theorem dgMorseStrictSublevelShortComplex_g_comp_dgMorseSuperlevelComplexUmkehrHom
    (𝓕 : DGLocalSystem Y y₀ R) :
    ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        (-b) 𝓕).g ≫
        hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
          g hg H Tm T hφ 𝓕 =
      hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          𝓕 ≫
        ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
        (-a) ((DGLocalSystem.pullback R g hg).obj 𝓕)).g⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧' := by
  classical
  rw [dgMorseComplexUmkehrHom_eq_shiftedConjugate, dgMorseSuperlevelComplexUmkehrHom_def]
  exact Iso.comp_shiftedConjugate_eq_shiftedConjugate_comp_shift_map _ _ _ _
    (hX₁.dgMorsePoincareDualityIso_hom_comp_g hf₁ hdense₁ hθ hc₁ S₁ b 𝓕).symm
    (hX₀.dgMorsePoincareDualityIso_hom_comp_g hf₀ hdense₀ hθ₀ hc₀ S₀ a _).symm
    (hX₀.dgMorseStrictSuperlevelCochainShortComplex_g_comp_dgMorseSublevelCochainPullbackHom φ hX₁
      h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕)

/-- **The Umkehr map of a map of sublevel pairs** as a morphism of short exact sequences: the Umkehr
map above the levels, the Umkehr map of DG Morse complexes and the Umkehr map of the sublevels
relative to their boundaries, from the short exact sequence of the strict sublevel of `-f₁` at `-b`
to that of `-f₀` at `-a`, shifted by `n' - n`. -/
noncomputable def dgMorseStrictSublevelShortComplexUmkehrHom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₁.neg hf₁).dgMorseStrictSublevelShortComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        (-b) 𝓕 ⟶
      ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
        (-a) ((DGLocalSystem.pullback R g hg).obj 𝓕)).map
          (shiftFunctor (CochainComplex (ModuleCat R) ℤ)
            ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E)) where
  τ₁ := hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm T hφ 𝓕
  τ₂ := hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
    T 𝓕
  τ₃ := hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ
    g hg H Tm T hφ 𝓕
  comm₁₂ := (hX₀.dgMorseStrictSublevelShortComplex_f_comp_dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm
  comm₂₃ := (hX₀.dgMorseStrictSublevelShortComplex_g_comp_dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀
    h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hφ 𝓕).symm

@[simp]
theorem dgMorseStrictSublevelShortComplexUmkehrHom_τ₁ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕).τ₁ =
      hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T hφ 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexUmkehrHom_τ₂ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕).τ₂ =
      hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexUmkehrHom_τ₃ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseStrictSublevelShortComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T hφ 𝓕).τ₃ =
      hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm T hφ 𝓕 :=
  (rfl)

/-- **The Umkehr maps of a map of sublevel pairs commute with the connecting maps, up to sign.** The
connecting map of the pair sequence of `-f₁` at `-b` followed by the Umkehr map above the levels is
`(-1)^(n' - n)` times the Umkehr map of the sublevels relative to their boundaries followed by the
connecting map of the pair sequence of `-f₀` at `-a`. For regular values this is the square
`∂ ∘ φ_! = (-1)^(n' - n) φ_! ∘ ∂` between `H_*({f₁ ≤ b}, f₁⁻¹(b); 𝓕)` and
`H_*({f₀ ≥ a}; g^* 𝓕)`, under the comparison with geometric homology described in the module
docstring. -/
@[reassoc]
theorem δ_comp_shiftMap_dgMorseStrictSublevelComplexUmkehrHom (𝓕 : DGLocalSystem Y y₀ R)
    (i j i' j' : ℤ) (hij : i + 1 = j) (hi : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + i = i')
    (hj : (Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E + j = j') :
    ((hX₁.neg hf₁).dgMorseStrictSublevelShortComplex_shortExact hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        (-b) 𝓕).δ i j hij ≫
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseStrictSublevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm T hφ 𝓕) j j' hj =
    ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E).negOnePow •
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
          (hX₀.dgMorseSuperlevelComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
            hθ g hg H Tm T hφ 𝓕) i i' hi ≫
        ((hX₀.neg hf₀).dgMorseStrictSublevelShortComplex_shortExact hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
          (-a) ((DGLocalSystem.pullback R g hg).obj 𝓕)).δ i' j'
            (by simp only [ComplexShape.up_Rel]; lia)) :=
  ShortComplex.ShortExact.δ_comp_shiftMap_τ₁ _ _
    (hX₀.dgMorseStrictSublevelShortComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
      hθφ hθ g hg H Tm T hφ 𝓕) i j i' j' hij hi hj

end Umkehr

/-! ### The Umkehr maps of sublevels along the identity -/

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
  {a : ℝ}

/-- **The Umkehr map above a level along the identity is a quasi-isomorphism.** For a continuation
chain system `T` on the continuation spaces along the identity of `M` whose diagonal chains at the
critical points above `a` have unit augmentation, the Umkehr map `id_!` between the strict sublevel
DG Morse complexes of `-f` at `-a` is a quasi-isomorphism for every DG local system `𝓕` on
`(Y, y₀)`. -/
theorem quasiIso_dgMorseStrictSublevelComplexUmkehrHom_id
    (hT : ∀ p : criticalPoints 𝓘(ℝ, E) f, a < f p →
      IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseStrictSublevelComplexUmkehrHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθ hθ g hg H Tm T (a := a) (b := a) (mapsTo_id _) 𝓕) := by
  have := h.quasiIso_dgMorseStrictSuperlevelCochainPullbackHom_id hf hc₀ hc₁ hdense₀ hdense₁ hθ T
    hθ₀ g hg H Tm hT 𝓕
  rw [dgMorseStrictSublevelComplexUmkehrHom_def (hθφ := hθ) (hφ := mapsTo_id _),
    Iso.shiftedConjugate_def]
  infer_instance

/-- **The Umkehr map of a sublevel relative to its boundary along the identity is a
quasi-isomorphism.** For a continuation chain system `T` on the continuation spaces along the
identity of `M` whose diagonal chains at the critical points at or below `a` have unit augmentation,
the Umkehr map `id_!` between the superlevel DG Morse complexes of `-f` at `-a` is a
quasi-isomorphism for every DG local system `𝓕` on `(Y, y₀)`. -/
theorem quasiIso_dgMorseSuperlevelComplexUmkehrHom_id
    (hT : ∀ p : criticalPoints 𝓘(ℝ, E) f, f p ≤ a →
      IsUnit (NormalizedCubicalChain.augment _ R (T.chain p p 0)))
    (𝓕 : DGLocalSystem Y y₀ R) :
    QuasiIso (hX.dgMorseSuperlevelComplexUmkehrHom (ContinuousMap.id M) hX h h hf hf hc₀ hc₁ hdense₀
      hdense₁ hθ₀ hθ hθ g hg H Tm T (a := a) (b := a) (mapsTo_id _) 𝓕) := by
  have := h.quasiIso_dgMorseSublevelCochainPullbackHom_id hf hc₀ hc₁ hdense₀ hdense₁ hθ T
    hθ₀ g hg H Tm hT 𝓕
  rw [dgMorseSuperlevelComplexUmkehrHom_def (hθφ := hθ) (hφ := mapsTo_id _),
    Iso.shiftedConjugate_def]
  infer_instance

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
