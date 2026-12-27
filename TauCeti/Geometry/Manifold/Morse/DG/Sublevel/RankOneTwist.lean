/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict.Map
public import TauCeti.Geometry.Manifold.Morse.DG.RankOneTwist
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel

/-!
# Twisting the DG Morse complexes of a sublevel pair by a local system of rank one

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient,
`S` a twisting chain system on its trajectory spaces, `L` a rank-one local system and `𝓕` a DG local
system on `(Y, y₀)`. The DG Morse complex of `S` with coefficients in `𝓕 ⊗ L` is the DG Morse
complex of the twist of `S` by the holonomy of `L`, with coefficients in `𝓕`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexTensorIso`), by the identity of the underlying
families of coefficients. This file proves the same for the strict sublevel complex of the critical
points below a level `b` and for the superlevel complex of those at or above `b`, and shows that the
three isomorphisms form an isomorphism of the short exact sequences of the pair. So a twist by a
local system of rank one, such as the orientation local system of `M`, may be moved between the
coefficients and the orientations of the trajectory spaces compatibly with the long exact sequence
of the pair.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSublevelComplexTensorIso`, `dgMorseSuperlevelComplexTensorIso`: the isomorphisms
  from the strict sublevel and the superlevel complex of `S` with coefficients in `𝓕 ⊗ L` to those
  of the twist of `S` by `L` with coefficients in `𝓕`.
* `dgMorseStrictSublevelShortComplexTensorIso`: the isomorphism of the short exact sequences of the
  pair which they form with `dgMorseComplexTensorIso`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexTensorIso_hom_f_apply`,
  `twistedCochainComplexXEquiv_dgMorseSuperlevelComplexTensorIso_hom_f_apply`, and the same for the
  inverses: the isomorphisms are the identity of the underlying families.
* `dgMorseStrictSublevelShortComplexTensorIso_hom_naturality`: the isomorphism of short exact
  sequences is natural in the DG local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remark 4.6 and §5.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (L : RankOneLocalSystem Y y₀ R) (b : ℝ)

/-! ### The strict sublevel complex -/

/-- **The strict sublevel DG Morse complex with coefficients in `𝓕 ⊗ L`** is isomorphic to that of
the twist of the chain system by `L` with coefficients in `𝓕`, by the identity of the underlying
families of coefficients. -/
def dgMorseStrictSublevelComplexTensorIso (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseStrictSublevelComplex hf hdense hθ hc S b (L.tensor.obj 𝓕) ≅
      hX.dgMorseStrictSublevelComplex hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) b 𝓕 :=
  TwistingCocycle.twistedCochainComplexIsoOfMapEq L.twist
    (TwistingCocycle.map_restrict_eq L.twist
      (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm _ _ _) 𝓕

/-- The isomorphism `dgMorseStrictSublevelComplexTensorIso` is the identification of the twisted
complex with coefficients restricted along `Φ^L` with that of the image of the restricted
Barraud–Cornea cocycle under `Φ^L`, which is the restriction of the Barraud–Cornea cocycle of the
twist (`TwistingCocycle.map_restrict_eq`, `barraudCorneaCocycle_rankOneTwist`). -/
theorem dgMorseStrictSublevelComplexTensorIso_def (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseStrictSublevelComplexTensorIso hf hdense hθ hc S L b 𝓕 =
      TwistingCocycle.twistedCochainComplexIsoOfMapEq L.twist
        (TwistingCocycle.map_restrict_eq L.twist
          (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm _ _ _) 𝓕 :=
  (rfl)

/-- The isomorphism `dgMorseStrictSublevelComplexTensorIso` is the identity of the underlying
families. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexTensorIso_hom_f_apply
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ)
    (a : (hX.dgMorseStrictSublevelComplex hf hdense hθ hc S b (L.tensor.obj 𝓕)).X n) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n
        (((hX.dgMorseStrictSublevelComplexTensorIso hf hdense hθ hc S L b 𝓕).hom.f n).hom a) :
          {x : criticalPoints 𝓘(ℝ, E) f | f x < b} → 𝓕) =
      fun x ↦ DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕
        ((twistedCochainComplexXEquiv _ _ (L.tensor.obj 𝓕).isDGRightModule n a).val x) := by
  rw [dgMorseStrictSublevelComplexTensorIso]
  exact TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f L.twist
    _ 𝓕 n a

/-- The inverse of `dgMorseStrictSublevelComplexTensorIso` is the identity of the underlying
families. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseStrictSublevelComplexTensorIso_inv_f_apply
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ)
    (a : (hX.dgMorseStrictSublevelComplex hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) b
      𝓕).X n) :
    (twistedCochainComplexXEquiv _ _ (L.tensor.obj 𝓕).isDGRightModule n
        (((hX.dgMorseStrictSublevelComplexTensorIso hf hdense hθ hc S L b 𝓕).inv.f n).hom a) :
          {x : criticalPoints 𝓘(ℝ, E) f | f x < b} → L.tensor.obj 𝓕) =
      fun x ↦ (DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕).symm
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n a).val x) := by
  rw [dgMorseStrictSublevelComplexTensorIso]
  exact TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_inv_f L.twist
    _ 𝓕 n a

/-- **The isomorphism `dgMorseStrictSublevelComplexTensorIso` is natural in the coefficients.** -/
@[reassoc]
theorem dgMorseStrictSublevelComplexTensorIso_hom_naturality {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc S b).map (L.tensor.map ψ) ≫
        (hX.dgMorseStrictSublevelComplexTensorIso hf hdense hθ hc S L b 𝓖).hom =
      (hX.dgMorseStrictSublevelComplexTensorIso hf hdense hθ hc S L b 𝓕).hom ≫
        (hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc
          (hX.rankOneTwist hf hdense hθ hc L S) b).map ψ := by
  rw [dgMorseStrictSublevelComplexFunctor_map, dgMorseStrictSublevelComplexFunctor_map,
    dgMorseStrictSublevelComplexTensorIso, dgMorseStrictSublevelComplexTensorIso]
  exact TwistingCocycle.twistedCochainComplexIsoOfMapEq_hom_naturality L.twist _ ψ

/-! ### The superlevel complex -/

/-- **The superlevel DG Morse complex with coefficients in `𝓕 ⊗ L`** is isomorphic to that of the
twist of the chain system by `L` with coefficients in `𝓕`, by the identity of the underlying
families of coefficients. -/
def dgMorseSuperlevelComplexTensorIso (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseSuperlevelComplex hf hdense hθ hc S b (L.tensor.obj 𝓕) ≅
      hX.dgMorseSuperlevelComplex hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) b 𝓕 :=
  TwistingCocycle.twistedCochainComplexIsoOfMapEq L.twist
    (TwistingCocycle.map_restrict_eq L.twist
      (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm _ _ _) 𝓕

/-- The isomorphism `dgMorseSuperlevelComplexTensorIso` is the identification of the twisted
complex with coefficients restricted along `Φ^L` with that of the image of the restricted
Barraud–Cornea cocycle under `Φ^L`, which is the restriction of the Barraud–Cornea cocycle of the
twist (`TwistingCocycle.map_restrict_eq`, `barraudCorneaCocycle_rankOneTwist`). -/
theorem dgMorseSuperlevelComplexTensorIso_def (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseSuperlevelComplexTensorIso hf hdense hθ hc S L b 𝓕 =
      TwistingCocycle.twistedCochainComplexIsoOfMapEq L.twist
        (TwistingCocycle.map_restrict_eq L.twist
          (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm _ _ _) 𝓕 :=
  (rfl)

/-- The isomorphism `dgMorseSuperlevelComplexTensorIso` is the identity of the underlying
families. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseSuperlevelComplexTensorIso_hom_f_apply
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ)
    (a : (hX.dgMorseSuperlevelComplex hf hdense hθ hc S b (L.tensor.obj 𝓕)).X n) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n
        (((hX.dgMorseSuperlevelComplexTensorIso hf hdense hθ hc S L b 𝓕).hom.f n).hom a) :
          {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} → 𝓕) =
      fun x ↦ DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕
        ((twistedCochainComplexXEquiv _ _ (L.tensor.obj 𝓕).isDGRightModule n a).val x) := by
  rw [dgMorseSuperlevelComplexTensorIso]
  exact TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f L.twist
    _ 𝓕 n a

/-- The inverse of `dgMorseSuperlevelComplexTensorIso` is the identity of the underlying
families. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseSuperlevelComplexTensorIso_inv_f_apply
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) (n : ℤ)
    (a : (hX.dgMorseSuperlevelComplex hf hdense hθ hc (hX.rankOneTwist hf hdense hθ hc L S) b
      𝓕).X n) :
    (twistedCochainComplexXEquiv _ _ (L.tensor.obj 𝓕).isDGRightModule n
        (((hX.dgMorseSuperlevelComplexTensorIso hf hdense hθ hc S L b 𝓕).inv.f n).hom a) :
          {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} → L.tensor.obj 𝓕) =
      fun x ↦ (DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕).symm
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n a).val x) := by
  rw [dgMorseSuperlevelComplexTensorIso]
  exact TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_inv_f L.twist
    _ 𝓕 n a

/-- **The isomorphism `dgMorseSuperlevelComplexTensorIso` is natural in the coefficients.** -/
@[reassoc]
theorem dgMorseSuperlevelComplexTensorIso_hom_naturality {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc S b).map (L.tensor.map ψ) ≫
        (hX.dgMorseSuperlevelComplexTensorIso hf hdense hθ hc S L b 𝓖).hom =
      (hX.dgMorseSuperlevelComplexTensorIso hf hdense hθ hc S L b 𝓕).hom ≫
        (hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc
          (hX.rankOneTwist hf hdense hθ hc L S) b).map ψ := by
  rw [dgMorseSuperlevelComplexFunctor_map, dgMorseSuperlevelComplexFunctor_map,
    dgMorseSuperlevelComplexTensorIso, dgMorseSuperlevelComplexTensorIso]
  exact TwistingCocycle.twistedCochainComplexIsoOfMapEq_hom_naturality L.twist _ ψ

/-! ### The short exact sequences of the pair -/

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

/-- **The short exact sequence of the strict sublevel `{f < b}` with coefficients in `𝓕 ⊗ L`** is
isomorphic to that of the twist of the chain system by `L` with coefficients in `𝓕`, through the
isomorphisms `dgMorseStrictSublevelComplexTensorIso`, `dgMorseComplexTensorIso` and
`dgMorseSuperlevelComplexTensorIso`. -/
def dgMorseStrictSublevelShortComplexTensorIso (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b (L.tensor.obj 𝓕) ≅
      hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc
        (hX.rankOneTwist hf hdense hθ hc L S) b 𝓕 :=
  ShortComplex.isoMk (hX.dgMorseStrictSublevelComplexTensorIso hf hdense hθ hc S L b 𝓕)
    (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕)
    (hX.dgMorseSuperlevelComplexTensorIso hf hdense hθ hc S L b 𝓕)
    (by
      rw [dgMorseComplexTensorIso_def, dgMorseStrictSublevelComplexTensorIso,
        dgMorseStrictSublevelShortComplex_f, dgMorseStrictSublevelShortComplex_f]
      exact
        (ContinuationCocycle.ofRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom
          L.twist (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm 𝓕 _ _ _).symm)
    (by
      rw [dgMorseComplexTensorIso_def, dgMorseSuperlevelComplexTensorIso,
        dgMorseStrictSublevelShortComplex_g, dgMorseStrictSublevelShortComplex_g]
      exact
        (ContinuationCocycle.toRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom
          L.twist (hX.barraudCorneaCocycle_rankOneTwist hf hdense hθ hc L S).symm 𝓕 _ _ _).symm)

@[simp]
theorem dgMorseStrictSublevelShortComplexTensorIso_hom_τ₁ (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplexTensorIso hf hdense hθ hc S L b 𝓕).hom.τ₁ =
      (hX.dgMorseStrictSublevelComplexTensorIso hf hdense hθ hc S L b 𝓕).hom :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexTensorIso_hom_τ₂ (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplexTensorIso hf hdense hθ hc S L b 𝓕).hom.τ₂ =
      (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).hom :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexTensorIso_hom_τ₃ (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplexTensorIso hf hdense hθ hc S L b 𝓕).hom.τ₃ =
      (hX.dgMorseSuperlevelComplexTensorIso hf hdense hθ hc S L b 𝓕).hom :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexTensorIso_inv_τ₁ (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplexTensorIso hf hdense hθ hc S L b 𝓕).inv.τ₁ =
      (hX.dgMorseStrictSublevelComplexTensorIso hf hdense hθ hc S L b 𝓕).inv :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexTensorIso_inv_τ₂ (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplexTensorIso hf hdense hθ hc S L b 𝓕).inv.τ₂ =
      (hX.dgMorseComplexTensorIso hf hdense hθ hc S L 𝓕).inv :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexTensorIso_inv_τ₃ (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplexTensorIso hf hdense hθ hc S L b 𝓕).inv.τ₃ =
      (hX.dgMorseSuperlevelComplexTensorIso hf hdense hθ hc S L b 𝓕).inv :=
  (rfl)

/-- **The isomorphism `dgMorseStrictSublevelShortComplexTensorIso` is natural in the
coefficients**: for a morphism `ψ : 𝓕 ⟶ 𝓖` of DG local systems, it commutes with the morphisms of
short exact sequences induced by `ψ ⊗ L` and by `ψ`. -/
@[reassoc]
theorem dgMorseStrictSublevelShortComplexTensorIso_hom_naturality
    {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseStrictSublevelShortComplexFunctor hf hdense hθ hc S b).map (L.tensor.map ψ) ≫
        (hX.dgMorseStrictSublevelShortComplexTensorIso hf hdense hθ hc S L b 𝓖).hom =
      (hX.dgMorseStrictSublevelShortComplexTensorIso hf hdense hθ hc S L b 𝓕).hom ≫
        (hX.dgMorseStrictSublevelShortComplexFunctor hf hdense hθ hc
          (hX.rankOneTwist hf hdense hθ hc L S) b).map ψ :=
  ShortComplex.hom_ext _ _
    (hX.dgMorseStrictSublevelComplexTensorIso_hom_naturality hf hdense hθ hc S L b ψ)
    (hX.dgMorseComplexTensorIso_hom_naturality hf hdense hθ hc S L ψ)
    (hX.dgMorseSuperlevelComplexTensorIso_hom_naturality hf hdense hθ hc S L b ψ)

end IsAdaptedPseudoGradient

end TauCeti
