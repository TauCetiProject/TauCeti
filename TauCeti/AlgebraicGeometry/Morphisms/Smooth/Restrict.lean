/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Smooth morphisms on open subschemes

Smoothness of relative dimension `n` restricts to every open subscheme of the source. In
particular, an open subscheme of a scheme smooth of relative dimension `n` over a base is
smooth of the same relative dimension over that base, without a connectedness assumption.
On the target, restriction to an open preserves the relative dimension of fibres over its points.

## Main declarations

* `AlgebraicGeometry.Scheme.Opens.smoothOfRelativeDimension_ι_comp`: restricting the source of
  a smooth morphism to an open subscheme preserves its relative dimension.
* `AlgebraicGeometry.Scheme.Opens.smoothOfRelativeDimension_over`: an open subscheme of a
  scheme smooth of relative dimension `n` over a base is smooth of that relative dimension.
* `AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_fiberToSpecResidueField_of_restrict`:
  smoothness of a given relative dimension over an open implies the same for the original
  residue-field fibres at its points.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Opens

universe u

/-- Restriction to an arbitrary open subscheme preserves smoothness of relative dimension `n`. -/
instance smoothOfRelativeDimension_ι_comp {X S : Scheme.{u}} (U : X.Opens) (n : ℕ)
    (f : X ⟶ S) [SmoothOfRelativeDimension n f] :
    SmoothOfRelativeDimension n (U.ι ≫ f) :=
  -- An open immersion has relative dimension zero, and dimensions add under composition.
  Nat.zero_add n ▸ inferInstanceAs (SmoothOfRelativeDimension (0 + n) (U.ι ≫ f))

/-- An arbitrary open subscheme is smooth of the same relative dimension over the base. -/
instance smoothOfRelativeDimension_over {X S : Scheme.{u}} [X.Over S] (U : X.Opens) (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ S)] : SmoothOfRelativeDimension n (U.toScheme ↘ S) := by
  rw [← U.ι_comp_over]
  infer_instance

end AlgebraicGeometry.Scheme.Opens

namespace AlgebraicGeometry.Scheme.Hom

/-- Restricting the source from `U` to a smaller open `V` preserves smoothness of relative
dimension `n`. -/
theorem smoothOfRelativeDimension_ι_comp_of_le {X S : Scheme.{u}} (f : X ⟶ S)
    {U V : X.Opens} {n : ℕ} (hVU : V ≤ U) (hn : SmoothOfRelativeDimension n (U.ι ≫ f)) :
    SmoothOfRelativeDimension n (V.ι ≫ f) := by
  rw [← X.homOfLE_ι hVU, Category.assoc]
  exact IsZariskiLocalAtSource.comp hn _

/-- If the composite of an open inclusion with `u` is smooth of relative dimension `n`,
its factorization through an open of the target has the same relative dimension. -/
theorem smoothOfRelativeDimension_resLE_of_ι_comp {Y X : Scheme.{u}} {n : ℕ}
    (u : Y ⟶ X) (U : X.Opens) (W : Y.Opens) (hWU : W ≤ u ⁻¹ᵁ U)
    (hn : SmoothOfRelativeDimension n (W.ι ≫ u)) :
    SmoothOfRelativeDimension n (u.resLE U W hWU) := by
  have h : IsPullback (𝟙 W.toScheme) (u.resLE U W hWU) (W.ι ≫ u) U.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, u.resLE_comp_ι hWU]⟩
  exact MorphismProperty.of_isPullback h hn

/-- The original residue-field fibre of a morphism over a point of an open where the morphism
is smooth of relative dimension `d` is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_fiberToSpecResidueField_of_restrict {X Y : Scheme.{u}}
    (f : X ⟶ Y) (U : Y.Opens) {d : ℕ} [SmoothOfRelativeDimension d (f ∣_ U)]
    {y : Y} (hy : y ∈ U) : SmoothOfRelativeDimension d (f.fiberToSpecResidueField y) := by
  let y' : U.toScheme := ⟨y, hy⟩
  let hU := (isPullback_morphismRestrict f U).flip
  let g := hU.toCommSq.fiberBaseChangeMap y'
  have : IsIso (U.ι.residueFieldMap y') := inferInstance
  have hbase : IsIso (Spec.map (U.ι.residueFieldMap y')) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (U.ι.residueFieldMap y').op))
  have : IsIso g := by
    dsimp only [g]
    rw [CommSq.fiberBaseChangeMap_def]
    delta Scheme.Hom.fiber
    exact (isPullback_fiberToSpecResidueField_of_isPullback hU y').isIso_fst_of_isIso hbase
  -- The open immersion `U.ι` sends the subtype point `y'` to its underlying point `y`.
  change SmoothOfRelativeDimension d (f.fiberToSpecResidueField (U.ι y'))
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension d)
    g _).mp ?_
  dsimp only [g]
  rw [hU.toCommSq.fiberBaseChangeMap_comp_fiberToSpecResidueField]
  have : SmoothOfRelativeDimension d ((f ∣_ U).fiberToSpecResidueField y') :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd (f ∣_ U)
      (U.toScheme.fromSpecResidueField y')))
  have : SmoothOfRelativeDimension 0 (Spec.map (U.ι.residueFieldMap y')) := inferInstance
  simpa only [Nat.add_zero] using
    (inferInstance : SmoothOfRelativeDimension (d + 0)
      ((f ∣_ U).fiberToSpecResidueField y' ≫ Spec.map (U.ι.residueFieldMap y')))

end AlgebraicGeometry.Scheme.Hom
