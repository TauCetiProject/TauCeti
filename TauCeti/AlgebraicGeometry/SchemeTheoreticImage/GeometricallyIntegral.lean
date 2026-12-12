/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Over

/-!
# Geometrically integral scheme-theoretic images over a field

The scheme-theoretic image of a quasi-compact morphism from a geometrically integral scheme over
a field is geometrically integral. This gives the geometric integrality of the image of a
homomorphism of abelian varieties.

## References

* The Stacks Project, Lemma 29.26.16, Tag 081I, on flat base change of scheme-theoretic images.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The scheme-theoretic image along a quasi-compact morphism preserves geometric integrality
over an integral, subsingleton base scheme. -/
theorem geometricallyIntegral_imageι_comp {S X Y : Scheme.{u}} [Subsingleton S] [IsIntegral S]
    (f : X ⟶ Y) [QuasiCompact f] (p : Y ⟶ S)
    [GeometricallyIntegral (f ≫ p)] : GeometricallyIntegral (f.imageι ≫ p) := by
  constructor
  intro L _ b Z a c h
  let fOver : Over.mk (f ≫ p) ⟶ Over.mk p := Over.homMk f
  have hf : fOver.left = f := Over.homMk_left _ _
  have hqc : QuasiCompact fOver.left := hf.symm ▸ ‹QuasiCompact f›
  let fL := (Over.pullback b).map fOver
  have : QuasiCompact fL.left := MorphismProperty.overPullbackMap (P := @QuasiCompact) b fOver hqc
  have : IsIntegral ((Over.pullback b).obj (Over.mk (f ≫ p))).left := by
    simpa only [Over.pullback_obj_left, Over.mk_hom] using
      (pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral L b :
        IsIntegral (pullback (f ≫ p) b))
  have : IsIntegral fL.imageOver.left := by
    rw [Over.Hom.imageOver_left]
    infer_instance
  let e : fL.imageOver.left ≅ ((Over.pullback b).obj fOver.imageOver).left :=
    (Over.forget (Spec (.of L))).mapIso (fOver.imageOverPullbackIso b)
  have : IsIntegral (pullback (f.imageι ≫ p) b) := by
    refine (congrArg (fun g : X ⟶ Y ↦ IsIntegral (pullback (g.imageι ≫ p) b)) hf).mp ?_
    simpa only [Over.pullback_obj_left, Over.Hom.imageOver_hom, Over.mk_hom] using
      IsIntegral.of_isIso e.hom
  exact IsIntegral.of_isIso h.isoPullback.inv

/-- If `f : X ⟶ Y` is quasi-compact and scheme-theoretically dominant and `f ≫ p` is
geometrically integral over an integral, subsingleton base `S`, then `p : Y ⟶ S` is
geometrically integral. -/
theorem geometricallyIntegral_of_isSchemeTheoreticallyDominant_comp {S X Y : Scheme.{u}}
    [Subsingleton S] [IsIntegral S] (f : X ⟶ Y) [QuasiCompact f]
    [IsSchemeTheoreticallyDominant f] (p : Y ⟶ S) [GeometricallyIntegral (f ≫ p)] :
    GeometricallyIntegral p := by
  have : IsIso f.imageι := (Scheme.isIso_subschemeι_iff_eq_bot _).mpr f.ker_eq_bot
  have := f.geometricallyIntegral_imageι_comp p
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIntegral)
    f.imageι p).mp this

end AlgebraicGeometry.Scheme.Hom
