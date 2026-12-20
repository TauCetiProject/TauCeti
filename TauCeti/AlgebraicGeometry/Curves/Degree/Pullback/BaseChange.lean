/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Pullback.FieldValued
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Degree under finite flat pullback on field-valued fibres

The pullback of a line-bundle class on a field-valued fibre multiplies its Euler degree by
the rank of the finite flat map. Properness supplies the cohomology finiteness on both
fibres, including when the source fibre is disconnected.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open scoped FieldValuedPullback

universe u

/-- After base change to a field-valued point, a finite flat morphism of rank `n` onto a proper
family of geometrically integral schemes of dimension at most one multiplies Euler degree by `n`.
-/
theorem eulerDegree_pullback_baseChange_of_finrank_eq {S : Scheme.{u}} {X Y : Over S}
    [IsProper Y.hom] [GeometricallyIntegral Y.hom] [RelativeDimensionLE 1 Y.hom]
    {K : Type u} [Field K] (h : X ⟶ Y) [IsFinite h.left] [Flat h.left]
    {n : ℕ} (hn : ∀ y, h.left.finrank y = n)
    (g : Spec (.of K) ⟶ S) (a : LineBundleClass (Limits.pullback g Y.hom)) :
    eulerDegree K (LineBundleClass.pullback (Over.pullbackLeftMap g h) a) =
      n * eulerDegree K a := by
  let γ := Over.pullbackLeftMap g h
  have : γ.IsOver (Spec (.of K)) := ⟨Over.pullbackLeftMap_fst g h⟩
  have hpb : IsPullback γ (Limits.pullback.snd g X.hom)
      (Limits.pullback.snd g Y.hom) h.left := by
    have square (x : X.left ⟶ S) (hx : h.left ≫ Y.hom = x) :
        IsPullback (Limits.pullback.mapSnd g Y.hom x h.left hx) (Limits.pullback.snd g x)
          (Limits.pullback.snd g Y.hom) h.left := by
      subst x
      exact isPullback_mapSnd_snd h.left Y.hom g
    simpa only [γ, Limits.pullback.mapSnd_def, Over.pullbackLeftMap_def] using
      square X.hom (Over.w h)
  have sq := hpb.flip
  have : IsFinite γ := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have : Flat γ := MorphismProperty.of_isPullback (P := @Flat) sq inferInstance
  have hrank (y : (Limits.pullback (C := Scheme) g Y.hom : Scheme)) : γ.finrank y = n :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq y).trans (hn _)
  have : IsProper X.hom := by rw [← Over.w h]; infer_instance
  have : IsIntegral (Limits.pullback g Y.hom) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Limits.pullback.fst g Y.hom)
  have : RelativeDimensionLE 1 (Limits.pullback g Y.hom ↘ Spec (.of K)) :=
    inferInstanceAs (RelativeDimensionLE 1 (Limits.pullback.fst g Y.hom))
  exact eulerDegree_pullback_of_finrank_eq K γ hrank a

end TauCeti.AlgebraicGeometry.LineBundleClass
