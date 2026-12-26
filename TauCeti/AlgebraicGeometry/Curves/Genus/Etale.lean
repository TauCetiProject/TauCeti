/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Etale
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Finite.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Unramified Riemann–Hurwitz for finite étale covers

An étale morphism `f : X ⟶ Y` of smooth proper geometrically connected curves over a field is
finite, and it pulls the canonical sheaf of `Y` back to that of `X`. Comparing degrees gives the
unramified genus formula `2g(X) - 2 = deg f · (2g(Y) - 2)`
(`two_mul_genus_sub_two_eq_finrank_mul_of_etale`). Hence one of the two curves has genus one exactly
when the other does (`genus_eq_one_iff_of_etale`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Section IV.2 (Corollary IV.2.4, Hurwitz's theorem).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
  [GeometricallyConnected (Y ↘ Spec (.of k))]

/-- **The unramified Riemann–Hurwitz formula**: for an étale morphism `f : X ⟶ Y` of smooth proper
geometrically connected curves over a field, `2g(X) - 2 = deg f · (2g(Y) - 2)`. Here `deg f` is the
rank `f.finrank y` of `f` at any point `y` of `Y`. -/
theorem two_mul_genus_sub_two_eq_finrank_mul_of_etale (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [Etale f] (y : Y) :
    2 * (X.genus k : ℤ) - 2 = f.finrank y * (2 * (Y.genus k : ℤ) - 2) := by
  have : IsProper (f ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have := IsFinite.of_comp_of_locallyQuasiFinite f (Y ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral X :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral Y :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth k X
  have := Scheme.IsCurveOver.of_smooth k Y
  let ΩX := InvertibleSheaf.relativeDifferentials k X
  let ΩY := InvertibleSheaf.relativeDifferentials k Y
  have e : ((InvertibleSheaf.pullback f).obj ΩY).obj ≅ ΩX.obj := by
    simpa only [ΩX, ΩY, InvertibleSheaf.pullback_obj_obj,
      InvertibleSheaf.relativeDifferentials_obj] using asIso (cotangentMap k f)
  have hdeg := LineBundleClass.eulerDegree_pullback_of_finrank_eq k f
    (fun z ↦ f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace z y) (.mk ΩY)
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_congr k e] at hdeg
  simpa only [ΩX, ΩY, eulerDegree_relativeDifferentials_of_smooth] using hdeg

/-- Genus one is preserved and reflected by étale morphisms of smooth proper geometrically
connected curves. -/
theorem genus_eq_one_iff_of_etale (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Etale f] :
    X.genus k = 1 ↔ Y.genus k = 1 := by
  have : IsProper (f ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have := IsFinite.of_comp_of_locallyQuasiFinite f (Y ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral Y :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral X :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have := f.isDominant_of_isOpenMap f.isOpenMap
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have h := two_mul_genus_sub_two_eq_finrank_mul_of_etale k f y
  have hn : 1 ≤ f.finrank y := (f.one_le_finrank_iff_surjective.mpr inferInstance) y
  constructor
  · intro hX
    rw [hX] at h
    have he : (f.finrank y : ℤ) * (2 * (Y.genus k : ℤ) - 2) = 0 := by simpa using h.symm
    rcases mul_eq_zero.mp he with h0 | h0 <;> omega
  · intro hY
    rw [hY] at h
    have : 2 * (X.genus k : ℤ) - 2 = 0 := by simpa using h
    omega

end TauCeti.AlgebraicGeometry
