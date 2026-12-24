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
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Unramified Riemann–Hurwitz for finite étale covers

For a finite étale map of smooth proper geometrically connected curves, the canonical sheaf
pulls back to the canonical sheaf. Its degree gives the unramified genus formula.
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

omit [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))] [GeometricallyConnected (Y ↘ Spec (.of k))] in
private theorem isFinite_of_etale (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Etale f] : IsFinite f := by
  have : IsProper (f ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have := IsProper.of_comp f (Y ↘ Spec (.of k))
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- The unramified Riemann–Hurwitz formula at any point of the target. -/
theorem two_mul_genus_sub_two_eq_finrank_mul_of_etale (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [Etale f] (y : Y) :
    2 * (X.genus k : ℤ) - 2 = f.finrank y * (2 * (Y.genus k : ℤ) - 2) := by
  have := isFinite_of_etale k f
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
    change (Scheme.Modules.pullback f).obj ΩY.obj ≅ ΩX.obj
    simpa only [ΩX, ΩY, InvertibleSheaf.relativeDifferentials_obj] using asIso (cotangentMap k f)
  have hdeg := LineBundleClass.eulerDegree_pullback_of_finrank_eq k f
    (fun z ↦ f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace z y) (.mk ΩY)
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_congr k e] at hdeg
  simpa only [ΩX, ΩY, eulerDegree_relativeDifferentials_of_smooth] using hdeg

/-- Genus one is preserved and reflected by étale morphisms of smooth proper geometrically
connected curves. -/
theorem genus_eq_one_iff_of_etale (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Etale f] :
    X.genus k = 1 ↔ Y.genus k = 1 := by
  have := isFinite_of_etale k f
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral Y :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of k))
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : AlgebraicGeometry.IsIntegral X :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have : Surjective f := ⟨Set.range_eq_univ.mp <|
    (IsClopen.eq_univ ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
      (Set.range_nonempty f))⟩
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
