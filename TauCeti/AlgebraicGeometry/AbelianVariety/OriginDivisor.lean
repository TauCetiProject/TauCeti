/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Curves.Degree.RationalPoint

/-!
# The origin divisor of a one-dimensional abelian variety

The line bundle `𝒪(n[0])` has degree `n` and is ample for `n > 0`. These are the rational-point
degree and ampleness results specialized to the origin; they give the degree and ampleness of
the theta line bundle on a genus-one Jacobian.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] (A : AbelianVariety k)
  [SmoothOfRelativeDimension 1 A.toOver.hom]

/-- The line bundle of `n` times the zero section has degree `n`. -/
theorem eulerDegree_mk_sectionDivisorLineBundle_zeroSection (n : ℕ) :
    letI : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
    LineBundleClass.eulerDegree k
      (LineBundleClass.mk (sectionDivisorLineBundle A.zeroSection_comp_toOver_hom n)) = n := by
  let : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  have : SmoothOfRelativeDimension 1 (A.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 A.toOver.hom)
  exact eulerDegree_mk_sectionDivisorLineBundle A.zeroSection_comp_toOver_hom n

/-- A positive multiple of the zero section gives an ample line bundle. -/
theorem isAmple_mk_sectionDivisorLineBundle_zeroSection {n : ℕ} (hn : 0 < n) :
    (LineBundleClass.mk (sectionDivisorLineBundle A.zeroSection_comp_toOver_hom n)).IsAmple := by
  let : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  have : SmoothOfRelativeDimension 1 (A.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 A.toOver.hom)
  exact isAmple_mk_sectionDivisorLineBundle A.zeroSection_comp_toOver_hom hn

end TauCeti.AlgebraicGeometry.AbelianVariety
