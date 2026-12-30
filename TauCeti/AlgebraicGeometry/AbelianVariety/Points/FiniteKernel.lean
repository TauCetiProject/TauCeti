/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Finite

/-!
# Homomorphisms of abelian varieties with finitely many rational points in the kernel

A homomorphism `f : A ⟶ B` of abelian varieties over a field `K` is proper, so it is finite exactly
when its scheme-theoretic kernel is finite. When `K` is algebraically closed, it is enough that the
kernel have finitely many rational points (`AbelianVariety.isFinite_toSchemeHom_of_finite_ker`). For
points with values in a separably closed extension of any field `K`, see
`AbelianVariety.isFinite_toSchemeHom_iff_finite_ker_mapHom` in
`TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.FiniteKernel`.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §7.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- Over an algebraically closed field, a homomorphism of abelian varieties whose kernel has
finitely many rational points is finite. Here rational points are morphisms from the unit of the
category of schemes over `K`; for points with values in an extension of `K` see
`isFinite_toSchemeHom_iff_finite_ker_mapHom`. -/
theorem isFinite_toSchemeHom_of_finite_ker [IsAlgClosed K] (f : A ⟶ B)
    (h : Finite (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of K))))).ker) :
    IsFinite (Hom.toSchemeHom f) := by
  have hproper := isProper_toSchemeHom f
  rw [toSchemeHom_eq_hom_hom_hom_hom_left] at hproper ⊢
  simp only [toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom] at h
  have := Grp.locallyQuasiFinite_of_finite_ker f.hom.hom h
  exact .of_isProper_of_locallyQuasiFinite _

end TauCeti.AlgebraicGeometry.AbelianVariety
