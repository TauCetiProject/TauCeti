/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Nonspecial.Twist
public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-!
# A nonspecial effective divisor of degree equal to the genus

On a smooth proper geometrically connected curve over a separably closed field, a
line bundle with one section and vanishing first cohomology has degree equal to the
genus. Taking the zero divisor of a nonzero section supplies a nonspecial effective
Cartier divisor of that degree.

## References

* [The Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- A smooth proper geometrically connected curve over a separably closed field admits
an effective Cartier divisor of degree equal to the genus, with nonspecial associated line
bundle and exactly one independent section. -/
theorem exists_isEffectiveCartier_genus_nonspecial [IsSepClosed k] :
    let _ : FiniteDimensional k (Cohomology (trivial X).obj 1) :=
      finite_cohomology_of_isProper k (trivial X).obj 1
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      (I.subschemeι ≫ X ↘ Spec (.of k)).finrank default = X.genus k ∧
        finrank k (Cohomology hI.toInvertibleSheaf.dual.obj 0) = 1 ∧
          Subsingleton (Cohomology hI.toInvertibleSheaf.dual.obj 1) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have : FiniteDimensional k (Cohomology (trivial X).obj 0) :=
    finite_cohomology_of_isProper k (trivial X).obj 0
  have : FiniteDimensional k (Cohomology (trivial X).obj 1) :=
    finite_cohomology_of_isProper k (trivial X).obj 1
  obtain ⟨L, hzero, hone⟩ := exists_nonspecial_finrank_cohomology_zero_eq_one (k := k) (X := X)
  have hfinrank : finrank k (Cohomology L.obj 1) = 0 := by
    let : Subsingleton (Cohomology L.obj 1) := hone
    exact Module.finrank_zero_of_subsingleton
  have hdeg : L.eulerDegree k = X.genus k := by
    simp only [eulerDegree_eq_finrank_sub, hzero, hfinrank,
      finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral, Scheme.genus_def]
    omega
  obtain ⟨s, hs⟩ := (finrank_cohomology_zero_pos_iff_of_isProper k L.obj).mp (by omega)
  obtain ⟨I, hI, hclass, hdegree⟩ := L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero k s hs
  have hdual : LineBundleClass.mk hI.toInvertibleSheaf.dual = LineBundleClass.mk L := by
    rw [← LineBundleClass.inv_mk, hclass, inv_inv]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hdual
  exact ⟨I, hI, by exact_mod_cast hdegree.symm.trans hdeg,
    (finrank_cohomology_congr k e 0).trans hzero,
    (Scheme.Modules.subsingleton_cohomology_congr e 1).mpr hone⟩

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
