/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.RationalPoint.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.One
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness

/-!
# Degrees of line bundles on curves with a rational point

On a smooth proper geometrically connected curve, a rational point yields a divisor of degree
one. Its integer multiples yield line-bundle classes of every degree. On a smooth proper connected
curve of genus at most one, every line bundle of degree one comes from a rational point.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

/-- A rational point on a smooth proper geometrically connected curve supplies line-bundle
classes of every integer degree. -/
theorem eulerDegree_surjective_of_smooth_of_section {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    {s : Spec (.of k) ⟶ X} (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    Function.Surjective (eulerDegree k : LineBundleClass X → ℤ) := by
  refine InvertibleSheaf.smoothCurveInstancesElim (k := k) (X := X) ?_
  intro _ _ _ _ _ _ _ _ _
  let y : Spec (.of k) := IsLocalRing.closedPoint k
  let x : CodimensionOnePoint X := ⟨s y, Scheme.IsCurveOver.coheight_section_eq_one k hs⟩
  intro d
  obtain ⟨a, ha⟩ :=
    SchemeWeilDivisor.eulerDegreeHom_surjective k (x₀ := x) (residueDegree_eq_one_of_section hs y) d
  exact ⟨a.toMul, by simpa only [eulerDegreeHom_apply] using ha⟩

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [ConnectedSpace X]

/-- A degree-one line bundle on a smooth proper connected curve of genus at most
one is the dual of the ideal sheaf of a rational point. -/
theorem exists_point_of_eulerDegree_eq_one (L : InvertibleSheaf X)
    (hg : Module.finrank k (Scheme.Modules.Cohomology (trivial X).obj 1) ≤ 1)
    (hL : L.eulerDegree k = 1) :
    ∃ (p : Spec (.of k) ⟶ X) (hp : p ≫ X ↘ Spec (.of k) = 𝟙 _),
      (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        p hp).isEffectiveCartier.toInvertibleSheaf)⁻¹ = LineBundleClass.mk L := by
  let f := X ↘ Spec (.of k)
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  have : RelativeDimensionLE 1 f := inferInstance
  have hpos : 0 < Module.finrank k (Scheme.Modules.Cohomology L.obj 0) := by
    have hdegree := L.eulerDegree_eq_finrank_sub k
    have htrivial := Scheme.Modules.finrank_cohomology_zero_trivial_pos k (X := X)
    omega
  obtain ⟨s, hs⟩ := (Scheme.Modules.finrank_cohomology_zero_pos_iff_of_isProper k L.obj).mp hpos
  obtain ⟨D, hD, hclass, hd⟩ := L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero k s hs
  have hdeg : (D.subschemeι ≫ f).finrank = 1 := by
    rw [hL] at hd
    have ht : (D.subschemeι ≫ f).finrank default = 1 := by exact_mod_cast hd.symm
    exact (Function.funext_iff_of_subsingleton default default).mp ht
  have hrel : D.IsRelativeEffectiveCartier f :=
    (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier D f).mpr hD
  obtain ⟨p, hp, rfl⟩ := hrel.exists_comp_eq_id_and_ker_eq_iff_finrank_eq_one.mpr hdeg
  exact ⟨p, hp, by rw [hclass, inv_inv]⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
