/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.RationalPoint.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Criterion
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.One
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness

/-!
# Degrees of line bundles on curves with a rational point

On a smooth proper geometrically connected curve, a rational point yields a divisor of degree
one. Its integer multiples yield line-bundle classes of every degree. On any smooth proper
curve the bundle of `n` times a rational point has degree `n`. If the curve is connected,
the bundle is ample for positive `n`, and in genus at most one every line bundle of degree
one comes from a rational point.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  {s : Spec (.of k) ⟶ X} (hs : s ≫ X ↘ Spec (.of k) = 𝟙 _)

/-- On a smooth proper curve the line bundle of `n` times a rational point has degree `n`. -/
theorem eulerDegree_mk_sectionDivisorLineBundle [IsProper (X ↘ Spec (.of k))] (n : ℕ) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk (sectionDivisorLineBundle hs n)) = n := by
  simpa only [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_id] using
    eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback hs n k
      (IsPullback.id_horiz (X ↘ Spec (.of k)))

/-- A positive multiple of a rational point on a smooth proper connected curve gives an
ample line bundle. -/
theorem isAmple_mk_sectionDivisorLineBundle [IsProper (X ↘ Spec (.of k))] [ConnectedSpace X]
    {n : ℕ} (hn : 0 < n) : (LineBundleClass.mk (sectionDivisorLineBundle hs n)).IsAmple := by
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  apply LineBundleClass.isAmple_of_eulerDegree_pos k
  rw [eulerDegree_mk_sectionDivisorLineBundle hs n]
  exact_mod_cast hn

end TauCeti.AlgebraicGeometry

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
  obtain ⟨s, hs⟩ := L.exists_ne_zero_of_finrank_le_eulerDegree k (by rw [hL]; exact_mod_cast hg)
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
