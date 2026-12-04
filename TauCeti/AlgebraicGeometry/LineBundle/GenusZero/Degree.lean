/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import TauCeti.AlgebraicGeometry.LineBundle.GenusZero.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.LineBundle.SerreDuality
import TauCeti.AlgebraicGeometry.RationalPoint.Degree
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The image of degree on a smooth curve of genus zero

On a smooth proper geometrically connected curve of genus zero, degree is surjective
when the curve has a rational point. When it has no rational point, the image is
exactly the even integers. A degree-one line bundle exists precisely when the curve
has a rational point.

The canonical line bundle has degree `-2`. An odd-degree class can therefore be
twisted to degree one, when the divisor criterion identifies the curve with the
projective line.
-/

public section

open AlgebraicGeometry CategoryTheory Order

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [proper : IsProper (X ↘ Spec (.of k))]
  [smooth : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [connected : GeometricallyConnected (X ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "f" => X ↘ S

/-- The structural map of the smooth curve is smooth. -/
private local instance genusZeroSmooth : Smooth f := SmoothOfRelativeDimension.smooth 1 f

/-- The smooth curve is a curve over its ground field. -/
private local instance genusZeroIsCurveOver : X.IsCurveOver k := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton f
  exact Scheme.IsCurveOver.of_smooth k X

/-- The first cohomology of the trivial bundle on the proper curve is finite-dimensional. -/
private local instance genusZeroFiniteDimensional :
    FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton f
  exact finiteDimensional_cohomology_one_trivial_of_smooth k X

include smooth connected in
private theorem withCurveInstances {P : Prop}
    (h : ∀ [IsIntegral X] [IsNoetherian X]
      [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
      [Fact (∀ x : X, coheight x ≤ 1)],
      IsFunctionField k X.functionField → IsIntegrallyClosedIn k X.functionField → P) : P := by
  obtain ⟨hI, hDVR, hdim, hF, hk⟩ :=
    InvertibleSheaf.high_degree_hypotheses_of_smooth (k := k) (X := X)
  have := Scheme.IsCurveOver.isNoetherian k X
  have : Fact (∀ x : X, coheight x ≤ 1) := ⟨hdim⟩
  exact h hF hk

private theorem exists_section_of_eulerDegree_eq_one
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {a : LineBundleClass X} (ha : eulerDegree k a = 1) :
    ∃ s : S ⟶ X, s ≫ f = 𝟙 S := by
  refine withCurveInstances (k := k) (X := X) ?_
  intro _ _ _ hdim _ hk
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨D, ⟨e⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim.out L
  rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_relativeDegree_of_smooth k e] at ha
  obtain ⟨i, hi⟩ := X.exists_iso_projectiveLine_of_genus_eq_zero_of_divisor_degree_eq_one
    hk hg (D := D) ha
  have h : i.inv ≫ f = projectiveLine k ↘ S := by
    rw [← hi.comp_over, Iso.inv_hom_id_assoc]
  refine ⟨projectiveLine.infinitySection k ≫ i.inv, ?_⟩
  rw [Category.assoc, h, projectiveLine.infinitySection_over]

/-- A smooth proper geometrically connected genus-zero curve has a rational point if and
only if it has a line-bundle class of degree one. -/
theorem exists_section_iff_exists_eulerDegree_eq_one_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    (∃ s : S ⟶ X, s ≫ f = 𝟙 S) ↔ ∃ a : LineBundleClass X, eulerDegree k a = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    exact eulerDegree_surjective_of_smooth_of_section hs 1
  · rintro ⟨a, ha⟩
    exact exists_section_of_eulerDegree_eq_one hg ha

private theorem exists_eulerDegree_eq_neg_two
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ∃ a : LineBundleClass X, eulerDegree k a = -2 := by
  refine withCurveInstances (k := k) (X := X) ?_
  intro _ _ _ hdim hF hk
  have := Scheme.IsSeparated.of_isSeparated f
  let hex := Scheme.IsCurveOver.valuativeCriterion_existence k X
  refine ⟨mk (InvertibleSheaf.canonicalBundle hex hdim.out hF hk), ?_⟩
  rw [eulerDegree_mk]
  have h := InvertibleSheaf.eulerDegree_canonicalBundle hex hdim.out hF hk
  simpa only [Scheme.genus_def, hg, Nat.cast_zero, mul_zero, zero_sub] using h

/-- The degrees of line bundles on a smooth proper geometrically connected curve of genus
zero without a rational point are precisely the even integers. -/
theorem mem_range_eulerDegree_iff_even_of_genus_eq_zero_of_no_section
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S ⟶ X, s ≫ f = 𝟙 S) (n : ℤ) :
    n ∈ Set.range (eulerDegree k : LineBundleClass X → ℤ) ↔ Even n := by
  refine withCurveInstances (k := k) (X := X) ?_
  intro _ _ _ _ _ _
  obtain ⟨c, hc⟩ := exists_eulerDegree_eq_neg_two hg
  constructor
  · rintro ⟨a, ha⟩
    by_contra hn
    obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hn
    have h : eulerDegree k (a * c ^ m) = 1 := by
      rw [eulerDegree_mul_of_smooth, eulerDegree_zpow k, ha, hc, hm]
      ring
    exact hs ((exists_section_iff_exists_eulerDegree_eq_one_of_genus_eq_zero hg).2 ⟨_, h⟩)
  · rintro ⟨m, rfl⟩
    refine ⟨c ^ (-m), ?_⟩
    rw [eulerDegree_zpow k, hc]
    ring

end TauCeti.AlgebraicGeometry.LineBundleClass
