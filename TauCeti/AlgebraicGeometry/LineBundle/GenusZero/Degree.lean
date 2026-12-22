/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GenusZero.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Curves.Differentials
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Curves.Degree.RationalPoint
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The image of degree on a smooth curve of genus zero

Euler degree is injective on a smooth proper geometrically connected curve of genus zero,
and on every field-valued base change of that curve. A degree-one class exists exactly when
the curve has a rational point. For a curve without a rational point, the image is the even
integers. The surjectivity result in the presence of a rational point is
`LineBundleClass.eulerDegree_surjective_of_smooth_of_section` in
`TauCeti.AlgebraicGeometry.Curves.Degree.RationalPoint`.

A degree-two effective Cartier divisor always exists; without a rational point every effective
Cartier divisor has even degree.

The canonical line bundle has degree `-2`. Twisting an odd-degree class by an
appropriate power of the canonical bundle gives degree one. The degree-one
line-bundle criterion then gives a rational point.

## References

* The Stacks Project, Section 53.10 (Tag 0C6L), Lemma 53.10.2 (Tag 0C6T)
  and Proposition 53.10.4 (Tag 0C6U).
* The Stacks Project, Lemma 53.8.3 (Tag 0C19) for the degree of the dualizing sheaf.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [proper : IsProper (X ↘ Spec (.of k))]
  [smooth : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [connected : GeometricallyConnected (X ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "f" => X ↘ S

/-- Euler degree is injective on a smooth proper geometrically connected curve of genus zero. -/
theorem eulerDegree_injective_of_smooth_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    Function.Injective (eulerDegree k : LineBundleClass X → ℤ) := by
  refine InvertibleSheaf.smoothCurveInstancesElim (k := k) (X := X) ?_
  intro _ _ _ _ _ _ _ _ _
  exact eulerDegree_injective_of_genus_eq_zero (Scheme.IsCurveOver.coheight_le_one (k := k))
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective
    ((Scheme.genus_def k X).trans hg)

/-- Euler degree is injective after field base change of a smooth proper geometrically
connected curve of genus zero. -/
theorem eulerDegree_fieldValuedBaseChange_injective_of_smooth_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) :
    letI : (Limits.pullback g f).Over (Spec (.of K)) := ⟨Limits.pullback.fst g f⟩
    Function.Injective (eulerDegree K : LineBundleClass (Limits.pullback g f) → ℤ) := by
  let Y := Limits.pullback g f
  let _ : Y.Over (Spec (.of K)) := ⟨Limits.pullback.fst g f⟩
  let _ : Algebra k K := (Spec.preimage g).hom.toAlgebra
  have hg' : Spec.map (CommRingCat.ofHom (algebraMap k K)) = g := Spec.map_preimage g
  have H : IsPullback (Limits.pullback.snd g f) (Y ↘ Spec (.of K)) f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    hg'.symm ▸ (IsPullback.of_hasPullback g f).flip
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper (Limits.pullback.fst g f))
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst g f))
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.fst g f))
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  exact eulerDegree_injective_of_smooth_of_genus_eq_zero
    ((finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth H).trans hg)

/-- A smooth proper geometrically connected genus-zero curve has a rational point if and
only if it has a line-bundle class of degree one. -/
theorem exists_section_iff_exists_eulerDegree_eq_one_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    (∃ s : S ⟶ X, s ≫ f = 𝟙 S) ↔ ∃ a : LineBundleClass X, eulerDegree k a = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    exact eulerDegree_surjective_of_smooth_of_section hs 1
  · rintro ⟨a, ha⟩
    obtain ⟨L, rfl⟩ := mk_surjective a
    rw [eulerDegree_mk] at ha
    have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
    obtain ⟨s, hs, _⟩ := L.exists_point_of_eulerDegree_eq_one (hg.le.trans (Nat.zero_le 1)) ha
    exact ⟨s, hs⟩

private theorem exists_eulerDegree_eq_neg_two
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ∃ a : LineBundleClass X, eulerDegree k a = -2 := by
  refine ⟨mk (InvertibleSheaf.relativeDifferentials k X), ?_⟩
  simpa only [eulerDegree_mk, Scheme.genus_def, hg, Nat.cast_zero, mul_zero, zero_sub] using
    eulerDegree_relativeDifferentials_of_smooth (k := k) (X := X)

/-- The degrees of line bundles on a smooth proper geometrically connected curve of genus
zero without a rational point are precisely the even integers. -/
theorem mem_range_eulerDegree_iff_even_of_genus_eq_zero_of_no_section
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S ⟶ X, s ≫ f = 𝟙 S) (n : ℤ) :
    n ∈ Set.range (eulerDegree k : LineBundleClass X → ℤ) ↔ Even n := by
  refine InvertibleSheaf.smoothCurveInstancesElim (k := k) (X := X) ?_
  intro _ _ _ _ _ _ _ _ _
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

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "f₀" => X ↘ S₀

/-- A smooth proper geometrically connected genus-zero curve has an effective Cartier divisor of
degree two. -/
theorem exists_isEffectiveCartier_finrank_eq_two_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0) :
    ∃ I : X.IdealSheafData, I.IsEffectiveCartier ∧ (I.subschemeι ≫ f₀).finrank default = 2 := by
  refine InvertibleSheaf.smoothCurveInstancesElim (k := k) (X := X) ?_
  intro _ _ _ _ _ _ _ _ _
  -- A line-bundle class of degree two exists with or without a rational point.
  obtain ⟨c, hc⟩ : ∃ c : LineBundleClass X, c.eulerDegree k = 2 := by
    by_cases hs : ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀
    · obtain ⟨s, hs⟩ := hs
      exact LineBundleClass.eulerDegree_surjective_of_smooth_of_section hs 2
    · exact (LineBundleClass.mem_range_eulerDegree_iff_even_of_genus_eq_zero_of_no_section
        hg hs 2).2 even_two
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [LineBundleClass.eulerDegree_mk] at hc
  -- By Riemann–Roch it has a nonzero section, whose zero divisor has degree two.
  obtain ⟨s, hs⟩ := L.exists_ne_zero_of_finrank_lt_eulerDegree k (by rw [hg, hc]; norm_num)
  obtain ⟨I, hI, -, hd⟩ := L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero k s hs
  exact ⟨I, hI, by omega⟩

/-- On a smooth proper geometrically connected genus-zero curve without a rational point, every
effective Cartier divisor has even degree. -/
theorem even_finrank_of_isEffectiveCartier_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (hs : ¬ ∃ s : S₀ ⟶ X, s ≫ f₀ = 𝟙 S₀) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    Even ((I.subschemeι ≫ f₀).finrank default) := by
  refine InvertibleSheaf.smoothCurveInstancesElim (k := k) (X := X) ?_
  intro _ _ _ _ _ _ _ _ _
  have := hI.isFinite_subschemeι_comp (f := f₀)
  rw [← Int.even_natCast]
  rw [← hI.eulerDegree_inv_mk_toInvertibleSheaf k I default]
  exact (LineBundleClass.mem_range_eulerDegree_iff_even_of_genus_eq_zero_of_no_section
    hg hs _).1 ⟨_, rfl⟩

end AlgebraicGeometry.Scheme.IdealSheafData
