/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Norm.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pushforward.Degree

/-!
# Degree of the norm of a line bundle

The determinant norm along a finite flat morphism to a proper integral curve over a field
preserves the Euler-characteristic degree. The two direct images defining the norm have the
same rank, so their structure-sheaf correction terms cancel. The source need not be integral.
The base-change formula gives the same degree identity on each residue fibre that is a proper
integral curve.

## Main declarations

* `LineBundleClass.eulerDegree_norm`: the norm preserves degree over the ground field.
* `AlgebraicGeometry.Scheme.Hom.eulerDegree_pullback_norm_fiber`: the norm preserves degree on a
  residue fibre.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

section Field

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f]

/-- The norm preserves the degree of a line-bundle class along a finite flat morphism to a
proper integral curve over a field. -/
@[simp] theorem eulerDegree_norm [LocallyOfFinitePresentation f] (a : LineBundleClass X) :
    eulerDegree k (norm f a) = eulerDegree k a := by
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  let y₀ : Y := Classical.choice (inferInstance : Nonempty Y)
  have hn (y : Y) : f.finrank y = f.finrank y₀ :=
    f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y y₀
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [norm_mk_eq_div, div_eq_mul_inv, eulerDegree_mul_of_isIntegral, eulerDegree_inv_of_isIntegral,
    ← InvertibleSheaf.pushforwardDetFunctor_obj f L,
    ← InvertibleSheaf.pushforwardDetFunctor_obj f (InvertibleSheaf.trivial X),
    eulerDegree_mk, eulerDegree_mk, eulerDegree_mk,
    InvertibleSheaf.eulerDegree_pushforwardDetFunctor_obj k f hn,
    InvertibleSheaf.eulerDegree_pushforwardDetFunctor_obj k f hn, InvertibleSheaf.eulerDegree_def]
  ring

end Field

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry LineBundleClass

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f]
  [LocallyOfFinitePresentation f] (p : Y ⟶ S) (s : S)

/-- On a residue fibre that is a proper integral curve, restricting the norm preserves the
degree of the restriction of the original line bundle to the source fibre. -/
theorem eulerDegree_pullback_norm_fiber (a : LineBundleClass X)
    (hCurve : letI := p.fiberOverSpecResidueField s
      (p.fiber s).IsCurveOver (S.residueField s)) :
    letI := p.fiberOverSpecResidueField s
    letI := (f ≫ p).fiberOverSpecResidueField s
    eulerDegree (S.residueField s) (pullback (p.fiberι s) (norm f a)) =
      eulerDegree (S.residueField s) (pullback ((f ≫ p).fiberι s) a) := by
  let _ := p.fiberOverSpecResidueField s
  let _ := (f ≫ p).fiberOverSpecResidueField s
  let : (p.fiber s).IsCurveOver (S.residueField s) := hCurve
  have H := (f.isPullback_fiberCompMap p s).flip
  have : IsFinite (f.fiberCompMap p s) := MorphismProperty.of_isPullback H ‹IsFinite f›
  have : Flat (f.fiberCompMap p s) := MorphismProperty.of_isPullback H ‹Flat f›
  have : LocallyOfFinitePresentation (f.fiberCompMap p s) :=
    MorphismProperty.of_isPullback H ‹LocallyOfFinitePresentation f›
  have : (f.fiberCompMap p s).IsOver (Spec (.of (S.residueField s))) :=
    ⟨f.fiberCompMap_fiberToSpecResidueField p s⟩
  rw [norm_baseChange f H, eulerDegree_norm]

end AlgebraicGeometry.Scheme.Hom
