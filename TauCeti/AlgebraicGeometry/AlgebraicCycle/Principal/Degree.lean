/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Norm
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic

/-!
# Degree of principal cycles

`Scheme.Hom.map_height_div_functionFieldMap_of_topologicalKrullDim_eq`: along a proper dominant
morphism `g : X ⟶ Y` of integral schemes of the same dimension over a field,
`g_* div(g^* r) = [K(X) : K(Y)] div r`. This is the case of a pulled-back function of
`Scheme.Hom.map_height_div_eq_div_norm`, whose norm is `r ^ [K(X) : K(Y)]`.

A modification `f : X' ⟶ X` of integral schemes locally of finite type over a field preserves the
dimension and the function field, so `f_* div(f^* r) = div r`
(`IsModification.map_height_div_functionFieldMap`).
Applied to the normalization of `X` in its function field, which is finite and birational, this
reduces `AlgebraicCycle.degree_div`, the vanishing of the degree of a principal cycle on a proper
integral curve, to the Weil divisor case.

## References

* W. Fulton, *Intersection Theory*, 2nd ed. (1998), Proposition 1.4 and Theorem 1.4.
* The Stacks Project, Tags [02R3](https://stacks.math.columbia.edu/tag/02R3),
  [02S0](https://stacks.math.columbia.edu/tag/02S0), and
  [0AZ0](https://stacks.math.columbia.edu/tag/0AZ0).
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.AlgebraicCycle (div)
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (g : X ⟶ Y) [IsProper g] [IsDominant g]

/-- For a proper dominant map of integral schemes of the same dimension over a field, pushing
forward the principal cycle of the image of a rational function under the function-field map
multiplies its principal cycle by the function-field degree (Fulton, Proposition 1.4(b)). -/
lemma map_height_div_functionFieldMap_of_topologicalKrullDim_eq (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y) (r : Y.functionFieldˣ) :
    _root_.AlgebraicGeometry.AlgebraicCycle.map g height height
      (@div X _ (LocallyOfFiniteType.isLocallyNoetherian (g ≫ Y ↘ Spec (.of k)))
        (Units.map g.functionFieldMap.hom.toMonoidHom r)) =
        g.toRationalMap.topologicalDegree •
          @div Y _ (LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))) r := by
  let _ := g.functionFieldMap.hom.toAlgebra
  refine induced_over (Spec (.of k)) g fun {_ _ _} ↦ ?_
  -- The norm of a function pulled back from `K(Y)` is its power to the degree `[K(X) : K(Y)]`.
  have hnorm : Units.map (Algebra.norm Y.functionField)
      (Units.map g.functionFieldMap.hom.toMonoidHom r) = r ^ g.toRationalMap.topologicalDegree := by
    ext
    rw [Units.coe_map, Units.coe_map, RingHom.coe_toMonoidHom,
      Units.val_pow_eq_pow_val, g.toRationalMap.topologicalDegree_eq_finrank
        (by rw [Hom.functionFieldMap_toRationalMap, RingHom.algebraMap_toAlgebra]),
      ← Algebra.norm_algebraMap (r : Y.functionField), RingHom.algebraMap_toAlgebra]
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  rw [map_height_div_eq_div_norm k g hdim, hnorm,
    TauCeti.AlgebraicGeometry.AlgebraicCycle.div_pow]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

/-- For a modification `f : X' ⟶ X` of integral schemes locally of finite type over a field, for
instance a blow-up or a finite normalization, the divisor of a rational function on `X` is the
pushforward of the divisor of its pullback: `f_* div(f^* r) = div r`. -/
theorem IsModification.map_height_div_functionFieldMap {X' X : Scheme.{u}} [IsIntegral X']
    [IsIntegral X] (f : X' ⟶ X) [IsModification f] (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsLocallyNoetherian X'] [IsLocallyNoetherian X]
    (r : X.functionFieldˣ) :
    _root_.AlgebraicGeometry.AlgebraicCycle.map f height height
        (AlgebraicCycle.div (Units.map f.functionFieldMap.hom.toMonoidHom r)) =
      AlgebraicCycle.div r := by
  have h := f.map_height_div_functionFieldMap_of_topologicalKrullDim_eq k
    ((IsModification.birational f).topologicalKrullDim_eq_of_locallyOfFiniteType
      (f ≫ X ↘ Spec (.of k)) (X ↘ Spec (.of k))) r
  rwa [IsModification.topologicalDegree_toRationalMap f, one_nsmul] at h

open _root_.AlgebraicGeometry.AlgebraicCycle in
/-- A principal cycle on a proper integral curve over a field has degree zero. The reduction to
the normalization uses Fulton's Proposition 1.4(b).
See also Stacks Project, Section 42.41 (Tag 0AZ0). -/
@[simp]
lemma AlgebraicCycle.degree_div (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsCurveOver k] [CompactSpace X] (r : X.functionFieldˣ) :
    degree (X ↘ Spec (.of k))
      (@AlgebraicCycle.div X _ (LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))) r) =
        0 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  let Y := (X.fromSpecStalk (genericPoint X)).normalization
  let _ : Y.Over (Spec (.of k)) := ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Y.IsCurveOver k := inferInstanceAs
    ((X.fromSpecStalk (genericPoint X)).normalization.IsCurveOver k)
  have : IsRegular Y := Scheme.IsCurveOver.isRegular_normalization k
  have : IsNoetherian Y := _root_.AlgebraicGeometry.Scheme.IsCurveOver.isNoetherian k Y
  rw [← IsModification.map_height_div_functionFieldMap ν k r, degree_map_height k ν,
    ← AlgebraicCycle.toAlgebraicCycle_principalDivisor, SchemeWeilDivisor.degree_toAlgebraicCycle]
  exact SchemeWeilDivisor.relativeDegree_principalDivisor k
    (_root_.AlgebraicGeometry.Scheme.IsCurveOver.coheight_le_one (k := k)) _

end TauCeti.AlgebraicGeometry
