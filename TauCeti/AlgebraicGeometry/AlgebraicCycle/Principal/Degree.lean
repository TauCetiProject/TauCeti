/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Norm
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic

/-!
# Degree of principal cycles

`Scheme.Hom.map_height_div_functionFieldMap`: along a finite dominant morphism `g : X ⟶ Y` of
integral schemes over a field, `g_* div(g^* r) = [K(X) : K(Y)] div r`. This is the case of a
pulled-back function of `Scheme.Hom.map_height_div_eq_div_norm`, whose norm is
`r ^ [K(X) : K(Y)]`. It reduces `AlgebraicCycle.degree_div` to the Weil divisor case on the
normalization.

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
  (g : X ⟶ Y) [IsFinite g] [IsDominant g]

/-- For a finite dominant map of integral schemes over a field, pushing forward the principal
cycle of the image of a rational function under the function-field map multiplies its principal
cycle by the function-field degree (Fulton, Proposition 1.4(b)). -/
lemma map_height_div_functionFieldMap (k : Type u) [Field k] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (r : Y.functionFieldˣ) :
    _root_.AlgebraicGeometry.AlgebraicCycle.map g height height
      (@div X _ (LocallyOfFiniteType.isLocallyNoetherian (g ≫ Y ↘ Spec (.of k)))
        (Units.map g.functionFieldMap.hom.toMonoidHom r)) =
        g.toRationalMap.topologicalDegree •
          @div Y _ (LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))) r := by
  let _ := g.functionFieldMap.hom.toAlgebra
  let _ : X.Over (Spec (.of k)) := ⟨g ≫ Y ↘ Spec (.of k)⟩
  have : g.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (g ≫ Y ↘ Spec (.of k)))
  -- A finite morphism has finite residue extensions, so it preserves the height of the generic
  -- point, which is the dimension.
  have hdim : topologicalKrullDim X = topologicalKrullDim Y := by
    rw [← (genericPoint_spec X).height_eq_topologicalKrullDim,
      ← (genericPoint_spec Y).height_eq_topologicalKrullDim, ← g.genericPoint_eq_of_isDominant,
      TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero k g
        ((g.residueDegree_ne_zero_iff _).mpr (g.quasiFiniteAt _).finite_residueField)]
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
  have hdeg := IsModification.topologicalDegree_toRationalMap ν
  have hr := ν.map_height_div_functionFieldMap k r
  rw [hdeg, one_nsmul] at hr
  rw [← hr, degree_map_height k ν, ← AlgebraicCycle.toAlgebraicCycle_principalDivisor,
    SchemeWeilDivisor.degree_toAlgebraicCycle]
  exact SchemeWeilDivisor.relativeDegree_principalDivisor k
    (_root_.AlgebraicGeometry.Scheme.IsCurveOver.coheight_le_one (k := k)) _

end TauCeti.AlgebraicGeometry
