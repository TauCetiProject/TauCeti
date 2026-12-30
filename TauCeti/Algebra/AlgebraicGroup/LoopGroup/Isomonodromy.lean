/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.GaugeGroupoid
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Isomonodromy

/-!
# Isomonodromy groupoids on the punctured formal disc

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`. Suppose that every commutative `k`-algebra `R` is given a set `F R` of parameters and a family
of connections `d + c x dt`, `x ∈ F R`, on the trivial `G`-torsor over the punctured disc
`Spec R⸨t⸩`, naturally in `R`. Then the isomonodromy groupoids of these families
(`Derivation.IsomonodromyGroupoid`) form a functor from commutative `k`-algebras, nonreduced ones
included, to groupoids (`TauCeti.HopfAlgebra.isomonodromyGroupoidFunctor`): an arrow `x ⟶ y` over
`R` is a loop `g ∈ G(R⸨t⸩)` with `gauge g (c x) = c y`. It comes with a natural transformation to
the gauge groupoid functor (`TauCeti.HopfAlgebra.isomonodromyGroupoidToGauge`), which is fully
faithful over every `R` by `Derivation.IsomonodromyGroupoid.fullyFaithfulToGaugeGroupoid`.

For the functor of opers on the trivial torsor
(`TauCeti.HopfAlgebra.operIsomonodromyGroupoidFunctor`) this is the groupoid `Isom_Op` of Frenkel
and Gaitsgory before opers are identified along oper isomorphisms.

## Main definitions

* `TauCeti.HopfAlgebra.isomonodromyGroupoidFunctor`: the functor `R ↦` the isomonodromy groupoid
  over `R`.
* `TauCeti.HopfAlgebra.isomonodromyGroupoidToGauge`: the comparison with
  `TauCeti.HopfAlgebra.gaugeGroupoidFunctor`.

## Main results

* `TauCeti.HopfAlgebra.isIsofibration_isomonodromyGroupoidFunctor_map_iff`: base change along
  `R ⟶ S` is an isofibration exactly when isomorphisms between members of the family lift from
  `S` to `R`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.1.
-/

public section

open CategoryTheory Derivation
open scoped LaurentSeries

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {F : CommAlgCat.{w} k ⥤ Type (max v w)}
  (c : ∀ R : CommAlgCat.{w} k, F.obj R → Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))
  (hc : ∀ {R S : CommAlgCat.{w} k} (f : R ⟶ S) (x : F.obj R),
    mapValue (HahnSeries.mapAlgHom f.hom) (c R x) = c S (F.map f x))

/-- **The isomonodromy groupoid functor** of a natural family `c` of connections on the punctured
formal disc, with parameters in `F`: it sends a commutative `k`-algebra `R` to the groupoid whose
objects are the parameters `x ∈ F R` and whose arrows `x ⟶ y` are the loops `g ∈ G(R⸨t⸩)` with
`gauge g (c x) = c y`, and a morphism of algebras to base change. -/
@[expose] noncomputable def isomonodromyGroupoidFunctor :
    CommAlgCat.{w} k ⥤ Grpd.{max v w, max v w} where
  obj R := Grpd.of ((relativeLaurentSeriesDerivation k R).IsomonodromyGroupoid (c R))
  map {R S} f := IsomonodromyGroupoid.map (c := c R) (c' := c S) (HahnSeries.mapAlgHom f.hom)
    (relativeLaurentSeriesDerivation_mapAlgHom f.hom) (fun x ↦ F.map f x) (hc f)
  map_id R := (IsomonodromyGroupoid.map_congr _ _ _ _
    (by rw [CommAlgCat.hom_id, HahnSeries.mapAlgHom_id]) (by ext; simp)).trans
      (IsomonodromyGroupoid.map_id _ (c R))
  map_comp f g := (IsomonodromyGroupoid.map_congr _ _ _ _
    (by ext; simp) (by ext; simp)).trans
      (IsomonodromyGroupoid.map_comp _ _ _ (hc f) _ _ _ (hc g)).symm

/-- Over `R` the functor takes the value the isomonodromy groupoid of the family `c R`. -/
lemma isomonodromyGroupoidFunctor_obj (R : CommAlgCat.{w} k) :
    (isomonodromyGroupoidFunctor c hc).obj R =
      Grpd.of ((relativeLaurentSeriesDerivation k R).IsomonodromyGroupoid (c R)) :=
  (rfl)

/-- Base change along `f : R ⟶ S` acts on parameters as `F.map f`. -/
@[simp]
lemma isomonodromyGroupoidFunctor_map_obj_objEquiv {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    (x : F.obj R) :
    ((isomonodromyGroupoidFunctor c hc).map f).obj
        (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) (c R) x) =
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (c S) (F.map f x) :=
  IsomonodromyGroupoid.map_obj_objEquiv _ _ _ _ x

/-- Base change along `f : R ⟶ S` acts on gauge transformations as the loop group functor
`LG(f) : LG(R) → LG(S)`. -/
@[simp]
lemma gauge_isomonodromyGroupoidFunctor_map {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    {a b : (isomonodromyGroupoidFunctor c hc).obj R} (g : a ⟶ b) :
    IsomonodromyGroupoid.gauge (((isomonodromyGroupoidFunctor c hc).map f).map g) =
      (loopGroup k H).map f (IsomonodromyGroupoid.gauge g) :=
  IsomonodromyGroupoid.gauge_map _ _ _ _ g

/-- **When isomorphisms of connections lift along `f`.** Base change along `f : R ⟶ S` is an
isofibration exactly when every loop `g ∈ G(S⸨t⸩)` that takes the base change of `c x` to a member
`c y` of the family over `S` lifts to a loop over `R` that takes `c x` to a member of the family
with parameter above `y`. -/
lemma isIsofibration_isomonodromyGroupoidFunctor_map_iff {R S : CommAlgCat.{w} k} (f : R ⟶ S) :
    ((isomonodromyGroupoidFunctor c hc).map f).IsIsofibration ↔
      ∀ (x : F.obj R) (y : F.obj S) (g : (loopGroup k H).obj S),
        (relativeLaurentSeriesDerivation k S).pointGauge g
            (mapValue (HahnSeries.mapAlgHom f.hom) (c R x)) = c S y →
          ∃ (x' : F.obj R) (g' : (loopGroup k H).obj R),
            (relativeLaurentSeriesDerivation k R).pointGauge g' (c R x) = c R x' ∧
              F.map f x' = y ∧ (loopGroup k H).map f g' = g :=
  IsomonodromyGroupoid.isIsofibration_map_iff _ _ _ (hc f)

/-- **The comparison with the gauge groupoid functor**: over `R` it is the fully faithful functor
`Derivation.IsomonodromyGroupoid.toGaugeGroupoid`, sending a parameter to its connection. -/
noncomputable def isomonodromyGroupoidToGauge :
    isomonodromyGroupoidFunctor c hc ⟶ gaugeGroupoidFunctor k H where
  app R := IsomonodromyGroupoid.toGaugeGroupoid (relativeLaurentSeriesDerivation k R) (c R)
  naturality _ _ f := IsomonodromyGroupoid.map_comp_toGaugeGroupoid _ _ _ (hc f)

lemma isomonodromyGroupoidToGauge_app (R : CommAlgCat.{w} k) :
    (isomonodromyGroupoidToGauge c hc).app R =
      IsomonodromyGroupoid.toGaugeGroupoid (relativeLaurentSeriesDerivation k R) (c R) :=
  (rfl)

/-- The comparison sends a parameter to its connection. -/
@[simp]
lemma isomonodromyGroupoidToGauge_app_obj_objEquiv (R : CommAlgCat.{w} k) (x : F.obj R) :
    ((isomonodromyGroupoidToGauge c hc).app R).obj
        (IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) (c R) x) =
      GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) (c R x) :=
  IsomonodromyGroupoid.toGaugeGroupoid_obj_objEquiv x

/-- The comparison does not change the gauge transformations. -/
@[simp]
lemma gauge_isomonodromyGroupoidToGauge_app_map (R : CommAlgCat.{w} k)
    {a b : (isomonodromyGroupoidFunctor c hc).obj R} (g : a ⟶ b) :
    GaugeGroupoid.gauge (((isomonodromyGroupoidToGauge c hc).app R).map g) =
      IsomonodromyGroupoid.gauge g :=
  IsomonodromyGroupoid.gauge_toGaugeGroupoid_map g

end TauCeti.HopfAlgebra
