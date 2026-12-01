/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# The gauge groupoid of connections on the punctured formal disc

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`. For a commutative `k`-algebra `R`, a connection on the trivial `G`-torsor over the punctured
formal disc `Spec R⸨t⸩` is `d + A dt` with `A` a tangent vector in `Lie(G)(R⸨t⸩)`, and the loop
group `LG(R) = G(R⸨t⸩)` acts on these connections by gauge transformations
`gauge g A = Ad g A - (dg) g⁻¹`. Here `d/dt` is the relative derivative of `R⸨t⸩`, which kills
`R` (`TauCeti.relativeLaurentSeriesDerivation`).

The **gauge groupoid** of `G` over `R` is the action groupoid of this gauge action
(`Derivation.GaugeGroupoid`): an arrow `A ⟶ A'` is a loop `g ∈ LG(R)` with `gauge g A = A'`, and
the composite of `g` followed by `h` is `h * g`. A `k`-algebra map `f : R → S` commutes with
`d/dt` coefficientwise, so it induces a base-change functor from the gauge groupoid over `R` to
that over `S`, acting on loops as `LG(f)`. Base change is strictly functorial, so the gauge
groupoids form a functor `TauCeti.HopfAlgebra.gaugeGroupoidFunctor k H` from commutative
`k`-algebras, nonreduced ones included, to groupoids.

When `R` has no additive torsion, for instance when `R` is a `ℚ`-algebra, nonreduced ones
included, a constant of `d/dt` in `R⸨t⸩` lies in `R`. So the loops fixing the trivial connection
`d` are the constant loops, and the automorphism group of `d` in the gauge groupoid is `G(R)`.
Without this hypothesis it fails: over `𝔽_p` the nonconstant loop `t ^ p` of `𝔾ₘ` is horizontal.

## Main definitions

* `TauCeti.HopfAlgebra.gaugeGroupoidFunctor k H`: the functor `R ↦` the gauge groupoid of `G`
  over `R⸨t⸩`, from commutative `k`-algebras to groupoids.

* `TauCeti.HopfAlgebra.constantLoopMulEquivAutZero R`: for `R` without additive torsion, the
  automorphism group of the trivial connection is `G(R)`, acting by constant loops.

## Main results

* `TauCeti.HopfAlgebra.gauge_gaugeGroupoidFunctor_map`: base change along `f : R → S` acts on
  gauge transformations as the loop group `LG(f)`.
* `TauCeti.HopfAlgebra.pointGaugeStabilizer_relativeLaurentSeriesDerivation_zero`: for `R`
  without additive torsion, the loops fixing the trivial connection are the constant loops.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §1.1 and §4.3, (4.5).
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.6, (1.2-7).
-/

public section

open CategoryTheory
open scoped LaurentSeries

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable (k : Type u) [CommRing k] (H : Type v) [CommRing H] [_root_.HopfAlgebra k H]

/-- **The gauge groupoid functor** of the affine group with coordinate Hopf algebra `H`: it sends
a commutative `k`-algebra `R` to the action groupoid of the gauge action of the loop group
`G(R⸨t⸩)` on connections `d + A dt` on the punctured formal disc over `R`, and a morphism
`f : R ⟶ S` to base change along `f` applied to the coefficients. -/
@[expose] noncomputable def gaugeGroupoidFunctor :
    CommAlgCat.{w} k ⥤ Grpd.{max v w, max v w} where
  obj R := Grpd.of ((relativeLaurentSeriesDerivation k R).GaugeGroupoid H)
  map f := Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom f.hom) _
    (relativeLaurentSeriesDerivation_mapAlgHom f.hom)
  map_id R := by
    have h : HahnSeries.mapAlgHom (Γ := ℤ) (𝟙 R : R ⟶ R).hom = AlgHom.id k R⸨X⸩ := by
      ext; simp
    simp only [h]
    exact Derivation.GaugeGroupoid.map_id _ H
  map_comp f g := by
    have h : HahnSeries.mapAlgHom (Γ := ℤ) (f ≫ g).hom =
        (HahnSeries.mapAlgHom g.hom).comp (HahnSeries.mapAlgHom f.hom) := by
      ext; simp
    simp only [h]
    exact (Derivation.GaugeGroupoid.map_comp _ _ _ _ _ _).symm

/-- The gauge groupoid over `R` is that of the relative derivative of `R⸨t⸩`. -/
lemma gaugeGroupoidFunctor_obj (R : CommAlgCat.{w} k) :
    (gaugeGroupoidFunctor k H).obj R =
      Grpd.of ((relativeLaurentSeriesDerivation k R).GaugeGroupoid H) :=
  (rfl)

/-- Base change along `f : R ⟶ S` sends the connection `A` to `f ∘ A`, with `f` applied to the
coefficients. -/
@[simp]
lemma gaugeGroupoidFunctor_map_obj_objEquiv {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) :
    ((gaugeGroupoidFunctor k H).map f).obj
        (Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) A) =
      Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k S)
        (Derivation.mapValue (HahnSeries.mapAlgHom f.hom) A) :=
  Derivation.GaugeGroupoid.map_obj_objEquiv _ _ _ A

/-- Base change along `f : R ⟶ S` acts on gauge transformations as the loop group functor
`LG(f) : LG(R) → LG(S)`. -/
@[simp]
lemma gauge_gaugeGroupoidFunctor_map {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    {a b : (gaugeGroupoidFunctor k H).obj R} (x : a ⟶ b) :
    Derivation.GaugeGroupoid.gauge (((gaugeGroupoidFunctor k H).map f).map x) =
      (loopGroup k H).map f (Derivation.GaugeGroupoid.gauge x) :=
  Derivation.GaugeGroupoid.gauge_map _ _ _ x

section Stabilizer

variable {k H} (R : Type w) [CommRing R] [Algebra k R]

/-- The inclusion of constants `R → R⸨t⸩` is injective: under the coefficientwise algebra
structure it is `HahnSeries.C`. -/
private lemma toAlgHom_laurentSeries_injective :
    Function.Injective (IsScalarTower.toAlgHom k R R⸨X⸩) :=
  fun _ _ h => HahnSeries.C_injective h

/-- **Horizontal loops are constant** in the absence of additive torsion, for instance over a
`ℚ`-algebra, nonreduced ones included: the gauge stabilizer of the trivial connection `d` on the
punctured disc over `R` is the group `G(R)` of constant loops. -/
theorem pointGaugeStabilizer_relativeLaurentSeriesDerivation_zero [IsAddTorsionFree R] :
    (relativeLaurentSeriesDerivation k R).pointGaugeStabilizer (H := H) 0 =
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom k R R⸨X⸩)).range := by
  ext g
  rw [Derivation.mem_pointGaugeStabilizer_zero_iff, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    AlgHom.mem_mrange_mapValue_iff (toAlgHom_laurentSeries_injective R), LinearMap.ext_iff]
  exact forall_congr' fun h => by
    simpa [HahnSeries.algebraMap_apply] using
      _root_.LaurentSeries.derivative_eq_zero_iff_exists_C (f := g.ofConv h)

/-- **The automorphisms of the trivial connection** `d` on the punctured disc over a ring `R`
without additive torsion are the constant loops: the automorphism group of `d` in the gauge
groupoid is `G(R)`. -/
noncomputable def constantLoopMulEquivAutZero [IsAddTorsionFree R] :
    WithConv (H →ₐ[k] R) ≃*
      Aut (Derivation.GaugeGroupoid.objEquiv (H := H) (relativeLaurentSeriesDerivation k R) 0) :=
  ((MonoidHom.ofInjective
      (AlgHom.mapValue_injective (R := k) (H := H) (toAlgHom_laurentSeries_injective R))).trans
    (MulEquiv.subgroupCongr
      (pointGaugeStabilizer_relativeLaurentSeriesDerivation_zero R).symm)).trans
    (Derivation.GaugeGroupoid.stabilizerMulEquivAut _ 0)

/-- The automorphism of the trivial connection given by a point `g ∈ G(R)` is the constant
loop `g`. -/
@[simp]
theorem gauge_constantLoopMulEquivAutZero_hom [IsAddTorsionFree R] (g : WithConv (H →ₐ[k] R)) :
    Derivation.GaugeGroupoid.gauge (constantLoopMulEquivAutZero R g).asIso.hom =
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) g := by
  simp [constantLoopMulEquivAutZero, MonoidHom.ofInjective_apply]

/-- The point of `G(R)` behind an automorphism `e` of the trivial connection is the constant loop
labelling `e`. -/
theorem mapValue_constantLoopMulEquivAutZero_symm_apply [IsAddTorsionFree R]
    (e : Aut (Derivation.GaugeGroupoid.objEquiv (H := H) (relativeLaurentSeriesDerivation k R) 0)) :
    AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) ((constantLoopMulEquivAutZero R).symm e) =
      Derivation.GaugeGroupoid.gauge e.asIso.hom := by
  rw [← gauge_constantLoopMulEquivAutZero_hom, MulEquiv.apply_symm_apply]

end Stabilizer

end TauCeti.HopfAlgebra
