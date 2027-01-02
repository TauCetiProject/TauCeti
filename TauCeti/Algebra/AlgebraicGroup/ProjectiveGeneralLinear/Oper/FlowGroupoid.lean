/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.CotangentArrow
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Regular.Locus
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic

/-!
# The groupoid of first-order flows of `PGL₂`-opers

Let `S` be a commutative `k`-algebra and `e ∈ S` a scalar of square zero. A continuous differential
`ξ` on the space of `PGL₂`-opers over `k` moves the oper over `S` with coordinate `p` along its
first-order flow `p ↦ p + e P_p(r ξ(p))` (`TauCeti.ProjectiveGeneralLinear.operFlow`), for the
bracket `r {·, ·}`. The flows for a fixed `e` add, so they are an action of the additive group of
differentials on the opers over `S`.

This file defines the action groupoid of the flows for the scalar `e`. Its objects are the opers
over `S`, and an arrow `p ⟶ q` is a differential `ξ` whose flow carries `p` to `q`. An arrow gives
the gauge transformation `1 - e x_v`, for the label `v = r ξ(p)`, and this is a functor to the
isomonodromy groupoid of all gauge transformations between opers over `S`. The functor is in general
not faithful: only `e ξ(p)` matters for the gauge transformation.

So data given for each differential separately, such as derivations of the completed enveloping
algebra at the critical level, become functions on the arrows of this groupoid, which can be
compared with data on gauge transformations by pulling the latter back.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operFlowArrow`: the gauge transformation of the flow of `ξ`, as
  an arrow to a target given up to equality.
* `TauCeti.ProjectiveGeneralLinear.OperFlowGroupoid r he`: the action groupoid of the flows, with
  its objects `OperFlowGroupoid.objEquiv`, its arrows `OperFlowGroupoid.homMk` and their
  differentials `OperFlowGroupoid.differential`.
* `TauCeti.ProjectiveGeneralLinear.OperFlowGroupoid.toIsomonodromyGroupoid`: the functor to the
  isomonodromy groupoid.

## Main results

* `TauCeti.ProjectiveGeneralLinear.operFlowArrow_zero`,
  `TauCeti.ProjectiveGeneralLinear.operFlowArrow_comp`,
  `TauCeti.ProjectiveGeneralLinear.inv_operFlowArrow`: the arrow is additive in `ξ`.
* `TauCeti.ProjectiveGeneralLinear.operFlowArrow_completedKoszulBracket`: the arrow of the bracket
  `[ξ, η]` for the scalar `e f` is the commutator path of the arrows of `ξ` and `η`.
* `TauCeti.ProjectiveGeneralLinear.OperFlowGroupoid.toIsomonodromyGroupoid_map_homMk`: the functor
  sends the arrow `homMk ξ h` to `TauCeti.ProjectiveGeneralLinear.operFlowArrow`, the gauge
  transformation of the flow of `ξ`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2–4.3, for the
  identification of the Lie algebroid of the isomonodromy groupoid with the cotangent sheaf of the
  space of opers.
-/

public section

noncomputable section

open CategoryTheory Derivation TauCeti.LaurentCoordinateAlgebra
open scoped LaurentSeries

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.ProjectiveGeneralLinear

universe u v

variable {k : Type u} {S : Type v} [CommRing k] [CommRing S] [Algebra k S] [Invertible (2 : S)]
  (r : k) {e : S} (he : e * e = 0)

/-- The action of the additive group of continuous differentials on the coordinates of opers over
`S`, by the first-order flows for a scalar `e` of square zero. -/
-- Not an instance, because it depends on `r` and on `e`.
abbrev operFlowMulAction : MulAction (Multiplicative (CompletedDifferential Unit k)) S⸨X⸩ where
  smul ξ p := operFlow r e ξ.toAdd p
  one_smul p := (congrArg (operFlow r e · p) toAdd_one).trans (operFlow_zero r e p)
  mul_smul ξ η p := (congrArg (operFlow r e · p) ((toAdd_mul ξ η).trans (add_comm _ _))).trans
    (operFlow_add r _ _ _ he)

variable {r} in
/-- **The arrow of a flow**: if the flow of `ξ` carries the oper with coordinate `x` to the one with
coordinate `y`, the arrow `x ⟶ y` of the isomonodromy groupoid given by the gauge transformation
`1 - e x_v`, for the label `v = r ξ(x)`. It is `TauCeti.ProjectiveGeneralLinear.cotangentOperArrow`
with a target which is given up to equality. -/
def operFlowArrow (ξ : CompletedDifferential Unit k) {x y : S⸨X⸩} (h : operFlow r e ξ x = y) :
    IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (operTangent k) x ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (operTangent k) y :=
  cotangentOperArrow r ξ x he ≫ eqToHom (congrArg _ h)

-- `no_index` is needed for the same reason as in `gauge_cotangentOperArrow`.
variable {r} in
/-- The arrow of a flow has the gauge transformation of
`TauCeti.ProjectiveGeneralLinear.cotangentOperArrow`. -/
@[simp]
theorem gauge_operFlowArrow (ξ : CompletedDifferential Unit k) {x y : S⸨X⸩}
    (h : operFlow r e ξ x = y) :
    IsomonodromyGroupoid.gauge (H := no_index _) (operFlowArrow he ξ h) =
      IsomonodromyGroupoid.gauge (cotangentOperArrow r ξ x he) := by
  rw [operFlowArrow, IsomonodromyGroupoid.gauge_comp, IsomonodromyGroupoid.gauge_eqToHom, one_mul]

/-- The arrow of the flow of `ξ` to its endpoint is
`TauCeti.ProjectiveGeneralLinear.cotangentOperArrow`. -/
@[simp]
theorem operFlowArrow_rfl (ξ : CompletedDifferential Unit k) (x : S⸨X⸩) :
    operFlowArrow he ξ (rfl : operFlow r e ξ x = _) = cotangentOperArrow r ξ x he :=
  IsomonodromyGroupoid.hom_ext (gauge_operFlowArrow he ξ rfl)

/-- The arrow of the differential `0` is the identity. -/
@[simp]
theorem operFlowArrow_zero (x : S⸨X⸩) : operFlowArrow he 0 (operFlow_zero r e x) = 𝟙 _ :=
  IsomonodromyGroupoid.hom_ext <| by simp

variable {r} in
/-- The arrow of `ξ + η` is the composite of the arrows of `ξ` and `η`. -/
theorem operFlowArrow_comp (ξ η : CompletedDifferential Unit k) {x y z : S⸨X⸩}
    (h : operFlow r e ξ x = y) (h' : operFlow r e η y = z) :
    operFlowArrow he ξ h ≫ operFlowArrow he η h' =
      operFlowArrow he (ξ + η) ((operFlow_add r ξ η x he).trans (h ▸ h')) := by
  subst h
  exact IsomonodromyGroupoid.hom_ext <| by
    rw [gauge_operFlowArrow, ← gauge_cotangentOperArrow_comp, IsomonodromyGroupoid.gauge_comp,
      IsomonodromyGroupoid.gauge_comp, gauge_operFlowArrow, gauge_operFlowArrow]

-- In the next two lemmas `no_index` is needed for the same reason as in `gauge_cotangentOperArrow`.
-- Without it `simp` does not apply them.
variable {r} in
/-- The arrow of `-ξ` is the inverse of the arrow of `ξ`. -/
@[simp]
theorem inv_operFlowArrow (ξ : CompletedDifferential Unit k) {x y : S⸨X⸩}
    (h : operFlow r e ξ x = y) :
    inv (C := no_index _) (X := no_index _) (Y := no_index _) (operFlowArrow he ξ h) =
      operFlowArrow he (-ξ) (h ▸ operFlow_neg_operFlow r ξ x he) :=
  IsIso.inv_eq_of_hom_inv_id <| IsomonodromyGroupoid.hom_ext <| by
    rw [operFlowArrow_comp, gauge_operFlowArrow]
    simp

/-- The inverse of the arrow of `ξ` to its endpoint is the arrow of `-ξ` back to the source. This is
`TauCeti.ProjectiveGeneralLinear.inv_operFlowArrow` in the form to which
`TauCeti.ProjectiveGeneralLinear.operFlowArrow_rfl` simplifies its left side. -/
@[simp]
theorem inv_cotangentOperArrow (ξ : CompletedDifferential Unit k) (x : S⸨X⸩) :
    inv (C := no_index _) (X := no_index _) (Y := no_index _) (cotangentOperArrow r ξ x he) =
      operFlowArrow he (-ξ) (operFlow_neg_operFlow r ξ x he) := by
  rw [← operFlowArrow_rfl, inv_operFlowArrow]

/-- The commutator path of the arrows of `ξ`, for the scalar `e`, and of `η`, for the scalar `f`, in
terms of inverses: its third and fourth steps are the inverses of the arrows of `ξ` and `η` which
end at the opers reached after two and after three steps. -/
theorem operFlowArrow_comp_comp_inv_comp_inv {f : S} (hf : f * f = 0)
    (ξ η : CompletedDifferential Unit k) (x : S⸨X⸩) :
    operFlowArrow he ξ (rfl : operFlow r e ξ x = _) ≫ operFlowArrow hf η rfl ≫
        inv (operFlowArrow he ξ (operFlow_operFlow_neg r ξ _ he)) ≫
          inv (operFlowArrow hf η (operFlow_operFlow_neg r η _ hf)) =
      cotangentOperArrow r ξ x he ≫ cotangentOperArrow r η _ hf ≫
        cotangentOperArrow r (-ξ) _ he ≫ cotangentOperArrow r (-η) _ hf := by
  rw [inv_operFlowArrow, inv_operFlowArrow]
  simp only [operFlowArrow_rfl]

variable {r} in
/-- **The arrow of the bracket is the commutator path**: the arrow of `[ξ, η]` for the scalar `e f`,
to the endpoint of the flows of `ξ`, `η`, `-ξ` and `-η`, is the composite of their arrows. -/
theorem operFlowArrow_completedKoszulBracket [Invertible (2 : k)] {f : S} (hf : f * f = 0)
    (ξ η : CompletedDifferential Unit k) (x : S⸨X⸩) :
    operFlowArrow (show e * f * (e * f) = 0 by rw [mul_mul_mul_comm, he, zero_mul])
        ((r • completedOperPoisson k).completedKoszulBracket
          (continuous_smul_completedOperPoisson k r) ξ η)
        (operFlow_commutator ξ η x he hf _).symm =
      cotangentOperArrow r ξ x he ≫ cotangentOperArrow r η _ hf ≫
        cotangentOperArrow r (-ξ) _ he ≫ cotangentOperArrow r (-η) _ hf :=
  IsomonodromyGroupoid.hom_ext <| by
    rw [gauge_operFlowArrow, gauge_cotangentOperArrow_commutator ξ η x he hf]

/-- **The groupoid of first-order flows of opers** for a scalar `e` of square zero: its objects are
the `PGL₂`-opers over `S`, and its arrows `p ⟶ q` are the continuous differentials whose flow, for
the bracket `r {·, ·}`, carries `p` to `q`. -/
abbrev OperFlowGroupoid : Type v :=
  @ActionCategory (Multiplicative (CompletedDifferential Unit k)) _ S⸨X⸩ (operFlowMulAction r he)

namespace OperFlowGroupoid

/-- The objects of the groupoid of flows are the Laurent series over `S`, as coordinates of
`PGL₂`-opers in canonical form. -/
-- Exposed so that the functor to the isomonodromy groupoid computes on the values.
@[expose] def objEquiv : S⸨X⸩ ≃ OperFlowGroupoid r he :=
  letI := operFlowMulAction r he
  ActionCategory.objEquiv _ _

variable {r he} {p q s : OperFlowGroupoid r he}

/-- The differential whose flow is an arrow of the groupoid. -/
-- Exposed, with `homMk`, so that data attached to the differentials compute on the arrows
-- `homMk ξ`.
@[expose] def differential (f : p ⟶ q) : CompletedDifferential Unit k :=
  (Functor.Elements.Hom.hom f).toAdd

/-- The flow of the differential of an arrow carries its source to its target. -/
@[simp]
theorem operFlow_differential (f : p ⟶ q) :
    operFlow r e (differential f) ((objEquiv r he).symm p) = (objEquiv r he).symm q :=
  -- The action `operFlowMulAction` is by definition the flow of the underlying differential.
  f.map_val

/-- The arrow given by a differential `ξ` whose flow carries `x` to `y`. -/
@[expose] def homMk (ξ : CompletedDifferential Unit k) {x y : S⸨X⸩} (h : operFlow r e ξ x = y) :
    objEquiv r he x ⟶ objEquiv r he y :=
  -- The action of `ofAdd ξ` in `operFlowMulAction` is by definition the flow of `ξ`, so `h` is the
  -- equation for this action.
  Functor.Elements.homMk (Multiplicative.ofAdd ξ) h

@[simp]
theorem differential_homMk (ξ : CompletedDifferential Unit k) {x y : S⸨X⸩}
    (h : operFlow r e ξ x = y) : differential (homMk (he := he) ξ h) = ξ :=
  -- This is `toAdd_ofAdd`. It is stated with `rfl` so that `dsimp` can use it.
  rfl

/-- Arrows of the groupoid of flows are determined by their differentials. -/
@[ext]
theorem hom_ext {f g : p ⟶ q} (h : differential f = differential g) : f = g :=
  Functor.Elements.Hom.ext (Multiplicative.toAdd.injective h)

/-- Every arrow is the one given by its differential. -/
@[simp]
theorem homMk_differential {x y : S⸨X⸩} (f : objEquiv r he x ⟶ objEquiv r he y) :
    homMk (differential f) (by simpa only [Equiv.symm_apply_apply] using operFlow_differential f) =
      f :=
  hom_ext (differential_homMk _ _)

@[simp]
theorem differential_id (p : OperFlowGroupoid r he) : differential (𝟙 p) = 0 :=
  letI := operFlowMulAction r he
  (congrArg Multiplicative.toAdd (ActionCategory.id_hom p)).trans toAdd_one

/-- Composition of arrows is addition of differentials. -/
@[simp]
theorem differential_comp (f : p ⟶ q) (g : q ⟶ s) :
    differential (f ≫ g) = differential f + differential g :=
  letI := operFlowMulAction r he
  (congrArg Multiplicative.toAdd (ActionCategory.comp_hom f g)).trans
    ((toAdd_mul _ _).trans (add_comm _ _))

@[simp]
theorem differential_inv (f : p ⟶ q) :
    differential (CategoryTheory.inv f) = -differential f :=
  letI := operFlowMulAction r he
  (congrArg Multiplicative.toAdd (ActionCategory.inv_hom f)).trans (toAdd_inv _)

/-! ### The functor to the isomonodromy groupoid -/

variable (r he) in
/-- **The gauge transformations of the flows**: the functor from the groupoid of flows to the
isomonodromy groupoid of opers which is the identity on opers and sends the arrow of `ξ` out of `p`
to the gauge transformation `1 - e x_v`, for the label `v = r ξ(p)`. -/
-- Exposed so that pulling back a family of categories along it computes its values.
@[expose] def toIsomonodromyGroupoid : OperFlowGroupoid r he ⥤
    IsomonodromyGroupoid (relativeLaurentSeriesDerivation k S) (operTangent k) where
  obj p := IsomonodromyGroupoid.objEquiv _ _ ((objEquiv r he).symm p)
  map f := operFlowArrow he (differential f) (operFlow_differential f)
  map_id p := by simp only [differential_id, operFlowArrow_zero]
  map_comp f g := by
    rw [operFlowArrow_comp]
    exact IsomonodromyGroupoid.hom_ext <| by
      rw [gauge_operFlowArrow, gauge_operFlowArrow, differential_comp]

/-- The functor to the isomonodromy groupoid does not change the oper. -/
@[simp]
theorem toIsomonodromyGroupoid_obj_objEquiv (x : S⸨X⸩) :
    (toIsomonodromyGroupoid r he).obj (objEquiv r he x) =
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k S) (operTangent k) x :=
  rfl

/-- The arrow `homMk ξ h` goes to the arrow of the flow of `ξ` in the isomonodromy groupoid. -/
@[simp]
theorem toIsomonodromyGroupoid_map_homMk (ξ : CompletedDifferential Unit k) {x y : S⸨X⸩}
    (h : operFlow r e ξ x = y) :
    (toIsomonodromyGroupoid r he).map (homMk ξ h) = operFlowArrow he ξ h :=
  rfl

end OperFlowGroupoid

end TauCeti.ProjectiveGeneralLinear
