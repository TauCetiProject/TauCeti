/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Smooth
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.CrossedCocycle
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Injective
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle.Orbit

/-!
# Reductivity of fixed points with an affine quotient

For a smooth linearly reductive affine group of finite type over an algebraically closed
field, a finite group action of invertible order has linearly reductive fixed subgroup.
Its identity component is reductive. This covers connected reductive groups in
characteristic zero. This result does not cover general connected reductive groups
in positive characteristic.

## References

* G. Prasad and J.-K. Yu, *On finite group actions on reductive groups and buildings*,
  Invent. Math. 147 (2002), Theorem 2.1.
* E. Cline, B. Parshall and L. Scott, *Induced modules and affine quotients*,
  Math. Ann. 230 (1977), Proposition 2.1 and Theorem 4.3.
-/

public section

open CategoryTheory

namespace TauCeti

universe u w

variable {k : Type u} [Field k]

/-- A smooth affine group is faithfully flat over the coinvariants of its fixed subgroup
for an action of invertible order over an algebraically closed field. -/
theorem CommHopfAlgCat.faithfullyFlat_coinvariants_fixedPointsHopfIdeal
    {G : _root_.CommHopfAlgCat.{u} k} [IsAlgClosed k] [Algebra.Smooth k G]
    {Γ : Type w} [Group Γ] (ρ : Γ →* Aut G) (hΓ : IsUnit (Nat.card Γ : k)) :
    (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦
      (ρ γ).asIso.hom).coinvariants.val.toRingHom.FaithfullyFlat := by
  have : _root_.Finite Γ := Nat.finite_of_card_ne_zero fun h ↦ hΓ.ne_zero (by rw [h, Nat.cast_zero])
  let e := (CommHopfAlgCat.cocycleFunctor.{u, u, w, u} ρ).corepresentableBy
  have hf := e.faithfullyFlat_range_crossedCocycleOrbitHom hΓ 1
  rwa [CommHopfAlgCat.range_crossedCocycleOrbitHom_one_eq_coinvariants e hf] at hf

namespace FiniteTypeCommHopfAlgCat

/-- Fixed points of an action of invertible order on a smooth linearly reductive group
over an algebraically closed field form a linearly reductive group. -/
theorem linearlyReductiveCommHopfAlgProperty_fixedPoints
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [IsAlgClosed k]
    (hH : smoothCommHopfAlgProperty k H.obj) (hL : linearlyReductiveCommHopfAlgProperty k H.obj)
    {Θ : Type w} [Group Θ] (ρ : Θ →* Aut H) (hΘ : IsUnit (Nat.card Θ : k)) :
    linearlyReductiveCommHopfAlgProperty k (fixedPoints fun θ ↦ (ρ θ).asIso.hom).obj := by
  have : _root_.Finite Θ := Nat.finite_of_card_ne_zero fun h ↦ hΘ.ne_zero (by rw [h, Nat.cast_zero])
  let σ : Θ →* Aut H.obj := ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k)
    (_root_.CommHopfAlgCat.{u} k)).mapAut H).comp ρ
  have : Algebra.Smooth k H.obj := (smoothCommHopfAlgProperty_iff _).mp hH
  exact (linearlyReductiveCommHopfAlgProperty_iff _ _).mpr
    ((fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom).isLinearlyReductive_quotient_of_faithfullyFlat
      ((linearlyReductiveCommHopfAlgProperty_iff _ _).mp hL)
      (CommHopfAlgCat.faithfullyFlat_coinvariants_fixedPointsHopfIdeal σ hΘ)
      (CommHopfAlgCat.injective_canonicalMap_fixedPointsHopfIdeal σ))

/-- The fixed identity component is reductive for a tame action on a smooth linearly
reductive affine group. This result does not cover general connected reductive groups
in positive characteristic. -/
theorem reductive_identityComponent_fixedPoints
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [IsAlgClosed k]
    (hH : smoothCommHopfAlgProperty k H.obj) (hL : linearlyReductiveCommHopfAlgProperty k H.obj)
    {Θ : Type w} [Group Θ] (ρ : Θ →* Aut H) (hΘ : IsUnit (Nat.card Θ : k)) :
    reductiveCommHopfAlgProperty k (identityComponent (fixedPoints fun θ ↦ (ρ θ).asIso.hom)) := by
  have : _root_.Finite Θ := Nat.finite_of_card_ne_zero fun h ↦ hΘ.ne_zero (by rw [h, Nat.cast_zero])
  let := isReduced_of_smoothCommHopfAlgProperty (smoothCommHopfAlgProperty_fixedPoints H hH ρ hΘ)
  exact (linearlyReductiveCommHopfAlgProperty_fixedPoints hH hL ρ hΘ).reductive_identityComponent

end FiniteTypeCommHopfAlgCat

end TauCeti
