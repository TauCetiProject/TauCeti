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

/-!
# Reductivity of fixed points with an affine quotient

Let a finite group of invertible order act on a smooth linearly reductive affine group
over a field. Then the fixed subgroup is linearly reductive
(`CommHopfAlgCat.linearlyReductiveCommHopfAlgProperty_fixedPoints`).
For a group of finite type over an algebraically closed field, the identity component
of the fixed subgroup is reductive (`reductive_identityComponent_fixedPoints`).
This covers connected reductive groups in characteristic zero. Over an algebraically closed
field of positive characteristic, the identity component of a smooth linearly reductive affine
group of finite type is a torus. Thus this result does not cover general connected reductive
groups in positive characteristic.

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

namespace CommHopfAlgCat

/-- For a smooth linearly reductive affine group over a field, the fixed subgroup
of a finite group action of invertible order is linearly reductive. -/
theorem linearlyReductiveCommHopfAlgProperty_fixedPoints
    {H : _root_.CommHopfAlgCat.{u} k}
    (hH : smoothCommHopfAlgProperty k H) (hL : linearlyReductiveCommHopfAlgProperty k H)
    {Θ : Type w} [Group Θ] (ρ : Θ →* Aut H) (hΘ : IsUnit (Nat.card Θ : k)) :
    linearlyReductiveCommHopfAlgProperty k (fixedPoints fun θ ↦ (ρ θ).asIso.hom) := by
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp hH
  exact (linearlyReductiveCommHopfAlgProperty_iff _ _).mpr
    ((fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom).isLinearlyReductive_quotient_of_faithfullyFlat
      ((linearlyReductiveCommHopfAlgProperty_iff _ _).mp hL)
      (faithfullyFlat_coinvariants_fixedPointsHopfIdeal ρ hΘ)
      (injective_canonicalMap_fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom))

end CommHopfAlgCat

namespace FiniteTypeCommHopfAlgCat

/-- For a smooth linearly reductive affine group of finite type over a field, the fixed
subgroup of a finite group action of invertible order is linearly reductive. -/
theorem linearlyReductiveCommHopfAlgProperty_fixedPoints
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : smoothCommHopfAlgProperty k H.obj) (hL : linearlyReductiveCommHopfAlgProperty k H.obj)
    {Θ : Type w} [Group Θ] (ρ : Θ →* Aut H) (hΘ : IsUnit (Nat.card Θ : k)) :
    linearlyReductiveCommHopfAlgProperty k (fixedPoints fun θ ↦ (ρ θ).asIso.hom).obj := by
  let σ : Θ →* Aut H.obj := ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k)
    (_root_.CommHopfAlgCat.{u} k)).mapAut H).comp ρ
  have hσ (θ : Θ) : (σ θ).asIso.hom = ((ρ θ).asIso.hom).hom := by
    simp only [σ, MonoidHom.comp_apply, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
      forget₂_commHopfAlgCat_map]
  have hI : CommHopfAlgCat.fixedPointsHopfIdeal (fun θ ↦ (σ θ).asIso.hom) =
      fixedPointsHopfIdeal (fun θ ↦ (ρ θ).asIso.hom) :=
    congrArg (CommHopfAlgCat.fixedPointsHopfIdeal (H := H.obj)) (funext hσ)
  have h := CommHopfAlgCat.linearlyReductiveCommHopfAlgProperty_fixedPoints hH hL σ hΘ
  rw [CommHopfAlgCat.fixedPoints, hI] at h
  exact h

/-- Let a finite group of order invertible in an algebraically closed field `k` act on a
smooth linearly reductive affine group of finite type over `k`. Then the identity component
of the fixed subgroup is reductive. This result does not cover general connected reductive
groups in positive characteristic. -/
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
