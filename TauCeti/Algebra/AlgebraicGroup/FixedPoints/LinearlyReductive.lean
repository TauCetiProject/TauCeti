/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Smooth
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.CrossedCocycle
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.FixedPoints.CanonicalMap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Injective
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Reductivity of fixed points with an affine quotient

Let a finite group of invertible order act on a smooth linearly reductive affine group
over a field. Then the fixed subgroup is linearly reductive
(`CommHopfAlgCat.linearlyReductiveCommHopfAlgProperty_fixedPoints`).
If the group is of finite type, the identity component of the fixed subgroup is reductive
over the original field (`reductive_identityComponent_fixedPoints`). We apply the
identity-component criterion over an algebraic closure and descend reductivity.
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

/-- Let a finite group of order invertible in a field `k` act on a smooth linearly
reductive affine group of finite type over `k`. Then the identity component
of the fixed subgroup is reductive. This result does not cover general connected reductive
groups in positive characteristic. -/
theorem reductive_identityComponent_fixedPoints
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : smoothCommHopfAlgProperty k H.obj) (hL : linearlyReductiveCommHopfAlgProperty k H.obj)
    {Θ : Type w} [Group Θ] (ρ : Θ →* Aut H) (hΘ : IsUnit (Nat.card Θ : k)) :
    reductiveCommHopfAlgProperty k (identityComponent (fixedPoints fun θ ↦ (ρ θ).asIso.hom)) := by
  have : _root_.Finite Θ := Nat.finite_of_card_ne_zero fun h ↦ hΘ.ne_zero (by rw [h, Nat.cast_zero])
  let G := fixedPoints fun θ ↦ (ρ θ).asIso.hom
  let K := AlgebraicClosure k
  let GK := baseChange (K := K) G
  have hs : Algebra.Smooth k G :=
    (smoothCommHopfAlgProperty_iff G.obj).mp (smoothCommHopfAlgProperty_fixedPoints H hH ρ hΘ)
  have : Algebra.Smooth K GK := (smooth_baseChange_iff (H := G) (K := K)).mpr hs
  have : IsReduced GK := isReduced_of_smooth K GK
  have hG : linearlyReductiveCommHopfAlgProperty k G.obj :=
    linearlyReductiveCommHopfAlgProperty_fixedPoints hH hL ρ hΘ
  have hred := linearlyReductiveCommHopfAlgProperty.reductive_identityComponent
    (H := GK) (hG.baseChange K)
  let e := quotientBaseChangeIsoOfEq (K := K) (H := G) _ _
    (CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal (K := K) (A := G.obj))
  exact reductiveCommHopfAlgProperty.of_baseChange (K := K)
    ((reductiveCommHopfAlgProperty K).prop_of_iso e.symm hred)

end FiniteTypeCommHopfAlgCat

end TauCeti
