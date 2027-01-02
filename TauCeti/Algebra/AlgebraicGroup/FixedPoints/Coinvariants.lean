/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.FixedPoints.CrossedCocycle
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Descent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle.Orbit

/-!
# Coinvariants of the fixed subgroup of a finite group action

Let a finite group of invertible order act on a smooth affine group over a field. The coordinate
ring is faithfully flat over the coinvariants of the fixed subgroup. Over an algebraically closed
field the coinvariants are the image ring of the orbit map of the trivial crossed cocycle, and this
map is flat with closed image. The general case follows by descent from an algebraic closure.

## Main results

* `TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariants_fixedPointsHopfIdeal`: the coordinate ring
  is faithfully flat over the coinvariants of the fixed subgroup.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*,
  Propositions 1.1 and 1.2.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u w

open CategoryTheory.Functor.CorepresentableBy

variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k}
  {Γ : Type w} [Group Γ] [Algebra.Smooth k G]

/-- Over an algebraically closed field, the coordinate ring of a smooth affine group is
faithfully flat over the coinvariants of the fixed subgroup of a finite group action
of invertible order. -/
private theorem faithfullyFlat_coinvariants_fixedPointsHopfIdeal_of_isAlgClosed [IsAlgClosed k]
    (ρ : Γ →* Aut G) (hΓ : IsUnit (Nat.card Γ : k)) :
    (fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).coinvariants.val.toRingHom.FaithfullyFlat := by
  have : _root_.Finite Γ := Nat.finite_of_card_ne_zero fun h ↦ hΓ.ne_zero (by rw [h, Nat.cast_zero])
  let e := (cocycleFunctor.{u, u, w, u} ρ).corepresentableBy
  have hf := e.faithfullyFlat_range_crossedCocycleOrbitHom hΓ 1
  have : Module.FaithfullyFlat (crossedCocycleOrbitHom e 1).range G :=
    RingHom.faithfullyFlat_algebraMap_iff.mp hf
  have he := Algebra.IsEffective.of_faithfullyFlat (crossedCocycleOrbitHom e 1).range G
  rwa [e.range_crossedCocycleOrbitHom_eq_coinvariants 1 he, cocycleTwist_one] at hf

/-- Let a finite group of invertible order act on a smooth affine group over a field.
The coordinate ring is faithfully flat over the coinvariants of the fixed subgroup. -/
theorem faithfullyFlat_coinvariants_fixedPointsHopfIdeal
    (ρ : Γ →* Aut G) (hΓ : IsUnit (Nat.card Γ : k)) :
    (fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).coinvariants.val.toRingHom.FaithfullyFlat := by
  let K := AlgebraicClosure k
  have hK : IsUnit (Nat.card Γ : K) := by
    simpa only [map_natCast] using hΓ.map (algebraMap k K)
  have hI : baseChangeHopfIdeal (K := K) (fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom) =
      fixedPointsHopfIdeal fun γ ↦ (baseChangeAction K ρ γ).asIso.hom := by
    simp only [baseChangeHopfIdeal_fixedPointsHopfIdeal, baseChangeAction_asIso_hom]
  apply (faithfullyFlat_coinvariants_baseChange_iff (S := K) _).mp
  rw [hI]
  have : Algebra.Smooth K (baseChange (K := K) G) := Algebra.Smooth.baseChange k G K
  exact faithfullyFlat_coinvariants_fixedPointsHopfIdeal_of_isAlgClosed (baseChangeAction K ρ) hK

end TauCeti.CommHopfAlgCat
