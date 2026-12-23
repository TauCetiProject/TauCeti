/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.SlopeTuple
import Mathlib.Algebra.Order.Rearrangement
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.Algebra.Order.BigOperators.Sum.PrefixSumSign

/-!
# Representations of `GLₙ` detect dominance

A tuple `ν = (ν₀, …, νₙ₋₁)` of rational numbers is a rational cocharacter of the diagonal torus of
`GLₙ`, and the weight `x = (x₀, …, xₙ₋₁)` has the slope `⟨x, ν⟩ = ∑ xₐ νₐ`. A finite-dimensional
representation `V` of `GLₙ` over a field, a comodule over the coordinate Hopf algebra, has a slope
tuple for `ν`: the slopes of its weights, with multiplicity, in decreasing order.

This file proves that, for decreasing tuples `ν` and `ν'`, the inequality `ν ≤ ν'` in the dominance
order holds exactly when the slope tuple of `ν` lies below that of `ν'` in every finite-dimensional
representation. For example `(1/2, 1/2) ≤ (1, 0)`, and in the symmetric square of the standard
representation of `GL₂` the slopes are `(1, 1, 1)` and `(2, 1, 0)`. The representations are not
assumed semisimple, and the field is arbitrary. The slopes may lie in any linearly ordered additive
group in place of `ℚ`.

## Main declarations

* `TauCeti.GeneralLinear.tupleCocharacter`: the homomorphism `x ↦ ∑ xₐ νₐ` on the characters of the
  diagonal torus.
* `TauCeti.GeneralLinear.slopeTuple`: the decreasing slope tuple of a representation of `GLₙ`.
* `TauCeti.GeneralLinear.dominates_slopeTuple`: `ν ≤ ν'` gives the inequality of slope tuples in
  every representation.
* `TauCeti.GeneralLinear.slopeTuple_standardComodule`: the slopes of the standard representation
  are the entries of `ν`.
* `TauCeti.GeneralLinear.dominates_slopeTuple_standardComodule_iff`: the standard representation
  detects the dominance order.
* `TauCeti.GeneralLinear.dominates_iff_forall_dominates_slopeTuple`: `ν ≤ ν'` exactly when the slope
  tuples satisfy the inequality in every representation.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of `F`-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181, Lemma 2.2.
-/

public section

open Module

namespace TauCeti.GeneralLinear

universe u v

variable {n : ℕ} {M : Type*} [AddCommGroup M]

/-- The homomorphism `x ↦ ∑ xₐ νₐ` on the characters `x = (x₀, …, xₙ₋₁)` of the diagonal torus of
`GLₙ` that a tuple `ν` in an additive group defines. For an integral tuple it is the cocharacter
`t ↦ diag(t ^ ν₀, …, t ^ νₙ₋₁)`, and for a rational tuple a rational cocharacter. -/
noncomputable def tupleCocharacter (ν : Fin n → M) :
    Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative M :=
  AddMonoidHom.toMultiplicative
    (Finsupp.linearCombination ℤ fun a : ULift.{u} (Fin n) ↦ ν a.down).toAddMonoidHom

/-- The value of the homomorphism of `ν` at the character `x` is `∑ xₐ νₐ`. -/
theorem toAdd_tupleCocharacter (ν : Fin n → M) (x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :
    (tupleCocharacter ν x).toAdd = ∑ a, x.toAdd (ULift.up a) • ν a := by
  rw [tupleCocharacter, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply]
  refine (Finsupp.sum_fintype _ _ ?_).trans ?_
  · exact fun _ ↦ zero_smul ℤ _
  · exact (Equiv.sum_comp Equiv.ulift.symm
      fun a : ULift.{u} (Fin n) ↦ x.toAdd a • ν a.down).symm

/-- The value of the homomorphism of `ν` at the `a`-th coordinate character is `νₐ`. -/
@[simp]
theorem tupleCocharacter_ofAdd_single (ν : Fin n → M) (a : ULift.{u} (Fin n)) :
    tupleCocharacter ν (Multiplicative.ofAdd (Finsupp.single a 1)) =
      Multiplicative.ofAdd (ν a.down) := by
  rw [tupleCocharacter, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul]

variable [LinearOrder M]
variable (k : Type u) [Field k]

section Representation

variable (V : Type v) [AddCommGroup V] [Module k V] [Comodule k (coordinateHopfAlgebra k n) V]
  [FiniteDimensional k V]

/-- **The slope tuple of a representation of `GLₙ`** for a tuple `ν`: the slopes `∑ xₐ νₐ` of the
weights `x` of `V` for the diagonal torus, with multiplicity, in decreasing order. -/
noncomputable def slopeTuple (ν : Fin n → M) : Fin (finrank k V) → M :=
  letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) V :=
    Comodule.Corestrict (M := V) (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
  Comodule.slopeTuple k _ V (tupleCocharacter ν)

/-- The slope tuple of a representation of `GLₙ` is the slope tuple of its restriction to the
diagonal torus. -/
theorem slopeTuple_def (ν : Fin n → M) :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) V :=
      Comodule.Corestrict (M := V) (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
    slopeTuple k V ν = Comodule.slopeTuple k _ V (tupleCocharacter ν) :=
  (rfl)

/-- The slope tuple of a representation of `GLₙ` is decreasing. -/
theorem antitone_slopeTuple (ν : Fin n → M) : Antitone (slopeTuple k V ν) := by
  let : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) V :=
    Comodule.Corestrict (M := V) (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
  rw [slopeTuple_def]
  exact Comodule.antitone_slopeTuple k _ V _

/-- **Dominance gives dominance of the slope tuples in every representation.** Let `ν` be a
decreasing tuple with `ν ≤ ν'` in the dominance order. Then the slope tuple of `ν` lies below that
of `ν'` in every finite-dimensional representation of `GLₙ` over a field. -/
theorem dominates_slopeTuple [IsOrderedAddMonoid M] {ν ν' : Fin n → M} (hν : Antitone ν)
    (h : Dominates ν ν') : Dominates (slopeTuple k V ν) (slopeTuple k V ν') := by
  let : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) V :=
    Comodule.Corestrict (M := V) (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
  rw [slopeTuple_def, slopeTuple_def]
  refine Comodule.dominates_slopeTuple_of_forall_exists_mulEquiv fun x ↦ ?_
  -- The permutation `s` puts the coordinates of the weight `x` in decreasing order.
  let y : Fin n → ℤ := fun a ↦ x.toAdd (ULift.up a)
  let s := Tuple.sortDesc y
  have hs : Antitone (y ∘ s) := Tuple.antitone_sortDesc y
  refine ⟨_, mapDomain_characterRelabel_formalCharacter V s.symm, ?_⟩
  have hrelabel (a : Fin n) : (SplitTorus.characterRelabel
      (Equiv.ulift.{u}.symm.permCongr s.symm) x).toAdd (ULift.up a) = (y ∘ s) a := by
    rw [SplitTorus.characterRelabel_apply, toAdd_ofAdd, Finsupp.equivMapDomain_apply]
    simp [y, Equiv.permCongr_def]
  rw [toAdd_tupleCocharacter, toAdd_tupleCocharacter]
  simp only [hrelabel]
  calc ∑ a, x.toAdd (ULift.up a) • ν a = ∑ a, (y ∘ s) (s.symm a) • ν a := by
        simp only [Function.comp_apply, Equiv.apply_symm_apply, y]
    _ ≤ ∑ a, (y ∘ s) a • ν a := (hs.monovary hν).sum_comp_perm_smul_le_sum_smul
    _ ≤ ∑ a, (y ∘ s) a • ν' a := h.sum_smul_le_sum_smul hs

end Representation

section StandardComodule

attribute [local instance] standardComodule

/-- **The slopes of the standard representation of `GLₙ`** for a decreasing tuple `ν` are the
entries of `ν`. -/
theorem slopeTuple_standardComodule {ν : Fin n → M} (hν : Antitone ν) :
    slopeTuple k (Fin n → k) ν = ν ∘ Fin.cast (finrank_fin_fun k) := by
  let : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) (Fin n → k) :=
    Comodule.Corestrict (M := Fin n → k)
      (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
  have hb (a : Fin n) : Pi.basisFun k (Fin n) a ∈ Comodule.weightSpace k _ (Fin n → k)
      (Multiplicative.ofAdd (Finsupp.single (ULift.up.{u} a) (1 : ℤ))) := by
    rw [Pi.basisFun_apply, ← DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace]
    exact single_mem_weightSpace_diagonalTorus a
  -- The standard basis, indexed by `Fin (finrank k (Fin n → k))`.
  let e : Fin (finrank k (Fin n → k)) ≃ Fin n := finCongr (finrank_fin_fun k)
  have hs : (fun i ↦ (tupleCocharacter ν
      (Multiplicative.ofAdd (Finsupp.single (ULift.up.{u} (e i)) (1 : ℤ)))).toAdd) =
        ν ∘ Fin.cast (finrank_fin_fun k) :=
    funext fun i ↦ by rw [tupleCocharacter_ofAdd_single, toAdd_ofAdd]; rfl
  rw [slopeTuple_def, Comodule.slopeTuple_eq_of_antitone ((Pi.basisFun k (Fin n)).reindex e.symm)
    (fun i ↦ by rw [Basis.reindex_apply]; exact hb (e i)), hs]
  exact hs ▸ hν.comp_monotone (Fin.cast_strictMono _).monotone

/-- **The standard representation of `GLₙ` detects the dominance order.** -/
theorem dominates_slopeTuple_standardComodule_iff {ν ν' : Fin n → M}
    (hν : Antitone ν) (hν' : Antitone ν') :
    Dominates (slopeTuple k (Fin n → k) ν) (slopeTuple k (Fin n → k) ν') ↔ Dominates ν ν' := by
  rw [slopeTuple_standardComodule k hν, slopeTuple_standardComodule k hν']
  have hcast (m : ℕ) (h : m = n) :
      Dominates (ν ∘ Fin.cast h) (ν' ∘ Fin.cast h) ↔ Dominates ν ν' := by
    subst h
    rfl
  exact hcast _ _

end StandardComodule

/-- **Representations of `GLₙ` detect dominance.** For decreasing tuples `ν` and `ν'` in a linearly
ordered additive group, for instance rational Newton points, `ν ≤ ν'` in the dominance order exactly
when, in every finite-dimensional representation of `GLₙ` over the field `k`, the decreasing slope
tuple of `ν` lies below that of `ν'`: equal totals, and an inequality between the sums of the `r`
largest slopes for every `r`. -/
theorem dominates_iff_forall_dominates_slopeTuple [IsOrderedAddMonoid M] {ν ν' : Fin n → M}
    (hν : Antitone ν) (hν' : Antitone ν') :
    Dominates ν ν' ↔ ∀ (V : Type u) [AddCommGroup V] [Module k V]
      [Comodule k (coordinateHopfAlgebra k n) V] [FiniteDimensional k V],
      Dominates (slopeTuple k V ν) (slopeTuple k V ν') := by
  refine ⟨fun h V _ _ _ _ ↦ dominates_slopeTuple k V hν h, fun h ↦ ?_⟩
  let _ := standardComodule k n
  exact (dominates_slopeTuple_standardComodule_iff k hν hν').mp (h (Fin n → k))

end TauCeti.GeneralLinear
