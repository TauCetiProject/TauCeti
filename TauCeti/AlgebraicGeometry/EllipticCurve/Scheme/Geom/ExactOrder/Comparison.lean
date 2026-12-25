/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.FiniteSubgroup
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Comma.Over.StrictInitial
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# Comparison of naive and Drinfeld exact order

Where the level is invertible, a point has Drinfeld exact order precisely when it has exact
order in every geometric fibre. This comparison holds over arbitrary, possibly nonreduced base
schemes and identifies the Drinfeld and naive moduli problems for points of exact order. For a point
`P` killed by `N` the condition says that none of `P, 2P, …, (N - 1)P` meets the zero section
(`EllipticCurveGeom.isOfExactOrder_iff_forall_pow_left_apply_ne`). Over a separably closed field in
which `N` is invertible, the points of exact order `N` are counted by Jordan's totient function
`J₂(N)` (`EllipticCurveGeom.natCard_isOfExactOrder`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4 and §3.7.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S}

variable {N : ℕ}

/-- A naive point of exact order is a Drinfeld point of exact order where the level is invertible.
This implication is valid over arbitrary, possibly nonreduced base schemes. -/
theorem IsOfNaiveExactOrder.isOfExactOrder
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : E.IsOfNaiveExactOrder P N)
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0) : E.IsOfExactOrder P N := by
  rcases eq_or_ne N 0 with rfl | hN0
  · have : IsEmpty S := ⟨fun s ↦ hN s (by simp)⟩
    exact isOfExactOrder_of_isEmpty
  have : NeZero N := ⟨hN0⟩
  let φ := (zmodMonoidHomEquiv N _).symm ⟨P, hP.pow_eq_one⟩
  have hφ1 : φ (.ofAdd 1) = P := zmodMonoidHomEquiv_symm_apply_ofAdd_one _
  have hφ : E.IsFiberwiseInjective φ :=
    isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by rwa [hφ1])
  have hkill (a : Multiplicative (ZMod N)) : φ a ^ N = 1 := by
    rw [← map_pow]
    have : a ^ N = 1 := Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
    rw [this, map_one]
  have hgrp := hφ.exists_grpObj_isMonHom_pointsDivisor hN hkill
  have hI : E.multiplesDivisor P N = E.pointsDivisor φ := by
    simpa only [hφ1] using multiplesDivisor_eq_pointsDivisor_of_isUnit φ isUnit_one
  exact (isOfExactOrder_iff_of_multiplesDivisor_eq hI).mpr hgrp

/-- Drinfeld and naive exact order agree where the level is invertible. -/
@[simp]
theorem isOfExactOrder_iff_isOfNaiveExactOrder
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0) :
    E.IsOfExactOrder P N ↔ E.IsOfNaiveExactOrder P N := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ hP.isOfExactOrder hN⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · have : IsEmpty S := ⟨fun s ↦ hN s (by simp)⟩
    refine isOfNaiveExactOrder_iff.mpr
      ⟨(Over.isTerminalOfIsInitial isInitialOfIsEmpty _).hom_ext _ _, fun d _ _ ↦ ?_⟩
    exact ⟨fun z ↦ isEmptyElim ((equalizer (P ^ d) 1).hom z)⟩
  have : NeZero N := ⟨hN0⟩
  let φ := (zmodMonoidHomEquiv N _).symm ⟨P, hP.pow_eq_one⟩
  have hφ1 : φ (.ofAdd 1) = P := zmodMonoidHomEquiv_symm_apply_ofAdd_one _
  rw [← hφ1, ← isFiberwiseInjective_iff_isOfNaiveExactOrder]
  exact IsOfExactOrder.isFiberwiseInjective (by rwa [hφ1]) hN

/-- Where `N` is invertible, a point `P` killed by `N` has exact order `N` exactly when none of
`P, 2P, …, (N - 1)P` meets the zero section. -/
theorem isOfExactOrder_iff_forall_pow_left_apply_ne
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0) {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : P ^ N = 1) :
    E.IsOfExactOrder P N ↔ ∀ k : ℕ, 0 < k → k < N → ∀ s : S, (P ^ k).left s ≠ E.zero s := by
  rcases eq_or_ne N 0 with rfl | hN0
  · have : IsEmpty S := ⟨fun s ↦ hN s (by simp)⟩
    exact iff_of_true isOfExactOrder_of_isEmpty fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)
  have : NeZero N := ⟨hN0⟩
  rw [isOfExactOrder_iff_isOfNaiveExactOrder hN, isOfNaiveExactOrder_iff_forall_lt,
    and_iff_right hP]
  -- in the lemma `s` is a point of `(𝟙_ (Over S)).left`, which is `S` by definition of the slice
  -- category
  exact forall₃_congr fun k _ _ ↦ isEmpty_equalizer_one_iff (P ^ k)

/-- Over a separably closed field where `N` is invertible, an elliptic curve has
`J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)` points of exact order `N`, where `J₂` is Jordan's totient
function. -/
theorem natCard_isOfExactOrder {K : Type u} [Field K] [IsSepClosed K]
    (E : EllipticCurveGeom (Spec (.of K))) (hN : (N : K) ≠ 0) :
    (Nat.card {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap // E.IsOfExactOrder P N} : ℤ) =
      ArithmeticFunction.jordanTotient 2 N := by
  simp only [isOfExactOrder_iff_isOfNaiveExactOrder fun s ↦
    (Spec.natCast_residueField_ne_zero_iff s).mpr hN]
  exact E.natCard_isOfNaiveExactOrder hN

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
