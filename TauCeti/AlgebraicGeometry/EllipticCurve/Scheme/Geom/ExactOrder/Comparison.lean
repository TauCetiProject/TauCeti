/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.FiniteSubgroup
import TauCeti.CategoryTheory.Comma.Over.StrictInitial
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.FinEquiv

/-!
# Comparison of naive and Drinfeld exact order

Where the level is invertible, a point has Drinfeld exact order precisely when it has exact
order in every geometric fibre. This comparison holds over arbitrary, possibly nonreduced base
schemes and identifies the Drinfeld and naive moduli problems for points of exact order.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4 and §3.7.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S}

variable {N : ℕ}

/-- A point has exact order `N` as soon as an ideal sheaf equal to its divisor of multiples is a
subgroup scheme. The transport is done once here, along the equality as a whole: rewriting the
dependent fields separately would keep the old inclusion in a proof argument. -/
theorem isOfExactOrder_of_multiplesDivisor_eq {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    {I : E.carrier.IdealSheafData} (hI : E.multiplesDivisor P N = I)
    (h : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)) :
    E.IsOfExactOrder P N := by
  subst hI
  exact isOfExactOrder_def.mpr h

section Generator

variable (E) [NeZero N]

/-- For a homomorphism from the constant cyclic group, the divisor of the multiples
of its generator is the divisor of the whole family of sections. -/
theorem multiplesDivisor_ofAdd_one
    (φ : Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E.multiplesDivisor (φ (.ofAdd 1)) N = E.pointsDivisor φ := by
  rw [multiplesDivisor_eq_pointsDivisor]
  let e : Fin N ≃ Multiplicative (ZMod N) :=
    ((ZMod.finEquiv N).toEquiv.trans (Equiv.addRight 1)).trans Multiplicative.ofAdd
  have he (a : Fin N) : φ (.ofAdd 1) ^ (a.val + 1) = φ (e a) := by
    rw [← map_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      _root_.mul_one, e, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      Equiv.coe_addRight, ZMod.finEquiv_apply]
  simp_rw [he]
  exact E.pointsDivisor_comp_equiv φ e

omit [NeZero N] in
/-- An automorphism of the indexing cyclic group leaves the subgroup divisor unchanged. -/
theorem multiplesDivisor_indexAut
    (φ : Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap))
    (σ : MulAut (Multiplicative (ZMod N))) :
    E.multiplesDivisor (φ (σ (.ofAdd 1))) N = E.multiplesDivisor (φ (.ofAdd 1)) N := by
  obtain rfl | _ := eq_zero_or_neZero N
  · simp only [multiplesDivisor_zero]
  exact (E.multiplesDivisor_ofAdd_one (φ.comp σ.toMonoidHom)).trans
    ((E.pointsDivisor_comp_equiv φ σ.toEquiv).trans (E.multiplesDivisor_ofAdd_one φ).symm)

end Generator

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
    rw [← hφ1]
    exact E.multiplesDivisor_ofAdd_one φ
  exact isOfExactOrder_of_multiplesDivisor_eq hI hgrp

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

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
