/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AffineSection
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.FiniteSubgroup
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.CategoryTheory.Comma.Over.StrictInitial
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# Comparison of naive and Drinfeld exact order

Where the level is invertible, a point has Drinfeld exact order precisely when it has exact
order in every geometric fibre. This comparison holds over arbitrary, possibly nonreduced base
schemes and identifies the Drinfeld and naive moduli problems for points of exact order. For a point
`P` killed by `N` the condition says that none of `P, 2P, …, (N - 1)P` meets the zero section
(`EllipticCurveGeom.isOfExactOrder_iff_forall_pow_left_apply_ne`). For a section `[x : y : 1]` of an
elliptic Weierstrass curve over a reduced ring this is a condition on the values of the division
polynomials at `x` (`WeierstrassCurve.isOfExactOrder_affineSection_iff`).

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

end TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-! ### Points of Weierstrass curves -/

namespace WeierstrassCurve

open TauCeti TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] {x y : R}

/-- **When a section given by coordinates is torsion**: over a reduced ring, the `m`-th multiple of
`[x : y : 1]` is the zero section exactly when `ΨSqₘ(x) = 0`. -/
theorem affineSection_zpow_eq_one_iff [_root_.IsReduced R] (h : W.toAffine.Equation x y) (m : ℤ) :
    W.affineSection h ^ m = 1 ↔ (W.ΨSq m).eval x = 0 := by
  have h1 (s : Spec (.of R)) : (1 : 𝟙_ (Over (Spec (.of R))) ⟶
      Over.mk W.toEllipticCurveGeom.structureMap).left s = W.toEllipticCurveGeom.zero s := by
    simp [EllipticCurveGeom.hom_one_left]
  rw [EllipticCurveGeom.eq_iff_forall_left_apply_eq]
  simp only [h1, affineSection_zpow_left_apply_eq_zero_iff]
  rw [← isNilpotent_iff_eq_zero, nilpotent_iff_mem_prime]
  exact ⟨fun H p hp ↦ H ⟨p, hp⟩, fun H s ↦ H _ s.isPrime⟩

/-- **Exact order of a section given by coordinates**: over a reduced ring in which `N` is
invertible, `[x : y : 1]` has exact order `N` exactly when `ΨSq_N(x) = 0` and `ΨSqₖ(x)` is a unit
for `0 < k < N`. -/
theorem isOfExactOrder_affineSection_iff [_root_.IsReduced R] {N : ℕ} (hN : IsUnit (N : R))
    (h : W.toAffine.Equation x y) :
    W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection h) N ↔
      (W.ΨSq N).eval x = 0 ∧ ∀ k : ℕ, 0 < k → k < N → IsUnit ((W.ΨSq k).eval x) := by
  have hN' := (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero N (Spec (.of R))).mp
    ((Scheme.isInvertibleOn_Spec_iff N (.of R)).mpr hN)
  rw [← affineSection_zpow_eq_one_iff W h, zpow_natCast]
  by_cases hP : W.affineSection h ^ N = 1
  · rw [EllipticCurveGeom.isOfExactOrder_iff_forall_pow_left_apply_ne hN' hP, and_iff_right hP]
    refine forall₃_congr fun k _ _ ↦ ?_
    simp only [← zpow_natCast, ne_eq, affineSection_zpow_left_apply_eq_zero_iff]
    refine ⟨fun H ↦ ?_, fun H s hs ↦ s.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hs H)⟩
    by_contra hu
    obtain ⟨p, hp, hm⟩ := exists_max_ideal_of_mem_nonunits hu
    exact H ⟨p, hp.isPrime⟩ hm
  · exact iff_of_false (fun H ↦ hP H.pow_eq_one) fun H ↦ hP H.1

/-- **Exact order over a field**: where `N` is invertible, the section of an elliptic Weierstrass
curve over a field `K` given by an element `P` of Mathlib's group of points has exact order `N`
exactly when `P` has order `N`. -/
theorem isOfExactOrder_pointsMulEquiv_symm_iff {K : Type u} [Field K] [DecidableEq K]
    (V : WeierstrassCurve K) [V.IsElliptic] {N : ℕ}
    (hN : ∀ s : Spec (.of K), (N : (Spec (.of K)).residueField s) ≠ 0)
    {P : V.toAffine.Point} :
    V.toEllipticCurveGeom.IsOfExactOrder (V.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)) N ↔
      addOrderOf P = N := by
  rw [EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder hN,
    EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq, MulEquiv.orderOf_eq,
    orderOf_ofAdd_eq_addOrderOf]

end WeierstrassCurve
