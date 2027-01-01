/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Basic
public import TauCeti.RingTheory.LaurentSeries.Substitution.Schwarzian
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Invertible

/-!
# Changes of coordinate for `PGL₂`-opers

Let `R` be a commutative ring in which `2` is invertible. By
`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operTangent` a `PGL₂`-oper on the punctured
formal disc over `R` is given by one Laurent series `q`, the coordinate of its canonical form
`d + [[0, q], [1, 0]] dX`. This file computes how `q` depends on the coordinate of the disc.

Pulling the connection `d + A dX` back along a formal coordinate `φ` gives `d + φ' A(φ) dX`. The
pullback of an oper is an oper, and its coordinate is

`q^φ = (φ')² q(φ) - (1/2) {φ, X}`,

where `{φ, X}` is the Schwarzian (`TauCeti.ProjectiveGeneralLinear.operCoordChange`,
`TauCeti.ProjectiveGeneralLinear.exists_pointGauge_eq_operTangent_operCoordChange`). So `q`
transforms as a projective connection, not as a quadratic differential. To first order, along the
vector field `a ∂_X`, this is

`δ_a q = a q' + 2 a' q - (1/2) a'''`

(`TauCeti.ProjectiveGeneralLinear.operLieDeriv`). For `a = X` it is `X q' + 2 q`, and for `a = X³`
the last term contributes `-3`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operCoordChange φ`: the map `q ↦ q^φ`, a permutation of `R⸨X⸩`.
* `TauCeti.ProjectiveGeneralLinear.operCoordChangeHom`: these maps as a right action of the group of
  formal coordinates.
* `TauCeti.ProjectiveGeneralLinear.operCoordMulAction`: the corresponding left action
  `φ • q = q^(φ⁻¹)`.
* `TauCeti.ProjectiveGeneralLinear.operLieDeriv a`: the map `q ↦ δ_a q`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_eq_operTangent_operCoordChange`: if an oper has
  coordinate `q`, its pullback along `φ` has coordinate `q^φ`.
* `TauCeti.ProjectiveGeneralLinear.operCoordChange_mul`: `q^(φ ∘ ψ) = (q^φ)^ψ`.
* `TauCeti.ProjectiveGeneralLinear.operCoordChange_mem_range_iff`: changes of coordinate preserve
  the opers without a pole.
* `TauCeti.ProjectiveGeneralLinear.operCoordChange_infinitesimal_apply`: `q ↦ q + e δ_a q` is the
  change of coordinate along `X + e a`, `e² = 0`.
* `TauCeti.ProjectiveGeneralLinear.operLieDeriv_commutator`: compatibility with the bracket of
  vector fields.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7, equations (3.5-11) and (3.5-12).
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries Matrix

namespace TauCeti.ProjectiveGeneralLinear

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-! ### The action of formal coordinates -/

/-- The change of coordinate `q ↦ q^φ = (φ')² q(φ) - (1/2) {φ, X}` of `PGL₂`-opers in canonical
form, where `{φ, X}` is the Schwarzian. Its inverse is the change of coordinate along the
compositional inverse of `φ` (`TauCeti.ProjectiveGeneralLinear.operCoordChange_symm`). -/
noncomputable def operCoordChange (φ : FormalCoordinate R) : R⸨X⸩ ≃ R⸨X⸩ :=
  (LaurentSeries.substFormEquiv 2 φ).toEquiv.trans
    (Equiv.subRight (HahnSeries.C ⅟(2 : R) * φ.schwarzian))

theorem operCoordChange_apply (φ : FormalCoordinate R) (q : R⸨X⸩) :
    operCoordChange φ q =
      LaurentSeries.substFormEquiv 2 φ q - HahnSeries.C ⅟(2 : R) * φ.schwarzian := (rfl)

/-- The formula `q^φ = (φ')² q(φ) - (1/2) {φ, X}` in terms of the unit `φ'` of `R⸨X⸩` and its
Schwarzian along `d/dX`. -/
theorem operCoordChange_eq (φ : FormalCoordinate R) (q : R⸨X⸩) :
    operCoordChange φ q = (φ.derivativeUnit : R⸨X⸩) ^ 2 * LaurentSeries.substAlgEquiv φ q -
      ⅟(2 : R⸨X⸩) * (laurentSeriesAlgebraDerivation R).schwarzian φ.derivativeUnit := by
  rw [operCoordChange_apply, LaurentSeries.substFormEquiv_apply, FormalCoordinate.schwarzian_def,
    HahnSeries.invOf_ofNat, zpow_ofNat, Units.val_pow_eq_pow_val, mul_comm (_ ^ 2)]

@[simp]
theorem operCoordChange_one : operCoordChange (1 : FormalCoordinate R) = .refl _ :=
  Equiv.ext fun q ↦ by simp [operCoordChange_apply]

/-- **Changes of coordinate compose contravariantly**: `q^(φ ∘ ψ) = (q^φ)^ψ`. -/
@[simp]
theorem operCoordChange_mul (φ ψ : FormalCoordinate R) :
    operCoordChange (φ * ψ) = (operCoordChange φ).trans (operCoordChange ψ) := Equiv.ext fun q ↦ by
  have hC : LaurentSeries.substFormEquiv 2 ψ (HahnSeries.C ⅟(2 : R) * φ.schwarzian) =
      HahnSeries.C ⅟(2 : R) * LaurentSeries.substFormEquiv 2 ψ φ.schwarzian := by
    rw [C_mul_eq_smul, C_mul_eq_smul, map_smul]
  rw [Equiv.trans_apply, operCoordChange_apply, operCoordChange_apply, operCoordChange_apply,
    map_sub, hC, LaurentSeries.substFormEquiv_mul, LinearEquiv.trans_apply,
    FormalCoordinate.schwarzian_mul]
  ring

@[simp]
theorem operCoordChange_symm (φ : FormalCoordinate R) :
    (operCoordChange φ).symm = operCoordChange φ⁻¹ := Equiv.ext fun q ↦ by
  rw [Equiv.symm_apply_eq, ← Equiv.trans_apply, ← operCoordChange_mul, inv_mul_cancel,
    operCoordChange_one, Equiv.refl_apply]

/-- The changes of coordinate of `PGL₂`-opers form a right action of the group of formal
coordinates, recorded as a homomorphism to the opposite of the permutation group of `R⸨X⸩`. -/
noncomputable def operCoordChangeHom : FormalCoordinate R →* (Equiv.Perm R⸨X⸩)ᵐᵒᵖ where
  toFun φ := .op (operCoordChange φ)
  map_one' := by rw [operCoordChange_one, ← Equiv.Perm.one_def, MulOpposite.op_one]
  map_mul' φ ψ := by rw [operCoordChange_mul, ← MulOpposite.op_mul, Equiv.Perm.mul_def]

@[simp]
theorem operCoordChangeHom_apply (φ : FormalCoordinate R) :
    operCoordChangeHom φ = .op (operCoordChange φ) := (rfl)

variable (R) in
/-- The left action of the group of formal coordinates on `PGL₂`-opers in canonical form,
`φ • q = q^(φ⁻¹)`. The inverse turns the right action `q ↦ q^φ` into a left action, as for the
action of formal coordinates on loops. This is not an instance, since Laurent series also model
functions and differentials, on which formal coordinates act differently; use it with
`attribute [local instance]`. -/
noncomputable abbrev operCoordMulAction : MulAction (FormalCoordinate R) R⸨X⸩ where
  smul φ q := operCoordChange φ⁻¹ q
  -- in both laws `show` unfolds the field `smul` just defined
  one_smul q := show operCoordChange (1 : FormalCoordinate R)⁻¹ q = q by simp
  mul_smul φ ψ q := show operCoordChange (φ * ψ)⁻¹ q =
    operCoordChange φ⁻¹ (operCoordChange ψ⁻¹ q) by simp

section MulAction

attribute [local instance] operCoordMulAction

/-- A formal coordinate `φ` moves the oper with coordinate `q` to the one with coordinate
`q^(φ⁻¹)`. -/
theorem operCoordMulAction_smul_def (φ : FormalCoordinate R) (q : R⸨X⸩) :
    φ • q = operCoordChange φ⁻¹ q :=
  -- by definition of the action
  rfl

end MulAction

/-- The change of coordinate is natural in the coefficient ring. -/
theorem mapRingHom_operCoordChange {S : Type*} [CommRing S] [Invertible (2 : S)] (σ : R →+* S)
    (φ : FormalCoordinate R) (q : R⸨X⸩) :
    mapRingHom σ (operCoordChange φ q) =
      operCoordChange (FormalCoordinate.map σ φ) (mapRingHom σ q) := by
  rw [operCoordChange_apply, operCoordChange_apply, map_sub, map_mul,
    LaurentSeries.mapRingHom_substFormEquiv, FormalCoordinate.mapRingHom_schwarzian,
    mapRingHom_apply _ (HahnSeries.C _), HahnSeries.map_C, map_invOf_ofNat]

/-- For the coordinate `a X` the Schwarzian vanishes, and `q^φ = a² q(a X)`. -/
@[simp]
theorem operCoordChange_homothety_apply (a : Rˣ) (q : R⸨X⸩) :
    operCoordChange (FormalCoordinate.homothety a) q =
      HahnSeries.C ((a : R) ^ 2) * LaurentSeries.rescale a q := by
  rw [operCoordChange_apply, FormalCoordinate.schwarzian_homothety, mul_zero, sub_zero,
    LaurentSeries.substFormEquiv_apply, LaurentSeries.substAlgEquiv_homothety, zpow_ofNat,
    Units.val_pow_eq_pow_val, FormalCoordinate.val_derivativeUnit_homothety, map_pow, mul_comm]

private theorem operCoordChange_mem_range (φ : FormalCoordinate R) {q : R⸨X⸩}
    (hq : q ∈ (ofPowerSeries ℤ R).range) : operCoordChange φ q ∈ (ofPowerSeries ℤ R).range := by
  obtain ⟨f, rfl⟩ := hq
  rw [operCoordChange_apply, LaurentSeries.substFormEquiv_apply, zpow_ofNat,
    Units.val_pow_eq_pow_val, FormalCoordinate.val_derivativeUnit, LaurentSeries.substAlgEquiv_coe,
    ← PowerSeries.coe_derivative, ← ofPowerSeries_C]
  exact sub_mem (mul_mem (RingHom.mem_range_self _ _) (pow_mem (RingHom.mem_range_self _ _) 2))
    (mul_mem (RingHom.mem_range_self _ _) φ.schwarzian_mem_range)

/-- **Changes of coordinate preserve regular opers**: `q^φ` is a power series exactly when `q`
is. -/
theorem operCoordChange_mem_range_iff {φ : FormalCoordinate R} {q : R⸨X⸩} :
    operCoordChange φ q ∈ (ofPowerSeries ℤ R).range ↔ q ∈ (ofPowerSeries ℤ R).range := by
  refine ⟨fun h ↦ ?_, operCoordChange_mem_range φ⟩
  simpa [← operCoordChange_symm] using operCoordChange_mem_range φ⁻¹ h

/-! ### Comparison with the pullback of connections -/

/-- **The coordinate of the pullback of an oper.** If an upper triangular gauge transformation
brings the connection `d + A dX` to the canonical form with coordinate `q`, then one brings its
pullback `d + φ' A(φ) dX` along the coordinate `φ` to the canonical form with coordinate `q^φ`. By
`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operTangent`, `q^φ` is the only coordinate with
this property. -/
theorem exists_pointGauge_eq_operTangent_operCoordChange (φ : FormalCoordinate R)
    {A : Matrix (Fin 2) (Fin 2) R⸨X⸩} {q : R⸨X⸩}
    (hA : ∃ g ∈ GL2Borel R⸨X⸩, (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix 2 g)
      (tangentOfMatrix 2 A) = operTangent R q) :
    ∃ g ∈ GL2Borel R⸨X⸩, (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix 2 g)
      (tangentOfMatrix 2 ((φ.derivativeUnit : R⸨X⸩) • A.map (LaurentSeries.substAlgEquiv φ))) =
        operTangent R (operCoordChange φ q) := by
  have h := exists_pointGauge_smul_map_eq_operTangent (laurentSeriesAlgebraDerivation R)
    (laurentSeriesAlgebraDerivation R) φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv hA
  simpa only [RingHom.coe_coe, operCoordChange_eq] using h

/-! ### The action of vector fields -/

/-- The infinitesimal change of coordinate `δ_a q = a q' + 2 a' q - (1/2) a'''` of a `PGL₂`-oper in
canonical form, along the vector field `a ∂_X`. -/
noncomputable def operLieDeriv (a q : R⸨X⸩) : R⸨X⸩ :=
  LaurentSeries.lieDerivForm 2 a q -
    HahnSeries.C ⅟(2 : R) * (_root_.LaurentSeries.derivative R)^[3] a

theorem operLieDeriv_def (a q : R⸨X⸩) :
    operLieDeriv a q = LaurentSeries.lieDerivForm 2 a q -
      HahnSeries.C ⅟(2 : R) * (_root_.LaurentSeries.derivative R)^[3] a := (rfl)

/-- The infinitesimal change of coordinate `δ_a q = a q' + 2 a' q - (1/2) a'''`, written with the
derivation of Laurent series. -/
theorem operLieDeriv_eq (a q : R⸨X⸩) :
    operLieDeriv a q =
      a * laurentSeriesAlgebraDerivation R q + 2 * (laurentSeriesAlgebraDerivation R a * q) -
        ⅟(2 : R⸨X⸩) * laurentSeriesAlgebraDerivation R (laurentSeriesAlgebraDerivation R
          (laurentSeriesAlgebraDerivation R a)) := by
  simp only [operLieDeriv_def, LaurentSeries.lieDerivForm_apply,
    laurentSeriesAlgebraDerivation_apply, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq, HahnSeries.invOf_ofNat, map_ofNat]

section Relative

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- The infinitesimal change of coordinate, written with the derivation of Laurent series as a
derivation over a base ring `k`. -/
theorem operLieDeriv_eq_relativeLaurentSeriesDerivation (k : Type*) [CommRing k] [Algebra k R]
    (v q : R⸨X⸩) :
    operLieDeriv v q = v * relativeLaurentSeriesDerivation k R q +
      2 * (relativeLaurentSeriesDerivation k R v * q) - ⅟(2 : R⸨X⸩) *
        relativeLaurentSeriesDerivation k R (relativeLaurentSeriesDerivation k R
          (relativeLaurentSeriesDerivation k R v)) := by
  simp only [operLieDeriv_eq, relativeLaurentSeriesDerivation_apply,
    laurentSeriesAlgebraDerivation_apply]

end Relative

@[simp]
theorem operLieDeriv_zero (q : R⸨X⸩) : operLieDeriv 0 q = 0 := by
  simp [operLieDeriv_def]

/-- `δ_a q` is additive in the vector field. -/
@[simp]
theorem operLieDeriv_add (a b q : R⸨X⸩) :
    operLieDeriv (a + b) q = operLieDeriv a q + operLieDeriv b q := by
  simp only [operLieDeriv_def, LaurentSeries.lieDerivForm_apply, iterate_map_add, map_add]
  ring

/-- `δ_a q` is homogeneous in the vector field. -/
@[simp]
theorem operLieDeriv_smul (r : R) (a q : R⸨X⸩) :
    operLieDeriv (r • a) q = r • operLieDeriv a q := by
  simp only [operLieDeriv_def, LaurentSeries.lieDerivForm_apply, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id_eq, map_smul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub]

@[simp]
theorem operLieDeriv_neg (a q : R⸨X⸩) : operLieDeriv (-a) q = -operLieDeriv a q := by
  rw [← neg_one_smul R a, operLieDeriv_smul, neg_one_smul]

@[simp]
theorem operLieDeriv_sub (a b q : R⸨X⸩) :
    operLieDeriv (a - b) q = operLieDeriv a q - operLieDeriv b q := by
  rw [sub_eq_add_neg, operLieDeriv_add, operLieDeriv_neg, sub_eq_add_neg]

/-- The infinitesimal change of coordinate is natural in the coefficient ring. -/
theorem mapRingHom_operLieDeriv {S : Type*} [CommRing S] [Invertible (2 : S)] (σ : R →+* S)
    (a q : R⸨X⸩) :
    mapRingHom σ (operLieDeriv a q) = operLieDeriv (mapRingHom σ a) (mapRingHom σ q) := by
  simp only [operLieDeriv_def, LaurentSeries.lieDerivForm_apply, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id_eq, map_sub, map_add, map_mul,
    _root_.LaurentSeries.derivative_mapRingHom, map_invOf_ofNat, map_ofNat]

/-- Up to elements killed by the scalar `e`, the infinitesimal change of coordinate `δ_a q` depends
only on `a` and `q` up to such elements. -/
theorem C_mul_operLieDeriv_congr {e : R} {a a' q q' : R⸨X⸩}
    (ha : HahnSeries.C e * a = HahnSeries.C e * a')
    (hq : HahnSeries.C e * q = HahnSeries.C e * q') :
    HahnSeries.C e * operLieDeriv a q = HahnSeries.C e * operLieDeriv a' q' := by
  let D := laurentSeriesAlgebraDerivation R
  have hD {b b' : R⸨X⸩} (h : HahnSeries.C e * b = HahnSeries.C e * b') :
      HahnSeries.C e * D b = HahnSeries.C e * D b' := by
    simpa [D] using congrArg D h
  rw [operLieDeriv_eq, operLieDeriv_eq]
  linear_combination a * hD hq + D q' * ha + 2 * (D a * hq + q' * hD ha) -
    ⅟(2 : R⸨X⸩) * hD (hD (hD ha))

/-- **`δ_a` is the first-order part of the change of coordinate**: along `X + e a`, `e² = 0`, it is
`q ↦ q + e δ_a q`. -/
@[simp]
theorem operCoordChange_infinitesimal_apply {e : R} (he : e ^ 2 = 0) {a : R⟦X⟧}
    (ha : e * constantCoeff a = 0) (q : R⸨X⸩) :
    operCoordChange (FormalCoordinate.infinitesimal e he a ha) q =
      q + HahnSeries.C e * operLieDeriv (a : R⸨X⸩) q := by
  rw [operCoordChange_apply, FormalCoordinate.schwarzian_infinitesimal,
    LaurentSeries.substFormEquiv_infinitesimal_apply, operLieDeriv_def, Int.cast_ofNat]
  ring

/-- **The infinitesimal action represents the vector fields.** The affine maps `δ_a`, whose linear
parts are the Lie derivatives `L_a` of quadratic differentials, satisfy
`L_a (δ_b q) - L_b (δ_a q) = δ_(a b' - b a') q`: the term `-(1/2) a'''` is a cocycle. -/
theorem operLieDeriv_commutator (a b q : R⸨X⸩) :
    LaurentSeries.lieDerivForm 2 a (operLieDeriv b q) -
        LaurentSeries.lieDerivForm 2 b (operLieDeriv a q) =
      operLieDeriv (a * _root_.LaurentSeries.derivative R b -
        b * _root_.LaurentSeries.derivative R a) q := by
  have h := LaurentSeries.lieDerivForm_commutator (2 : R) a b q
  have hC (f : R⸨X⸩) (c : R⸨X⸩) : LaurentSeries.lieDerivForm 2 c (HahnSeries.C ⅟(2 : R) * f) =
      HahnSeries.C ⅟(2 : R) * LaurentSeries.lieDerivForm 2 c f := by
    rw [C_mul_eq_smul, C_mul_eq_smul, map_smul]
  have h2 : (HahnSeries.C (2 : R) : R⸨X⸩) = 2 := map_ofNat _ 2
  rw [operLieDeriv_def, operLieDeriv_def, operLieDeriv_def, map_sub, map_sub, hC, hC, ← h]
  simp only [LaurentSeries.lieDerivForm_apply, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq, h2, ← laurentSeriesDerivation_apply, map_sub, map_add,
    Derivation.leibniz, smul_eq_mul]
  ring

/-- The infinitesimal action of the monomial vector field `r X ^ (n + 1) ∂_X`:
`δ q = r X ^ (n + 1) q' + 2 (n + 1) r X ^ n q - (1/2) (n + 1) n (n - 1) r X ^ (n - 2)`. For
`n = 0`, the vector field `X ∂_X`, it is `X q' + 2 q`; for `n = 2`, the vector field `X³ ∂_X`, the
last term is `-3`. -/
theorem operLieDeriv_single (n : ℤ) (r : R) (q : R⸨X⸩) :
    operLieDeriv (single (n + 1) r) q =
      single (n + 1) r * _root_.LaurentSeries.derivative R q + single n (2 * (n + 1) * r) * q -
        single (n - 2) (⅟(2 : R) * ((n + 1) * n * (n - 1) * r)) := by
  have hd (m : ℤ) (c : R) :
      _root_.LaurentSeries.derivative R (single m c) = single (m - 1) (m * c) := by
    simp
  -- the exponents, and the coefficients of `2 a'` and of `a'''`
  have h1 : n + 1 - 1 = n := by ring
  have h2 : n - 1 - 1 = n - 2 := by ring
  have hc1 : 2 * (((n + 1 : ℤ) : R) * r) = 2 * (n + 1) * r := by push_cast; ring
  have hc3 : ((n - 1 : ℤ) : R) * (n * (((n + 1 : ℤ) : R) * r)) = (n + 1) * n * (n - 1) * r := by
    push_cast; ring
  rw [operLieDeriv_def, LaurentSeries.lieDerivForm_apply, ← mul_assoc]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd, h1, h2,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, hc1, hc3]

end TauCeti.ProjectiveGeneralLinear
