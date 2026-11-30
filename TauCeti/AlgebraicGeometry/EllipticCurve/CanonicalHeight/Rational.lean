/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.LiftBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# The canonical height on the rational Mordell–Weil space

The canonical height of an elliptic curve `W` is a `ℤ`-quadratic map on its group of points
(`WeierstrassCurve.Affine.canonicalHeightQuadratic`). Since its values lie in the `ℚ`-vector space
`ℝ`, it extends uniquely to a `ℚ`-quadratic map on the rational Mordell–Weil space
`ℚ ⊗[ℤ] W.Point`, with value `q ^ 2 * P.canonicalHeight` at `q ⊗ₜ P`. Rational combinations of
points live in this space: for instance the average `(1 / d) ⊗ₜ P` of `d` points with sum `P`,
whose height is `P.canonicalHeight / d ^ 2`. This is the height in which Gross–Zagier formulas
are stated (Cai–Shu–Tian, §1). Torsion points become zero in `ℚ ⊗[ℤ] W.Point`, and when the
canonical height satisfies Northcott finiteness the extension is positive definite: it vanishes
only at `0`.

The space is written scalar first, as the carrier `ℚ ⊗[ℤ] W.Point` of Mathlib's
`TensorProduct.leftModule`; `TensorProduct.comm` identifies it with the point-first notation
`E(K) ⊗ ℚ` of the literature.

## Main definitions

* `WeierstrassCurve.Affine.canonicalHeightRat`: the canonical height on `ℚ ⊗[ℤ] W.Point`.
* `WeierstrassCurve.Affine.neronTatePairingRat`: the Néron–Tate pairing on `ℚ ⊗[ℤ] W.Point`.

## Main results

* `WeierstrassCurve.Affine.canonicalHeightRat_tmul`: its value at `q ⊗ₜ P` is
  `q ^ 2 * P.canonicalHeight`.
* `WeierstrassCurve.Affine.canonicalHeightRat_exists_unique`: it is the unique `ℚ`-quadratic map
  on `ℚ ⊗[ℤ] W.Point` restricting to the canonical height along `P ↦ 1 ⊗ₜ P`.
* `WeierstrassCurve.Affine.canonicalHeightRat_nonneg`: it is nonnegative.
* `WeierstrassCurve.Affine.posDef_canonicalHeightRat`: under Northcott finiteness it is positive
  definite.
* `WeierstrassCurve.Affine.neronTatePairingRat_self`: the extended pairing recovers the extended
  height on the diagonal.

## References

* L. Cai, J. Shu, Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number
  Theory 8 (2014), no. 10, 2523–2572, §1.
-/

public section

open scoped TensorProduct
open TensorProduct

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F} [Height.AdmissibleAbsValues F] [DecidableEq F]
  [W.toAffine.IsElliptic]

variable (W) in
/-- **The canonical height on the rational Mordell–Weil space** `ℚ ⊗[ℤ] W.Point`: the unique
`ℚ`-quadratic map taking the value `q ^ 2 * P.canonicalHeight` at `q ⊗ₜ P`. -/
noncomputable def canonicalHeightRat : QuadraticMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ :=
  (canonicalHeightQuadratic W).liftBaseChange ℚ

@[simp]
theorem canonicalHeightRat_tmul (q : ℚ) (P : W.Point) :
    canonicalHeightRat W (q ⊗ₜ P) = (q : ℝ) ^ 2 * P.canonicalHeight := by
  rw [canonicalHeightRat, QuadraticMap.liftBaseChange_tmul, canonicalHeightQuadratic_apply,
    Rat.smul_def, Rat.cast_mul, sq]

theorem canonicalHeightRat_one_tmul (P : W.Point) :
    canonicalHeightRat W (1 ⊗ₜ P) = P.canonicalHeight := by
  simp

/-- `canonicalHeightRat W` is the only `ℚ`-quadratic map on `ℚ ⊗[ℤ] W.Point` restricting to the
canonical height along `P ↦ 1 ⊗ₜ P`. -/
theorem eq_canonicalHeightRat_iff {q : QuadraticMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ} :
    q = canonicalHeightRat W ↔ ∀ P : W.Point, q (1 ⊗ₜ P) = P.canonicalHeight := by
  simp [canonicalHeightRat, QuadraticMap.eq_liftBaseChange_iff]

variable (W) in
/-- **The canonical height extends uniquely to the rational Mordell–Weil space**: there is a
unique `ℚ`-quadratic map on `ℚ ⊗[ℤ] W.Point` whose value at `1 ⊗ₜ P` is the canonical height of
`P`. -/
theorem canonicalHeightRat_exists_unique :
    ∃! q : QuadraticMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ,
      ∀ P : W.Point, q ((1 : ℚ) ⊗ₜ[ℤ] P) = P.canonicalHeight := by
  simpa only [canonicalHeightQuadratic_apply] using
    (canonicalHeightQuadratic W).existsUnique_liftBaseChange (A := ℚ)

/-- Every `x : ℚ ⊗[ℤ] W.Point` is a fraction `(1 ⊗ₜ P) / n`, so its extended height is
`P.canonicalHeight / n ^ 2`. -/
private theorem exists_smul_eq_one_tmul (x : ℚ ⊗[ℤ] W.Point) :
    ∃ (n : ℤ) (P : W.Point), n ≠ 0 ∧ n • x = 1 ⊗ₜ P ∧
      (n : ℝ) ^ 2 * canonicalHeightRat W x = P.canonicalHeight := by
  obtain ⟨n, P, hP, h⟩ :=
    (canonicalHeightQuadratic W).exists_smul_liftBaseChange_eq (nonZeroDivisors ℤ) x
  exact ⟨n, P, nonZeroDivisors.ne_zero n.property, hP, by
    simpa [canonicalHeightRat, sq, zsmul_eq_mul] using h⟩

/-- **The extended canonical height is nonnegative.** -/
theorem canonicalHeightRat_nonneg (x : ℚ ⊗[ℤ] W.Point) : 0 ≤ canonicalHeightRat W x := by
  obtain ⟨n, P, hn, -, h⟩ := exists_smul_eq_one_tmul x
  exact nonneg_of_mul_nonneg_right (h ▸ P.canonicalHeight_nonneg) (by positivity)

/-- **Under Northcott finiteness, the extended canonical height vanishes only at `0`.** Torsion
points already become `0` in `ℚ ⊗[ℤ] W.Point`. -/
theorem canonicalHeightRat_eq_zero_iff [Northcott (Point.canonicalHeight (W := W))]
    (x : ℚ ⊗[ℤ] W.Point) : canonicalHeightRat W x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ QuadraticMap.map_zero _⟩
  obtain ⟨n, P, hn, hP, h⟩ := exists_smul_eq_one_tmul x
  have hP0 : IsOfFinAddOrder P := by
    simpa [hx, eq_comm (a := (0 : ℝ)), Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder] using h
  simpa [TauCeti.tmul_eq_zero_of_isOfFinAddOrder _ hP0, ← Int.cast_smul_eq_zsmul ℚ, hn] using hP

/-- **Under Northcott finiteness, the extended canonical height is positive definite.** -/
theorem posDef_canonicalHeightRat [Northcott (Point.canonicalHeight (W := W))] :
    (canonicalHeightRat W).PosDef :=
  QuadraticMap.posDef_of_nonneg canonicalHeightRat_nonneg fun x ↦
    (canonicalHeightRat_eq_zero_iff x).mp

variable (W) in
/-- **The Néron–Tate pairing on the rational Mordell–Weil space** `ℚ ⊗[ℤ] W.Point`, taking the
value `a * b * ⟨P, Q⟩` at `(a ⊗ₜ P, b ⊗ₜ Q)`. -/
noncomputable def neronTatePairingRat : LinearMap.BilinMap ℚ (ℚ ⊗[ℤ] W.Point) ℝ :=
  LinearMap.BilinMap.liftBaseChange ℚ (neronTatePairing W)

@[simp]
theorem neronTatePairingRat_tmul (a b : ℚ) (P Q : W.Point) :
    neronTatePairingRat W (a ⊗ₜ P) (b ⊗ₜ Q) = a * b * neronTatePairing W P Q := by
  rw [neronTatePairingRat, LinearMap.BilinMap.liftBaseChange_tmul, Rat.smul_def, Rat.cast_mul]

/-- The extended pairing is the bilinear map associated with the extended height. -/
theorem neronTatePairingRat_eq_associated :
    neronTatePairingRat W = QuadraticMap.associated (canonicalHeightRat W) := by
  have h : neronTatePairing W = QuadraticMap.associated (canonicalHeightQuadratic W) :=
    LinearMap.ext₂ fun P Q ↦ by
      simp [neronTatePairing_apply, QuadraticMap.associated_apply, div_eq_inv_mul]
  rw [neronTatePairingRat, h, canonicalHeightRat, QuadraticMap.associated_liftBaseChange]

/-- **The extended pairing recovers the extended height on the diagonal.** -/
@[simp]
theorem neronTatePairingRat_self (x : ℚ ⊗[ℤ] W.Point) :
    neronTatePairingRat W x x = canonicalHeightRat W x := by
  rw [neronTatePairingRat_eq_associated, QuadraticMap.associated_eq_self_apply]

/-- **The extended pairing is symmetric**, as an equality of bilinear maps. -/
@[simp]
theorem neronTatePairingRat_flip : (neronTatePairingRat W).flip = neronTatePairingRat W :=
  LinearMap.BilinMap.eq_liftBaseChange_iff.mpr fun P Q ↦ by
    simp [neronTatePairingRat, neronTatePairing_comm]

/-- **The extended pairing is symmetric.** -/
theorem neronTatePairingRat_comm (x y : ℚ ⊗[ℤ] W.Point) :
    neronTatePairingRat W x y = neronTatePairingRat W y x := by
  rw [neronTatePairingRat_eq_associated, QuadraticMap.associated_isSymm]

end WeierstrassCurve.Affine
