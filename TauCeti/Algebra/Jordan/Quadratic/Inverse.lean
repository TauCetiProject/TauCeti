/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.Algebra.Jordan.Quadratic.Basic
import TauCeti.Algebra.Jordan.Frame.Peirce
import TauCeti.Algebra.Jordan.FundamentalFormula

/-!
# Jordan inversion and quadratic invertibility

Write `P(x)` for `quadratic R x`. In any unital commutative Jordan ring without `2`-torsion,
`P(x)` is invertible iff `x` has a Jordan inverse (`isUnit_quadratic_iff_exists_jordanInv`), and
`P(x) y` has a Jordan inverse iff `x` and `y` do (`exists_jordanInv_quadratic_iff`).

In a finite-dimensional formally real unital commutative Jordan algebra `J` over a real closed
field `K`, `P(x)` is invertible iff `0` is not an eigenvalue of `x` (`isUnit_quadratic_iff`), and
then its inverse is `P(x⁻¹)` (`ringInverse_quadratic`). `P(x) x⁻¹ = x` holds for every `x`, and
for invertible elements `P(w⁻¹) ∘ L_w = L_(w⁻¹)` and `(P(x) y)⁻¹ = P(x⁻¹) y⁻¹`.

## Main results

* `TauCeti.Jordan.isUnit_quadratic_iff_exists_jordanInv` and
  `TauCeti.Jordan.exists_jordanInv_quadratic_iff`: purely algebraic inverse criteria without
  `2`-torsion.
* `TauCeti.Jordan.isUnit_quadratic_iff` and `TauCeti.Jordan.ringInverse_quadratic`: over a real
  closed field, `P(x)` is invertible iff `0` is not an eigenvalue of `x`, with inverse `P(x⁻¹)`.
* `TauCeti.Jordan.zero_notMem_spectralEigenvalues_quadratic_iff` and
  `TauCeti.Jordan.jordanInv_quadratic`: `P(x) y` is invertible iff `x` and `y` are, and then
  `(P(x) y)⁻¹ = P(x⁻¹) y⁻¹`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Sections II.3 and III.2.
* K. McCrimmon, *A Taste of Jordan Algebras*, Section II.6.
-/

public section

noncomputable section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

section AlgebraicInverse

variable (R : Type*) {J : Type*} [CommSemiring R] [NonAssocCommRing J] [Module R J]
  [SMulCommClass R J J] [IsCommJordan J]

/-- In any unital commutative Jordan ring without `2`-torsion, `P(x)` is invertible iff `x` has a
Jordan inverse, that is, some `y` with `x * y = 1` and `x * x * y = x`. -/
theorem isUnit_quadratic_iff_exists_jordanInv (h₂ : IsSMulRegular J (2 : ℕ)) (x : J) :
    IsUnit (quadratic R x) ↔ ∃ y : J, x * y = 1 ∧ x * x * y = x := by
  constructor
  · rintro ⟨u, hu⟩
    let y : J := (↑u⁻¹ : Module.End R J) x
    have hxy_P : quadratic R x y = x := by
      simpa only [hu, mul_apply_eq_comp, y, one_apply_eq_self] using
        congrArg (fun f : Module.End R J ↦ f x) u.mul_inv
    have hcomm : quadratic R x (x * y) = x * quadratic R x y := by
      simp only [quadratic_apply, mul_sub, mul_smul_comm]
      congr 1
      exact IsJordan.lmul_lmul_comm_lmul x y
    have h1 : x * y = 1 := ((Module.End.isUnit_iff _).mp ⟨u, hu⟩).injective <| by
      rw [hcomm, hxy_P, quadratic_apply_one]
    refine ⟨y, h1, ?_⟩
    rw [quadratic_apply, h1, mul_one, two_smul] at hxy_P
    exact add_right_cancel (sub_eq_iff_eq_add'.mp hxy_P).symm
  · rintro ⟨y, h1, h2⟩
    have hyx : y * x = 1 := (mul_comm y x).trans h1
    have hx2y2 : x * x * (y * y) = 1 := by
      have h := mul_mul_mul_sub_add_add_eq_zero h₂ x x y y
      exact (by simpa only [h1, hyx, mul_one, one_mul, h2, sub_self, zero_add,
        sub_eq_zero] using h : 1 = x * x * (y * y)).symm
    have hxxy2 : x * (x * (y * y)) = 1 := by
      have h := mul_mul_mul_sub_add_add_eq_zero h₂ y y x x
      rw [← hx2y2]
      simpa only [h1, hyx, mul_one, one_mul, sub_self, zero_add, sub_eq_zero,
        mul_comm (y * y)] using h
    have hP : quadratic R x (y * y) = 1 := by
      rw [quadratic_apply, hxxy2, hx2y2, two_smul, add_sub_cancel_right]
    have hF : quadratic R x * (quadratic R (y * y) * quadratic R x) = 1 := by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← fundamentalFormula R h₂, hP,
        quadratic_one]
    exact isUnit_iff_exists_and_exists.mpr
      ⟨⟨quadratic R (y * y) * quadratic R x, hF⟩,
        ⟨quadratic R x * quadratic R (y * y), by rw [mul_assoc, hF]⟩⟩

/-- In any unital commutative Jordan ring without `2`-torsion, `P(x) y` has a Jordan inverse iff
`x` and `y` have one. -/
theorem exists_jordanInv_quadratic_iff (h₂ : IsSMulRegular J (2 : ℕ)) (x y : J) :
    (∃ z : J, quadratic R x y * z = 1 ∧
        quadratic R x y * quadratic R x y * z = quadratic R x y) ↔
      (∃ u : J, x * u = 1 ∧ x * x * u = x) ∧ (∃ v : J, y * v = 1 ∧ y * y * v = y) := by
  simpa only [← isUnit_quadratic_iff_exists_jordanInv R h₂] using
    h₂.isUnit_quadratic_apply_iff (R := R) x y

end AlgebraicInverse

section RealClosed

variable {K J : Type*} [Field K] [IsRealClosed K] [NonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- `P(x) x⁻¹ = x`, also at singular `x`, where `jordanInv` fixes the zero eigenvalue. -/
@[simp]
theorem quadratic_jordanInv_self (x : J) : quadratic K x (jordanInv K x) = x := by
  have hcomm : x * (x * jordanInv K x) = x := by
    have hc := LinearMap.congr_fun (commute_mulLeft_jordanInv (K := K) x).eq x
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
    rw [mul_comm x (jordanInv K x), ← hc, mul_comm (jordanInv K x), mul_self_mul_jordanInv]
  rw [quadratic_apply, hcomm, mul_self_mul_jordanInv, two_smul, add_sub_cancel_right]

/-- `P(x⁻¹) x = x⁻¹`, also at singular `x`. -/
@[simp]
theorem quadratic_jordanInv_apply_self (x : J) :
    quadratic K (jordanInv K x) x = jordanInv K x := by
  simpa only [jordanInv_jordanInv] using quadratic_jordanInv_self (K := K) (jordanInv K x)

/-- For invertible `x`, `P(x⁻¹)` is a left inverse of `P(x)`. -/
theorem quadratic_jordanInv_comp_quadratic {x : J} (hx : (0 : K) ∉ spectralEigenvalues K x) :
    quadratic K (jordanInv K x) ∘ₗ quadratic K x = LinearMap.id := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K x
  have hinv : jordanInv K x = ∑ i, (a i)⁻¹ • p i := jordanInv_eq_sum_of_isCompleteSystem hp hrep
  have h1 : jordanInv K x * x = 1 := (mul_comm _ _).trans (mul_jordanInv_eq_one hx)
  rw [hinv, hrep, quadratic_mul_of_same_system hp, ← hinv, ← hrep, h1, quadratic_one,
    Module.End.one_eq_id]

/-- For invertible `x`, `P(x⁻¹)` is a right inverse of `P(x)`. -/
theorem quadratic_comp_quadratic_jordanInv {x : J} (hx : (0 : K) ∉ spectralEigenvalues K x) :
    quadratic K x ∘ₗ quadratic K (jordanInv K x) = LinearMap.id := by
  have hinv : (0 : K) ∉ spectralEigenvalues K (jordanInv K x) :=
    zero_notMem_spectralEigenvalues_of_mul_eq_one
      ((mul_comm _ _).trans (mul_jordanInv_eq_one hx))
  simpa only [jordanInv_jordanInv] using quadratic_jordanInv_comp_quadratic hinv

private def quadraticUnit {x : J} (hx : (0 : K) ∉ spectralEigenvalues K x) : (Module.End K J)ˣ :=
  ⟨quadratic K x, quadratic K (jordanInv K x),
    by simpa only [Module.End.mul_eq_comp, Module.End.one_eq_id] using
      quadratic_comp_quadratic_jordanInv hx,
    by simpa only [Module.End.mul_eq_comp, Module.End.one_eq_id] using
      quadratic_jordanInv_comp_quadratic hx⟩

/-- `P(x)` is invertible iff `0` is not an eigenvalue of `x`. -/
theorem isUnit_quadratic_iff (x : J) :
    IsUnit (quadratic K x) ↔ (0 : K) ∉ spectralEigenvalues K x := by
  classical
  refine ⟨fun hunit h0 ↦ ?_, fun hx ↦ ⟨quadraticUnit hx, rfl⟩⟩
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K x
  obtain ⟨i, hi⟩ := (mem_spectralEigenvalues_iff_of_isCompleteSystem hp hrep).mp h0
  have hpi : p i ∈ peirceBlock K p s(i, i) :=
    mem_peirceBlock_diag.mpr (hp.isIdempotentElem i).eq
  have hzero : quadratic K x (p i) = 0 := by
    rw [hrep, quadratic_sum_smul_of_mem_peirceBlock hp a hpi, hi, mul_zero, zero_smul]
  exact hp.nonzero i
    (((Module.End.isUnit_iff _).mp hunit).injective (hzero.trans (map_zero _).symm))

/-- For invertible `x`, the inverse of `P(x)` is `P(x⁻¹)`. -/
theorem ringInverse_quadratic {x : J} (hx : (0 : K) ∉ spectralEigenvalues K x) :
    Ring.inverse (quadratic K x) = quadratic K (jordanInv K x) :=
  Ring.inverse_unit (quadraticUnit hx)

/-- For invertible `w`, `P(w⁻¹) ∘ L_w = L_(w⁻¹)`. -/
theorem quadratic_jordanInv_comp_mulLeft {w : J} (hw : (0 : K) ∉ spectralEigenvalues K w) :
    quadratic K (jordanInv K w) ∘ₗ LinearMap.mulLeft K w =
      LinearMap.mulLeft K (jordanInv K w) := by
  classical
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution K w
  have ha (i : Fin n) : a i ≠ 0 := fun h ↦
    hw ((mem_spectralEigenvalues_iff_of_isCompleteSystem hp hrep).mpr ⟨i, h⟩)
  have hinv := jordanInv_eq_sum_of_isCompleteSystem hp hrep
  refine hp.linearMap_ext_peirceBlock fun i j y hy ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hinv, hrep]
  simp only [sum_smul_mul_of_mem_peirceBlock hp _ hy, map_smul,
    quadratic_sum_smul_of_mem_peirceBlock hp _ hy, smul_smul]
  congr 1
  field_simp [ha i, ha j]
  ring

/-- `P(x) y` is invertible iff `x` and `y` are, in terms of eigenvalues. -/
theorem zero_notMem_spectralEigenvalues_quadratic_iff (x y : J) :
    (0 : K) ∉ spectralEigenvalues K (quadratic K x y) ↔
      (0 : K) ∉ spectralEigenvalues K x ∧ (0 : K) ∉ spectralEigenvalues K y := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  simpa only [isUnit_quadratic_iff] using
    (TauCeti.isSMulRegular_two K J).isUnit_quadratic_apply_iff (R := K) x y

/-- For invertible `x` and `y`, `(P(x) y)⁻¹ = P(x⁻¹) y⁻¹`. -/
theorem jordanInv_quadratic {x y : J} (hx : (0 : K) ∉ spectralEigenvalues K x)
    (hy : (0 : K) ∉ spectralEigenvalues K y) :
    jordanInv K (quadratic K x y) = quadratic K (jordanInv K x) (jordanInv K y) := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  -- Both sides have the same image `P(x) y` under the injective map `P(P(x) y)`.
  have hunit := (isUnit_quadratic_iff (quadratic K x y)).mpr
    ((zero_notMem_spectralEigenvalues_quadratic_iff x y).mpr ⟨hx, hy⟩)
  refine ((Module.End.isUnit_iff _).mp hunit).injective ?_
  have hxx : quadratic K x (quadratic K (jordanInv K x) (jordanInv K y)) = jordanInv K y :=
    LinearMap.congr_fun (quadratic_comp_quadratic_jordanInv hx) (jordanInv K y)
  rw [quadratic_jordanInv_self, fundamentalFormula K (TauCeti.isSMulRegular_two K J)]
  simp only [LinearMap.comp_apply, hxx, quadratic_jordanInv_self]

end RealClosed

end TauCeti.Jordan
