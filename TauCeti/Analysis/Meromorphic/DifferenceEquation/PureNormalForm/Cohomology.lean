/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PureNormalForm.Basic
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PositiveSlope
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.NegativeSlope
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.ZeroSlope
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Cohomology
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Difference cohomology of rational-slope normal forms

Restricting scalars from the ramified coordinate preserves the underlying vector
space over the constants and the differential `Φ - 1`. On scalar germs in the
ramified parameter `u` this differential sends `x` to `c⁻¹ u^a σ_p(x) - x`.
Thus the integral-slope recurrences apply at the chosen root `p` of `q`.

## Main results

* `rescaleFrobeniusSubOne_pureNormalForm_injective` gives vanishing of horizontal vectors at
  every nonzero slope, without assumptions on the order or norm of the dilation.
* For a complete field and contracting root, `rescaleFrobeniusSubOne_pureNormalForm_bijective`
  gives vanishing of both groups at positive slope. At negative slope `-d/r`,
  `pureNormalFormNegCokerEquiv` identifies the cokernel with `d` scalar coefficients.
* `finrank_ker_eq_finrank_quotient_range_rescaleFrobeniusSubOne_pureNormalForm_zero`
  gives equality of
  the two finite dimensions at slope zero, including resonances.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), §3.1.
-/

public noncomputable section

open scoped ModuleCat.Algebra

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
  (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)

local notation "K" => meromorphicGerms 𝕜 0
local notation "E" => pureNormalForm q r p hp a c

/-- In the ramified coordinate, the differential is the scalar monomial operator. -/
theorem pureNormalFormGermEquiv_rescaleFrobeniusSubOne (x : (E).carrier) :
    pureNormalFormGermEquiv q r p hp a c (rescaleFrobeniusSubOne q (E) x) =
      algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ) * coordinate (0 : 𝕜) ^ a *
        rescale p (pureNormalFormGermEquiv q r p hp a c x) -
          pureNormalFormGermEquiv q r p hp a c x := by
  rw [rescaleFrobeniusSubOne_apply, map_sub]
  congr 1
  rw [pureNormalFormGermEquiv_apply, pureNormalFormCarrierEquiv_frobenius q r p hp a c x,
    ramifiedRankOne_frobenius]
  simp [map_zpow₀]

private def vec : (E).carrier ≃ₗ[𝕜] (Unit → K) :=
  (pureNormalFormGermEquiv q r p hp a c).trans (LinearEquiv.funUnique Unit 𝕜 K).symm

private theorem vec_apply (x : (E).carrier) (i : Unit) :
    vec q r p hp a c x i = pureNormalFormGermEquiv q r p hp a c x := rfl

private theorem positive_comp (d : ℕ) :
    (vec q r p hp d c).toLinearMap ∘ₗ rescaleFrobeniusSubOne q (pureNormalForm q r p hp d c) =
      monomialMulRescaleSub p d (Matrix.GeneralLinearGroup.scalar Unit c⁻¹).val ∘ₗ
        (vec q r p hp d c).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, monomialMulRescaleSub_apply]
  simp only [LinearEquiv.coe_toLinearMap, vec_apply, pureNormalFormGermEquiv_rescaleFrobeniusSubOne,
    Fintype.sum_unique, Algebra.smul_def, zpow_natCast]
  simp [mul_left_comm, mul_assoc]

private def out (d : ℕ) : (pureNormalForm q r p hp (-(d : ℤ)) c).carrier ≃ₗ[𝕜] (Unit → K) :=
  (vec q r p hp (-(d : ℤ)) c).trans
    ((LinearEquiv.smulOfNeZero K (Unit → K) (coordinate (0 : 𝕜) ^ d * algebraMap 𝕜 K c.val)
      (by simp [coordinate_ne_zero])).restrictScalars 𝕜)

private theorem out_apply (d : ℕ) (x : (pureNormalForm q r p hp (-(d : ℤ)) c).carrier) :
    out q r p hp c d x = fun _ ↦ coordinate (0 : 𝕜) ^ d * algebraMap 𝕜 K c.val *
      pureNormalFormGermEquiv q r p hp (-(d : ℤ)) c x := by
  funext i
  rw [out, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.smulOfNeZero_apply, Pi.smul_apply, smul_eq_mul, vec_apply]

private theorem negative_comp (d : ℕ) :
    (out q r p hp c d).toLinearMap ∘ₗ
      rescaleFrobeniusSubOne q (pureNormalForm q r p hp (-(d : ℤ)) c) =
      rescaleSubMonomial p d (Matrix.GeneralLinearGroup.scalar Unit c).val ∘ₗ
        (vec q r p hp (-(d : ℤ)) c).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rescaleSubMonomial_apply,
    out_apply, vec_apply, pureNormalFormGermEquiv_rescaleFrobeniusSubOne,
    Fintype.sum_unique, Algebra.smul_def]
  simp [mul_sub, mul_assoc, coordinate_ne_zero]

-- At d = 0 the exponent -↑d reduces to 0. Keep this identification in one square.
private theorem zero_comp :
    (out q r p hp c 0).toLinearMap ∘ₗ rescaleFrobeniusSubOne q (pureNormalForm q r p hp 0 c) =
      rescaleSubMonomial p 0 (Matrix.GeneralLinearGroup.scalar Unit c).val ∘ₗ
        (vec q r p hp 0 c).toLinearMap :=
  negative_comp q r p hp c 0

/-- Positive numerator gives a bijective differential for a contracting root. -/
theorem rescaleFrobeniusSubOne_pureNormalForm_bijective [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) :
    Function.Bijective (rescaleFrobeniusSubOne q (pureNormalForm q r p hp d c)) := by
  exact (LinearEquiv.bijective_iff_of_comp_eq _ _ (positive_comp q r p hp c d)).mp
    (monomialMulRescaleSub_bijective p h hd _)

/-- Nonzero slopes have no horizontal vectors, for arbitrary dilation. -/
theorem rescaleFrobeniusSubOne_pureNormalForm_injective (ha : a ≠ 0) :
    Function.Injective (rescaleFrobeniusSubOne q (E)) := by
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ a = -(d : ℤ) := ⟨a.natAbs, by omega, by omega⟩
    exact (LinearEquiv.injective_iff_of_comp_eq _ _ (negative_comp q r p hp c d)).mp
      (rescaleSubMonomial_injective p hd _)
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ a = (d : ℤ) := ⟨a.natAbs, by omega, by omega⟩
    exact (LinearEquiv.injective_iff_of_comp_eq _ _ (positive_comp q r p hp c d)).mp
      (monomialMulRescaleSub_injective p hd _)

/-- The cokernel in slope `-d/r` has one free scalar for each exponent below `d`. -/
def pureNormalFormNegCokerEquiv [CompleteSpace 𝕜] (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) :
    ((pureNormalForm q r p hp (-(d : ℤ)) c).carrier ⧸
      LinearMap.range (rescaleFrobeniusSubOne q (pureNormalForm q r p hp (-(d : ℤ)) c))) ≃ₗ[𝕜]
      (Fin d → 𝕜) :=
  (LinearMap.cokerEquivOfComp _ _ (negative_comp q r p hp c d)).trans <|
    (polynomialDegreeLTEquivQuotientRange p h hd
      (Matrix.GeneralLinearGroup.scalar Unit c)).symm.trans
      (LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.funUnique Unit 𝕜 𝕜)

/-- The obstructions are the coefficients of the unique polynomial `P` of degree less than
`d` for which `c u^d x - P` belongs to the image of `σ_p - c u^d`, reading `x` as a germ in `u`. -/
@[simp]
theorem pureNormalFormNegCokerEquiv_mk [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d)
    (x : (pureNormalForm q r p hp (-(d : ℤ)) c).carrier) (i : Fin d) :
    pureNormalFormNegCokerEquiv q r p hp c h hd (Submodule.Quotient.mk x) i =
      ((rescaleSubMonomialEquiv p h hd (Matrix.GeneralLinearGroup.scalar Unit c)).symm
        (fun _ ↦ coordinate (0 : 𝕜) ^ d * algebraMap 𝕜 K c.val *
          pureNormalFormGermEquiv q r p hp (-(d : ℤ)) c x)).2 i () := by
  rw [pureNormalFormNegCokerEquiv, LinearEquiv.trans_apply, LinearMap.cokerEquivOfComp_mk,
    LinearEquiv.trans_apply, polynomialDegreeLTEquivQuotientRange_symm_apply_mk,
    out_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.funUnique_apply]

/-- A tuple of obstruction coordinates is represented by its polynomial divided by
`c u^d` in the ramified coordinate. -/
@[simp]
theorem pureNormalFormNegCokerEquiv_symm_apply [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) (v : Fin d → 𝕜) :
    (pureNormalFormNegCokerEquiv q r p hp c h hd).symm v =
      Submodule.Quotient.mk ((pureNormalFormGermEquiv q r p hp (-(d : ℤ)) c).symm
        ((coordinate (0 : 𝕜) ^ d * algebraMap 𝕜 K c.val)⁻¹ *
          ∑ i : Fin d, v i • coordinate (0 : 𝕜) ^ (i : ℕ))) := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  rw [pureNormalFormNegCokerEquiv_mk, LinearEquiv.apply_symm_apply,
    mul_inv_cancel_left₀ (by simp [coordinate_ne_zero])]
  let C := Matrix.GeneralLinearGroup.scalar Unit c
  have he := rescaleSubMonomialEquiv_symm_apply p h hd C 0 (fun j _ ↦ v j)
  rw [map_zero, zero_add] at he
  have hp' : polynomialDegreeLTToGerm d (fun j (_ : Unit) ↦ v j) =
      fun _ ↦ ∑ j : Fin d, v j • coordinate (0 : 𝕜) ^ (j : ℕ) := by
    funext j
    rw [polynomialDegreeLTToGerm_apply]
  rw [hp'] at he
  exact congrArg (fun z ↦ z.2 i ()) he.symm

/-- The cokernel dimension for slope `-d/r` and rank `r` is `d`. -/
theorem finrank_quotient_range_rescaleFrobeniusSubOne_pureNormalForm_neg [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) :
    Module.finrank 𝕜 ((pureNormalForm q r p hp (-(d : ℤ)) c).carrier ⧸
      LinearMap.range (rescaleFrobeniusSubOne q (pureNormalForm q r p hp (-(d : ℤ)) c))) = d := by
  rw [(pureNormalFormNegCokerEquiv q r p hp c h hd).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- In slope zero the kernel is the product of the resonant coefficient kernels. -/
def pureNormalFormZeroKerEquiv (h : ¬ IsOfFinOrder p) :
    LinearMap.ker (rescaleFrobeniusSubOne q (pureNormalForm q r p hp 0 c)) ≃ₗ[𝕜]
      (m : zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar Unit c).val) →
        LinearMap.ker (((p : 𝕜) ^ (m : ℤ) • (1 : Matrix Unit Unit 𝕜) -
          (Matrix.GeneralLinearGroup.scalar Unit c).val).mulVecLin) :=
  (LinearMap.kerEquivOfComp _ _ (zero_comp q r p hp c)).trans
    (zeroSlopeKerEquiv p h _)

/-- The kernel coordinates are the resonant Laurent coefficients in the ramified variable. -/
@[simp↓]
theorem pureNormalFormZeroKerEquiv_apply (h : ¬ IsOfFinOrder p)
    (x : LinearMap.ker (rescaleFrobeniusSubOne q (pureNormalForm q r p hp 0 c)))
    (m : zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar Unit c).val) :
    (pureNormalFormZeroKerEquiv q r p hp c h x m).val =
      vectorLaurentCoeff m (fun _ : Unit ↦ pureNormalFormGermEquiv q r p hp 0 c x.val) := by
  rw [pureNormalFormZeroKerEquiv, LinearEquiv.trans_apply, zeroSlopeKerEquiv_apply,
    LinearMap.coe_kerEquivOfComp_apply]
  exact congrArg (vectorLaurentCoeff m) (funext (vec_apply q r p hp 0 c x.val))

/-- The horizontal germ is the sum of the monomials at resonant degrees. -/
@[simp↓]
theorem pureNormalFormZeroKerEquiv_symm_val (h : ¬ IsOfFinOrder p)
    (v : (m : zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar Unit c).val) →
      LinearMap.ker (((p : 𝕜) ^ (m : ℤ) • (1 : Matrix Unit Unit 𝕜) -
        (Matrix.GeneralLinearGroup.scalar Unit c).val).mulVecLin)) :
    pureNormalFormGermEquiv q r p hp 0 c
        ((pureNormalFormZeroKerEquiv q r p hp c h).symm v).val =
      ∑ m : zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar Unit c).val,
        (v m).val () • coordinate (0 : 𝕜) ^ (m : ℤ) := by
  let e := LinearMap.kerEquivOfComp _ _ (zero_comp q r p hp c)
  let x := (zeroSlopeKerEquiv p h (Matrix.GeneralLinearGroup.scalar Unit c).val).symm v
  have he := congrArg Subtype.val (e.apply_symm_apply x)
  rw [show e = LinearMap.kerEquivOfComp _ _ (zero_comp q r p hp c) from rfl,
    LinearMap.coe_kerEquivOfComp_apply] at he
  have he' := congrFun he ()
  rw [vec_apply] at he'
  rw [pureNormalFormZeroKerEquiv, LinearEquiv.symm_trans_apply]
  exact he'.trans (by simp only [x, zeroSlopeKerEquiv_symm_val, Finset.sum_apply,
    vectorLaurentMonomial_apply])

/-- The cokernel in slope zero is the product of the resonant coefficient cokernels. -/
def pureNormalFormZeroCokerEquiv [CompleteSpace 𝕜] (h : ‖(p : 𝕜)‖ < 1) :
    ((pureNormalForm q r p hp 0 c).carrier ⧸
      LinearMap.range (rescaleFrobeniusSubOne q (pureNormalForm q r p hp 0 c))) ≃ₗ[𝕜]
      (m : zeroSlopeResonantFinset p (Units.not_isOfFinOrder_of_norm_ne_one h.ne)
        (Matrix.GeneralLinearGroup.scalar Unit c).val) →
          ((Unit → 𝕜) ⧸ LinearMap.range (((p : 𝕜) ^ (m : ℤ) • (1 : Matrix Unit Unit 𝕜) -
            (Matrix.GeneralLinearGroup.scalar Unit c).val).mulVecLin)) :=
  (LinearMap.cokerEquivOfComp _ _ (zero_comp q r p hp c)).trans
    (zeroSlopeCokerEquiv p h (Matrix.GeneralLinearGroup.scalar Unit c))

/-- The obstruction at a resonant degree is the class of the coefficient after
multiplying the right hand side by `c`. -/
@[simp↓]
theorem pureNormalFormZeroCokerEquiv_mk [CompleteSpace 𝕜] (h : ‖(p : 𝕜)‖ < 1)
    (x : (pureNormalForm q r p hp 0 c).carrier)
    (m : zeroSlopeResonantFinset p (Units.not_isOfFinOrder_of_norm_ne_one h.ne)
      (Matrix.GeneralLinearGroup.scalar Unit c).val) :
    pureNormalFormZeroCokerEquiv q r p hp c h (Submodule.Quotient.mk x) m =
      Submodule.Quotient.mk (vectorLaurentCoeff m (fun _ : Unit ↦
        algebraMap 𝕜 K c.val * pureNormalFormGermEquiv q r p hp 0 c x)) := by
  rw [pureNormalFormZeroCokerEquiv, LinearEquiv.trans_apply, LinearMap.cokerEquivOfComp_mk,
    zeroSlopeCokerEquiv_mk, out_apply]
  simp

/-- The slope-zero kernel is finite-dimensional for an infinite-order dilation. -/
theorem finiteDimensional_ker_rescaleFrobeniusSubOne_pureNormalForm_zero (h : ¬ IsOfFinOrder p) :
    FiniteDimensional 𝕜
      (LinearMap.ker (rescaleFrobeniusSubOne q (pureNormalForm q r p hp 0 c))) := by
  let e := pureNormalFormZeroKerEquiv q r p hp c h
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- The slope-zero cokernel is finite-dimensional for a contracting dilation. -/
theorem finiteDimensional_quotient_range_rescaleFrobeniusSubOne_pureNormalForm_zero
    [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) :
    FiniteDimensional 𝕜 ((pureNormalForm q r p hp 0 c).carrier ⧸
      LinearMap.range (rescaleFrobeniusSubOne q (pureNormalForm q r p hp 0 c))) := by
  let e := pureNormalFormZeroCokerEquiv q r p hp c h
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- The Euler characteristic vanishes in slope zero. -/
theorem finrank_ker_eq_finrank_quotient_range_rescaleFrobeniusSubOne_pureNormalForm_zero
    [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) :
    Module.finrank 𝕜 (LinearMap.ker (rescaleFrobeniusSubOne q (pureNormalForm q r p hp 0 c))) =
    Module.finrank 𝕜 ((pureNormalForm q r p hp 0 c).carrier ⧸
      LinearMap.range (rescaleFrobeniusSubOne q (pureNormalForm q r p hp 0 c))) := by
  have he := zero_comp q r p hp c
  exact (LinearMap.kerEquivOfComp _ _ he).finrank_eq.trans
    ((finrank_ker_eq_finrank_quotient_range_rescaleSubMonomial_zero p h _).trans
      (LinearMap.cokerEquivOfComp _ _ he).finrank_eq.symm)

end TauCeti.meromorphicGerms
