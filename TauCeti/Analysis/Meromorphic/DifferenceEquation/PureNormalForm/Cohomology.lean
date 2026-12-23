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

* `difference_pureNormalForm_injective` gives vanishing of horizontal vectors at
  every nonzero slope, without assumptions on the order or norm of the dilation.
* For a complete field and contracting root, `difference_pureNormalForm_bijective`
  gives vanishing of both groups at positive slope. At negative slope `-d/r`,
  `pureNormalFormCokerEquiv` identifies the cokernel with `d` scalar coefficients.
* `finrank_ker_eq_finrank_coker_difference_pureNormalForm_zero` gives equality of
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
theorem pureNormalFormGermEquiv_difference (x : (E).carrier) :
    pureNormalFormGermEquiv q r p hp a c (difference q (E) x) =
      algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ) * coordinate (0 : 𝕜) ^ a *
        rescale p (pureNormalFormGermEquiv q r p hp a c x) -
          pureNormalFormGermEquiv q r p hp a c x := by
  rw [difference_apply, map_sub]
  congr 1
  rw [pureNormalFormGermEquiv_apply, pureNormalFormCarrierEquiv_frobenius q r p hp a c x,
    ramifiedRankOne_frobenius]
  simp [map_zpow₀]

private def vec : (E).carrier ≃ₗ[𝕜] (Unit → K) :=
  (pureNormalFormGermEquiv q r p hp a c).trans (LinearEquiv.funUnique Unit 𝕜 K).symm

private theorem vec_apply (x : (E).carrier) (i : Unit) :
    vec q r p hp a c x i = pureNormalFormGermEquiv q r p hp a c x := rfl

private theorem positive_comp (d : ℕ) :
    (vec q r p hp d c).toLinearMap ∘ₗ difference q (pureNormalForm q r p hp d c) =
      monomialMulRescaleSub p d (Matrix.GeneralLinearGroup.scalar Unit c⁻¹).val ∘ₗ
        (vec q r p hp d c).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, monomialMulRescaleSub_apply]
  simp only [LinearEquiv.coe_toLinearMap, vec_apply, pureNormalFormGermEquiv_difference,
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
    (out q r p hp c d).toLinearMap ∘ₗ difference q (pureNormalForm q r p hp (-(d : ℤ)) c) =
      rescaleSubMonomial p d (Matrix.GeneralLinearGroup.scalar Unit c).val ∘ₗ
        (vec q r p hp (-(d : ℤ)) c).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rescaleSubMonomial_apply,
    out_apply, vec_apply, pureNormalFormGermEquiv_difference,
    Fintype.sum_unique, Algebra.smul_def]
  simp [mul_sub, mul_assoc, coordinate_ne_zero]

/-- Positive numerator gives a bijective differential for a contracting root. -/
theorem difference_pureNormalForm_bijective [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) :
    Function.Bijective (difference q (pureNormalForm q r p hp d c)) := by
  exact (LinearEquiv.bijective_iff_of_comp_eq _ _ (positive_comp q r p hp c d)).mp
    (monomialMulRescaleSub_bijective p h hd _)

private theorem injective_of_square {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module 𝕜 V] [Module 𝕜 W] {D : Module.End 𝕜 V} {T : Module.End 𝕜 W}
    {i j : V ≃ₗ[𝕜] W} (he : j.toLinearMap ∘ₗ D = T ∘ₗ i.toLinearMap)
    (ht : Function.Injective T) : Function.Injective D := by
  apply Function.Injective.of_comp (f := j.toLinearMap)
  rw [← LinearMap.coe_comp, he, LinearMap.coe_comp]
  exact ht.comp i.injective

/-- Nonzero slopes have no horizontal vectors, for arbitrary dilation. -/
theorem difference_pureNormalForm_injective (ha : a ≠ 0) :
    Function.Injective (difference q (E)) := by
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ a = -(d : ℤ) := ⟨a.natAbs, by omega, by omega⟩
    exact injective_of_square (negative_comp q r p hp c d) (rescaleSubMonomial_injective p hd _)
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ a = (d : ℤ) := ⟨a.natAbs, by omega, by omega⟩
    exact injective_of_square (positive_comp q r p hp c d) (monomialMulRescaleSub_injective p hd _)

/-- The cokernel in slope `-d/r` has one free scalar for each exponent below `d`. -/
def pureNormalFormCokerEquiv [CompleteSpace 𝕜] (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) :
    ((pureNormalForm q r p hp (-(d : ℤ)) c).carrier ⧸
      LinearMap.range (difference q (pureNormalForm q r p hp (-(d : ℤ)) c))) ≃ₗ[𝕜]
      (Fin d → 𝕜) :=
  (LinearMap.cokerEquivOfComp _ _ (negative_comp q r p hp c d)).trans <|
    (polynomialDegreeLTEquivQuotientRange p h hd
      (Matrix.GeneralLinearGroup.scalar Unit c)).symm.trans
      (LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.funUnique Unit 𝕜 𝕜)

/-- The obstructions of a class are the polynomial part of the normalized right
hand side after multiplying by `c u^d`. -/
@[simp]
theorem pureNormalFormCokerEquiv_mk [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d)
    (x : (pureNormalForm q r p hp (-(d : ℤ)) c).carrier) (i : Fin d) :
    pureNormalFormCokerEquiv q r p hp c h hd (Submodule.Quotient.mk x) i =
      ((rescaleSubMonomialEquiv p h hd (Matrix.GeneralLinearGroup.scalar Unit c)).symm
        (fun _ ↦ coordinate (0 : 𝕜) ^ d * algebraMap 𝕜 K c.val *
          pureNormalFormGermEquiv q r p hp (-(d : ℤ)) c x)).2 i () := by
  rw [pureNormalFormCokerEquiv, LinearEquiv.trans_apply, LinearMap.cokerEquivOfComp_mk,
    LinearEquiv.trans_apply, polynomialDegreeLTEquivQuotientRange_symm_apply_mk,
    out_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.funUnique_apply]

/-- The cokernel dimension for slope `-d/r` and rank `r` is `d`. -/
theorem finrank_coker_difference_pureNormalForm [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) :
    Module.finrank 𝕜 ((pureNormalForm q r p hp (-(d : ℤ)) c).carrier ⧸
      LinearMap.range (difference q (pureNormalForm q r p hp (-(d : ℤ)) c))) = d := by
  rw [(pureNormalFormCokerEquiv q r p hp c h hd).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- In slope zero the kernel is the product of the resonant coefficient kernels. -/
def pureNormalFormZeroKerEquiv (h : ¬ IsOfFinOrder p) :
    LinearMap.ker (difference q (pureNormalForm q r p hp 0 c)) ≃ₗ[𝕜]
      (m : zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar Unit c).val) →
        LinearMap.ker (((p : 𝕜) ^ (m : ℤ) • (1 : Matrix Unit Unit 𝕜) -
          (Matrix.GeneralLinearGroup.scalar Unit c).val).mulVecLin) :=
  (LinearMap.kerEquivOfComp _ _ (negative_comp q r p hp c 0)).trans
    (zeroSlopeKerEquiv p h _)

/-- The kernel coordinates are the resonant Laurent coefficients in the ramified variable. -/
theorem pureNormalFormZeroKerEquiv_apply (h : ¬ IsOfFinOrder p)
    (x : LinearMap.ker (difference q (pureNormalForm q r p hp 0 c)))
    (m : zeroSlopeResonantFinset p h (Matrix.GeneralLinearGroup.scalar Unit c).val) :
    (pureNormalFormZeroKerEquiv q r p hp c h x m).val =
      vectorLaurentCoeff m (fun _ : Unit ↦ pureNormalFormGermEquiv q r p hp 0 c x.val) := by
  rw [pureNormalFormZeroKerEquiv, LinearEquiv.trans_apply, zeroSlopeKerEquiv_apply,
    LinearMap.coe_kerEquivOfComp_apply]
  exact congrArg (vectorLaurentCoeff m) (funext (vec_apply q r p hp 0 c x.val))

/-- The cokernel in slope zero is the product of the resonant coefficient cokernels. -/
def pureNormalFormZeroCokerEquiv [CompleteSpace 𝕜] (h : ‖(p : 𝕜)‖ < 1) :
    ((pureNormalForm q r p hp 0 c).carrier ⧸
      LinearMap.range (difference q (pureNormalForm q r p hp 0 c))) ≃ₗ[𝕜]
      (m : zeroSlopeResonantFinset p (Units.not_isOfFinOrder_of_norm_ne_one h.ne)
        (Matrix.GeneralLinearGroup.scalar Unit c).val) →
          ((Unit → 𝕜) ⧸ LinearMap.range (((p : 𝕜) ^ (m : ℤ) • (1 : Matrix Unit Unit 𝕜) -
            (Matrix.GeneralLinearGroup.scalar Unit c).val).mulVecLin)) :=
  (LinearMap.cokerEquivOfComp _ _ (negative_comp q r p hp c 0)).trans
    (zeroSlopeCokerEquiv p h (Matrix.GeneralLinearGroup.scalar Unit c))

/-- The obstruction at a resonant degree is the class of the coefficient after
multiplying the right hand side by `c`. -/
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
theorem finiteDimensional_ker_difference_pureNormalForm_zero (h : ¬ IsOfFinOrder p) :
    FiniteDimensional 𝕜 (LinearMap.ker (difference q (pureNormalForm q r p hp 0 c))) := by
  let e := pureNormalFormZeroKerEquiv q r p hp c h
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- The slope-zero cokernel is finite-dimensional for a contracting dilation. -/
theorem finiteDimensional_coker_difference_pureNormalForm_zero [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) :
    FiniteDimensional 𝕜 ((pureNormalForm q r p hp 0 c).carrier ⧸
      LinearMap.range (difference q (pureNormalForm q r p hp 0 c))) := by
  let e := pureNormalFormZeroCokerEquiv q r p hp c h
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- The Euler characteristic vanishes in slope zero. -/
theorem finrank_ker_eq_finrank_coker_difference_pureNormalForm_zero [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) :
    Module.finrank 𝕜 (LinearMap.ker (difference q (pureNormalForm q r p hp 0 c))) =
    Module.finrank 𝕜 ((pureNormalForm q r p hp 0 c).carrier ⧸
      LinearMap.range (difference q (pureNormalForm q r p hp 0 c))) := by
  have he := negative_comp q r p hp c 0
  exact (LinearMap.kerEquivOfComp _ _ he).finrank_eq.trans
    ((finrank_ker_eq_finrank_quotient_range_rescaleSubMonomial_zero p h _).trans
      (LinearMap.cokerEquivOfComp _ _ he).finrank_eq.symm)

end TauCeti.meromorphicGerms
