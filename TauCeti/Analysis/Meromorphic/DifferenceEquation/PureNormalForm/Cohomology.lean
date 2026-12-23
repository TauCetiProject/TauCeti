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
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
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

open TauCeti.FrobeniusModuleCat

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
  (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)

local notation "K" => meromorphicGerms 𝕜 0
local notation "E" => pureNormalForm q r p hp a c

local notation "Frob" => FrobeniusModuleCat (AlgEquiv.toRingEquiv (rescale q) : K →+* K)

/-- Restrict scalars of a dilation module to the field of constants. -/
scoped instance moduleOfGerms (M : Frob) : Module 𝕜 M.carrier :=
  Module.compHom M.carrier (algebraMap 𝕜 K)

/-- The cohomology differential over the ground field of constants. -/
def difference (M : Frob) : Module.End 𝕜 M.carrier where
  toFun := M.frobeniusSubOne
  map_add' := map_add _
  map_smul' t x := by
    rw [frobeniusSubOne_apply, frobeniusSubOne_apply]
    change M.frobenius (algebraMap 𝕜 K t • x) - algebraMap 𝕜 K t • x =
      algebraMap 𝕜 K t • (M.frobenius x - x)
    rw [map_smulₛₗ, smul_sub]
    simp

/-- Identify the underlying vector space with scalar germs in the ramified coordinate. -/
def pureNormalFormGermEquiv : (E).carrier ≃ₗ[𝕜] K where
  toAddEquiv := (pureNormalFormCarrierEquiv q r p hp a c).toAddEquiv.trans
    (Ramified.ringEquivGerm 𝕜 r).toAddEquiv
  map_smul' t x := by
    change Ramified.ringEquivGerm 𝕜 r (pureNormalFormCarrierEquiv q r p hp a c
      (algebraMap 𝕜 K t • x)) = t • Ramified.ringEquivGerm 𝕜 r
        (pureNormalFormCarrierEquiv q r p hp a c x)
    rw [map_smul, Algebra.smul_def, Algebra.smul_def]
    simp

@[simp]
theorem difference_apply (M : Frob) (x : M.carrier) :
    difference q M x = M.frobenius x - x := frobeniusSubOne_apply _ _

@[simp]
theorem pureNormalFormGermEquiv_apply (x : (E).carrier) :
    pureNormalFormGermEquiv q r p hp a c x =
      Ramified.ringEquivGerm 𝕜 r (pureNormalFormCarrierEquiv q r p hp a c x) := by rfl

/-- In the ramified coordinate, the differential is the scalar monomial operator. -/
theorem pureNormalFormGermEquiv_difference (x : (E).carrier) :
    pureNormalFormGermEquiv q r p hp a c (difference q (E) x) =
      algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ) * coordinate (0 : 𝕜) ^ a *
        rescale p (pureNormalFormGermEquiv q r p hp a c x) -
          pureNormalFormGermEquiv q r p hp a c x := by
  rw [difference_apply, map_sub]
  congr 1
  change Ramified.ringEquivGerm 𝕜 r (pureNormalFormCarrierEquiv q r p hp a c
    ((E).frobenius x)) = _
  rw [pureNormalFormCarrierEquiv_frobenius q r p hp a c x, ramifiedRankOne_frobenius]
  simp [map_zpow₀, pureNormalFormGermEquiv]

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

private theorem negative_comp (d : ℕ) :
    (out q r p hp c d).toLinearMap ∘ₗ difference q (pureNormalForm q r p hp (-(d : ℤ)) c) =
      rescaleSubMonomial p d (Matrix.GeneralLinearGroup.scalar Unit c).val ∘ₗ
        (vec q r p hp (-(d : ℤ)) c).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rescaleSubMonomial_apply, out,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, LinearEquiv.smulOfNeZero_apply,
    Pi.smul_apply, smul_eq_mul, vec_apply, pureNormalFormGermEquiv_difference,
    Fintype.sum_unique, Algebra.smul_def]
  simp [mul_sub, mul_assoc, coordinate_ne_zero]

/-- Positive numerator gives a bijective differential for a contracting root. -/
theorem difference_pureNormalForm_bijective [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) :
    Function.Bijective (difference q (pureNormalForm q r p hp d c)) := by
  apply (Function.Bijective.of_comp_iff' (vec q r p hp d c).bijective _).mp
  change Function.Bijective ((vec q r p hp d c).toLinearMap ∘ₗ
    difference q (pureNormalForm q r p hp d c))
  rw [positive_comp]
  exact (monomialMulRescaleSub_bijective p h hd _).comp (vec q r p hp d c).bijective

/-- Nonzero slopes have no horizontal vectors, for arbitrary dilation. -/
theorem difference_pureNormalForm_injective (ha : a ≠ 0) :
    Function.Injective (difference q (E)) := by
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ a = -(d : ℤ) := ⟨a.natAbs, by omega, by omega⟩
    intro x y he
    apply (vec q r p hp (-(d : ℤ)) c).injective
    apply rescaleSubMonomial_injective p hd (Matrix.GeneralLinearGroup.scalar Unit c).val
    exact (LinearMap.congr_fun (negative_comp q r p hp c d) x).symm.trans
      ((congrArg (out q r p hp c d) he).trans (LinearMap.congr_fun (negative_comp q r p hp c d) y))
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ a = (d : ℤ) := ⟨a.natAbs, by omega, by omega⟩
    intro x y he
    apply (vec q r p hp d c).injective
    apply monomialMulRescaleSub_injective p hd (Matrix.GeneralLinearGroup.scalar Unit c⁻¹).val
    exact (LinearMap.congr_fun (positive_comp q r p hp c d) x).symm.trans
      ((congrArg (vec q r p hp d c) he).trans (LinearMap.congr_fun (positive_comp q r p hp c d) y))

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
    LinearEquiv.trans_apply, polynomialDegreeLTEquivQuotientRange_symm_apply_mk]
  rfl

/-- The cokernel dimension for slope `-d/r` and rank `r` is `d`. -/
theorem finrank_coker_difference_pureNormalForm [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) {d : ℕ} (hd : 0 < d) :
    Module.finrank 𝕜 ((pureNormalForm q r p hp (-(d : ℤ)) c).carrier ⧸
      LinearMap.range (difference q (pureNormalForm q r p hp (-(d : ℤ)) c))) = d := by
  rw [(pureNormalFormCokerEquiv q r p hp c h hd).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- The kernel in slope zero consists of finitely many resonant terms. -/
theorem finiteDimensional_ker_difference_pureNormalForm_zero (h : ¬ IsOfFinOrder p) :
    FiniteDimensional 𝕜 (LinearMap.ker (difference q (pureNormalForm q r p hp 0 c))) := by
  let e := (LinearMap.kerEquivOfComp _ _ (negative_comp q r p hp c 0)).trans
    (zeroSlopeKerEquiv p h _)
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- The cokernel in slope zero consists of finitely many resonance obstructions. -/
theorem finiteDimensional_coker_difference_pureNormalForm_zero [CompleteSpace 𝕜]
    (h : ‖(p : 𝕜)‖ < 1) :
    FiniteDimensional 𝕜 ((pureNormalForm q r p hp 0 c).carrier ⧸
      LinearMap.range (difference q (pureNormalForm q r p hp 0 c))) := by
  let e := (LinearMap.cokerEquivOfComp _ _ (negative_comp q r p hp c 0)).trans
    (zeroSlopeCokerEquiv p h (Matrix.GeneralLinearGroup.scalar Unit c))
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
