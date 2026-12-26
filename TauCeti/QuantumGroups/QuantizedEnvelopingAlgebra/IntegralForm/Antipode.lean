/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Chevalley
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf

/-!
# The antipode of the specialized integral form is bijective

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form inside `U_v`, and let `U_R = R ⊗_A U_A`
for a commutative `A`-algebra `R` over which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D R`). The inverse of the antipode `S` of `U_q(D)` is `ω S ω`, where
`ω` is the Chevalley involution. Both `S` and `ω` preserve `U_A`, so the same formula gives the
inverse of the antipode of `U_R`. This holds for every Cartan datum.

The square of the antipode of `U_R` multiplies `Eᵢ^(n)` and `Fᵢ^(n)` by powers of `v`.

## Main results

* `antipodeLinearEquiv_symm_apply`: `S⁻¹ = ω S ω` on `U_q(D)`.
* `antipodeLinearEquiv_symm_mem_integralForm`: the inverse of the antipode preserves `U_A`.
* `antipode_specializedChevalleyInvolution_antipode`: `S ω S = ω` on `U_R`.
* `antipode_bijective_integralFormBaseChange`: the antipode of `U_R` is bijective.
* `antipode_antipode_specializedDividedE`, `antipode_antipode_specializedDividedF`: the square of
  the antipode of `U_R` on the divided powers of the generators.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)

section Field

variable {K : Type*} [Field K]

/-- The inverse of the antipode is its conjugate by the Chevalley involution. -/
theorem antipodeLinearEquiv_symm_apply (q : K) (x : QuantizedEnvelopingAlgebra D q) :
    (antipodeLinearEquiv D q).symm x =
      chevalleyInvolution D q (antipodeLinearEquiv D q (chevalleyInvolution D q x)) := by
  rw [LinearEquiv.symm_apply_eq]
  have hK (i : ι) : antipodeLinearEquiv D q (chevalleyInvolution D q (simpleK D q i)) =
      simpleK D q i := by simp [simpleK_def]
  have hKInv (i : ι) : antipodeLinearEquiv D q (chevalleyInvolution D q (simpleKInv D q i)) =
      simpleKInv D q i := by simp [simpleKInv_def]
  have hx : x ∈ Algebra.adjoin K (Set.range (generator D q)) := by
    rw [adjoin_range_generator]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i | i | y, rfl⟩ := hx <;> simp [mul_assoc, hK, hKInv, simpleK_mul_simpleKInv_assoc]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy => simp only [map_add, ← hx, ← hy]
  | mul x y _ _ hx hy => simp only [map_mul, antipodeLinearEquiv_mul, ← hx, ← hy]

variable {D} in
/-- The inverse of the antipode maps `U_A` into itself. -/
theorem antipodeLinearEquiv_symm_mem_integralForm [Algebra ℤ[T;T⁻¹] K]
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    (antipodeLinearEquiv D (laurentParameter K)).symm x ∈ integralForm D K := by
  rw [antipodeLinearEquiv_symm_apply]
  exact chevalleyInvolution_mem_integralForm
    (antipodeLinearEquiv_mem_integralForm (chevalleyInvolution_mem_integralForm hx))

end Field

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R] [IsIntegralFormTensorSeparated D R]

/-- The antipode of `U_A` is the restriction of the antipode of `U_v`. -/
private theorem coe_antipode_integralForm (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    (isStableUnderHopfOps_integralForm.antipode x :
        QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))) =
      antipodeLinearEquiv D _ (x : QuantizedEnvelopingAlgebra D _) := by
  rw [isStableUnderHopfOps_integralForm.coe_antipode, hopfAlgebra_antipode,
    LinearEquiv.coe_toLinearMap]

/-- `S ω S = ω` on `U_R`, where `S` is the antipode and `ω` is the Chevalley involution. -/
@[simp]
theorem antipode_specializedChevalleyInvolution_antipode (u : IntegralFormBaseChange D R) :
    HopfAlgebra.antipode R (specializedChevalleyInvolution D R (HopfAlgebra.antipode R u)) =
      specializedChevalleyInvolution D R u := by
  induction u using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul r x =>
    simp only [antipode_integralFormBaseChange_tmul, specializedChevalleyInvolution_tmul]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_antipode_integralForm, coe_integralFormChevalleyInvolution, coe_antipode_integralForm,
      coe_integralFormChevalleyInvolution, ← LinearEquiv.eq_symm_apply,
      antipodeLinearEquiv_symm_apply, chevalleyInvolution_chevalleyInvolution]

/-- **The antipode of `U_R` is bijective**, for every Cartan datum. Its inverse is `ω S ω`, where
`ω` is the Chevalley involution. -/
theorem antipode_bijective_integralFormBaseChange :
    Function.Bijective (HopfAlgebra.antipode R (A := IntegralFormBaseChange D R)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun u => specializedChevalleyInvolution D R
        (HopfAlgebra.antipode R (specializedChevalleyInvolution D R u)),
      fun u => by simp, fun u => by simp⟩

/-! ### The square of the antipode on divided powers -/

/-- The square of the antipode of `U_R` on the image of an element of `U_A`. -/
private theorem antipode_antipode_one_tmul_eq
    {x x' : integralForm D (FractionRing ℤ[T;T⁻¹])}
    (h : antipodeSqEquiv D (laurentParameter (FractionRing ℤ[T;T⁻¹])) x = x') :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (1 ⊗ₜ x : IntegralFormBaseChange D R)) =
      1 ⊗ₜ x' := by
  rw [antipode_integralFormBaseChange_tmul, antipode_integralFormBaseChange_tmul]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_antipode_integralForm, coe_antipode_integralForm,
    antipodeLinearEquiv_antipodeLinearEquiv, h]

/-- `S²(Eᵢ^(n)) = vᵢ^(-2n) Eᵢ^(n)` in `U_R`. -/
theorem antipode_antipode_specializedDividedE (i : ι) (n : ℕ) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (specializedDividedE D R i n)) =
      (T (-(D.symmetrizer i * (2 * n) : ℕ)) : ℤ[T;T⁻¹]) • specializedDividedE D R i n := by
  rw [specializedDividedE_def, ← TensorProduct.tmul_smul]
  refine antipode_antipode_one_tmul_eq D R ?_
  rw [map_quantumDividedPower, antipodeSqEquiv_e, quantumDividedPower_smul, Subalgebra.coe_smul,
    ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) (T _ : ℤ[T;T⁻¹]),
    algebraMap_T_eq_laurentParameter_zpow]
  simp only [zpow_neg, zpow_natCast, inv_pow, pow_mul]

/-- `S²(Fᵢ^(n)) = vᵢ^(2n) Fᵢ^(n)` in `U_R`. -/
theorem antipode_antipode_specializedDividedF (i : ι) (n : ℕ) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (specializedDividedF D R i n)) =
      (T ((D.symmetrizer i * (2 * n) : ℕ) : ℤ) : ℤ[T;T⁻¹]) • specializedDividedF D R i n := by
  rw [specializedDividedF_def, ← TensorProduct.tmul_smul]
  refine antipode_antipode_one_tmul_eq D R ?_
  rw [map_quantumDividedPower, antipodeSqEquiv_f, quantumDividedPower_smul, Subalgebra.coe_smul,
    ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) (T _ : ℤ[T;T⁻¹]),
    algebraMap_T_eq_laurentParameter_zpow]
  simp only [zpow_natCast, pow_mul]

end QuantizedEnvelopingAlgebra

end TauCeti
