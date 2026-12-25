/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.Analysis.HeisenbergModel.Fock.SchwartzCoefficient
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.STFT.SchroedingerSchwartz

/-!
# Polynomial vectors from Schwartz coefficients

Let `ε` be signs on a finite type `ι`, `E = EuclideanSpace ℝ ι`, `ϱ` the Schrödinger
representation of the Fock datum on `L²(E)`, `φ_e` its vacuum vector, and
`ℐ : 𝓢(E) → 𝓕(ε)`, `(ℐ φ)(z) = ⟪ϱ(z) φ_e, φ⟫`, the coefficient map of
`TauCeti.Fock.schwartzToFockSpace`.

`ℐ` intertwines `ϱ(y)` with the Heisenberg operator `ϱ(y)` of the Fock space. For `y = i εⱼ eⱼ`,
`ϱ(τ y)` is the modulation by `exp (-2 i τ uⱼ)`, whose derivative at `τ = 0` in `L²` is
multiplication by `-2 i uⱼ` on `𝓢(E)`; comparing with the derivative of the Heisenberg operators on
polynomial vectors gives: if `ℐ φ = v_P`, then `ℐ (uⱼ φ) = -½ v_{Xⱼ P + ∂ⱼ P}`, for either sign
`εⱼ`. Starting from `ℐ φ_e = v_1`, every `ℐ (p φ_e)`, for `p` a polynomial in the coordinates of
`E`, is a polynomial vector.

## Main definitions

* `TauCeti.Fock.schroedingerPolyVector`: the linear map `p ↦ p φ_e` from polynomials to `𝓢(E)`.

## Main results

* `TauCeti.Fock.schwartzToFockSpace_smulLeftCLM_of_eq_polyVector`: if `ℐ φ = v_P`, then
  `ℐ (uⱼ φ) = -½ v_{Xⱼ P + ∂ⱼ P}`.
* `TauCeti.Fock.range_schwartzToFockSpace_comp_schroedingerPolyVector_le`: every `ℐ (p φ_e)` is a
  polynomial vector.

## References

* `ℐ` is the map of `TauCeti.Analysis.HeisenbergModel.Fock.SchwartzCoefficient`, read through the
  comparison map of `TauCeti.Analysis.HeisenbergModel.Fock.SegalBargmann`; the polynomial vectors
  and their derivatives are those of `TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector`, and
  the derivative of the centered shifts of Schwartz functions in `L²` is that of
  `TauCeti.Analysis.Fourier.STFT.SchroedingerSchwartz`.
-/

public noncomputable section

open MeasureTheory Complex SchwartzMap MvPolynomial
open scoped ComplexConjugate InnerProductSpace SchwartzMap Real

namespace TauCeti.Fock

open ReproducingModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-! ### Multiplication by a coordinate -/

/-- `TimeFrequencyAnalysis.hasDerivAt_centeredShift_toLp` in the direction `-π⁻¹ eⱼ`: the
modulations of a Schwartz function `φ` by `exp (-2 i τ uⱼ)` have derivative `-2 i uⱼ φ` at `0` in
`L²`. -/
private theorem hasDerivAt_centeredShift_single_toLp (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) (j : ι) :
    HasDerivAt (fun τ : ℝ ↦ TimeFrequencyAnalysis.centeredShift
        (0, τ • EuclideanSpace.single j (-π⁻¹ : ℝ)) (φ.toLp 2))
      ((-2 * I) • (smulLeftCLM ℂ (fun u : EuclideanSpace ℝ ι ↦ (u.ofLp j : ℂ)) φ).toLp 2) 0 := by
  refine (TimeFrequencyAnalysis.hasDerivAt_centeredShift_toLp φ _).congr_deriv (Lp.ext ?_)
  -- `2πi ⟪u, -π⁻¹ eⱼ⟫ φ(u) = -2 i uⱼ φ(u)`.
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  filter_upwards [(smulLeftCLM ℂ (fun u : EuclideanSpace ℝ ι ↦
      (⟪u, EuclideanSpace.single j (-π⁻¹ : ℝ)⟫_ℝ * (2 * π * I) : ℂ)) φ).coeFn_toLp two_ne_zero,
    Lp.coeFn_smul (-2 * I) ((smulLeftCLM ℂ (fun u : EuclideanSpace ℝ ι ↦ (u.ofLp j : ℂ)) φ).toLp 2),
    (smulLeftCLM ℂ (fun u : EuclideanSpace ℝ ι ↦ (u.ofLp j : ℂ)) φ).coeFn_toLp two_ne_zero]
    with u h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smulLeftCLM_apply_apply (by fun_prop),
    smulLeftCLM_apply_apply (g := fun u : EuclideanSpace ℝ ι ↦ (u.ofLp j : ℂ))
      (ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth]
  simp [EuclideanSpace.inner_single_right]
  field_simp

/-- Differentiating `τ ↦ (ϱ(τ i εⱼ eⱼ) (ℐ φ))(x) = ⟪ϱ(x) φ_e, ϱ(τ i εⱼ eⱼ) φ⟫` at `0` gives
`-2 i (ℐ (uⱼ φ))(x)`. -/
private theorem hasDerivAt_heisenbergRep_schwartzToFockSpace_apply (φ : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (j : ι) (x : ι → ℂ) :
    HasDerivAt (fun τ : ℝ ↦
        heisenbergRep (τ • Pi.single j (((ε j : ℤ) : ℂ) * I)) (schwartzToFockSpace ε φ) x)
      (I * (-2 * schwartzToFockSpace ε
        (smulLeftCLM ℂ (fun u : EuclideanSpace ℝ ι ↦ (u.ofLp j : ℂ)) φ) x)) 0 := by
  -- `τ i εⱼ eⱼ = -π i ε (-τ π⁻¹ eⱼ)`, so `ϱ(τ i εⱼ eⱼ)` is the centered shift by `(0, -τ π⁻¹ eⱼ)`.
  have hz (τ : ℝ) : τ • Pi.single j (((ε j : ℤ) : ℂ) * I) = fun i ↦
      -(((0 : EuclideanSpace ℝ ι).ofLp i : ℝ) : ℂ) - π * ((ε i : ℤ) : ℂ) *
        (((τ • EuclideanSpace.single j (-π⁻¹ : ℝ)).ofLp i : ℝ) : ℂ) * I := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp
      field_simp
    · simp [h]
  -- Pair the derivative in `L²` with `ϱ(x) φ_e`.
  refine (((innerSL ℂ (schroedingerRep ε x ((schroedingerVacuum ι).toLp 2))).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_centeredShift_single_toLp φ j)).congr_deriv
      ?_ |>.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)
  · rw [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, inner_smul_right,
      schwartzToFockSpace_apply, schwartzCoefficient_apply]
    ring
  -- `(ϱ(y) (ℐ φ))(x) = ⟪ϱ(x) φ_e, ϱ(y) φ⟫`, as the comparison map intertwines the two `ϱ(y)`.
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
  conv_lhs => rw [← inner_schroedingerRep_schroedingerEquiv_symm,
    ← hilbertHeisenbergRep_toHilbertCompletion, schroedingerEquiv_symm_hilbertHeisenbergRep,
    ← schroedingerEquiv_toLp, LinearIsometryEquiv.symm_apply_apply]
  rw [hz, centeredShift_eq_schroedingerRep]

/-- **Multiplication by a coordinate on polynomial vectors**: if `ℐ φ` is the polynomial vector
`v_P`, then `ℐ (uⱼ φ) = -½ v_{Xⱼ P + ∂ⱼ P}`, where `uⱼ φ` is `u ↦ uⱼ φ(u)`. -/
theorem schwartzToFockSpace_smulLeftCLM_of_eq_polyVector {φ : 𝓢(EuclideanSpace ℝ ι, ℂ)}
    {P : MvPolynomial ι ℂ} (h : schwartzToFockSpace ε φ = polyVector ε P) (j : ι) :
    schwartzToFockSpace ε (smulLeftCLM ℂ (fun u : EuclideanSpace ℝ ι ↦ (u.ofLp j : ℂ)) φ) =
      -(2⁻¹ : ℂ) • polyVector ε (X j * P + pderiv j P) := by
  refine ext fun x ↦ ?_
  have hS := hasDerivAt_heisenbergRep_schwartzToFockSpace_apply ε φ j x
  rw [h] at hS
  have hP := ((evalCLM x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_heisenbergRep_polyVector (ε := ε) (Pi.single j (((ε j : ℤ) : ℂ) * I)) P)
  -- The derivative along `i εⱼ eⱼ` is `D = i (εⱼ Aⱼ + Bⱼ) = i (Xⱼ + ∂ⱼ)`, for either sign.
  have hD : heisenbergDeriv ε (Pi.single j (((ε j : ℤ) : ℂ) * I)) P =
      I • (X j * P + pderiv j P) := by
    rw [heisenbergDeriv_single]
    rcases Int.units_eq_one_or (ε j) with hj | hj
    · simp [hj, smul_add]
    · simp [hj, smul_add, add_comm]
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', evalCLM_apply,
    hD, map_smul] at hP
  rw [ReproducingModel.smul_apply]
  linear_combination (-2⁻¹ : ℂ) * mul_left_cancel₀ I_ne_zero (hS.unique hP)

/-! ### Products of polynomials with the vacuum vector -/

omit [DecidableEq ι] in
/-- The polynomial vectors `p φ_e : u ↦ p(u) φ_e(u)` of the Schrödinger model, as a linear map
from the complex polynomials in the coordinates of `u` to the Schwartz space. -/
def schroedingerPolyVector : MvPolynomial ι ℂ →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) where
  toFun p := smulLeftCLM ℂ (fun u : EuclideanSpace ℝ ι ↦ eval (fun i ↦ (u.ofLp i : ℂ)) p)
    (schroedingerVacuum ι)
  -- At each `u`, both sides are `p(u) φ_e(u)` summed, resp. scaled.
  map_add' p q := by
    ext u
    simp only [_root_.add_apply, smulLeftCLM_apply_apply
      (g := fun u : EuclideanSpace ℝ ι ↦ eval (fun i ↦ (u.ofLp i : ℂ)) _)
      (Function.HasTemperateGrowth.mvPolynomial_eval_euclideanSpace _)]
    rw [map_add, add_smul]
  map_smul' c p := by
    ext u
    simp only [_root_.smul_apply, smulLeftCLM_apply_apply
      (g := fun u : EuclideanSpace ℝ ι ↦ eval (fun i ↦ (u.ofLp i : ℂ)) _)
      (Function.HasTemperateGrowth.mvPolynomial_eval_euclideanSpace _)]
    rw [smul_eval, RingHom.id_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

omit [DecidableEq ι] in
/-- `p φ_e` is the function `u ↦ p(u) φ_e(u)`. -/
@[simp]
theorem schroedingerPolyVector_apply (p : MvPolynomial ι ℂ) (u : EuclideanSpace ℝ ι) :
    schroedingerPolyVector p u = eval (fun i ↦ (u.ofLp i : ℂ)) p * schroedingerVacuum ι u := by
  -- Unfold the definition and evaluate `smulLeftCLM` at `u`.
  rw [schroedingerPolyVector, LinearMap.coe_mk, AddHom.coe_mk, smulLeftCLM_apply_apply
    (g := fun u : EuclideanSpace ℝ ι ↦ eval (fun i ↦ (u.ofLp i : ℂ)) p)
    (Function.HasTemperateGrowth.mvPolynomial_eval_euclideanSpace p), smul_eq_mul]

omit [DecidableEq ι] in
/-- `1 φ_e = φ_e`. -/
@[simp]
theorem schroedingerPolyVector_one :
    schroedingerPolyVector (1 : MvPolynomial ι ℂ) = schroedingerVacuum ι :=
  SchwartzMap.ext fun u ↦ by simp

omit [DecidableEq ι] in
/-- `(p Xⱼ) φ_e` is `uⱼ` times `p φ_e`: multiplying the polynomial by `Xⱼ` multiplies the
polynomial vector by the coordinate `uⱼ`. -/
theorem schroedingerPolyVector_mul_X (p : MvPolynomial ι ℂ) (j : ι) :
    schroedingerPolyVector (p * X j) =
      smulLeftCLM ℂ (fun u : EuclideanSpace ℝ ι ↦ (u.ofLp j : ℂ)) (schroedingerPolyVector p) := by
  ext u
  rw [smulLeftCLM_apply_apply (g := fun u : EuclideanSpace ℝ ι ↦ (u.ofLp j : ℂ))
    (ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth]
  simp only [schroedingerPolyVector_apply, map_mul, eval_X, smul_eq_mul]
  ring

/-- If `ℐ (p φ_e) = v_Q`, then `ℐ ((p Xⱼ) φ_e) = -½ v_{Xⱼ Q + ∂ⱼ Q}`. -/
private theorem schwartzToFockSpace_schroedingerPolyVector_mul_X {p Q : MvPolynomial ι ℂ}
    (hp : schwartzToFockSpace ε (schroedingerPolyVector p) = polyVector ε Q) (j : ι) :
    schwartzToFockSpace ε (schroedingerPolyVector (p * X j)) =
      -(2⁻¹ : ℂ) • polyVector ε (X j * Q + pderiv j Q) := by
  rw [schroedingerPolyVector_mul_X]
  exact schwartzToFockSpace_smulLeftCLM_of_eq_polyVector ε hp j

/-- **Polynomial vectors from the Schrödinger model**: every `ℐ (p φ_e)`, for `p` a complex
polynomial in the coordinates of `E`, is a polynomial vector `v_P` of the Fock space. -/
theorem range_schwartzToFockSpace_comp_schroedingerPolyVector_le :
    LinearMap.range ((schwartzToFockSpace ε : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] FockSpace ε) ∘ₗ
      schroedingerPolyVector) ≤ LinearMap.range (polyVector ε) := by
  set F := (schwartzToFockSpace ε : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] FockSpace ε) ∘ₗ
    schroedingerPolyVector
  have h_one : F 1 = polyVector ε 1 := by simp [F, polyVector_one]
  have hX {p Q : MvPolynomial ι ℂ} (hp : F p = polyVector ε Q) (j : ι) :
      F (p * X j) = -(2⁻¹ : ℂ) • polyVector ε (X j * Q + pderiv j Q) :=
    schwartzToFockSpace_schroedingerPolyVector_mul_X ε hp j
  -- Induction on `p`: constants, sums, and products with `Xⱼ`.
  rintro _ ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, h_one, ← map_smul]
    exact LinearMap.mem_range_self _ _
  | add p q hp hq => exact map_add F p q ▸ add_mem hp hq
  | mul_X p j hp =>
    obtain ⟨Q, hQ⟩ := hp
    rw [hX hQ.symm, ← map_smul]
    exact LinearMap.mem_range_self _ _

end TauCeti.Fock
