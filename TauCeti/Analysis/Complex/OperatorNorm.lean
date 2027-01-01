/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# Bounds for real-linear maps out of the complex line

The values on `1` and `I` determine a continuous real-linear map on every complex vector
(`ContinuousLinearMap.apply_eq_re_smul_one_add_im_smul_I`), so one vanishing at `1` and nonzero
somewhere is nonzero at `I` (`ContinuousLinearMap.apply_I_ne_zero_of_apply_one_eq_zero`).
A real-linear map is the sum of its values at `1` and `I` weighted by the real and imaginary
parts (`ContinuousLinearMap.eq_reCLM_smulRight_add_imCLM_smulRight`, and for families
`ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM`), so the coefficients of a
continuous family `x ↦ re ⬝ P x + im ⬝ Q x` are continuous
(`Continuous.continuous_coeffs_of_eq_reCLM_smulRight_add_imCLM_smulRight`). A complex antilinear
one is determined by its value at `1`: it is `w ↦ conj w • L 1`, the image of `L 1` under
`ContinuousLinearMap.antilinearOfOneL`
(`ContinuousLinearMap.antilinearOfOneL_apply_eq_of_antilinear`).

Multiplication by `c : ℂ` is a similarity of ratio `‖c‖`, so precomposing a real-linear map with
it multiplies the operator norm by `‖c‖`
(`ContinuousLinearMap.norm_comp_restrictScalars_smulRight_one`). Conversely, if `L I = A (L 1)`
for an endomorphism `A` with `A² = -1` and `‖A‖ ≤ M`, then `L` is complex linear for `A`, and its
value at any `a` controls its value at `1`: `‖a‖ * ‖L 1‖ ≤ (1 + M) * ‖L a‖`
(`ContinuousLinearMap.norm_mul_norm_apply_one_le_of_apply_I_eq`). In particular `L` is zero if it
vanishes at some `a ≠ 0` (`ContinuousLinearMap.eq_zero_of_apply_eq_zero_of_apply_I_eq`). When `A` is
multiplication by `I` on a complex vector space, `L` is conformal: `‖L z‖ = ‖z‖ * ‖L 1‖`
(`ContinuousLinearMap.norm_apply_eq_mul_norm_apply_one_of_apply_I_eq`).

A combination `a • reCLM ± b • imCLM` of the real and imaginary parts has operator norm at most
`|a| + |b|` (`Complex.norm_smul_reCLM_add_smul_imCLM_le`,
`Complex.norm_smul_reCLM_sub_smul_imCLM_le`).

The norm bounds in terms of the values on `1` and `I` hold over any `RCLike` field and live in
`TauCeti.Analysis.RCLike.OperatorNorm`.
-/

public section

namespace ContinuousLinearMap

/-- A continuous real-linear map out of the complex plane is evaluated in the real basis
`(1,I)`. -/
theorem apply_eq_re_smul_one_add_im_smul_I {F : Type*} [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (L : ℂ →L[ℝ] F) (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I :=
  L.toLinearMap.apply_eq_re_smul_one_add_im_smul_I z

/-- A continuous real-linear map out of `ℂ` vanishing at `1` and nonzero somewhere is nonzero at
`I`. -/
theorem apply_I_ne_zero_of_apply_one_eq_zero {F : Type*} [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] {L : ℂ →L[ℝ] F} (h1 : L 1 = 0) {v : ℂ} (hv : L v ≠ 0) : L Complex.I ≠ 0 :=
  fun hI ↦ hv (by rw [L.apply_eq_re_smul_one_add_im_smul_I, h1, hI, smul_zero, smul_zero, add_zero])

/-- A real-linear map out of `ℂ` is determined by its values at `1` and `I`:
`L = re ⬝ L 1 + im ⬝ L I`. -/
theorem eq_reCLM_smulRight_add_imCLM_smulRight {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (L : ℂ →L[ℝ] V) :
    L = Complex.reCLM.smulRight (L 1) + Complex.imCLM.smulRight (L Complex.I) := by
  ext z
  simp [L.apply_eq_re_smul_one_add_im_smul_I z]

/-- The complex antilinear real-linear map out of `ℂ` with value `v` at `1`, `w ↦ conj w • v`, as
a continuous linear map in `v`: `ContinuousLinearMap.smulRightL` applied to complex conjugation. -/
noncomputable def antilinearOfOneL (V : Type*) [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] : V →L[ℝ] ℂ →L[ℝ] V :=
  smulRightL ℝ ℝ ℂ ℂ V (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- **The antilinear map with value `v` at `1`** is `w ↦ conj w • v`. -/
@[simp]
theorem antilinearOfOneL_apply_apply {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] (v : V) (w : ℂ) :
    antilinearOfOneL V v w = (starRingEnd ℂ w) • v := by
  simp [antilinearOfOneL]

/-- `antilinearOfOneL V v` has value `v` at `1`. -/
theorem antilinearOfOneL_apply_apply_one {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] (v : V) :
    antilinearOfOneL V v 1 = v := by
  simp

/-- `antilinearOfOneL V` is injective: `antilinearOfOneL V v` has value `v` at `1`. -/
theorem antilinearOfOneL_injective {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] : Function.Injective (antilinearOfOneL V) :=
  fun u v h ↦ by
    simpa only [antilinearOfOneL_apply_apply_one] using congrArg (fun L : ℂ →L[ℝ] V ↦ L 1) h

/-- `antilinearOfOneL V v` is complex antilinear: `w ↦ conj w • v` anticommutes with `i`, since
`conj (i w) = -i conj w`. -/
theorem antilinearOfOneL_apply_I_smul {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] (v : V) (w : ℂ) :
    antilinearOfOneL V v (Complex.I • w) = -(Complex.I • antilinearOfOneL V v w) := by
  simp [smul_smul]

/-- **Antilinear maps are determined by their value at `1`.** A complex antilinear real-linear map
out of `ℂ` is the antilinear map with its value at `1`: `L w = conj w • L 1`. -/
theorem antilinearOfOneL_apply_eq_of_antilinear {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] (L : ℂ →L[ℝ] V)
    (hL : ∀ v, L (Complex.I • v) = -(Complex.I • L v)) : antilinearOfOneL V (L 1) = L := by
  -- `L` is conjugate linear, so `L w = L (w • 1) = conj w • L 1`.
  ext w
  simpa using (L.toLinearMap.map_smul_eq_conj_smul_of_map_I_smul hL w 1).symm

/-- A family of real-linear maps out of `ℂ` splits through its values at `1` and `I`, written
with the continuous linear maps `smulRightL` so that it can be postcomposed in families. -/
theorem fun_eq_smulRightL_reCLM_add_smulRightL_imCLM {X V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (D : X → ℂ →L[ℝ] V) :
    D = (fun x => smulRightL ℝ ℝ ℝ ℂ V Complex.reCLM (D x 1)) +
      fun x => smulRightL ℝ ℝ ℝ ℂ V Complex.imCLM (D x Complex.I) := by
  funext x
  conv_lhs => rw [(D x).eq_reCLM_smulRight_add_imCLM_smulRight]
  ext z
  simp

/-- **The coefficients of a continuous family `P dx + Q dy` are continuous.** If a continuous
family of real-linear maps out of `ℂ` is `x ↦ re ⬝ P x + im ⬝ Q x`, then `P` and `Q` are
continuous: they are its values at `1` and `I`. -/
theorem _root_.Continuous.continuous_coeffs_of_eq_reCLM_smulRight_add_imCLM_smulRight
    {X V : Type*} [TopologicalSpace X] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {D : X → ℂ →L[ℝ] V} (hD : Continuous D) {P Q : X → V}
    (h : ∀ x, D x = Complex.reCLM.smulRight (P x) + Complex.imCLM.smulRight (Q x)) :
    Continuous P ∧ Continuous Q :=
  ⟨((apply ℝ V (1 : ℂ)).continuous.comp hD).congr fun x ↦ by simp [h x],
    ((apply ℝ V Complex.I).continuous.comp hD).congr fun x ↦ by simp [h x]⟩

/-- Precomposing a real-linear map out of the complex plane with multiplication by `c`, a
similarity of ratio `‖c‖`, multiplies its operator norm by `‖c‖`. -/
theorem norm_comp_restrictScalars_smulRight_one {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (L : ℂ →L[ℝ] V) (c : ℂ) :
    ‖L.comp ((smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)‖ = ‖L‖ * ‖c‖ := by
  have hnorm (a : ℂ) : ‖(smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ‖ = ‖a‖ := by
    rw [norm_restrictScalars, norm_smulRight_apply, norm_one, one_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm ((L.opNorm_comp_le _).trans_eq (by rw [hnorm])) ?_
  -- Multiplying back by `c⁻¹` recovers `L`, which gives the reverse inequality.
  have hL : L = (L.comp ((smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)).comp
      ((smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹).restrictScalars ℝ) := by
    ext w
    simp [hc]
  rw [← le_div_iff₀ (norm_pos_iff.2 hc), div_eq_mul_inv, ← norm_inv, ← hnorm c⁻¹]
  calc ‖L‖ = ‖(L.comp ((smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)).comp
        ((smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹).restrictScalars ℝ)‖ := congrArg norm hL
    _ ≤ _ := opNorm_comp_le _ _

/-- **Inverse Cauchy--Riemann bound.** If a real-linear map out of the complex plane sends `I` to
`A (L 1)`, where `A² = -1` and `‖A‖ ≤ M`, then its value at any `a` controls its value at `1`:
`‖a‖ * ‖L 1‖ ≤ (1 + M) * ‖L a‖`. -/
theorem norm_mul_norm_apply_one_le_of_apply_I_eq {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {L : ℂ →L[ℝ] V} {A : V →L[ℝ] V} {M : ℝ} (hL : L Complex.I = A (L 1))
    (hA : ∀ v, A (A v) = -v) (hAM : ‖A‖ ≤ M) (a : ℂ) : ‖a‖ * ‖L 1‖ ≤ (1 + M) * ‖L a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  -- The composite `b ↦ L (b * a)` satisfies the same Cauchy--Riemann equation and takes the
  -- value `L 1` at `a⁻¹`.
  set L' := L.comp ((smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ)
  have hL' : L' Complex.I = A (L' 1) := by
    simpa [L', mul_comm] using
      L.toLinearMap.apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap) hL hA a
  have h := norm_apply_le_of_apply_I_eq hL' hAM a⁻¹
  simp only [L', comp_apply, coe_restrictScalars', smulRight_apply, one_apply_eq_self,
    smul_eq_mul, inv_mul_cancel₀ ha, one_mul, norm_inv] at h
  calc ‖a‖ * ‖L 1‖ ≤ ‖a‖ * ((1 + M) * ‖L a‖ * ‖a‖⁻¹) := by gcongr
    _ = (1 + M) * ‖L a‖ := by field_simp

/-- A real-linear map out of `ℂ` that is complex linear for an endomorphism `A` with `A² = -1`, that
is `L I = A (L 1)`, vanishes as soon as it has a nonzero zero. -/
theorem eq_zero_of_apply_eq_zero_of_apply_I_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {L : ℂ →L[ℝ] V} {A : V →L[ℝ] V} (hL : L Complex.I = A (L 1))
    (hA : ∀ v, A (A v) = -v) {a : ℂ} (ha : a ≠ 0) (h : L a = 0) : L = 0 := by
  have h1 := norm_mul_norm_apply_one_le_of_apply_I_eq hL hA le_rfl a
  rw [h, norm_zero, mul_zero] at h1
  exact (eq_zero_iff_apply_one_eq_zero_of_apply_I_eq (K := ℂ) hL).2
    (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 (norm_pos_iff.2 ha)))

/-- **A real-linear map out of `ℂ` with `L I = I • L 1` is conformal**: it scales norms by
`‖L 1‖`. -/
theorem norm_apply_eq_mul_norm_apply_one_of_apply_I_eq {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [LinearMap.CompatibleSMul ℂ V ℝ ℂ] {L : ℂ →L[ℝ] V}
    (hL : L Complex.I = Complex.I • L 1) (z : ℂ) : ‖L z‖ = ‖z‖ * ‖L 1‖ := by
  obtain ⟨L', rfl⟩ := L.exists_restrictScalars_eq_iff_apply_I_eq.2 hL
  simpa [norm_smul] using congr(‖$(L'.map_smul z 1)‖)

end ContinuousLinearMap

namespace Complex

/-- `‖a • reCLM + b • imCLM‖ ≤ |a| + |b|`. -/
theorem norm_smul_reCLM_add_smul_imCLM_le (a b : ℝ) :
    ‖a • reCLM + b • imCLM‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, reCLM_norm, imCLM_norm, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
    mul_one]

/-- `‖a • reCLM - b • imCLM‖ ≤ |a| + |b|`. -/
theorem norm_smul_reCLM_sub_smul_imCLM_le (a b : ℝ) :
    ‖a • reCLM - b • imCLM‖ ≤ |a| + |b| := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, reCLM_norm, imCLM_norm, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
    mul_one]

end Complex

end
