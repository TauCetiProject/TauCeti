/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import TauCeti.Analysis.Complex.Beltrami.Distortion
public import TauCeti.Analysis.Complex.Beltrami.Linear

/-!
# Quasiconformal linear maps and planar `C¹` quasiconformal maps

This file assembles the first basic API for quasiconformal maps from the Beltrami/dilatation
material in `TauCeti.Analysis.Complex.Beltrami`.

A real-linear endomorphism `A` of `ℂ` of positive determinant is `K`-quasiconformal when
`‖A‖² ≤ K det A` (`TauCeti.Beltrami.IsQuasiconformalLinear`). For `K ≥ 0`, this is equivalent
to the bound `‖A.beltramiCoeff‖ ≤ (K - 1) / (K + 1)` and to the conjugate-coefficient bound
`‖conjCoeff A‖ ≤ ((K - 1) / (K + 1)) ‖complexCoeff A‖`; the equivalence between the
determinant inequality and the conjugate-coefficient bound is
`ContinuousLinearMap.norm_sq_le_mul_det_iff_norm_conjCoeff_le`.

The basic closure properties are proved: identity, composition (`K₁ * K₂`), monotonicity in `K`,
the `K = 1` characterization (complex linearity), and the affine normalizers
`z ↦ z + μ conj z` with dilatation `(1 + ‖μ‖) / (1 - ‖μ‖)`.

For a `C¹` map `f : ℂ → ℂ`, `TauCeti.Beltrami.IsQuasiconformalMap K f` says that `f` is `C¹`
and every derivative `Df(z)` is a `K`-quasiconformal linear map. The composition law for these
maps is the chain rule for `fderiv`; the identity and affine examples are immediate. This is the
pointwise/linear layer; global quasiregularity and its outer/inner dilatations live in
`TauCeti.Analysis.Quasiregular` and `TauCeti.Analysis.Complex.RiemannSurface.Dilatation`.

## Main definitions

* `TauCeti.Beltrami.IsQuasiconformalLinear`: `K`-quasiconformal real-linear maps of `ℂ`.
* `TauCeti.Beltrami.IsQuasiconformalMap`: `C¹` maps `ℂ → ℂ` with `K`-quasiconformal derivative
  at every point.

## Main results

* `TauCeti.Beltrami.isQuasiconformalLinear_iff_norm_conjCoeff_le`: the determinant inequality,
  the Beltrami coefficient bound, and the conjugate-coefficient bound agree.
* `TauCeti.Beltrami.isQuasiconformalLinear_iff_norm_beltramiCoeff_le`: the same characterization
  directly in terms of `LinearMap.beltramiCoeff`.
* `TauCeti.Beltrami.one_le_of_isQuasiconformalLinear`: a nonempty `K`-quasiconformal linear
  map has `1 ≤ K`.
* `TauCeti.Beltrami.isQuasiconformalLinear_one_iff`: `1`-quasiconformality is complex linearity.
* `TauCeti.Beltrami.IsQuasiconformalLinear.comp`: composition of `K₁`- and `K₂`-quasiconformal
  maps is `K₁ * K₂`-quasiconformal.
* `TauCeti.Beltrami.isQuasiconformalLinear_linearMap`: `z ↦ z + μ conj z` is
  `(1 + ‖μ‖) / (1 - ‖μ‖)`-quasiconformal for `‖μ‖ < 1`.
* `TauCeti.Beltrami.IsQuasiconformalMap.comp`, `isQuasiconformalMap_id`,
  `isQuasiconformalMap_mono`: the planar `C¹` interface and its composition law.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace TauCeti.Beltrami

/-- A real-linear endomorphism `A` of `ℂ` is `K`-quasiconformal if it preserves orientation
(`0 < det A`) and satisfies the dilatation inequality `‖A‖² ≤ K det A`. -/
def IsQuasiconformalLinear (K : ℝ) (A : ℂ →L[ℝ] ℂ) : Prop :=
  0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ∧
    ‖A‖ ^ 2 ≤ K * LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)

/-- `A` is `K`-quasiconformal exactly when its conjugate coefficient is bounded by
`(K - 1)/(K + 1)` times its complex coefficient, for `K ≥ 0`. -/
theorem isQuasiconformalLinear_iff_norm_conjCoeff_le {K : ℝ} (hK : 0 ≤ K)
    (A : ℂ →L[ℝ] ℂ) :
    IsQuasiconformalLinear K A ↔
      0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ∧
        ‖(A : ℂ →ₗ[ℝ] ℂ).conjCoeff‖ ≤
          ((K - 1) / (K + 1)) * ‖(A : ℂ →ₗ[ℝ] ℂ).complexCoeff‖ := by
  have hk : (K - 1) / (K + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hKpos : 0 < K + 1 := by positivity
  have hK_eq : K = (1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)) := by
    field_simp [hKpos.ne']
    ring
  constructor
  · rintro ⟨hdet, hineq⟩
    refine ⟨hdet, ?_⟩
    rw [hK_eq] at hineq
    exact (ContinuousLinearMap.norm_sq_le_mul_det_iff_norm_conjCoeff_le hk A).mp hineq
  · rintro ⟨hdet, hle⟩
    refine ⟨hdet, ?_⟩
    rw [hK_eq]
    exact (ContinuousLinearMap.norm_sq_le_mul_det_iff_norm_conjCoeff_le hk A).mpr hle

/-- `A` is `K`-quasiconformal exactly when its Beltrami coefficient `μ = b / a` has norm at most
`(K - 1)/(K + 1)`, for `K ≥ 0`. -/
theorem isQuasiconformalLinear_iff_norm_beltramiCoeff_le {K : ℝ} (hK : 0 ≤ K)
    (A : ℂ →L[ℝ] ℂ) :
    IsQuasiconformalLinear K A ↔
      0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ∧
        ∀ h : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ),
          ‖((A : ℂ →ₗ[ℝ] ℂ).beltramiCoeff h : ℂ)‖ ≤ (K - 1) / (K + 1) := by
  rw [isQuasiconformalLinear_iff_norm_conjCoeff_le hK A]
  constructor
  · rintro ⟨hdet, hle⟩
    refine ⟨hdet, fun h ↦ ?_⟩
    rw [LinearMap.beltramiCoeff_def, norm_div, div_le_iff₀
      (norm_pos_iff.mpr (LinearMap.complexCoeff_ne_zero h))]
    exact hle
  · rintro ⟨hdet, hbound⟩
    refine ⟨hdet, ?_⟩
    have h := hbound hdet
    rw [LinearMap.beltramiCoeff_def, norm_div] at h
    exact (div_le_iff₀ (norm_pos_iff.mpr (LinearMap.complexCoeff_ne_zero hdet))).mp h

/-- The determinant of a real-linear endomorphism of `ℂ` is at most the square of its operator
norm. -/
private theorem det_le_norm_sq (A : ℂ →L[ℝ] ℂ) :
    LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≤ ‖A‖ ^ 2 := by
  let a := (A : ℂ →ₗ[ℝ] ℂ).complexCoeff
  let b := (A : ℂ →ₗ[ℝ] ℂ).conjCoeff
  have hA : A = TauCeti.wirtingerPartsCLM a b := by
    ext z
    exact congrArg (fun L : ℂ →ₗ[ℝ] ℂ => L z) (A : ℂ →ₗ[ℝ] ℂ).eq_wirtingerPartsCLM
  have hnorm : ‖A‖ = ‖a‖ + ‖b‖ := by
    rw [hA]
    exact TauCeti.norm_wirtingerPartsCLM a b
  have hdet : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
    rw [hA]
    exact TauCeti.det_wirtingerPartsCLM a b
  rw [hnorm, hdet]
  nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ + ‖b‖),
    sq_nonneg (‖a‖ - ‖b‖)]

/-- A nonempty `K`-quasiconformal linear map has `1 ≤ K`. -/
theorem one_le_of_isQuasiconformalLinear {K : ℝ} {A : ℂ →L[ℝ] ℂ}
    (h : IsQuasiconformalLinear K A) : 1 ≤ K := by
  obtain ⟨hdet, hineq⟩ := h
  have hle : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≤ ‖A‖ ^ 2 := det_le_norm_sq A
  nlinarith

/-- `1`-quasiconformal linear maps are exactly the orientation-preserving complex-linear maps. -/
theorem isQuasiconformalLinear_one_iff (A : ℂ →L[ℝ] ℂ) :
    IsQuasiconformalLinear 1 A ↔
      0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ∧ (A : ℂ →ₗ[ℝ] ℂ).conjCoeff = 0 := by
  rw [isQuasiconformalLinear_iff_norm_conjCoeff_le zero_le_one A]
  constructor
  · rintro ⟨hdet, hle⟩
    refine ⟨hdet, ?_⟩
    have hle' : ‖(A : ℂ →ₗ[ℝ] ℂ).conjCoeff‖ ≤ 0 := by
      simpa using hle
    exact norm_le_zero_iff.mp hle'
  · rintro ⟨hdet, hzero⟩
    refine ⟨hdet, ?_⟩
    simp [hzero]

/-- `K`-quasiconformality is monotone in `K`. -/
theorem IsQuasiconformalLinear.mono {K K' : ℝ} {A : ℂ →L[ℝ] ℂ}
    (h : IsQuasiconformalLinear K A) (hKK' : K ≤ K') : IsQuasiconformalLinear K' A := by
  obtain ⟨hdet, hineq⟩ := h
  refine ⟨hdet, ?_⟩
  nlinarith

/-- The identity real-linear map is `1`-quasiconformal. -/
theorem isQuasiconformalLinear_id :
    IsQuasiconformalLinear 1 (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨by simp, ?_⟩
  simp

/-- Composition of `K₁`- and `K₂`-quasiconformal linear maps is `K₁ * K₂`-quasiconformal. -/
theorem IsQuasiconformalLinear.comp {K₁ K₂ : ℝ} {A B : ℂ →L[ℝ] ℂ}
    (hA : IsQuasiconformalLinear K₁ A) (hB : IsQuasiconformalLinear K₂ B) :
    IsQuasiconformalLinear (K₁ * K₂) (A.comp B) := by
  obtain ⟨hAdet, hAineq⟩ := hA
  obtain ⟨hBdet, hBineq⟩ := hB
  have hK1pos : 0 ≤ K₁ := by
    have := one_le_of_isQuasiconformalLinear ⟨hAdet, hAineq⟩
    linarith
  refine ⟨?_, ?_⟩
  · have hdet : LinearMap.det ((A.comp B : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) := by
      rw [show ((A.comp B : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
          (A : ℂ →ₗ[ℝ] ℂ).comp (B : ℂ →ₗ[ℝ] ℂ) from rfl, LinearMap.det_comp]
    rw [hdet]
    exact mul_pos hAdet hBdet
  · have hdet : LinearMap.det ((A.comp B : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) := by
      rw [show ((A.comp B : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
          (A : ℂ →ₗ[ℝ] ℂ).comp (B : ℂ →ₗ[ℝ] ℂ) from rfl, LinearMap.det_comp]
    have hnorm : ‖A.comp B‖ ≤ ‖A‖ * ‖B‖ :=
      ContinuousLinearMap.opNorm_comp_le A B
    have hsq : ‖A.comp B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
      exact sq_le_sq' (by nlinarith [norm_nonneg (A.comp B), norm_nonneg A, norm_nonneg B])
        hnorm
    rw [hdet]
    calc
      ‖A.comp B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := hsq
      _ = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by ring
      _ ≤ (K₁ * LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) *
            (K₂ * LinearMap.det (B : ℂ →ₗ[ℝ] ℂ)) := by
            exact mul_le_mul hAineq hBineq (by positivity)
              (mul_nonneg hK1pos (le_of_lt hAdet))
      _ = K₁ * K₂ * (LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) *
            LinearMap.det (B : ℂ →ₗ[ℝ] ℂ)) := by ring

/-- The affine normalizer `z ↦ z + μ conj z` is `(1 + ‖μ‖)/(1 - ‖μ‖)`-quasiconformal for
`‖μ‖ < 1`. -/
theorem isQuasiconformalLinear_linearMap {μ : ℂ} (hμ : ‖μ‖ < 1) :
    IsQuasiconformalLinear ((1 + ‖μ‖) / (1 - ‖μ‖)) (linearMap μ) := by
  have hμpos : 0 < 1 - ‖μ‖ := by linarith
  have hdet : 0 < LinearMap.det (linearMap μ : ℂ →ₗ[ℝ] ℂ) := by
    rw [det_linearMap, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg μ]
  refine ⟨hdet, ?_⟩
  rw [det_linearMap, Complex.normSq_eq_norm_sq]
  have hnorm : ‖linearMap μ‖ = 1 + ‖μ‖ := by
    rw [linearMap_eq_wirtingerPartsCLM, TauCeti.norm_wirtingerPartsCLM]
    simp
  rw [hnorm]
  rw [div_mul_eq_mul_div, le_div_iff₀ hμpos]
  nlinarith [norm_nonneg μ]

/-- A `C¹` map `f : ℂ → ℂ` is `K`-quasiconformal when every derivative `Df(z)` is a
`K`-quasiconformal real-linear map. -/
def IsQuasiconformalMap (K : ℝ) (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ z, IsQuasiconformalLinear K (fderiv ℝ f z)

/-- `K`-quasiconformality of a `C¹` map is monotone in `K`. -/
theorem IsQuasiconformalMap.mono {K K' : ℝ} {f : ℂ → ℂ}
    (h : IsQuasiconformalMap K f) (hKK' : K ≤ K') : IsQuasiconformalMap K' f :=
  ⟨h.1, fun z ↦ (h.2 z).mono hKK'⟩

/-- The identity map of `ℂ` is `1`-quasiconformal. -/
theorem isQuasiconformalMap_id : IsQuasiconformalMap 1 (id : ℂ → ℂ) := by
  refine ⟨contDiff_id, fun z ↦ ?_⟩
  simpa using isQuasiconformalLinear_id

/-- An affine normalizer `z ↦ z + μ conj z` is a `C¹` `(1 + ‖μ‖)/(1 - ‖μ‖)`-quasiconformal map
for `‖μ‖ < 1`. -/
theorem isQuasiconformalMap_linearMap {μ : ℂ} (hμ : ‖μ‖ < 1) :
    IsQuasiconformalMap ((1 + ‖μ‖) / (1 - ‖μ‖)) (linearMap μ) := by
  refine ⟨?_, fun z ↦ ?_⟩
  · exact (linearMap μ).contDiff
  · have hfd : fderiv ℝ (linearMap μ) z = linearMap μ :=
      (linearMap μ).fderiv
    rw [hfd]
    exact isQuasiconformalLinear_linearMap hμ

/-- Composition of `K₁`- and `K₂`-quasiconformal `C¹` maps is `K₁ * K₂`-quasiconformal. -/
theorem IsQuasiconformalMap.comp {K₁ K₂ : ℝ} {f g : ℂ → ℂ}
    (hg : IsQuasiconformalMap K₂ g) (hf : IsQuasiconformalMap K₁ f) :
    IsQuasiconformalMap (K₁ * K₂) (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun z ↦ ?_⟩
  have hfz : DifferentiableAt ℝ f z := hf.1.differentiable one_ne_zero z
  have hgz : DifferentiableAt ℝ g (f z) := hg.1.differentiable one_ne_zero (f z)
  have hcomp : fderiv ℝ (g ∘ f) z =
      (fderiv ℝ g (f z)).comp (fderiv ℝ f z) :=
    fderiv_comp (f := f) (g := g) (x := z) hgz hfz
  rw [hcomp]
  simpa [mul_comm] using (hg.2 (f z)).comp (hf.2 z)

end TauCeti.Beltrami

end

end
