/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralFamily
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Checks for spectral families

The three Checks of UnboundedOperators UO-A05 for the spectral family `E(t) = P_A((-∞, t])`
(`TauCeti.ProjValMeasure.spectralFamily`) of the spectral measure `P_A` of a self-adjoint operator
`A` (`LinearPMap.spectralPVM`). On an eigenvector `x` of `A` with eigenvalue `r`,
`P_A(B) x = 1_B(r) x` (`spectralPVM_proj_apply_of_apply_eq_smul`), which computes all the
projections below.

* On the zero space the identity is zero, so the endpoint limits `0` and `I` of every spectral
  family agree and every increment `E(b) - E(a)` is `0` (`spectralFamily_of_subsingleton`).
* For `A = aI` on `ℂ` and `a < b`, `E(a) = E(b) = I`, so `P((a, b]) = E(b) - E(a) = 0`, while
  `P([a, b]) = I` (`spectralFamily_scalar`, `proj_Ioc_scalar`, `proj_Icc_scalar`). The
  left-continuous family `t ↦ P((-∞, t))` has increment `P([a, b)) = I` on `[a, b]`, which puts the
  atom at `a` into the wrong interval (`proj_Iio_sub_proj_Iio_scalar`).
* For `A = diag(0, 1)` on `ℂ²`, `E(1) - E(0) = diag(0, 1)`, the projection of `(0, 1]`
  (`spectralFamily_one_sub_spectralFamily_zero_diag`), and this increment is not a scalar
  multiple of the identity (`spectralFamily_one_sub_spectralFamily_zero_diag_ne_smul_one`).
-/

public section

noncomputable section

open MeasureTheory Set Complex Matrix
open scoped InnerProductSpace

namespace TauCeti.Examples.SpectralFamily

/-- On an eigenvector `x` of a self-adjoint `A` with real eigenvalue `r`, the spectral projection
of a Borel set `B` acts as multiplication by `1_B(r)`. -/
theorem spectralPVM_proj_apply_of_apply_eq_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {B : Set ℝ} (hB : MeasurableSet B) (x : A.domain) {r : ℝ}
    (hx : A x = (r : ℂ) • (x : H)) :
    (A.spectralPVM hA).proj B hB (x : H) = B.indicator (1 : ℝ → ℂ) r • (x : H) := by
  rw [← ProjValMeasure.integral_indicator,
    LinearPMap.spectralPVM_integral_apply_of_apply_eq_smul hA _ x hx]
  simp [BoundedBorelFunction.indicator_apply]

/-- **Check 1.** On the zero space, every spectral family is `0`, which is also the identity, and
every increment `E(b) - E(a)` is `0`. -/
theorem spectralFamily_of_subsingleton {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Subsingleton H] (P : ProjValMeasure ℝ H) (a b : ℝ) :
    P.spectralFamily a = 0 ∧ (1 : H →L[ℂ] H) = 0 ∧ P.spectralFamily b - P.spectralFamily a = 0 :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The operator `A = aI` on `ℂ`, as an everywhere defined partial map. -/
abbrev scalar (a : ℝ) : ℂ →ₗ.[ℂ] ℂ :=
  (((a : ℂ) • (1 : ℂ →L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

/-- `aI` is self-adjoint. -/
theorem isSelfAdjoint_scalar (a : ℝ) : IsSelfAdjoint (scalar a) :=
  LinearPMap.isSelfAdjoint_toPMap_top <|
    IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, conj_ofReal]) (.one _)

/-- For `A = aI` on `ℂ`, `P_A(B) = 1_B(a) I`. -/
theorem proj_scalar (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    ((scalar a).spectralPVM (isSelfAdjoint_scalar a)).proj B hB =
      B.indicator (1 : ℝ → ℂ) a • (1 : ℂ →L[ℂ] ℂ) := by
  ext1
  have h := spectralPVM_proj_apply_of_apply_eq_smul (isSelfAdjoint_scalar a) hB
    (⟨1, Submodule.mem_top⟩ : (scalar a).domain) (r := a) (by simp)
  simpa using h

/-- **Check 2.** For `A = aI` on `ℂ`, `E(t) = I` for every `t ≥ a`; in particular
`E(a) = E(b) = I` for `a < b`. -/
theorem spectralFamily_scalar {a t : ℝ} (ht : a ≤ t) :
    ((scalar a).spectralPVM (isSelfAdjoint_scalar a)).spectralFamily t =
      (1 : ℂ →L[ℂ] ℂ) := by
  rw [ProjValMeasure.spectralFamily_def, proj_scalar, indicator_of_mem (mem_Iic.2 ht),
    Pi.one_apply, one_smul]

/-- **Check 2.** For `A = aI` on `ℂ` and `a < b`, `P((a, b]) = E(b) - E(a) = 0`. -/
theorem proj_Ioc_scalar {a b : ℝ} (hab : a < b) :
    ((scalar a).spectralPVM (isSelfAdjoint_scalar a)).proj (Ioc a b) measurableSet_Ioc = 0 ∧
      ((scalar a).spectralPVM (isSelfAdjoint_scalar a)).spectralFamily b -
        ((scalar a).spectralPVM (isSelfAdjoint_scalar a)).spectralFamily a = 0 := by
  refine ⟨?_, by rw [spectralFamily_scalar hab.le, spectralFamily_scalar le_rfl, sub_self]⟩
  rw [proj_scalar, indicator_of_notMem (show a ∉ Ioc a b from fun h ↦ lt_irrefl a h.1)]
  simp

/-- **Check 2.** For `A = aI` on `ℂ` and `a ≤ b`, `P([a, b]) = I`. -/
theorem proj_Icc_scalar {a b : ℝ} (hab : a ≤ b) :
    ((scalar a).spectralPVM (isSelfAdjoint_scalar a)).proj (Icc a b) measurableSet_Icc =
      (1 : ℂ →L[ℂ] ℂ) := by
  rw [proj_scalar, indicator_of_mem (left_mem_Icc.2 hab), Pi.one_apply, one_smul]

/-- **Check 2.** For `A = aI` on `ℂ` and `a < b`, the left-continuous family
`t ↦ P((-∞, t))` has increment `I` between `a` and `b`, not `P((a, b]) = 0`. -/
theorem proj_Iio_sub_proj_Iio_scalar {a b : ℝ} (hab : a < b) :
    ((scalar a).spectralPVM (isSelfAdjoint_scalar a)).proj (Iio b) measurableSet_Iio -
        ((scalar a).spectralPVM (isSelfAdjoint_scalar a)).proj (Iio a) measurableSet_Iio =
      (1 : ℂ →L[ℂ] ℂ) := by
  rw [proj_scalar, proj_scalar, indicator_of_mem (mem_Iio.2 hab),
    indicator_of_notMem (lt_irrefl a)]
  simp

/-- The operator `A = diag(0, 1)` on `ℂ²`, as an everywhere defined partial map. -/
abbrev diag01 : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagonal ![0, 1]) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤

/-- `diag(0, 1)` is self-adjoint. -/
theorem isSelfAdjoint_diag01 : IsSelfAdjoint diag01 := by
  refine LinearPMap.isSelfAdjoint_toPMap_top
    (IsSelfAdjoint.map (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_)
  rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The eigenvectors `e₀`, `e₁` of `diag(0, 1)`, with eigenvalues `0` and `1`. -/
theorem diag01_single (i : Fin 2) :
    diag01 (⟨EuclideanSpace.single i 1, Submodule.mem_top⟩ : diag01.domain) =
      ((![0, 1] i : ℝ) : ℂ) • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, mulVec, dotProduct]

/-- **Check 3.** For `A = diag(0, 1)` on `ℂ²`, `E(1) - E(0) = diag(0, 1)`: the projection of
`(0, 1]` is the eigenprojection onto `e₁`. -/
theorem spectralFamily_one_sub_spectralFamily_zero_diag :
    (diag01.spectralPVM isSelfAdjoint_diag01).spectralFamily 1 -
        (diag01.spectralPVM isSelfAdjoint_diag01).spectralFamily 0 =
      toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagonal ![0, 1]) := by
  rw [ProjValMeasure.spectralFamily_sub_spectralFamily _ zero_le_one]
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext fun i ↦ ?_)
  have h := spectralPVM_proj_apply_of_apply_eq_smul isSelfAdjoint_diag01
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) _ (diag01_single i)
  simp only [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply, ContinuousLinearMap.coe_coe]
  rw [h]
  ext j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, mulVec, dotProduct]

/-- **Check 3.** The increment `E(1) - E(0)` for `A = diag(0, 1)` is not a scalar multiple of the
identity: it kills `e₀` and fixes `e₁`. -/
theorem spectralFamily_one_sub_spectralFamily_zero_diag_ne_smul_one (c : ℂ) :
    (diag01.spectralPVM isSelfAdjoint_diag01).spectralFamily 1 -
        (diag01.spectralPVM isSelfAdjoint_diag01).spectralFamily 0 ≠
      c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rw [spectralFamily_one_sub_spectralFamily_zero_diag]
  intro h
  have h0 := congrArg (fun T ↦ T (EuclideanSpace.single 0 1) 0) h
  have h1 := congrArg (fun T ↦ T (EuclideanSpace.single 1 1) 1) h
  simp [Matrix.diagonal, mulVec, dotProduct] at h0 h1
  simp [← h0] at h1

end TauCeti.Examples.SpectralFamily
