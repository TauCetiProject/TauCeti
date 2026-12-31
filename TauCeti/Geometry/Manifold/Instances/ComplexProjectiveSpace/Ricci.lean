/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Ricci
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
import TauCeti.Analysis.InnerProductSpace.FubiniStudy.LeviForm
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.FubiniStudy
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# The Ricci form of the Fubini–Study metric

Let `ω_FS` be the Fubini–Study form of `CPⁿ`, normalized to have area `1` on a projective line. In
the affine chart `X_k ≠ 0`, with `r = 1 + ∑ |z_l|²`, it is `(i / 2π) ∂∂bar log r` and the matrix of
its metric is `H = (δ_ij / r - z_i conj (z_j) / r²) / π`, whose determinant is
`π^{-n} r^{-(n + 1)}`. Hence the Ricci form is

  `Ric(ω_FS) = (n + 1) i∂∂bar log r = 2π (n + 1) ω_FS`,

so the Fubini–Study metric is Kähler–Einstein with positive constant. For the multiple
`ω = 2π ω_FS`, which is `i∂∂bar log (1 + |z|²)` in an affine chart, this reads
`Ric(ω) = (n + 1) ω`; on the projective line `Ric(ω) = 2 ω`. All positive multiples of `ω_FS` have
the same Ricci form.

## Main results

* `TauCeti.ComplexProjectiveSpace.ddbarForm_log_norm_sq_affineVector`: in an affine chart,
  `2π ω_FS = i∂∂bar log (1 + ∑ |z_l|²)`.
* `TauCeti.ComplexProjectiveSpace.det_metricMatrix_affineParam`: the determinant of a multiple of
  the Fubini–Study metric in an affine chart.
* `TauCeti.ComplexProjectiveSpace.ricciForm_of_fundamentalForm_eq_smul`: a metric with fundamental
  form `c ω_FS`, `c > 0`, has the Ricci form `2π (n + 1) ω_FS`.
* `TauCeti.ComplexProjectiveSpace.ricciForm_eq_smul_fundamentalForm`: a metric with fundamental form
  `ω = 2π ω_FS` on `CPⁿ` has `Ric(ω) = (n + 1) ω`.
* `TauCeti.ComplexProjectiveSpace.ricciForm_projectiveLine`: on `CP¹`, `Ric(c ω) = 2 ω` for
  every `c > 0`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1.
* D. H. Phong, J. Song and J. Sturm, *Complex Monge–Ampère equations*, Section 2 (whose Ricci form
  is half of the one here).
-/

public section

noncomputable section

open Complex Function Module Set
open scoped ComplexConjugate ContDiff Manifold Matrix TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℂ) ∞ (Fin n → ℂ)
    (fun x : ComplexProjectiveSpace n ↦ TangentSpace 𝓘(ℝ, Fin n → ℂ) x)}
  (hg : ∀ x (v w : Fin n → ℂ), g.inner x (I • v) (I • w) = g.inner x v w) {c : ℝ}

/-- The affine parametrizations are holomorphic. -/
private theorem contMDiff_affineParam_complex (k : Fin (n + 1)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (affineParam (n := n) k) :=
  (contMDiff_affineChart_symm k ∞).congr fun z ↦ (affineChart_symm_apply k z).symm

/-- The affine parametrizations are immersive. -/
private theorem bijective_mfderiv_affineParam (k : Fin (n + 1)) (z : Fin n → ℂ) :
    Bijective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam (n := n) k) z) := by
  have hs : ((affineChart k).symm : (Fin n → ℂ) → ComplexProjectiveSpace n) = affineParam k :=
    funext (affineChart_symm_apply k)
  rw [← hs]
  exact ((affineChart k).isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (I := 𝓘(ℝ, Fin n → ℂ)) (n := ∞) (affineChart_mem_maximalAtlas k)
    (by rw [affineChart_target]; exact mem_univ z)).mfderivToContinuousLinearEquiv
      (by simp) |>.bijective

/-- The value of the Fubini–Study form on tangent vectors of an affine chart. -/
private theorem eval₂_fubiniStudyForm_mfderiv_affineParam (k : Fin (n + 1)) (z v w : Fin n → ℂ) :
    (fubiniStudyForm n).eval₂ (affineParam k z)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z v)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z w) =
      (fubiniStudyHermitian ℂ (affineVector k z) (insertZeroL k v) (insertZeroL k w)).im :=
  (SmoothForm.eval₂_mpullback _ (contMDiff_affineParam_real k ∞) _ z v w).symm.trans
    (eval₂_mpullback_affineParam_fubiniStudyForm k z v w)

/-- The homogeneous coordinate vector of an affine point is a holomorphic function of `z`. -/
private theorem contDiff_affineVector_complex (k : Fin (n + 1)) :
    ContDiff ℂ 2 (affineVector (n := n) k) := by
  have h : affineVector (n := n) k = fun y ↦ affineVector k 0 + insertZeroL k y := by
    ext y i
    induction i using Fin.succAboveCases k <;> simp [insertZeroL_apply]
  rw [h]
  exact contDiff_const.add (insertZeroL k).contDiff

/-- The function `log r`, `r = ‖a(z)‖²`, is `C²`. -/
private theorem contDiffAt_log_norm_sq_affineVector (k : Fin (n + 1)) (z : Fin n → ℂ) :
    ContDiffAt ℝ 2 (fun y : Fin n → ℂ ↦ Real.log (‖affineVector k y‖ ^ 2)) z := by
  have h : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℂ (Fin (n + 1)) ↦ Real.log (‖y‖ ^ 2))
      (affineVector k z) :=
    (contDiff_norm_sq ℂ).contDiffAt.log (by simpa using affineVector_ne_zero k z)
  exact h.comp z (contDiff_affineVector k).contDiffAt

/-- **The potential of the Fubini–Study form in an affine chart.** For the homogeneous coordinate
vector `a(z)` of the point with affine coordinates `z`, the form `i∂∂bar log ‖a(z)‖²`, that is
`i∂∂bar log (1 + ∑ |z_l|²)` (`norm_affineVector_sq`), is `2π ω_FS` in the affine chart. -/
theorem ddbarForm_log_norm_sq_affineVector (k : Fin (n + 1)) (z v w : Fin n → ℂ) :
    ddbarForm (Fin n → ℂ) (fun y ↦ Real.log (‖affineVector k y‖ ^ 2)) z ![v, w] =
      2 * Real.pi * (fubiniStudyForm n).eval₂ (affineParam k z)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z v)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z w) := by
  have h0 := affineVector_ne_zero k z
  have hlog : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℂ (Fin (n + 1)) ↦ Real.log (‖y‖ ^ 2))
      (affineVector k z) :=
    (contDiff_norm_sq ℂ).contDiffAt.log (by simpa using h0)
  -- The Levi form of `log r` is `π` times the Hermitian form of `ω_FS`.
  have hlevi := leviForm_comp_apply hlog (contDiff_affineVector_complex (n := n) k).contDiffAt v w
  rw [fderiv_affineVector, leviForm_log_norm_sq_self h0] at hlevi
  rw [ddbarForm_apply_of_contMDiffAt (contDiffAt_log_norm_sq_affineVector k z).contMDiffAt,
    manifoldLeviForm_eq_leviForm, eval₂_fubiniStudyForm_mfderiv_affineParam]
  refine (congrArg (fun a : ℂ ↦ 2 * a.im) hlevi).trans ?_
  simp only [im_ofReal_mul]
  ring

/-- A multiple of the Fubini–Study metric in an affine chart. -/
private theorem coordinateForm_affineParam_apply
    (h : g.fundamentalForm hg = c • fubiniStudyForm n) (k : Fin (n + 1)) (z v w : Fin n → ℂ) :
    g.coordinateForm (affineParam k) z v w =
      c * (fubiniStudyHermitian ℂ (affineVector k z) (insertZeroL k v) (insertZeroL k w)).re := by
  -- `i dψ(w) = dψ(i w)`, because `ψ = affineParam k` is holomorphic.
  have hI : SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)
      (affineParam k z) (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z w) =
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (affineParam k) z (I • w) :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply _ _).trans
      (((contMDiff_affineParam_complex k).mdifferentiable (by simp) z
        ).mfderiv_modelWithCornersSelf_smul ℝ I w).symm
  refine (g.coordinateForm_apply (affineParam k) z v w).trans
    ((g.inner_eq_eval₂_fundamentalForm hg _ _ _).trans ?_)
  rw [hI, h, SmoothForm.eval₂_smul]
  refine (congrArg (c * ·) (eval₂_fubiniStudyForm_mfderiv_affineParam k z v (I • w))).trans ?_
  simp

/-- The matrix of a multiple of the Fubini–Study metric in an affine chart. -/
private theorem metricMatrix_affineParam_apply
    (h : g.fundamentalForm hg = c • fubiniStudyForm n) (k : Fin (n + 1)) (z : Fin n → ℂ)
    (i j : Fin n) :
    g.metricMatrix (Pi.basisFun ℂ (Fin n)) (affineParam k) z i j =
      c * fubiniStudyHermitian ℂ (affineVector k z) (insertZeroL k (Pi.single i 1))
        (insertZeroL k (Pi.single j 1)) := by
  rw [g.metricMatrix_apply, coordinateForm_affineParam_apply hg h,
    coordinateForm_affineParam_apply hg h, Pi.basisFun_apply, Pi.basisFun_apply]
  apply Complex.ext <;> simp

/-- **The determinant of the Fubini–Study metric in an affine chart.** If the fundamental form of
`g` is `c ω_FS`, then the determinant of the metric in the coordinates `z` of an affine chart is
`(c / π)^n / r^{n + 1}` with `r = ‖a(z)‖² = 1 + ∑ |z_l|²`, for the homogeneous coordinate vector
`a(z)` of the point. -/
theorem det_metricMatrix_affineParam (h : g.fundamentalForm hg = c • fubiniStudyForm n)
    (k : Fin (n + 1)) (z : Fin n → ℂ) :
    (g.metricMatrix (Pi.basisFun ℂ (Fin n)) (affineParam k) z).det =
      (((c / Real.pi) ^ n / (‖affineVector k z‖ ^ 2) ^ (n + 1) : ℝ) : ℂ) := by
  have hr : ‖affineVector k z‖ ^ 2 = 1 + ∑ l, ‖z l‖ ^ 2 := norm_affineVector_sq k z
  have hr0 : ((‖affineVector k z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    simpa using affineVector_ne_zero k z
  set r : ℝ := ‖affineVector k z‖ ^ 2
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM : g.metricMatrix (Pi.basisFun ℂ (Fin n)) (affineParam k) z =
      (c / (Real.pi * r) : ℂ) •
        (1 - Matrix.vecMulVec z fun j ↦ conj (z j) / (r : ℂ)) := by
    ext i j
    rw [metricMatrix_affineParam_apply hg h, fubiniStudyHermitian_affineVector_insertZeroL_single,
      ← hr, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    field_simp
  have hdot : (fun j ↦ conj (z j) / (r : ℂ)) ⬝ᵥ z = (r - 1) / r := by
    have hz : ((r - 1 : ℝ) : ℂ) = ∑ l, conj (z l) * z l := by
      rw [hr, add_sub_cancel_left]
      push_cast
      exact Finset.sum_congr rfl fun l _ ↦ (conj_mul' (z l)).symm
    rw [← ofReal_one, ← ofReal_sub, hz, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 : 1 - ((r : ℂ) - 1) / r = 1 / r := by
    field_simp
    ring
  rw [hM, Matrix.det_smul, det_one_sub_vecMulVec, hdot, Fintype.card_fin, h1]
  push_cast
  rw [div_pow, div_pow, mul_pow, pow_succ]
  field_simp

/-- **The Ricci form of the Fubini–Study metric.** If the fundamental form of a metric `g` on `CPⁿ`
is a positive multiple `c ω_FS` of the Fubini–Study form, normalized to have area `1` on a
projective line, then the Ricci form of `g` is `2π (n + 1) ω_FS`, whatever `c` is. -/
theorem ricciForm_of_fundamentalForm_eq_smul (hc : 0 < c)
    (h : g.fundamentalForm hg = c • fubiniStudyForm n) :
    g.ricciForm hg = (2 * Real.pi * (n + 1)) • fubiniStudyForm n := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  obtain ⟨k, z, rfl⟩ : ∃ k z, affineParam k z = x := ⟨_, _, affineParam_chartAt x⟩
  have hbij := bijective_mfderiv_affineParam k z
  let L : (Fin n → ℂ) → ℝ := fun y ↦ Real.log (‖affineVector k y‖ ^ 2)
  -- `log det H = n log (c / π) - (n + 1) log r`.
  have hlog : g.logDet (Pi.basisFun ℂ (Fin n)) (affineParam k) =
      (fun _ ↦ Real.log ((c / Real.pi) ^ n)) + (-(n + 1 : ℝ)) • L := by
    funext y
    have hy : ‖affineVector k y‖ ^ 2 ≠ 0 := by simpa using affineVector_ne_zero k y
    rw [g.logDet_def, det_metricMatrix_affineParam hg h, ofReal_re,
      Real.log_div (pow_pos (div_pos hc Real.pi_pos) n).ne' (pow_ne_zero _ hy),
      Real.log_pow _ (n + 1)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L]
    push_cast
    ring
  have hL : ContDiffAt ℝ 2 L z := contDiffAt_log_norm_sq_affineVector k z
  have hdet (a b : Fin n → ℂ) :
      ddbarForm (Fin n → ℂ) (g.logDet (Pi.basisFun ℂ (Fin n)) (affineParam k)) z ![a, b] =
        -(n + 1 : ℝ) * ddbarForm (Fin n → ℂ) L z ![a, b] := by
    have hsm : ContDiffAt ℝ 2 (-(n + 1 : ℝ) • L) z := contDiffAt_const.smul hL
    rw [hlog, ddbarForm_add contMDiffAt_const hsm.contMDiffAt, ddbarForm_const, ddbarForm_smul,
      Pi.zero_apply, zero_add]
    rfl
  obtain ⟨v, rfl⟩ := hbij.surjective v
  obtain ⟨w, rfl⟩ := hbij.surjective w
  rw [SmoothForm.eval₂_smul, SmoothBundleForm.eval₂_apply]
  refine (Bundle.ContMDiffRiemannianMetric.ricciForm_apply_mfderiv hg (Pi.basisFun ℂ (Fin n))
    (contMDiff_affineParam_complex k z) hbij.injective v w).trans ?_
  refine (congrArg Neg.neg ((hdet v w).trans (congrArg (-(n + 1 : ℝ) * ·)
    (ddbarForm_log_norm_sq_affineVector k z v w)))).trans ?_
  simp only [smul_eq_mul]
  ring

/-- **The Fubini–Study metric is Kähler–Einstein.** Let `g` be the metric on `CPⁿ` with fundamental
form `ω = 2π ω_FS`, which is `i∂∂bar log (1 + |z|²)` in an affine chart. Then
`Ric(ω) = (n + 1) ω`. In particular `Ric(ω) = 2 ω` on the projective line. -/
theorem ricciForm_eq_smul_fundamentalForm
    (h : g.fundamentalForm hg = (2 * Real.pi) • fubiniStudyForm n) :
    g.ricciForm hg = (n + 1 : ℝ) • g.fundamentalForm hg := by
  rw [ricciForm_of_fundamentalForm_eq_smul hg Real.two_pi_pos h, h, smul_smul]
  congr 1
  ring

/-- **The Ricci form of the round metrics on the projective line.** Let `ω = 2π ω_FS`, which is
`i∂∂bar log (1 + |z|²)` in an affine chart of `CP¹`. For every `c > 0`, the metric with fundamental
form `c ω` has `Ric(c ω) = 2 ω`. -/
theorem ricciForm_projectiveLine
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin 1 → ℂ) ∞ (Fin 1 → ℂ)
      (fun x : ComplexProjectiveSpace 1 ↦ TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)}
    (hg : ∀ x (v w : Fin 1 → ℂ), g.inner x (I • v) (I • w) = g.inner x v w) (hc : 0 < c)
    (h : g.fundamentalForm hg = c • (2 * Real.pi) • fubiniStudyForm 1) :
    g.ricciForm hg = (2 : ℝ) • (2 * Real.pi) • fubiniStudyForm 1 := by
  rw [smul_smul] at h
  rw [ricciForm_of_fundamentalForm_eq_smul hg (mul_pos hc Real.two_pi_pos) h, smul_smul]
  congr 1
  push_cast
  ring

end TauCeti.ComplexProjectiveSpace
