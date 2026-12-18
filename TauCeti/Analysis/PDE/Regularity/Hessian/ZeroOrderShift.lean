/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.SeparatedVariables
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.LpNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.InnerProductSpace.Euclidean.HyperplaneReflection
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# The `W^{2,p}` estimate with a zero-order shift, for VMO coefficients

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation. This file proves the `W^{2,p}` estimate with a zero-order shift, on the whole space
and on a half-space.

* **The whole space.** For `1 < p < ∞` there is `λ₀ > 0` such that for every `μ ≥ λ₀` every
  `u ∈ W^{2,p}(ℝ^{n+1})` satisfies

  `μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u‖_{Lᵖ}`,

  with `C` depending only on `n`, `p`, `λ` and `Λ`, and `λ₀` depending on `a` through the radius
  below which its mean oscillation is small
(`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`).
  The estimate without the shift,
  `TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`, keeps `‖u‖` on the
  right side; here it is absorbed, so the shifted operator is injective on `W^{2,p}(ℝ^{n+1})` for
  `μ ≥ λ₀` (`TauCeti.PDE.exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO`). This
  is the a priori estimate of Krylov's whole-space theorem.
* **A half-space.** For `1 < p < ∞` the same estimate holds, with norms on `H`, for every
  `u ∈ W^{2,p}(H)` vanishing on the boundary of a half-space `H = {x | c₀ < ⟪x, ν⟫}`, with `λ₀`
  independent of `H`
(`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`),
  and the shifted operator is injective there
  (`TauCeti.PDE.exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO_of_inner_lt`).
  The estimate without the shift is
  `TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt`, whose range `1 < p` this
  inherits. Odd reflection reduces the half-space case to the whole space for the Laplacian, but
  for variable coefficients it changes the sign of the mixed entries `a₁ⱼ` below the hyperplane,
  so the reflected coefficient need not have vanishing mean oscillation. So the argument is
  repeated on the half-space.

The threshold `λ₀` depends on `a` only through `λ`, `Λ` and its VMO modulus `η_a`: there are `K`
and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, such that `λ₀ = K r₀⁻²` serves for every
radius `r₀ > 0` with `η_a(16 r₀) ≤ δ`. This is stated for operators whose coefficients are
only locally integrable, uniformly elliptic and of small VMO modulus at the one scale `16 r₀`, on
the whole space
(in the `TauCeti.PDE` namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`) and on
a half-space
(`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt`); the
statements for coefficients of vanishing mean oscillation follow by choosing such a radius.

On the whole space, bounded lower-order terms raise the threshold and double the constant, which
stays independent of `B` and `G`: with measurable `b`, `c` and `r₀ ‖b‖_∞ ≤ B`, `r₀² ‖c‖_∞ ≤ G`,
the estimate holds with constant `2 C` for `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u - μ u` and every
`μ ≥ K r₀⁻²`, where `K` depends moreover on `B` and `G` (in the `TauCeti.PDE` namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le`).
Above the threshold, `C ‖b‖_∞ ≤ √μ / 4` and `C ‖c‖_∞ ≤ μ / 4`, so the terms `‖b‖_∞ ‖∇u‖` and
`‖c‖_∞ ‖u‖` are absorbed by the left side.

Solvability of the shifted equation is not treated here.

## The argument

The estimate for the zero-order term is Agmon's device of an extra variable.

* **The extra variable.** On `ℝ^{n+2} = ℝ × ℝ^{n+1}`, `y = (t, x)`, the coefficient
  `ã(y) = diag(1, a(x))` is uniformly elliptic with constants `min λ 1` and `max Λ 1`, and has
  VMO modulus at most `2ⁿ⁺⁴` times that of `a` (`TauCeti.vmoModulus_comp_snd_consEquivL_symm_le`,
  `LipschitzWith.vmoModulus_comp_le`), so the estimate without shift holds for it with the same
  radius `r₀`, on the whole space and on every half-space.
* **Agmon's inequality.** Let `μ = k²`, let `φ` be `C²` with compact support on `ℝ^{n+1}`, let
  `g = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ`, and let `η(t) = ζ(t) cos(k t + θ)` for a fixed bump function `ζ`.
  Then `v(t, x) = φ(x) η(t)` solves `∑ᵢⱼ ãᵢⱼ ∂ᵢ∂ⱼv = g(x) η(t) + φ(x) (η'' + k² η)(t)`, and
  `η'' + k² η = ζ'' cos - 2 k ζ' sin` involves no factor `k²`. The estimate for `v`, whose
  `Lᵖ` norms factor (`EuclideanSpace.lpNorm_smul_comp_consEquivL_symm`), and the lower bound
  `‖D²v‖ ≥ ‖∂ₜ²v‖ = ‖φ‖ ‖η''‖` give `k² ‖η‖ ‖φ‖ ≤ C (‖ζ‖ ‖g‖ + (1 + k + r₀⁻²) ‖φ‖)` up to
  constants depending on `ζ`. On a half-space `H`, `v` is restricted to the half-space
  `{y | x ∈ H}` of `ℝ^{n+2}`, whose normal is `(0, ν)`. When `φ` is odd with respect to the
  reflection `ρ` in `∂H`, `v` is odd with respect to the reflection in the new boundary, so it
  vanishes there (`TauCeti.W1p.restrictL_mem_w1p0Submodule_of_odd`) and the half-space estimate
  applies to it.
* **Two phases.** Since `|cos| + |sin| ≥ 1`, the phases `θ = 0` and `θ = -π/2` together carry the
  norm of `ζ`; summing the two inequalities, the terms with `‖φ‖` on the right are absorbed for
  `μ ≥ λ₀`, and `μ ‖φ‖ ≤ 4 C ‖g‖`. Rescaling the extra variable by `r₀` makes `λ₀ = K r₀⁻²`
  with `K` independent of `r₀`.
* **Density.** Both sides are continuous on `W^{2,p}(ℝ^{n+1})`, in which the test functions are
  dense, so the bound holds for every `u`. On a half-space, `T w = (w - w ∘ ρ)|_H`
  (`TauCeti.Wkp.restrictSubCompHyperplaneReflectionL`) is continuous from `W^{2,p}(ℝ^{n+1})` to
  `W^{2,p}(H)` and maps test functions to odd smooth functions, so the bound holds for every
  `T w`. Every `u ∈ W^{2,p}(H)` vanishing on `∂H` is `T (w / 2)` for its odd reflection `w`
  (`TauCeti.Wkp.exists_restrictSubCompHyperplaneReflectionL_eq`).
* **Higher derivatives.** The estimate without shift for `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f + μ u` bounds `‖D²u‖`
  once `μ ≥ r₀⁻²`, and the interpolation inequality with step `1 / √μ` bounds `√μ ‖∇u‖`; on a
  half-space this is `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6 and its use of Agmon's idea.
* S. Agmon, *On the eigenfunctions and on the eigenvalues of general elliptic boundary value
  problems*, Comm. Pure Appl. Math. **15** (1962), 119–147 (the extra variable).
-/
public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open EuclideanSpace Matrix

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The coefficient `diag(1, a)` on `ℝ × ℝ^m` -/

section Coefficient

variable {m : ℕ}

/-- The block matrix `diag(1, A)`, with the new coordinate first. -/
private def consOneMatrix (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (A i))

@[simp] private theorem consOneMatrix_zero_zero (A : Matrix (Fin m) (Fin m) ℝ) :
    consOneMatrix A 0 0 = 1 := by simp [consOneMatrix]

@[simp] private theorem consOneMatrix_zero_succ (A : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    consOneMatrix A 0 j.succ = 0 := by simp [consOneMatrix]

@[simp] private theorem consOneMatrix_succ_zero (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    consOneMatrix A i.succ 0 = 0 := by simp [consOneMatrix]

@[simp] private theorem consOneMatrix_succ_succ (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    consOneMatrix A i.succ j.succ = A i j := by simp [consOneMatrix]

/-- The operator `(t, x) ↦ (t, M x)` on `ℝ^{m+1} = ℝ × ℝ^m`. -/
private def consOneCLM (M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (consEquivL ℝ m : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
    ((ContinuousLinearMap.id ℝ ℝ).prodMap M) ∘L
      ((consEquivL ℝ m).symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m))

private theorem consOneCLM_consEquivL (M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    consOneCLM M (consEquivL ℝ m (t, x)) = consEquivL ℝ m (t, M x) := by
  simp [consOneCLM]

private theorem toEuclideanCLM_consOneMatrix (A : Matrix (Fin m) (Fin m) ℝ) :
    toEuclideanCLM (𝕜 := ℝ) (consOneMatrix A) = consOneCLM (toEuclideanCLM (𝕜 := ℝ) A) := by
  ext y : 1
  obtain ⟨⟨t, x⟩, rfl⟩ := (consEquivL ℝ m).surjective y
  rw [consOneCLM_consEquivL]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ]

private theorem lipschitzWith_consOneCLM :
    LipschitzWith 1 (consOneCLM (m := m)) := by
  refine LipschitzWith.of_dist_le_mul fun M N => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  obtain ⟨⟨t, x⟩, rfl⟩ := (consEquivL ℝ m).surjective y
  rw [sub_apply, consOneCLM_consEquivL, consOneCLM_consEquivL, ← dist_eq_norm]
  have h1 := dist_consEquivL_sq (t, M x) (t, N x)
  have h2 := norm_consEquivL_sq (t, x)
  rw [dist_self, zero_pow two_ne_zero, zero_add] at h1
  have h3 : ‖M x - N x‖ ≤ ‖M - N‖ * ‖x‖ := by
    rw [← sub_apply]; exact ContinuousLinearMap.le_opNorm _ _
  have h4 : ‖x‖ ≤ ‖consEquivL ℝ m (t, x)‖ :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ‖t‖]) (norm_nonneg _)
  calc dist (consEquivL ℝ m (t, M x)) (consEquivL ℝ m (t, N x)) = ‖M x - N x‖ := by
        rw [← dist_eq_norm, ← sq_eq_sq₀ dist_nonneg dist_nonneg, h1]
    _ ≤ ‖M - N‖ * ‖consEquivL ℝ m (t, x)‖ := h3.trans (by gcongr)

private theorem consOneCLM_mem_ellipticCLMSet {lam Lam : ℝ}
    {M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hM : M ∈ ellipticCLMSet lam Lam) :
    consOneCLM M ∈ ellipticCLMSet (min lam 1) (max Lam 1) := by
  obtain ⟨hlow, hup⟩ := mem_ellipticCLMSet_iff.1 hM
  refine mem_ellipticCLMSet_iff.2 ⟨fun ξ => ?_, fun η ξ => ?_⟩
  · obtain ⟨⟨t, x⟩, rfl⟩ := (consEquivL ℝ m).surjective ξ
    rw [consOneCLM_consEquivL, inner_consEquivL, norm_consEquivL_sq, real_inner_self_eq_norm_sq]
    have h := hlow x
    have h1 : min lam 1 ≤ lam := min_le_left _ _
    have h2 : min lam 1 ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg ‖t‖, sq_nonneg ‖x‖]
  · obtain ⟨⟨t, x⟩, rfl⟩ := (consEquivL ℝ m).surjective ξ
    obtain ⟨⟨s, z⟩, rfl⟩ := (consEquivL ℝ m).surjective η
    rw [consOneCLM_consEquivL, inner_consEquivL]
    have hzx := hup z x
    -- Cauchy–Schwarz in `ℝ²` for the vectors `(‖s‖, ‖z‖)` and `(‖t‖, ‖x‖)`.
    have hcs : ‖s‖ * ‖t‖ + ‖z‖ * ‖x‖ ≤ ‖consEquivL ℝ m (s, z)‖ * ‖consEquivL ℝ m (t, x)‖ := by
      have h1 := norm_consEquivL_sq (s, z)
      have h2 := norm_consEquivL_sq (t, x)
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, h1, h2]
      nlinarith [sq_nonneg (‖s‖ * ‖x‖ - ‖z‖ * ‖t‖)]
    calc |⟪s, t⟫_ℝ + ⟪z, M x⟫_ℝ| ≤ ‖s‖ * ‖t‖ + Lam * ‖z‖ * ‖x‖ :=
          (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm s t) hzx)
      _ ≤ max Lam 1 * (‖s‖ * ‖t‖ + ‖z‖ * ‖x‖) := by
          have h1 : Lam ≤ max Lam 1 := le_max_left _ _
          have h2 : 1 ≤ max Lam 1 := le_max_right _ _
          nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg t),
            mul_nonneg (norm_nonneg z) (norm_nonneg x)]
      _ ≤ max Lam 1 * ‖consEquivL ℝ m (s, z)‖ * ‖consEquivL ℝ m (t, x)‖ := by
          rw [mul_assoc]; gcongr

/-- The coefficient field `diag(1, a(x))` on `ℝ^{m+1} = ℝ × ℝ^m`, constant in the new variable. -/
private def extCoeff (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  consOneMatrix (a ((consEquivL ℝ m).symm y).2)

private theorem uniformlyEllipticOn_extCoeff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    UniformlyEllipticOn univ (extCoeff a) (min lam 1) (max Lam 1) := by
  refine uniformlyEllipticOn_of_forall_toEuclideanCLM_mem (lt_min hell.pos one_pos)
    ((min_le_left _ _).trans (hell.le.trans (le_max_left _ _))) fun y _ => ?_
  rw [extCoeff, toEuclideanCLM_consOneMatrix]
  exact consOneCLM_mem_ellipticCLMSet ((toEuclideanCLM_mem_ellipticCLMSet_iff _).2
    ((uniformlyEllipticOn_iff.1 hell).2.2 (mem_univ _)))

/-- The operators of `diag(1, a(x))` are a.e. strongly measurable when those of `a` are. -/
private theorem aestronglyMeasurable_toEuclideanCLM_extCoeff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (ha : AEStronglyMeasurable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) :
    AEStronglyMeasurable (fun y => toEuclideanCLM (𝕜 := ℝ) (extCoeff a y)) volume := by
  refine (lipschitzWith_consOneCLM.continuous.comp_aestronglyMeasurable
    ha.comp_snd_consEquivL_symm).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [extCoeff, toEuclideanCLM_consOneMatrix]

/-- The VMO modulus of `diag(1, a)` on `ℝ^{m+1}` is at most `2^{m+3}` times that of `a` on
`ℝ^m`, at every radius. -/
private theorem vmoModulus_extCoeff_le {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (ha : LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) (r : ℝ) :
    vmoModulus (fun y => toEuclideanCLM (𝕜 := ℝ) (extCoeff a y)) volume r ≤
      2 ^ (m + 3) * vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r := by
  have h := lipschitzWith_consOneCLM.vmoModulus_comp_le
    ha.aestronglyMeasurable.comp_snd_consEquivL_symm r
  have hfun : (consOneCLM ∘ fun y => toEuclideanCLM (𝕜 := ℝ) (a ((consEquivL ℝ m).symm y).2)) =
      fun y => toEuclideanCLM (𝕜 := ℝ) (extCoeff a y) := by
    ext1 y
    simp only [Function.comp_apply, extCoeff, toEuclideanCLM_consOneMatrix]
  rw [hfun, ENNReal.coe_one, mul_one] at h
  calc _ ≤ 2 * vmoModulus (fun y => toEuclideanCLM (𝕜 := ℝ) (a ((consEquivL ℝ m).symm y).2))
        volume r := h
    _ ≤ 2 * (2 ^ (m + 2) * vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r) := by
        gcongr
        exact vmoModulus_comp_snd_consEquivL_symm_le ha r
    _ = _ := by ring

/-- If the VMO modulus of `a` at a radius `r` is at most `δ / 2^{m+3}`, then that of
`diag(1, a)` is at most `δ`. -/
private theorem vmoModulus_extCoeff_le_ofReal
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (ha : LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {r δ : ℝ}
    (hη : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r ≤
      ENNReal.ofReal (δ / 2 ^ (m + 3))) :
    vmoModulus (fun y => toEuclideanCLM (𝕜 := ℝ) (extCoeff a y)) volume r ≤ ENNReal.ofReal δ := by
  refine (vmoModulus_extCoeff_le ha r).trans ((mul_le_mul_right hη _).trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.mul_div_cancel (by positivity) (by finiteness)]

/-- The operators of `diag(1, a(x))` are locally integrable when `a` is uniformly elliptic and
its operators are locally integrable. -/
private theorem locallyIntegrable_toEuclideanCLM_extCoeff
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam)
    (ha : LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) :
    LocallyIntegrable (fun y => toEuclideanCLM (𝕜 := ℝ) (extCoeff a y)) volume :=
  (uniformlyEllipticOn_extCoeff hell).locallyIntegrable_toEuclideanCLM
    (aestronglyMeasurable_toEuclideanCLM_iff.1
      (aestronglyMeasurable_toEuclideanCLM_extCoeff ha.aestronglyMeasurable))

end Coefficient

/-! ### The extra variable -/

section Tensor

variable {m : ℕ}

/-- The projection `(t, x) ↦ x` of `ℝ^{m+1} = ℝ × ℝ^m` onto the old variables. -/
private abbrev consSndCLM (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.snd ℝ ℝ _ ∘L (consEquivL ℝ m).symm.toContinuousLinearMap

/-- The projection `(t, x) ↦ t` of `ℝ^{m+1} = ℝ × ℝ^m` onto the new variable. -/
private abbrev consFstCLM (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _ ∘L (consEquivL ℝ m).symm.toContinuousLinearMap

/-- The tensor product `y ↦ φ(x) η(t)`, `y = (t, x)`, of two `C²` functions is `C²`. -/
private theorem contDiff_tensor {φ : EuclideanSpace ℝ (Fin m) → ℝ} {η : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 2 η) :
    ContDiff ℝ 2 fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1 :=
  (hφ.comp (consSndCLM m).contDiff).mul (hη.comp (consFstCLM m).contDiff)

/-- The second derivative of `y ↦ φ(x) η(t)`, `y = (t, x)`, in the new direction is
`φ(x) η''(t)`. -/
private theorem fderiv_fderiv_tensor_single_zero {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {η : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 2 η) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      φ ((consEquivL ℝ m).symm y).2 * iteratedDeriv 2 η ((consEquivL ℝ m).symm y).1 := by
  have h := fderiv_fderiv_mul_comp_apply (φ := φ) (η := η) (consSndCLM m) (consFstCLM m) (y := y)
    hφ.contDiffAt hη.contDiffAt (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  simpa using h

/-- The second derivatives of `y ↦ φ(x) η(t)`, `y = (t, x)`, in the old directions are
`η(t) ∂ᵢ∂ⱼφ(x)`. -/
private theorem fderiv_fderiv_tensor_single_succ {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {η : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 2 η) (y : EuclideanSpace ℝ (Fin (m + 1)))
    (i j : Fin m) :
    fderiv ℝ (fderiv ℝ fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1) y
        (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1) =
      η ((consEquivL ℝ m).symm y).1 * fderiv ℝ (fderiv ℝ φ) ((consEquivL ℝ m).symm y).2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h := fderiv_fderiv_mul_comp_apply (φ := φ) (η := η) (consSndCLM m) (consFstCLM m) (y := y)
    hφ.contDiffAt hη.contDiffAt (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1)
  simpa using h

/-- The principal part of `diag(1, a)` applied to `y ↦ φ(x) η(t)` is `(aⁱʲ ∂ᵢ∂ⱼφ)(x) η(t) +
φ(x) η''(t)`. -/
private theorem sum_extCoeff_mul_fderiv_fderiv_tensor
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {η : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 2 η) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ i, ∑ j, extCoeff a y i j *
        fderiv ℝ (fderiv ℝ fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1)
          y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      (∑ i, ∑ j, a ((consEquivL ℝ m).symm y).2 i j *
          fderiv ℝ (fderiv ℝ φ) ((consEquivL ℝ m).symm y).2 (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1)) * η ((consEquivL ℝ m).symm y).1 +
        φ ((consEquivL ℝ m).symm y).2 * iteratedDeriv 2 η ((consEquivL ℝ m).symm y).1 := by
  simp only [Fin.sum_univ_succ, extCoeff, consOneMatrix_zero_zero, consOneMatrix_zero_succ,
    consOneMatrix_succ_zero, consOneMatrix_succ_succ, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, one_mul, fderiv_fderiv_tensor_single_zero hφ hη,
    fderiv_fderiv_tensor_single_succ hφ hη, Finset.sum_mul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The tensor product `y ↦ φ(x) η(t)`, `y = (t, x)`, of two `C²` functions with compact support
is a `W^{2,p}` function on `ℝ^{m+1}` whose weak Hessian is its classical one. -/
private theorem exists_wkp_tensor {φ : EuclideanSpace ℝ (Fin m) → ℝ} {η : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) :
    ∃ V : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) ⊤ p 2,
      (Wkp.value 2 V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume]
        (fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1) ∧
      ∀ᵐ y, ∀ i j : Fin (m + 1),
        Wkp.iteratedGradient 1 V y (EuclideanSpace.single j 1) i =
          fderiv ℝ (fderiv ℝ fun y => φ ((consEquivL ℝ m).symm y).2 *
            η ((consEquivL ℝ m).symm y).1) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) := by
  set v := fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1
  have hv : ContDiff ℝ 2 v := contDiff_tensor hφ hη
  have hvc : HasCompactSupport v := hφc.smul_comp_consEquivL_symm hηc
  obtain ⟨V, hV, -⟩ := Wkp.exists_value_ae_eq_and_norm_le (p := p) (k := 2)
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))) hv fun i hi =>
      (hv.continuous_iteratedFDeriv (by exact_mod_cast hi)).memLp_of_hasCompactSupport
        (hvc.iteratedFDeriv i)
  have hV' : (Wkp.value 2 V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict
      ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
        Set (EuclideanSpace ℝ (Fin (m + 1))))] v :=
    hV.filter_mono (Measure.ae_restrict_coe_opens_top _).le
  exact ⟨V, hV, (Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn V hv.contDiffOn
    hV').filter_mono Measure.ae_le_ae_restrict_coe_opens_top⟩

/-! ### Agmon's inequality -/

/-- The Calderón–Zygmund estimate `‖D²V‖ ≤ C (‖∑ᵢⱼ ãᵢⱼ ∂ᵢ∂ⱼV‖ + r₀⁻² ‖V‖)` on
`W^{2,p}(ℝ^{m+1})` for the coefficient `ã = diag(1, a)`, the hypothesis of Agmon's argument. -/
private def ExtCoeffEstimate (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) (C r₀ : ℝ) : Prop :=
  ∀ (V : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) ⊤ p 2)
    (F : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))))),
    (∀ᵐ y, ∑ i, ∑ j, extCoeff a y i j * ⟪Wkp.iteratedGradient 1 V y
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = F y) →
    ‖Wkp.iteratedGradient 1 V‖ ≤ C * (‖F‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 V‖)

omit [Fact (1 ≤ p)] in
/-- The second derivative of a `C²` function with compact support on `ℝ` is in every `Lᵖ`. -/
private theorem memLp_iteratedDeriv_two {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) : MemLp (iteratedDeriv 2 η) p volume :=
  hη.memLp_iteratedFDeriv_apply_of_hasCompactSupport le_rfl hηc fun _ => 1

omit [Fact (1 ≤ p)] in
/-- Multiplying by `cos (k t + θ)` keeps a function in `Lᵖ` and does not increase its `Lᵖ`
norm. -/
private theorem memLp_mul_cos_and_lpNorm_le {f : ℝ → ℝ} (hf : MemLp f p volume) (k θ : ℝ) :
    MemLp (fun t => f t * Real.cos (k * t + θ)) p volume ∧
      lpNorm (fun t => f t * Real.cos (k * t + θ)) p volume ≤ lpNorm f p volume := by
  simpa only [smul_eq_mul, mul_comm (Real.cos _), one_mul] using
    memLp_smul_and_lpNorm_smul_le_of_ae_le (c := 1) hf
      ((by fun_prop : Continuous fun t => Real.cos (k * t + θ)).aestronglyMeasurable)
      (.of_forall fun t => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))

omit [Fact (1 ≤ p)] in
/-- On the cylinder `S' = {y | x ∈ S}`, `y = (t, x)`, a function `g(x) h(t)` of separated
variables with `g ∈ Lᵖ(S)` and `h ∈ Lᵖ(ℝ)` is in `Lᵖ(S')`, with norm `‖h‖ ‖g‖_{Lᵖ(S)}`. -/
private theorem memLp_and_lpNorm_mul_comp_consEquivL_symm
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : MeasurableSet S)
    {S' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hS' : (S' : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      (fun y => ((consEquivL ℝ m).symm y).2) ⁻¹' S)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {h : ℝ → ℝ} (hg : MemLp g p (volume.restrict S))
    (hh : MemLp h p volume) :
    MemLp (fun y => g ((consEquivL ℝ m).symm y).2 * h ((consEquivL ℝ m).symm y).1) p
        (volume.restrict S') ∧
      lpNorm (fun y => g ((consEquivL ℝ m).symm y).2 * h ((consEquivL ℝ m).symm y).1) p
        (volume.restrict S') = lpNorm h p volume * lpNorm g p (volume.restrict S) := by
  rw [hS']
  exact ⟨hg.smul_comp_consEquivL_symm_restrict_preimage hS hh,
    lpNorm_smul_comp_consEquivL_symm_restrict_preimage hS hg.aestronglyMeasurable
      hh.aestronglyMeasurable⟩

/-- On the cylinder `S' = {y | x ∈ S}`, `y = (t, x)`, the weak Hessian of `V ∈ W^{2,p}(S')` with
value `φ(x) η(t)`, for `C²` functions `φ` and `η` with compact support, has `Lᵖ(S')` norm at least
`‖η''‖ ‖φ‖_{Lᵖ(S)}`, the norm of `∂ₜ²V = φ(x) η''(t)`. -/
private theorem lpNorm_iteratedDeriv_two_mul_lpNorm_le_norm_iteratedGradient
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : MeasurableSet S)
    {S' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hS' : (S' : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      (fun y => ((consEquivL ℝ m).symm y).2) ⁻¹' S)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (V : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) S' p 2)
    (hV : (Wkp.value 2 V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict S']
      fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1) :
    lpNorm (iteratedDeriv 2 η) p volume * lpNorm φ p (volume.restrict S) ≤
      ‖Wkp.iteratedGradient 1 V‖ := by
  have hae : ∀ᵐ y ∂volume.restrict S',
      ‖φ ((consEquivL ℝ m).symm y).2 * iteratedDeriv 2 η ((consEquivL ℝ m).symm y).1‖ ≤
        1 * ‖Wkp.iteratedGradient 1 V y‖ := by
    filter_upwards [Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn V
      (contDiff_tensor hφ hη).contDiffOn hV] with y hHy
    rw [← fderiv_fderiv_tensor_single_zero hφ hη, ← hHy, one_mul]
    refine (PiLp.norm_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    simp
  have hφp : MemLp φ p (volume.restrict S) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict S
  have hη2p : MemLp (iteratedDeriv 2 η) p volume := memLp_iteratedDeriv_two hη hηc
  obtain ⟨h3, h3n⟩ := memLp_and_lpNorm_mul_comp_consEquivL_symm hS hS' hφp hη2p
  have h := lpNorm_le_mul_lpNorm_of_ae_le_mul h3.aestronglyMeasurable
    (Lp.memLp (Wkp.iteratedGradient 1 V)) hae
  rw [one_mul, ← Lp.norm_eq_lpNorm_of_ae_eq .rfl] at h
  exact h3n.symm.le.trans h

/-- **Agmon's inequality for a tensor product.** Let `S ⊆ ℝ^m` be measurable and let `S'` be the
open set `{y | x ∈ S}` of `ℝ^{m+1}`, `y = (t, x)`. Let `φ` and `η` be `C²` with compact support,
`g = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ` on `S`, and let `V ∈ W^{2,p}(S')` have value `y ↦ φ(x) η(t)`. If the
Calderón–Zygmund estimate `‖D²V‖ ≤ C (‖∑ᵢⱼ ãᵢⱼ ∂ᵢ∂ⱼV‖ + r₀⁻² ‖V‖)` holds on `S'` for the
coefficient `ã = diag(1, a)`, then
`‖η''‖ ‖φ‖ ≤ C (‖η‖ ‖g‖ + ‖η'' + μ η‖ ‖φ‖ + r₀⁻² ‖η‖ ‖φ‖)`, the norms of `φ` and `g` being taken
on `S`. -/
private theorem lpNorm_iteratedDeriv_two_mul_lpNorm_le {C r₀ μ : ℝ} (hC : 0 ≤ C)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : MeasurableSet S)
    {S' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hS' : (S' : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      (fun y => ((consEquivL ℝ m).symm y).2) ⁻¹' S)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : MemLp g p (volume.restrict S))
    (hgeq : ∀ x ∈ S, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x)
    (V : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) S' p 2)
    (hV : (Wkp.value 2 V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict S']
      fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1)
    (hest : ∀ F : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict S'),
      (∀ᵐ y ∂volume.restrict S', ∑ i, ∑ j, extCoeff a y i j * ⟪Wkp.iteratedGradient 1 V y
        (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = F y) →
      ‖Wkp.iteratedGradient 1 V‖ ≤ C * (‖F‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 V‖)) :
    lpNorm (iteratedDeriv 2 η) p volume * lpNorm φ p (volume.restrict S) ≤
      C * (lpNorm η p volume * lpNorm g p (volume.restrict S) +
        lpNorm (fun t => iteratedDeriv 2 η t + μ * η t) p volume *
          lpNorm φ p (volume.restrict S) +
          (r₀ ^ 2)⁻¹ * (lpNorm η p volume * lpNorm φ p (volume.restrict S))) := by
  set ρ := fun t => iteratedDeriv 2 η t + μ * η t
  have hS'm : MeasurableSet (S' : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
    S'.isOpen.measurableSet
  have hH := Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn V
    (contDiff_tensor hφ hη).contDiffOn hV
  have hφp : MemLp φ p (volume.restrict S) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict S
  have hηp : MemLp η p volume := hη.continuous.memLp_of_hasCompactSupport hηc
  have hη2p : MemLp (iteratedDeriv 2 η) p volume := memLp_iteratedDeriv_two hη hηc
  have hρp : MemLp ρ p volume := hη2p.add (hηp.const_mul μ)
  -- Norms of functions of separated variables on `S'` factor.
  obtain ⟨h1, h1n⟩ := memLp_and_lpNorm_mul_comp_consEquivL_symm hS hS' hg hηp
  obtain ⟨h2, h2n⟩ := memLp_and_lpNorm_mul_comp_consEquivL_symm hS hS' hφp hρp
  obtain ⟨-, hVn⟩ := memLp_and_lpNorm_mul_comp_consEquivL_symm hS hS' hφp hηp
  have hF := h1.add h2
  have heq : ∀ᵐ y ∂volume.restrict S', ∑ i, ∑ j, extCoeff a y i j * ⟪Wkp.iteratedGradient 1 V y
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = hF.toLp _ y := by
    filter_upwards [hF.coeFn_toLp, hH, ae_restrict_mem hS'm] with y hy hHy hyS
    rw [hS'] at hyS
    simp only [hy, EuclideanSpace.inner_single_right, one_mul, conj_trivial, hHy]
    rw [sum_extCoeff_mul_fderiv_fderiv_tensor a hφ hη y]
    simp only [Pi.add_apply, hgeq _ hyS]
    ring
  have hFn : ‖hF.toLp _‖ ≤ lpNorm η p volume * lpNorm g p (volume.restrict S) +
      lpNorm ρ p volume * lpNorm φ p (volume.restrict S) := by
    rw [Lp.norm_toLp, ← lpNorm, ← h1n, ← h2n]
    exact lpNorm_add_le h1 Fact.out
  calc _ ≤ ‖Wkp.iteratedGradient 1 V‖ :=
        lpNorm_iteratedDeriv_two_mul_lpNorm_le_norm_iteratedGradient hS hS' hφ hφc hη hηc V hV
    _ ≤ _ := hest _ heq
    _ ≤ _ := by rw [Lp.norm_eq_lpNorm_of_ae_eq hV, hVn]; gcongr

/-! ### The oscillating cutoffs -/

/-- `t ↦ ζ(t) cos(k t + θ)` is `C²` when `ζ` is. -/
private theorem contDiff_mul_cos {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 2 ζ) (k θ : ℝ) :
    ContDiff ℝ 2 fun t => ζ t * Real.cos (k * t + θ) :=
  hζ.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).add contDiff_const))

/-- The remainder `η'' + k² η = ζ'' cos(k t + θ) - 2 k ζ' sin(k t + θ)` of
`η(t) = ζ(t) cos(k t + θ)` has `Lᵖ` norm at most `‖ζ''‖ + 2 |k| ‖ζ'‖`. -/
private theorem lpNorm_iteratedDeriv_two_mul_cos_add_le {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 2 ζ)
    (hζc : HasCompactSupport ζ) (k θ : ℝ) :
    lpNorm (fun t => iteratedDeriv 2 (fun t => ζ t * Real.cos (k * t + θ)) t +
        k ^ 2 * (ζ t * Real.cos (k * t + θ))) p volume ≤
      lpNorm (iteratedDeriv 2 ζ) p volume + 2 * |k| * lpNorm (deriv ζ) p volume := by
  have h1 : MemLp (deriv ζ) p volume :=
    (hζ.continuous_deriv one_le_two).memLp_of_hasCompactSupport hζc.deriv
  obtain ⟨hc, hcn⟩ := memLp_mul_cos_and_lpNorm_le (memLp_iteratedDeriv_two (p := p) hζ hζc) k θ
  have hsin : lpNorm (fun t => deriv ζ t * Real.sin (k * t + θ)) p volume ≤
      lpNorm (deriv ζ) p volume := by
    simpa only [smul_eq_mul, mul_comm (Real.sin _), one_mul] using
      (memLp_smul_and_lpNorm_smul_le_of_ae_le (c := 1) h1
        ((by fun_prop : Continuous fun t => Real.sin (k * t + θ)).aestronglyMeasurable)
        (.of_forall fun t => (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one _))).2
  simp_rw [iteratedDeriv_two_mul_cos hζ, sub_add_cancel]
  calc _ ≤ lpNorm (fun t => iteratedDeriv 2 ζ t * Real.cos (k * t + θ)) p volume +
        lpNorm (fun t => 2 * k * (deriv ζ t * Real.sin (k * t + θ))) p volume :=
        lpNorm_sub_le hc Fact.out
    _ ≤ _ := by
        gcongr
        · rw [show (fun t => 2 * k * (deriv ζ t * Real.sin (k * t + θ))) =
            (2 * k) • fun t => deriv ζ t * Real.sin (k * t + θ) by
              ext t; simp only [Pi.smul_apply, smul_eq_mul], lpNorm_const_smul]
          simp only [nnNorm_mul, Real.nnNorm_ofNat, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm,
            Real.norm_eq_abs]
          gcongr

/-- Since `|cos x| + |sin x| ≥ 1`, the two phases `θ = 0` and `θ = -π/2` of `ζ(t) cos(k t + θ)`
together carry the full `Lᵖ` norm of `ζ`. -/
private theorem lpNorm_le_lpNorm_mul_cos_add_lpNorm_mul_cos {ζ : ℝ → ℝ} (hζ : MemLp ζ p volume)
    (k : ℝ) :
    lpNorm ζ p volume ≤ lpNorm (fun t => ζ t * Real.cos (k * t + 0)) p volume +
      lpNorm (fun t => ζ t * Real.cos (k * t + -(Real.pi / 2))) p volume := by
  have hm (θ : ℝ) := (memLp_mul_cos_and_lpNorm_le hζ k θ).1
  have hsum := (hm 0).norm.add (hm (-(Real.pi / 2))).norm
  have h := lpNorm_le_mul_lpNorm_of_ae_le_mul (c := 1) hζ.aestronglyMeasurable hsum
    (.of_forall fun t => ?_)
  · rw [one_mul] at h
    refine h.trans ((lpNorm_add_le (hm 0).norm Fact.out).trans_eq ?_)
    rw [lpNorm_norm (hm 0).aestronglyMeasurable, lpNorm_norm (hm _).aestronglyMeasurable]
  · rw [one_mul, Pi.add_apply]
    refine le_trans ?_ (Real.le_norm_self _)
    rw [norm_mul, norm_mul, add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two, ← mul_add]
    refine le_mul_of_one_le_right (norm_nonneg _) ?_
    have hc := Real.abs_cos_le_one (k * t)
    have hs := Real.abs_sin_le_one (k * t)
    simp only [Real.norm_eq_abs]
    nlinarith [Real.cos_sq_add_sin_sq (k * t), sq_abs (Real.cos (k * t)),
      sq_abs (Real.sin (k * t)), abs_nonneg (Real.cos (k * t)), abs_nonneg (Real.sin (k * t))]

/-- Agmon's hypothesis, for `A = ‖φ‖` and `G = ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ‖`: the inequality
`‖η''‖ A ≤ C (‖η‖ G + ‖η'' + μ η‖ A + r₀⁻² ‖η‖ A)` for every `C²` function `η` with compact
support on `ℝ`. The Calderón–Zygmund estimate for `diag(1, a)` gives it, applied to
`y ↦ φ(x) η(t)` (`lpNorm_iteratedDeriv_two_mul_lpNorm_le`). -/
private def AgmonBound (p : ℝ≥0∞) (C r₀ μ A G : ℝ) : Prop :=
  ∀ ⦃η : ℝ → ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
    lpNorm (iteratedDeriv 2 η) p volume * A ≤
      C * (lpNorm η p volume * G + lpNorm (fun t => iteratedDeriv 2 η t + μ * η t) p volume * A +
        (r₀ ^ 2)⁻¹ * (lpNorm η p volume * A))

/-- Agmon's inequality for `η(t) = ζ(t) cos(k t + θ)` and the shift `μ = k²`: with
`R = ‖ζ''‖ + 2 |k| ‖ζ'‖`, `k² ‖η‖ A ≤ C (‖ζ‖ G + R A + r₀⁻² ‖ζ‖ A) + R A`. -/
private theorem sq_mul_lpNorm_mul_cos_mul_le {C r₀ k A G : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG : 0 ≤ G) (hag : AgmonBound p C r₀ (k ^ 2) A G)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) (θ : ℝ) :
    k ^ 2 * lpNorm (fun t => ζ t * Real.cos (k * t + θ)) p volume * A ≤
      C * (lpNorm ζ p volume * G +
        (lpNorm (iteratedDeriv 2 ζ) p volume + 2 * |k| * lpNorm (deriv ζ) p volume) * A +
          (r₀ ^ 2)⁻¹ * (lpNorm ζ p volume * A)) +
        (lpNorm (iteratedDeriv 2 ζ) p volume + 2 * |k| * lpNorm (deriv ζ) p volume) * A := by
  have hη := contDiff_mul_cos hζ k θ
  have hηc : HasCompactSupport fun t => ζ t * Real.cos (k * t + θ) := hζc.mul_right
  have hag := hag hη hηc
  have hρ := lpNorm_iteratedDeriv_two_mul_cos_add_le (p := p) hζ hζc k θ
  have hζp : MemLp ζ p volume := hζ.continuous.memLp_of_hasCompactSupport hζc
  have hN := (memLp_mul_cos_and_lpNorm_le hζp k θ).2
  have hη2 : MemLp (iteratedDeriv 2 fun t => ζ t * Real.cos (k * t + θ)) p volume :=
    memLp_iteratedDeriv_two hη hηc
  have hlow : k ^ 2 * lpNorm (fun t => ζ t * Real.cos (k * t + θ)) p volume ≤
      lpNorm (iteratedDeriv 2 fun t => ζ t * Real.cos (k * t + θ)) p volume +
        lpNorm (fun t => iteratedDeriv 2 (fun t => ζ t * Real.cos (k * t + θ)) t +
          k ^ 2 * (ζ t * Real.cos (k * t + θ))) p volume := by
    rw [← lpNorm_const_smul_of_nonneg (sq_nonneg k)]
    refine le_of_eq_of_le ?_ ((lpNorm_sub_le (g := iteratedDeriv 2
      fun t => ζ t * Real.cos (k * t + θ)) ?_ Fact.out).trans_eq (add_comm _ _))
    · congr 1
      ext t
      simp
    · exact hη2.add ((hη.continuous.memLp_of_hasCompactSupport hηc).const_mul _)
  calc _ ≤ (lpNorm (iteratedDeriv 2 fun t => ζ t * Real.cos (k * t + θ)) p volume +
        lpNorm (fun t => iteratedDeriv 2 (fun t => ζ t * Real.cos (k * t + θ)) t +
          k ^ 2 * (ζ t * Real.cos (k * t + θ))) p volume) * A := by gcongr
    _ ≤ _ := by
      rw [add_mul]
      refine add_le_add (hag.trans ?_) (by gcongr)
      gcongr

/-- **Agmon's argument.** There is `λ₀ > 0`, depending only on `p`, `C` and `r₀`, such that
Agmon's hypothesis `AgmonBound p C r₀ μ A G` with `A, G ≥ 0` and `μ ≥ λ₀` forces
`μ A ≤ 4 C G`. -/
private theorem exists_mul_le_of_agmonBound {C : ℝ} (hC : 0 ≤ C) (r₀ : ℝ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ, lam₀ ≤ μ → ∀ {A G : ℝ}, 0 ≤ A → 0 ≤ G →
      AgmonBound p C r₀ μ A G → μ * A ≤ 4 * C * G := by
  set ζ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hζ : ContDiff ℝ 2 ζ := ζ.contDiff
  have hζc : HasCompactSupport ζ := ζ.hasCompactSupport
  set Z := lpNorm ζ p volume
  set Z₁ := lpNorm (deriv ζ) p volume
  set Z₂ := lpNorm (iteratedDeriv 2 ζ) p volume
  have hZ : 0 < Z := ζ.lpNorm_pos (zero_lt_one.trans_le Fact.out).ne' volume
  set K₁ := (2 * (C + 1) * Z₂ + 2 * C * (r₀ ^ 2)⁻¹ * Z) / Z
  set K₂ := 4 * (C + 1) * Z₁ / Z
  refine ⟨max (4 * K₁) ((4 * K₂) ^ 2) + 1, by positivity, fun μ hμ A G hA hG hag => ?_⟩
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  set k := Real.sqrt μ
  have hk : k ^ 2 = μ := Real.sq_sqrt hμ0
  have hk0 : 0 ≤ k := Real.sqrt_nonneg μ
  have hag' : AgmonBound p C r₀ (k ^ 2) A G := by rwa [hk]
  have h₀ := sq_mul_lpNorm_mul_cos_mul_le hC hA hG hag' hζ hζc 0
  have h₁ := sq_mul_lpNorm_mul_cos_mul_le hC hA hG hag' hζ hζc (-(Real.pi / 2))
  have hsum := lpNorm_le_lpNorm_mul_cos_add_lpNorm_mul_cos (p := p)
    (ζ.continuous.memLp_of_hasCompactSupport hζc) k
  rw [abs_of_nonneg hk0, hk] at h₀ h₁
  -- Summing the two phases: `μ ‖ζ‖ A ≤ 2 C ‖ζ‖ G + ‖ζ‖ (K₁ + K₂ √μ) A`.
  have hmain : μ * Z * A ≤ 2 * C * Z * G + Z * (K₁ + K₂ * k) * A := by
    have hK₁ : Z * K₁ = 2 * (C + 1) * Z₂ + 2 * C * (r₀ ^ 2)⁻¹ * Z := mul_div_cancel₀ _ hZ.ne'
    have hK₂ : Z * K₂ = 4 * (C + 1) * Z₁ := mul_div_cancel₀ _ hZ.ne'
    have hsumA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hA) hμ0
    have e1 : Z * K₁ * A = (2 * (C + 1) * Z₂ + 2 * C * (r₀ ^ 2)⁻¹ * Z) * A := by rw [hK₁]
    have e2 : Z * K₂ * k * A = 4 * (C + 1) * Z₁ * k * A := by rw [hK₂]
    linarith
  -- The threshold makes `K₁ + K₂ √μ ≤ μ / 2`.
  have hK₁μ : K₁ ≤ μ / 4 := by
    have := (le_max_left _ _).trans (le_of_add_le_of_nonneg_left hμ zero_le_one)
    linarith
  have hK₂μ : K₂ * k ≤ μ / 4 := by
    have h4 : 4 * K₂ ≤ k := (le_abs_self _).trans (Real.abs_le_sqrt
      ((le_max_right _ _).trans (le_of_add_le_of_nonneg_left hμ zero_le_one)))
    nlinarith
  have hfin : μ * Z * A ≤ 4 * C * Z * G := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hK₁μ hK₂μ) (mul_nonneg hZ.le hA)]
  exact (mul_le_mul_iff_left₀ hZ).1 (by linarith : μ * A * Z ≤ 4 * C * G * Z)

omit [Fact (1 ≤ p)] in
/-- **Rescaling Agmon's hypothesis.** Substituting `η(t) = ξ(t / r₀)`, Agmon's hypothesis at
scale `r₀` with shift `μ` gives it at scale `1` with shift `r₀² μ` and `G` replaced by `r₀² G`. -/
private theorem agmonBound_one_of_agmonBound {C r₀ μ A G : ℝ} (hr₀ : 0 < r₀)
    (hag : AgmonBound p C r₀ μ A G) : AgmonBound p C 1 (r₀ ^ 2 * μ) A (r₀ ^ 2 * G) := by
  intro ξ hξ hξc
  set c := r₀⁻¹
  have hc : c ≠ 0 := inv_ne_zero hr₀.ne'
  have hcr : c ^ 2 * r₀ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr₀.ne', one_pow]
  -- Dilating the variable by `c` multiplies every `Lᵖ` norm by the same factor `s > 0`.
  set e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  set s := |(LinearMap.det (e : ℝ →ₗ[ℝ] ℝ))⁻¹| ^ (1 / p).toReal
  have hs : 0 < s := Real.rpow_pos_of_pos (abs_pos.2 (inv_ne_zero
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero)) _
  have hscale (u : ℝ → ℝ) : lpNorm (fun t => u (c * t)) p volume = s * lpNorm u p volume := by
    have hu : (fun t => u (c * t)) = u ∘ e := by
      ext t
      simp [e]
    rw [hu]
    exact Measure.lpNorm_comp_continuousLinearEquiv volume u e p
  have h2 : lpNorm (iteratedDeriv 2 fun t => ξ (c * t)) p volume =
      c ^ 2 * (s * lpNorm (iteratedDeriv 2 ξ) p volume) := by
    rw [iteratedDeriv_comp_mul_left, ← hscale, ← lpNorm_const_smul_of_nonneg (sq_nonneg c),
      Pi.smul_def]
  have hρ : lpNorm (fun t => iteratedDeriv 2 (fun t => ξ (c * t)) t + μ * ξ (c * t)) p volume =
      c ^ 2 * (s * lpNorm (fun t => iteratedDeriv 2 ξ t + r₀ ^ 2 * μ * ξ t) p volume) := by
    rw [← hscale, ← lpNorm_const_smul_of_nonneg (sq_nonneg c)]
    congr 1
    ext t
    simp only [iteratedDeriv_comp_mul_left, Pi.smul_apply, smul_eq_mul]
    linear_combination -(μ * ξ (c * t)) * hcr
  have hηc : HasCompactSupport fun t => ξ (c * t) := by
    simpa only [smul_eq_mul] using hξc.comp_smul hc
  have h := @hag (fun t => ξ (c * t)) (by fun_prop) hηc
  rw [h2, hρ, hscale, ← inv_pow] at h
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < s * c ^ 2)
  calc _ = c ^ 2 * (s * lpNorm (iteratedDeriv 2 ξ) p volume) * A := by ring
    _ ≤ _ := h
    _ = _ := by linear_combination (-(C * s * lpNorm ξ p volume * G)) * hcr

/-- **Agmon's argument, at every scale.** There is `K > 0`, depending only on `p` and `C`, such
that for every `r₀ > 0`, Agmon's hypothesis `AgmonBound p C r₀ μ A G` with `A, G ≥ 0` and
`μ ≥ K r₀⁻²` forces `μ A ≤ 4 C G`. -/
private theorem exists_mul_le_of_agmonBound_of_mul_inv_sq_le {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∀ μ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {A G : ℝ}, 0 ≤ A → 0 ≤ G → AgmonBound p C r₀ μ A G → μ * A ≤ 4 * C * G := by
  obtain ⟨K, hK, h⟩ := exists_mul_le_of_agmonBound (p := p) hC 1
  refine ⟨K, hK, fun {r₀} hr₀ μ hμ A G hA hG hag => ?_⟩
  have hr : 0 < r₀ ^ 2 := by positivity
  have hKμ : K ≤ r₀ ^ 2 * μ :=
    calc K = r₀ ^ 2 * (K * (r₀ ^ 2)⁻¹) := by field_simp
      _ ≤ r₀ ^ 2 * μ := by gcongr
  have h' := h _ hKμ hA (mul_nonneg hr.le hG) (agmonBound_one_of_agmonBound hr₀ hag)
  refine le_of_mul_le_mul_left ?_ hr
  linear_combination h'

/-- **The zero-order shift for smooth functions.** There is `K > 0`, depending only on `p` and
`C`, such that if `r₀ > 0` and the Calderón–Zygmund estimate holds for `diag(1, a)` on
`W^{2,p}(ℝ^{m+1})` with constants `C` and `r₀`, then every `C²` function `φ` with compact support
on `ℝ^m` satisfies `μ ‖φ‖ ≤ 4 C ‖g‖` for `g = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ` and every `μ ≥ K r₀⁻²`. -/
private theorem exists_mul_lpNorm_le_of_contDiff {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {r₀ : ℝ},
      0 < r₀ → ExtCoeffEstimate p a C r₀ → ∀ μ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {φ : EuclideanSpace ℝ (Fin m) → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∀ {g : EuclideanSpace ℝ (Fin m) → ℝ}, MemLp g p volume →
      (∀ x, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) →
      μ * lpNorm φ p volume ≤ 4 * C * lpNorm g p volume := by
  obtain ⟨K, hK, hshift⟩ := exists_mul_le_of_agmonBound_of_mul_inv_sq_le (p := p) hC
  refine ⟨K, hK, fun {a r₀} hr₀ hest μ hμ φ hφ hφc g hg hgeq => hshift hr₀ μ hμ
    lpNorm_nonneg lpNorm_nonneg fun η hη hηc => ?_⟩
  obtain ⟨V, hV, -⟩ := exists_wkp_tensor (p := p) hφ hφc hη hηc
  have h := lpNorm_iteratedDeriv_two_mul_lpNorm_le (S' := ⊤) hC MeasurableSet.univ
    (by simp) hφ hφc hη hηc (by rwa [Measure.restrict_univ]) (fun x _ => hgeq x) V
    (hV.filter_mono (Measure.ae_restrict_coe_opens_top _).le)
    (fun F hF => hest V F (by rwa [Measure.ae_restrict_coe_opens_top] at hF))
  simpa only [Measure.restrict_univ] using h

/-! ### Density -/

/-- The shifted operator `w ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` with bounded measurable coefficients maps
`W^{2,p}(Ω)` into `Lᵖ(Ω)`, with norm at most `m² Λ + |μ|`. -/
private theorem memLp_contraction_sub_mul_and_lpNorm_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) (μ : ℝ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2) :
    MemLp (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) ∧
      lpNorm (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) ≤ (m ^ 2 * Λ + |μ|) * ‖w‖ := by
  obtain ⟨hc, hcn⟩ := Matrix.memLp_contraction_and_lpNorm_le ha.restrict
    (.of_forall fun x => hΛ x) (Lp.memLp (Wkp.iteratedGradient 1 w))
  have hv := (Lp.memLp (Wkp.value 2 w)).const_mul μ
  refine ⟨hc.sub hv, (lpNorm_sub_le hc Fact.out).trans ?_⟩
  have h1 : lpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict Ω) ≤ ‖w‖ := by
    rw [← Lp.norm_eq_lpNorm_of_ae_eq .rfl]; exact Wkp.norm_iteratedGradient_le 1 w
  have h2 : lpNorm (fun x => μ * Wkp.value 2 w x) p (volume.restrict Ω) ≤ |μ| * ‖w‖ := by
    rw [show (fun x => μ * Wkp.value 2 w x) = μ • ⇑(Wkp.value 2 w) by
        ext x; simp only [Pi.smul_apply, smul_eq_mul], lpNorm_const_smul,
      ← Lp.norm_eq_lpNorm_of_ae_eq .rfl]
    simpa using mul_le_mul_of_nonneg_left (Wkp.norm_value_le 2 w) (abs_nonneg μ)
  calc _ ≤ m ^ 2 * Λ * ‖w‖ + |μ| * ‖w‖ :=
        add_le_add (hcn.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) h2
    _ = _ := by ring

/-- The `Lᵖ(Ω)` norm of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` is continuous, indeed Lipschitz, in
`w ∈ W^{2,p}(Ω)`, since the shifted operator is linear up to null sets. -/
private theorem continuous_lpNorm_contraction_sub_mul
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) (μ : ℝ) :
    Continuous fun w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2 =>
      lpNorm (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) := by
  set F := fun (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) - μ * Wkp.value 2 w x
  have hF := memLp_contraction_sub_mul_and_lpNorm_le (p := p) (Ω := Ω) ha hΛ0 hΛ μ
  have hlip : ∀ w w', lpNorm (F w) p (volume.restrict Ω) ≤
      lpNorm (F w') p (volume.restrict Ω) + (m ^ 2 * Λ + |μ|) * dist w w' := by
    intro w w'
    have hsub : F w - F w' =ᵐ[volume.restrict Ω] F (w - w') := by
      filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 w) (Wkp.iteratedGradient 1 w'),
        Lp.coeFn_sub (Wkp.value 2 w) (Wkp.value 2 w')] with x hDx hvx
      simp only [F, Pi.sub_apply]
      rw [Wkp.iteratedGradient_sub, Wkp.value_sub, hDx, hvx, Pi.sub_apply, Pi.sub_apply, map_sub]
      ring
    rw [dist_eq_norm]
    exact (lpNorm_le_lpNorm_add_lpNorm_sub' (hF w').1 Fact.out).trans
      (add_le_add_right ((lpNorm_congr_ae hsub).trans_le (hF (w - w')).2) _)
  exact (LipschitzWith.of_le_add_mul' _ hlip).continuous

/-- **Density.** A bound `μ ‖φ‖ ≤ K ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ‖` for `C²` functions with compact
support extends to all of `W^{2,p}(ℝ^m)`, `p < ∞`, since both sides are continuous there. -/
private theorem mul_norm_value_le_of_forall_contDiff (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) {μ K : ℝ}
    (hsmooth : ∀ {φ : EuclideanSpace ℝ (Fin m) → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∀ {g : EuclideanSpace ℝ (Fin m) → ℝ}, MemLp g p volume →
      (∀ x, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) →
      μ * lpNorm φ p volume ≤ K * lpNorm g p volume)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) ⊤ p 2) :
    μ * ‖Wkp.value 2 u‖ ≤ K * lpNorm (fun x => Matrix.contraction (a x)
      (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) p volume := by
  set F := fun (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) ⊤ p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) - μ * Wkp.value 2 w x
  have hcont : Continuous fun w => lpNorm (F w) p volume := by
    simpa only [Measure.restrict_coe_opens_top] using
      continuous_lpNorm_contraction_sub_mul (p := p) (Ω := ⊤) ha hΛ0 hΛ μ
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on u (isClosed_le ?_
    (continuous_const.mul hcont)) fun ψ => ?_
  · simp only [← Wkp.valueL_apply]
    exact continuous_const.mul (Wkp.valueL 2).continuous.norm
  have hψ : ContDiff ℝ 2 (ψ : EuclideanSpace ℝ (Fin m) → ℝ) := ψ.contDiff.of_le (by simp)
  have hval := Wkp.value_ofTestFunctionₗ_top_ae (mu := volume) (p := p) 2 ψ
  have hH := (Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn _ hψ.contDiffOn
    (hval.filter_mono (Measure.ae_restrict_coe_opens_top _).le)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top
  have hFg : F (Wkp.ofTestFunctionₗ 2 ψ) =ᵐ[volume] fun x => ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) - μ * ψ x := by
    filter_upwards [hH, hval] with x hx hv
    simp only [F, Matrix.contraction_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, hx, hv]
  have hnorm : ‖Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 ψ)‖ =
      lpNorm ψ p volume := by
    rw [Lp.norm_eq_lpNorm_of_restrict_coe_opens_top]
    exact lpNorm_congr_ae hval
  have hFm : MemLp (F (Wkp.ofTestFunctionₗ 2 ψ)) p volume := by
    simpa only [Measure.restrict_coe_opens_top] using
      (memLp_contraction_sub_mul_and_lpNorm_le (p := p) ha hΛ0 hΛ μ (Wkp.ofTestFunctionₗ 2 ψ)).1
  rw [hnorm, lpNorm_congr_ae hFg]
  exact hsmooth hψ ψ.hasCompactSupport (hFm.ae_eq hFg) fun x => rfl

end Tensor

/-! ### The estimate on the whole space -/

variable {n : ℕ}

/-- **The threshold of the shifted estimate.** If `r₀ > 0` and `μ ≥ max K 1 · r₀⁻²`, then
`μ ≥ K r₀⁻²`, `μ ≥ r₀⁻²` and `μ > 0`. -/
private theorem mul_inv_sq_le_of_max_one_mul_inv_sq_le {K r₀ μ : ℝ} (hr₀ : 0 < r₀)
    (hμ : max K 1 * (r₀ ^ 2)⁻¹ ≤ μ) : K * (r₀ ^ 2)⁻¹ ≤ μ ∧ (r₀ ^ 2)⁻¹ ≤ μ ∧ 0 < μ := by
  have hρ : 0 < (r₀ ^ 2)⁻¹ := by positivity
  have hμ1 : (r₀ ^ 2)⁻¹ ≤ μ := (le_mul_of_one_le_left hρ.le (le_max_right _ _)).trans hμ
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le).trans hμ, hμ1, hρ.trans_le hμ1⟩

/-- **The arithmetic of the shifted estimate.** Suppose the zero-order bound
`μ ‖v‖ ≤ 4 C₁ ‖f‖`, the Hessian bound `D ≤ C₂ (‖f + μ v‖ + ρ ‖v‖)` given by the estimate without
shift with `ρ ≤ μ`, and the interpolation inequality `G ≤ ε D + (K / ε) ‖v‖` with the step
`ε = 1 / √μ`. Then `μ ‖v‖ + √μ G + D ≤ (4 C₁ + 2 C₂ (1 + 8 C₁) + 4 K C₁) ‖f‖`. -/
private theorem mul_norm_add_sqrt_mul_add_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f v : E} {μ ρ K G D : ℝ} {C₁ C₂ : ℝ≥0} (hμ : 0 < μ) (hρ : ρ ≤ μ)
    (hK : 0 ≤ K) (hU : μ * ‖v‖ ≤ 4 * C₁ * ‖f‖) (hD : D ≤ C₂ * (‖f + μ • v‖ + ρ * ‖v‖))
    (hG : G ≤ (√μ)⁻¹ * D + K / (√μ)⁻¹ * ‖v‖) :
    μ * ‖v‖ + √μ * G + D ≤ (4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 4 * K * C₁) * ‖f‖ := by
  -- The Hessian, by `‖f + μ v‖ ≤ ‖f‖ + μ ‖v‖`, `ρ ≤ μ` and the zero-order bound.
  have hD' : D ≤ C₂ * (1 + 8 * C₁) * ‖f‖ := by
    have hfU : ‖f + μ • v‖ ≤ ‖f‖ + μ * ‖v‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg hμ.le]
    have hr : ρ * ‖v‖ ≤ μ * ‖v‖ := mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    calc D ≤ C₂ * (‖f + μ • v‖ + ρ * ‖v‖) := hD
      _ ≤ C₂ * (‖f‖ + μ * ‖v‖ + μ * ‖v‖) := by gcongr
      _ ≤ C₂ * (‖f‖ + 4 * C₁ * ‖f‖ + 4 * C₁ * ‖f‖) := by gcongr
      _ = C₂ * (1 + 8 * C₁) * ‖f‖ := by ring
  -- The gradient: multiply the interpolation inequality by `√μ`.
  have hG' : √μ * G ≤ D + K * (μ * ‖v‖) := by
    calc √μ * G ≤ √μ * ((√μ)⁻¹ * D + K / (√μ)⁻¹ * ‖v‖) := by gcongr
      _ = D + K * (√μ * √μ * ‖v‖) := by field_simp
      _ = _ := by rw [Real.mul_self_sqrt hμ.le]
  have hU' := mul_le_mul_of_nonneg_left hU hK
  calc μ * ‖v‖ + √μ * G + D ≤ μ * ‖v‖ + (D + K * (μ * ‖v‖)) + D := by gcongr
    _ ≤ 4 * C₁ * ‖f‖ + (C₂ * (1 + 8 * C₁) * ‖f‖ + K * (4 * C₁ * ‖f‖)) +
        C₂ * (1 + 8 * C₁) * ‖f‖ := by gcongr
    _ = _ := by ring

/-- A function `u ∈ W^{2,p}(Ω)` with `μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ 0` for some `μ > 0` is zero. -/
private theorem eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2} {μ : ℝ} (hμ : 0 < μ)
    (h : μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.iteratedGradient 1 u‖ ≤ 0) : u = 0 := by
  have hv : ‖Wkp.value 2 u‖ = 0 := by
    have := mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg (Wkp.iteratedGradient 0
      (Wkp.lowerOrder 1 u)))
    nlinarith [norm_nonneg (Wkp.value 2 u), norm_nonneg (Wkp.iteratedGradient 1 u)]
  exact Wkp.ext 2 (by rw [norm_eq_zero.1 hv, ← Wkp.valueL_apply, map_zero])

/-- **The zero-order term of the shifted estimate.** For `1 < p < ∞` there are `C`, `K > 0` and
`δ > 0`, depending on `n`, `p`, `λ`, `Λ`, such that for every uniformly elliptic coefficient field
`a` whose VMO modulus satisfies `η_a(16 r₀) ≤ δ` at a radius `r₀ > 0`, every
`u ∈ W^{2,p}(ℝ^{n+1})` satisfies `μ ‖u‖ ≤ 4 C ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u‖` for every `μ ≥ K r₀⁻²`. -/
private theorem exists_mul_norm_value_le_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ ≤ 4 * C * ‖f‖ := by
  obtain ⟨C, δ, hδ, hC⟩ := exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le
    (n := n + 1) hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨K, hK, hsmooth⟩ := exists_mul_lpNorm_le_of_contDiff (p := p) (m := n + 1) C.coe_nonneg
  refine ⟨C, K, δ / 2 ^ (n + 1 + 3), hK, by positivity,
    fun {a r₀} hloc hell hr₀ hη μ hμ u f heq => ?_⟩
  have hest : ExtCoeffEstimate p a C r₀ := hC (locallyIntegrable_toEuclideanCLM_extCoeff hell hloc)
    (uniformlyEllipticOn_extCoeff hell) hr₀ (vmoModulus_extCoeff_le_ofReal hloc hη)
  have ha : AEStronglyMeasurable a volume :=
    aestronglyMeasurable_toEuclideanCLM_iff.1 hloc.aestronglyMeasurable
  have h := mul_norm_value_le_of_forall_contDiff hp_top ha hell.upper_nonneg
    (fun x i j => hell.abs_apply_le (mem_univ x) i j) (hsmooth hr₀ hest μ hμ) u
  have hf : (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) -
      μ * Wkp.value 2 u x) =ᵐ[volume] f := by
    filter_upwards [heq] with x hx
    rw [Matrix.contraction_apply, hx]
  rwa [lpNorm_congr_ae hf, ← Lp.norm_eq_lpNorm_of_restrict_coe_opens_top] at h

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift, explicit in the VMO
modulus.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C`, `K > 0` and `δ > 0`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are
locally integrable and uniformly elliptic with constants `λ, Λ`, and let `r₀ > 0` be a radius at
which the VMO modulus satisfies `η_a(16 r₀) ≤ δ`. Then for every `μ ≥ K r₀⁻²`, every
`u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ` almost everywhere satisfies

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

So the threshold `λ₀ = K r₀⁻²` depends on `a` only through `λ`, `Λ` and its VMO modulus. -/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K, δ₁, -, hδ₁, hC₁⟩ :=
    exists_mul_norm_value_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨C₂, δ₂, hδ₂, hC₂⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 4 * ((n + 1 : ℕ) : ℝ≥0) ^ 2 * C₁, max K 1,
    min δ₁ δ₂, lt_max_of_lt_right one_pos, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ u f heq => ?_⟩
  obtain ⟨hμK, hμ1, hμ0⟩ := mul_inv_sq_le_of_max_one_mul_inv_sq_le hr₀ hμ
  have heq' : ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = (f + μ • Wkp.value 2 u) x := by
    filter_upwards [heq, (Lp.coeFn_add f (μ • Wkp.value 2 u)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top, (Lp.coeFn_smul μ (Wkp.value 2 u)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top] with x hx h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← hx]
    ring
  have hG := Wkp.norm_iteratedGradient_lowerOrder_le hp_top u (inv_pos.2 (Real.sqrt_pos.2 hμ0))
  rw [finrank_euclideanSpace_fin] at hG
  refine (mul_norm_add_sqrt_mul_add_le hμ0 hμ1 (sq_nonneg _)
    (hC₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ hμK u f heq)
    (hC₂ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) u _ heq')
    hG).trans_eq ?_
  push_cast
  ring

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift and lower-order terms,
explicit in the VMO modulus.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, and for all bounds `B, G ≥ 0` a constant
`K > 0`, depending moreover on `B` and `G`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are
locally integrable and uniformly elliptic with constants `λ, Λ`, let `r₀ > 0` be a radius at which
the VMO modulus satisfies `η_a(16 r₀) ≤ δ`, and let `b`, `c` be measurable with `r₀ ‖b‖ ≤ B` and
`r₀² |c| ≤ G` almost everywhere. Then for every `μ ≥ K r₀⁻²`, every `u ∈ W^{2,p}(ℝ^{n+1})` with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + ⟪b, ∇u⟫ + c u - μ u = f ∈ Lᵖ` almost everywhere satisfies

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

So the lower-order terms raise the threshold `λ₀ = K r₀⁻²`, while the constant `C` depends only
on `n`, `p`, `λ` and `Λ`, not on `B` or `G`: it is twice the constant of the estimate without
lower-order terms. The coefficients enter only through `λ`, `Λ`, the VMO modulus of `a` and the
dimensionless bounds `r₀ ‖b‖_∞` and `r₀² ‖c‖_∞`. The theorem generalises, in the `TauCeti.PDE`
namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`: with
`b = 0` and `c = 0` it recovers that estimate up to a factor `2` in the constant. -/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ K : ℝ, 0 < K ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G) →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x -
            μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K₁, δ, hK₁, hδ, hC₁⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam
  refine ⟨2 * C₁, δ, hδ, fun B G => ⟨max K₁ (max ((4 * C₁ * B) ^ 2) (4 * C₁ * G)),
    lt_max_of_lt_left hK₁, fun {a b c r₀} hloc hell hr₀ hη hb hbB hc hcG μ hμ u f heq => ?_⟩⟩
  have hr₀2 : 0 < r₀ ^ 2 := by positivity
  have hρ : 0 < (r₀ ^ 2)⁻¹ := inv_pos.2 hr₀2
  have hμK : ∀ {K : ℝ}, K ≤ max K₁ (max ((4 * C₁ * B) ^ 2) (4 * C₁ * G)) →
      K * (r₀ ^ 2)⁻¹ ≤ μ := fun hK => (mul_le_mul_of_nonneg_right hK hρ.le).trans hμ
  have hμ0 : 0 ≤ μ := (mul_pos hK₁ hρ).le.trans (hμK (le_max_left _ _))
  -- Move the lower-order terms to the right side, with `‖b‖ ≤ r₀⁻¹ B` and `|c| ≤ r₀⁻² G`.
  obtain ⟨g, hg, hgf⟩ := Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq
    (P := fun x => ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x)
    hb.restrict (ae_restrict_of_ae (hbB.mono fun _ hx => (le_inv_mul_iff₀ hr₀).2 hx)) hc.restrict
    (ae_restrict_of_ae (hcG.mono fun _ hx => (Real.norm_eq_abs _).trans_le
      ((le_inv_mul_iff₀ hr₀2).2 hx))) _ (Wkp.value 2 u) f
    (ae_restrict_of_ae (by filter_upwards [heq] with x hx; rw [← hx]; ring))
  have hS := hC₁ hloc hell hr₀ hη μ (hμK (le_max_left _ _)) u g
    (hg.filter_mono Measure.ae_le_ae_restrict_coe_opens_top)
  set D := ‖Wkp.iteratedGradient 1 u‖
  set U := ‖Wkp.value 2 u‖
  set V := ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
  -- Above the threshold, `C₁ ‖b‖ ≤ √μ / 4` and `C₁ |c| ≤ μ / 4`.
  have hbμ : (C₁ : ℝ) * (r₀⁻¹ * B) ≤ √μ / 4 := by
    have h : 4 * C₁ * B * r₀⁻¹ ≤ √μ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * C₁ * B * r₀⁻¹)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, inv_pow]
      exact hμK ((le_max_left _ _).trans (le_max_right _ _))
    linarith
  have hcμ : (C₁ : ℝ) * ((r₀ ^ 2)⁻¹ * G) ≤ μ / 4 := by
    have h := hμK ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hSf : μ * U + √μ * V + D ≤ C₁ * ‖f‖ + √μ / 4 * V + μ / 4 * U :=
    calc μ * U + √μ * V + D ≤ C₁ * ‖g‖ := hS
      _ ≤ C₁ * (‖f‖ + r₀⁻¹ * B * V + (r₀ ^ 2)⁻¹ * G * U) := by gcongr
      _ = C₁ * ‖f‖ + (C₁ * (r₀⁻¹ * B)) * V + (C₁ * ((r₀ ^ 2)⁻¹ * G)) * U := by ring
      _ ≤ _ := by gcongr
  -- The last two terms are at most half of the left side, which absorbs them.
  have hD : 0 ≤ D := norm_nonneg _
  have hV : 0 ≤ √μ * V := by positivity
  have hU : 0 ≤ μ * U := by positivity
  push_cast
  linarith

/-- **Krylov's whole-space `W^{2,p}` estimate with a zero-order shift, for coefficients of
vanishing mean oscillation.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators `a(x)` have vanishing mean
oscillation. Then there is `λ₀ > 0` such that for every `μ ≥ λ₀`, every `u ∈ W^{2,p}(ℝ^{n+1})`
with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ` almost everywhere satisfies

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`.

The threshold `λ₀` depends on `a` through the radius below which its mean oscillation is small;
the estimate in terms of the VMO modulus is, in the `TauCeti.PDE` namespace,
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`. Unlike
`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`, the right side does not
contain `‖u‖`; in particular `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is injective on `W^{2,p}` for `μ ≥ λ₀`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- **Uniqueness for the shifted equation.** For `1 < p < ∞` and a uniformly elliptic coefficient
field `a` of vanishing mean oscillation on `ℝ^{n+1}`, there is `λ₀ > 0` such that for `μ ≥ λ₀` the
only `u ∈ W^{2,p}(ℝ^{n+1})` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = 0` almost everywhere is `u = 0`. -/
theorem exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = 0) → u = 0 := by
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO (n := n)
      hp hp_top lam Lam
  obtain ⟨lam₀, hlam₀, hest⟩ := hC hvmo hell
  refine ⟨lam₀, hlam₀, fun μ hμ u hu => ?_⟩
  have h := hest μ hμ u 0 (by
    filter_upwards [hu, (Lp.coeFn_zero ℝ p _).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
      with x hx h0
    rw [hx, h0, Pi.zero_apply])
  rw [norm_zero, mul_zero] at h
  exact eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero (hlam₀.trans_le hμ) h

/-! ### The estimate on a half-space -/

section HalfSpace

variable {m : ℕ}

/-- **Agmon's inequality on a half-space.** Suppose the Calderón–Zygmund estimate
`‖D²V‖ ≤ C (‖∑ᵢⱼ ãᵢⱼ ∂ᵢ∂ⱼV‖ + r₀⁻² ‖V‖)` holds for the coefficient `ã = diag(1, a)` on every
half-space of `ℝ^{m+1}`, for every `V` vanishing on the boundary hyperplane. Let
`H = {x | c₀ < ⟪x, ν⟫}`, let `φ` be `C²` with compact support and odd with respect to the
reflection `ρ` in `∂H`, and let `g = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ` on `H`. Then Agmon's hypothesis holds
for `A = ‖φ‖_{Lᵖ(H)}` and `G = ‖g‖_{Lᵖ(H)}`: the tensor `y ↦ φ(x) η(t)` restricted to the
half-space `{y | c₀ < ⟪y, (0, ν)⟫}` of `ℝ^{m+1}` is odd with respect to the reflection in its
boundary, so it vanishes there. -/
private theorem agmonBound_of_inner_lt {C r₀ μ : ℝ} (hC : 0 ≤ C) (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hest : ∀ {H' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))}
      {ν' : EuclideanSpace ℝ (Fin (m + 1))} {c' : ℝ}, ν' ≠ 0 →
      (∀ y, y ∈ H' ↔ c' < ⟪y, ν'⟫_ℝ) →
      ∀ V : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) H' p 2,
        Wkp.firstOrder 1 V ∈ w1p0Submodule volume H' p →
      ∀ F : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict H'),
        (∀ᵐ y ∂volume.restrict (H' : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ∑ i, ∑ j, extCoeff a y i j * ⟪Wkp.iteratedGradient 1 V y (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = F y) →
        ‖Wkp.iteratedGradient 1 V‖ ≤ C * (‖F‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 V‖))
    {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))} {ν : EuclideanSpace ℝ (Fin m)}
    {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hodd : ∀ x, φ (hyperplaneReflection ν c₀ x) = -φ x)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : MemLp g p (volume.restrict H))
    (hgeq : ∀ x ∈ H, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) :
    AgmonBound p C r₀ μ (lpNorm φ p (volume.restrict H)) (lpNorm g p (volume.restrict H)) := by
  intro η hη hηc
  set ν' := consEquivL ℝ m (0, ν)
  have hν' : ν' ≠ 0 := fun h => hν (by
    simpa using congrArg Prod.snd ((consEquivL ℝ m).injective (h.trans (map_zero _).symm)))
  let H' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨{y | c₀ < ⟪y, ν'⟫_ℝ}, isOpen_lt continuous_const (continuous_id.inner continuous_const)⟩
  have hH' : ∀ y, y ∈ H' ↔ c₀ < ⟪y, ν'⟫_ℝ := fun y => Iff.rfl
  have hS' : (H' : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      (fun y => ((consEquivL ℝ m).symm y).2) ⁻¹' H := Set.ext fun y => by
    rw [SetLike.mem_coe, hH', inner_consEquivL_zero, mem_preimage, SetLike.mem_coe, hH]
  obtain ⟨V₀, hV₀, -⟩ := exists_wkp_tensor (p := p) hφ hφc hη hηc
  set V := Wkp.restrictL (le_top : H' ≤ ⊤) 2 V₀
  have hV : (Wkp.value 2 V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict H']
      fun y => φ ((consEquivL ℝ m).symm y).2 * η ((consEquivL ℝ m).symm y).1 :=
    (Wkp.value_restrictL_ae le_top 2 V₀).trans (ae_restrict_of_ae hV₀)
  -- The tensor is odd with respect to the reflection in `∂H'`, so it vanishes on `∂H'`.
  have hodd' : ∀ᵐ y, W1p.value (Wkp.lowerOrder 1 V₀) (hyperplaneReflection ν' c₀ y) =
      -W1p.value (Wkp.lowerOrder 1 V₀) y := by
    rw [Wkp.value_lowerOrder_one]
    filter_upwards [hV₀, (measurePreserving_hyperplaneReflection volume ν' c₀
      ).quasiMeasurePreserving.ae_eq_comp hV₀] with y h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2]
    obtain ⟨z, rfl⟩ := (consEquivL ℝ m).surjective y
    rw [hyperplaneReflection_consEquivL]
    simp [hodd]
  have hV0 : Wkp.firstOrder 1 V ∈ w1p0Submodule volume H' p := by
    rw [Wkp.firstOrder_one, Wkp.lowerOrder_restrictL, Wkp.restrictL_one]
    exact W1p.restrictL_mem_w1p0Submodule_of_odd hp_top hH' _ hodd'
  exact lpNorm_iteratedDeriv_two_mul_lpNorm_le hC H.isOpen.measurableSet hS' hφ hφc hη hηc hg
    hgeq V hV (hest hν' hH' V hV0)

/-- **Density on a half-space.** Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, `p < ∞`. A bound
`μ ‖φ‖ ≤ K ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ‖` on `H` for the `C²` functions `φ` with compact support that are
odd with respect to the reflection `ρ` in `∂H` extends to every `u ∈ W^{2,p}(H)` vanishing on
`∂H`. The odd part `T w = (w - w ∘ ρ)|_H` is continuous from `W^{2,p}(ℝ^m)` to `W^{2,p}(H)` and
sends test functions to odd smooth functions, so the bound holds for every `T w`, and every such
`u` is some `T w`. -/
private theorem mul_norm_value_le_of_forall_contDiff_of_inner_lt (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) {μ K : ℝ}
    {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))} {ν : EuclideanSpace ℝ (Fin m)}
    {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hsmooth : ∀ {φ : EuclideanSpace ℝ (Fin m) → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, φ (hyperplaneReflection ν c₀ x) = -φ x) →
      ∀ {g : EuclideanSpace ℝ (Fin m) → ℝ}, MemLp g p (volume.restrict H) →
      (∀ x ∈ H, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) →
      μ * lpNorm φ p (volume.restrict H) ≤ K * lpNorm g p (volume.restrict H))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) H p 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) :
    μ * ‖Wkp.value 2 u‖ ≤ K * lpNorm (fun x => Matrix.contraction (a x)
      (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) p (volume.restrict H) := by
  set ρ := hyperplaneReflection ν c₀
  set T := Wkp.restrictSubCompHyperplaneReflectionL (p := p) 2 ν c₀ H
  set F := fun (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) H p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 v x) - μ * Wkp.value 2 v x
  obtain ⟨w, rfl⟩ := Wkp.exists_restrictSubCompHyperplaneReflectionL_eq hν hH u hu
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on w (isClosed_le ?_
    (continuous_const.mul ((continuous_lpNorm_contraction_sub_mul ha hΛ0 hΛ μ).comp
      T.continuous))) fun ψ => ?_
  · simp only [← Wkp.valueL_apply]
    exact continuous_const.mul ((Wkp.valueL 2).continuous.comp T.continuous).norm
  -- On a test function `ψ`, `T ψ` is the odd smooth function `φ = ψ - ψ ∘ ρ` on `H`.
  set φ : EuclideanSpace ℝ (Fin m) → ℝ := fun x => ψ x - ψ (ρ x)
  have hψ : ContDiff ℝ 2 (ψ : EuclideanSpace ℝ (Fin m) → ℝ) := ψ.contDiff.of_le (by simp)
  have hφ : ContDiff ℝ 2 φ := hψ.sub (hψ.comp ρ.toAffineIsometry.toContinuousAffineMap.contDiff)
  have hφc : HasCompactSupport φ :=
    ψ.hasCompactSupport.sub (ψ.hasCompactSupport.comp_homeomorph ρ.toHomeomorph)
  have hodd : ∀ x, φ (ρ x) = -φ x := fun x => by
    simp only [φ, ρ, hyperplaneReflection_hyperplaneReflection]
    ring
  have hψv := Wkp.value_ofTestFunctionₗ_top_ae (mu := volume) (p := p) 2 ψ
  have hval : (Wkp.value 2 (T (Wkp.ofTestFunctionₗ 2 ψ)) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume.restrict H] φ := by
    filter_upwards [Wkp.value_restrictSubCompHyperplaneReflectionL_ae 2 ν c₀ H
      (Wkp.ofTestFunctionₗ (p := p) 2 ψ),
      ae_restrict_of_ae hψv, ae_restrict_of_ae ((measurePreserving_hyperplaneReflection volume ν
        c₀).quasiMeasurePreserving.ae_eq_comp hψv)] with x h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3]
  have hFg : F (T (Wkp.ofTestFunctionₗ 2 ψ)) =ᵐ[volume.restrict H] fun x => ∑ i, ∑ j,
      a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) - μ * φ x := by
    filter_upwards [Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn _ hφ.contDiffOn hval,
      hval] with x hx hv
    simp only [F, Matrix.contraction_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, hx, hv]
  rw [Lp.norm_eq_lpNorm_of_ae_eq hval, lpNorm_congr_ae hFg]
  exact hsmooth hφ hφc hodd ((memLp_contraction_sub_mul_and_lpNorm_le ha hΛ0 hΛ μ
    (T (Wkp.ofTestFunctionₗ 2 ψ))).1.ae_eq hFg) fun x _ => rfl

end HalfSpace

/-- **The zero-order term of the shifted estimate on a half-space.** For `1 < p < ∞` there are
`C`, `K > 0` and `δ > 0`, depending on `n`, `p`, `λ`, `Λ`, such that for every uniformly elliptic
coefficient field `a` whose VMO modulus satisfies `η_a(16 r₀) ≤ δ` at a radius `r₀ > 0`, every
half-space `H = {x | c₀ < ⟪x, ν⟫}` and every `u ∈ W^{2,p}(H)` vanishing on `∂H`,
`μ ‖u‖ ≤ 4 C ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u‖` for every `μ ≥ K r₀⁻²`. -/
private theorem exists_mul_norm_value_le_of_vmoModulus_le_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ ≤ 4 * C * ‖f‖ := by
  obtain ⟨C, δ, hδ, hC⟩ := exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt
    (n := n + 1) hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨K, hK, hshift⟩ := exists_mul_le_of_agmonBound_of_mul_inv_sq_le (p := p) C.coe_nonneg
  refine ⟨C, K, δ / 2 ^ (n + 1 + 3), hK, by positivity,
    fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH u hu f heq => ?_⟩
  have hli := locallyIntegrable_toEuclideanCLM_extCoeff hell hloc
  have hηext := vmoModulus_extCoeff_le_ofReal hloc hη
  have ha : AEStronglyMeasurable a volume :=
    aestronglyMeasurable_toEuclideanCLM_iff.1 hloc.aestronglyMeasurable
  have h := mul_norm_value_le_of_forall_contDiff_of_inner_lt hp_top ha hell.upper_nonneg
    (fun x i j => hell.abs_apply_le (mem_univ x) i j) hν hH
    (fun hφ hφc hodd g hg hgeq => hshift hr₀ μ hμ lpNorm_nonneg lpNorm_nonneg
      (agmonBound_of_inner_lt C.coe_nonneg hp_top
        (fun hν' hH' V hV F hF => hC hli (uniformlyEllipticOn_extCoeff hell) hr₀ hηext hν' hH' V hV
          F hF)
        hν hH hφ hφc hodd hg hgeq)) u hu
  have hf : (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) -
      μ * Wkp.value 2 u x) =ᵐ[volume.restrict H] f := by
    filter_upwards [heq] with x hx
    rw [Matrix.contraction_apply, hx]
  rwa [lpNorm_congr_ae hf, ← Lp.norm_eq_lpNorm_of_ae_eq .rfl] at h

/-- **The `W^{2,p}` estimate on a half-space with a zero-order shift, explicit in the VMO
modulus.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are constants `C`, `K > 0` and `δ > 0`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}` whose operators `a(x)` are locally integrable and uniformly elliptic with
constants `λ, Λ`, and let `r₀ > 0` be a radius at which the VMO modulus satisfies
`η_a(16 r₀) ≤ δ`. Then for every `μ ≥ K r₀⁻²`, every half-space `H = {x | c₀ < ⟪x, ν⟫}` with
`ν ≠ 0`, and every `u ∈ W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense that its
first-order part lies in `W^{1,p}_0(H)`, with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ(H)` almost everywhere
on `H`,

`μ ‖u‖_{Lᵖ(H)} + √μ ‖∇u‖_{Lᵖ(H)} + ‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`.

This is the half-space counterpart of the whole-space estimate (in the `TauCeti.PDE` namespace)
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K, δ₁, -, hδ₁, hC₁⟩ :=
    exists_mul_norm_value_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  obtain ⟨C₂, δ₂, hδ₂, hC₂⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  refine ⟨4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 16 * ((n + 1 : ℕ) : ℝ≥0) ^ 2 * C₁, max K 1,
    min δ₁ δ₂, lt_max_of_lt_right one_pos, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH u hu f heq => ?_⟩
  obtain ⟨hμK, hμ1, hμ0⟩ := mul_inv_sq_le_of_max_one_mul_inv_sq_le hr₀ hμ
  have heq' : ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = (f + μ • Wkp.value 2 u) x := by
    filter_upwards [heq, Lp.coeFn_add f (μ • Wkp.value 2 u), Lp.coeFn_smul μ (Wkp.value 2 u)]
      with x hx h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← hx]
    ring
  have hG := Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt hp_top hν hH hu
    (inv_pos.2 (Real.sqrt_pos.2 hμ0))
  rw [finrank_euclideanSpace_fin] at hG
  refine (mul_norm_add_sqrt_mul_add_le hμ0 hμ1 (by positivity)
    (hC₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ hμK hν hH
      u hu f heq)
    (hC₂ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) hν hH u hu _
      heq') hG).trans_eq ?_
  push_cast
  ring

/-- **The `W^{2,p}` estimate on a half-space with a zero-order shift, for coefficients of
vanishing mean oscillation.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There is a constant `C`, depending
only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators `a(x)` have vanishing mean
oscillation. Then there is `λ₀ > 0` such that for every `μ ≥ λ₀`, every half-space
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and every `u ∈ W^{2,p}(H)` vanishing on the boundary
hyperplane, in the sense that its first-order part lies in `W^{1,p}_0(H)`, with
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f ∈ Lᵖ(H)` almost everywhere on `H`,

`μ ‖u‖_{Lᵖ(H)} + √μ ‖∇u‖_{Lᵖ(H)} + ‖D²u‖_{Lᵖ(H)} ≤ C ‖f‖_{Lᵖ(H)}`.

The threshold `λ₀` depends on `a` through the radius below which its mean oscillation is small,
and not on `H`. Unlike `TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt`, the
right side does not contain `‖u‖`. This is the half-space counterpart of the whole-space estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`.
-/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top
      lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- **Uniqueness for the shifted equation on a half-space.** For `1 < p < ∞` and a uniformly
elliptic coefficient field `a` of vanishing mean oscillation on `ℝ^{n+1}`, there is `λ₀ > 0` such
that for `μ ≥ λ₀` and every half-space `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, the only
`u ∈ W^{2,p}(H)` vanishing on `∂H` with `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = 0` almost everywhere on `H` is
`u = 0`. -/
theorem exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = 0) → u = 0 := by
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
      (n := n) hp hp_top lam Lam
  obtain ⟨lam₀, hlam₀, hest⟩ := hC hvmo hell
  refine ⟨lam₀, hlam₀, fun μ hμ H ν c₀ hν hH u hu hu0 => ?_⟩
  have h := hest μ hμ hν hH u hu 0 (by
    filter_upwards [hu0, Lp.coeFn_zero ℝ p (volume.restrict (H : Set (EuclideanSpace ℝ
      (Fin (n + 1)))))] with x hx h0
    rw [hx, h0, Pi.zero_apply])
  rw [norm_zero, mul_zero] at h
  exact eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero (hlam₀.trans_le hμ) h

end PDE

end TauCeti
