/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.TimeIntegral
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The Oseen kernel

On a finite-dimensional real inner product space `E` of dimension `d`, the operator
`e^{tΔ} ℙ div`, the heat evolution of the Leray projection of the divergence of a matrix field
`F : E → E →L[ℝ] E` (divergence in the second index), is convolution with the **Oseen kernel**
`O_t`. Since `e^{tΔ} ℙ` has the matrix kernel `K_t 1 + ∫_t^∞ ∇²K_s ds`, with symbol
`e^{-4π²t‖ξ‖²}(1 - ξ ⊗ ξ/‖ξ‖²)`, and `K_s` is the explicit Gaussian heat kernel, `O_t(x)` is an
explicit linear map of the matrix `A = F(y)` built from `K_t(x)` and the two time integrals
`∫_t^∞ K_s(x)/s² ds` and `∫_t^∞ K_s(x)/s³ ds`. This file defines `O_t`, checks it against the
two cases where `e^{tΔ} ℙ div` vanishes, and proves that `O_t` is smooth, with the decay estimates
of all its derivatives. Its integrability makes `e^{tΔ} ℙ div` bounded from `Lᵖ` to `L^q` for all
`1 ≤ p ≤ q ≤ ∞`, including the endpoints where, for `d ≥ 2`, `ℙ` alone is unbounded. These
estimates drive the bilinear estimates for mild solutions of the Navier–Stokes equations. The
relation of `O_t` to the Leray projection is proved in
`TauCeti.Analysis.PDE.Incompressible.OseenKernel.LerayProjection`.

## Main declarations

* `TauCeti.oseenKernel`, `TauCeti.oseenKernel_apply`: the kernel and its defining formula.
* `TauCeti.oseenKernel_apply_id`: `O_t` annihilates the identity matrix, since `div (φ 1) = ∇φ`
  and `ℙ` kills gradients; `TauCeti.oseenKernel_eq_zero_of_finrank_eq_one`: on the line, where
  `ℙ = 0`, the kernel vanishes.
* `TauCeti.oseenKernel_eq_smul_oseenKernel_one`: parabolic scaling,
  `O_t(x) = t^(-(d+1)/2) O_1(x/√t)`.
* `TauCeti.contDiff_oseenKernel`, `TauCeti.isSymbolAtInfinity_oseenKernel`: `O_t` is smooth, and
  it is a symbol of order `-(d + 1)` at infinity.
* `TauCeti.exists_norm_iteratedFDeriv_oseenKernel_le`:
  `‖D^k O_t(x)‖ ≤ C (‖x‖ + √t)^(-(d + 1 + k))` for every `k`; the case `k = 0` is
  `TauCeti.exists_norm_oseenKernel_le`.
* `TauCeti.exists_eLpNorm_oseenKernel_le`: `‖O_t‖_r ≤ C t^(-1/2 - (d/2)(1 - 1/r))` for
  `1 ≤ r ≤ ∞`; at `r = 1` this is the integrability `‖O_t‖₁ ≤ C t^(-1/2)`.
* `TauCeti.exists_eLpNorm_oseenKernel_convolution_le`: the `Lᵖ`–`L^q` estimate
  `‖O_t ⋆ F‖_q ≤ C t^(-1/2 - (d/2)(1/p - 1/q)) ‖F‖_p`.

In each estimate the constant `C` is chosen for the space `E`, and for the order `k` of the
derivative, before `t`, `x`, `r`, `p`, `q` and `F`.

## Implementation notes

The time integrals of the heat kernel are symbols at infinity
(`TauCeti.isSymbolAtInfinity_integral_heatKernel_div_pow`), and the heat equation `∂ₛK_s = ΔK_s`
writes `K_t(x)/(2t)` through them (`TauCeti.integral_heatKernel_div_pow_succ_sub`); the same
identity is the cancellation in `TauCeti.oseenKernel_apply_id`. Since products of symbols add their
orders, `O_t` is a symbol of order `-(d + 1)`. At `t = 1` this bounds the derivatives by powers of
`1 + ‖x‖`, parabolic scaling gives the bounds at every time, and the `Lʳ` bounds on the weight
`(‖x‖ + √t)^(-(d + 1))` (`TauCeti.exists_eLpNorm_rpow_neg_norm_add_le`) give the `Lʳ` bounds on
`O_t`.

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  (1.13)–(1.14), for `d = 3`.
* C. Wang, *Introduction of the Navier–Stokes equations*, lecture notes, Beijing Normal
  University, 2013, Lemma 6.10, for every `d`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Filter Topology Bornology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Kernel

variable [FiniteDimensional ℝ E]

/-- The **Oseen kernel** `O_t(x)`, a linear map from matrices to vectors. The operator
`e^{tΔ} ℙ` is convolution with the matrix kernel `K_t 1 + ∫_t^∞ ∇²K_s ds`, whose symbol is
`e^{-4π²t‖ξ‖²}(1 - ξ ⊗ ξ/‖ξ‖²)`. For a matrix field `F : E → E →L[ℝ] E` with divergence taken in
the second index, `(div F)ⱼ = ∂ₖFⱼₖ`, moving the divergence onto this kernel writes
`e^{tΔ} ℙ div F` as the convolution `∫ O_t(x - y) (F y) dy`, where `O_t(x) A` is
`A(∇K_t(x)) + ∫_t^∞ ∇³K_s(x) ds` contracted with `A`. With the Gaussian `K_s` this is
`-(K_t(x)/(2t)) A x + (∫_t^∞ K_s(x)/s² ds / 4) (tr A x + A x + A† x)
  - (∫_t^∞ K_s(x)/s³ ds / 8) ⟪x, A x⟫ x`,
which is the definition used here. It is meaningful for `t > 0`. -/
def oseenKernel (t : ℝ) (x : E) : (E →L[ℝ] E) →L[ℝ] E :=
  let ev := ContinuousLinearMap.apply ℝ E x
  let adj : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (starL' ℝ).toContinuousLinearMap
  (-(heatKernel t x / (2 * t))) • ev +
    ((∫ s in Ioi t, heatKernel s x / s ^ 2) / 4) •
      ((traceCLM ℝ E).smulRight x + ev + ev.comp adj) -
    ((∫ s in Ioi t, heatKernel s x / s ^ 3) / 8) • ((innerSL ℝ x).comp ev).smulRight x

/-- The defining formula of the Oseen kernel. -/
theorem oseenKernel_apply (t : ℝ) (x : E) (A : E →L[ℝ] E) :
    oseenKernel t x A = (-(heatKernel t x / (2 * t))) • A x +
      ((∫ s in Ioi t, heatKernel s x / s ^ 2) / 4) •
        (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • x + A x + ContinuousLinearMap.adjoint A x) -
      ((∫ s in Ioi t, heatKernel s x / s ^ 3) / 8 * ⟪x, A x⟫) • x :=
  by simp only [oseenKernel, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, traceCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearEquiv.coe_coe,
    starL'_apply, ContinuousLinearMap.star_eq_adjoint, innerSL_apply_apply, mul_smul]

/-- The Oseen kernel annihilates the identity matrix: `e^{tΔ} ℙ div (φ 1) = e^{tΔ} ℙ ∇φ = 0`. -/
@[simp]
theorem oseenKernel_apply_id {t : ℝ} (ht : 0 < t) (x : E) :
    oseenKernel t x (ContinuousLinearMap.id ℝ E) = 0 := by
  have h := integral_heatKernel_div_pow_succ_sub ht le_rfl x
  rw [oseenKernel_apply, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]
  set I₂ := ∫ s in Ioi t, heatKernel s x / s ^ 2
  set I₃ := ∫ s in Ioi t, heatKernel s x / s ^ 3
  have hc : -(heatKernel t x / (2 * t)) + I₂ / 4 * (Module.finrank ℝ E + 2) -
      I₃ / 8 * ‖x‖ ^ 2 = 0 := by
    rw [Nat.cast_one, pow_one] at h
    rw [mul_comm 2 t, ← div_div]
    linear_combination h / 2
  calc _ = (-(heatKernel t x / (2 * t)) + I₂ / 4 * (Module.finrank ℝ E + 2) -
        I₃ / 8 * ‖x‖ ^ 2) • x := by
        rw [Nat.cast_smul_eq_nsmul]
        module
    _ = 0 := by rw [hc, zero_smul]

/-- On the real line the Leray projection is zero, and so is the Oseen kernel. -/
theorem oseenKernel_eq_zero_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) {t : ℝ}
    (ht : 0 < t) (x : E) : oseenKernel t x = 0 := by
  ext1 A
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hE (A : E →ₗ[ℝ] E)
  have hA : A = c • ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.coe_injective
    rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id]
    exact hc
  rw [hA, map_smul, oseenKernel_apply_id ht, smul_zero, zero_apply]

/-- **Parabolic scaling of the Oseen kernel.** For `t > 0`,
`O_t(x) = (√t)⁻¹ ^ (d + 1) O_1((√t)⁻¹ • x)`, that is `O_t(x) = t^(-(d+1)/2) O_1(x/√t)`. -/
theorem oseenKernel_eq_smul_oseenKernel_one {t : ℝ} (ht : 0 < t) (x : E) :
    oseenKernel t x =
      (√t)⁻¹ ^ (Module.finrank ℝ E + 1) • oseenKernel 1 ((√t)⁻¹ • x) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ t = u ^ 2 := ⟨√t, sqrt_pos.2 ht, (sq_sqrt ht.le).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = u • y := ⟨u⁻¹ • x, (smul_inv_smul₀ hu.ne' x).symm⟩
  have hu0 : u ≠ 0 := hu.ne'
  ext1 A
  rw [smul_apply, oseenKernel_apply, oseenKernel_apply,
    integral_heatKernel_div_pow_eq_mul_integral_Ioi_one ht 2,
    integral_heatKernel_div_pow_eq_mul_integral_Ioi_one ht 3,
    heatKernel_eq_mul_heatKernel_one_smul ht.le]
  simp only [sqrt_sq hu.le, inv_smul_smul₀ hu.ne', map_smul, real_inner_smul_left,
    real_inner_smul_right]
  rw [pow_succ u⁻¹ (Module.finrank ℝ E)]
  set c := u⁻¹ ^ Module.finrank ℝ E
  set I₂ := ∫ s in Ioi 1, heatKernel s y / s ^ 2
  set I₃ := ∫ s in Ioi 1, heatKernel s y / s ^ 3
  match_scalars <;> field_simp

/-- **The Oseen kernel is smooth** in the space variable at every positive time. -/
theorem contDiff_oseenKernel {t : ℝ} (ht : 0 < t) {n : ℕ∞} :
    ContDiff ℝ n (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) := by
  refine contDiff_clm_apply_iff.2 fun A => ?_
  simp only [oseenKernel_apply]
  have h2 := contDiff_integral_heatKernel_div_pow (E := E) ht le_rfl (k := n)
  have h3 := contDiff_integral_heatKernel_div_pow (E := E) ht (by norm_num : 2 ≤ 3) (k := n)
  have hK := contDiff_heatKernel (E := E) (k := n) t
  have hin : ContDiff ℝ n fun x => ⟪x, A x⟫ := contDiff_id.inner ℝ A.contDiff
  have hadj : ContDiff ℝ n (ContinuousLinearMap.adjoint A) := ContinuousLinearMap.contDiff _
  fun_prop

/-- The Oseen kernel is continuous in the space variable at every positive time. -/
theorem continuous_oseenKernel {t : ℝ} (ht : 0 < t) :
    Continuous (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) :=
  (contDiff_oseenKernel ht (n := 0)).continuous

/-- The symbol calculus behind the decay of the Oseen kernel: multiplying the scalar symbols `a`,
`b` and `c` by maps that are linear, linear and cubic in `x` raises their orders by `1`, `1` and
`3`. The space `V` of matrices is kept abstract because instance search does not see through the
nested operator space `(E →L[ℝ] E) →L[ℝ] E`. -/
private theorem isSymbolAtInfinity_smul_add_smul_sub_smul {F V : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c : F → ℝ} {k : ℕ} {ℓ : ℝ}
    (L M : F →L[ℝ] V →L[ℝ] F) (B : F →L[ℝ] F →L[ℝ] V →L[ℝ] ℝ)
    (ha : IsSymbolAtInfinity k (ℓ - 1) a) (hb : IsSymbolAtInfinity k (ℓ - 1) b)
    (hc : IsSymbolAtInfinity k (ℓ - 3) c) :
    IsSymbolAtInfinity k ℓ fun x => a x • L x + b x • M x - c x • (B x x).smulRight x := by
  have hid := (ContinuousLinearMap.id ℝ F).isSymbolAlong (l := cobounded F) (n := k)
  have hC := hc.smul
    ((hid.bilinear hid B).bilinear hid (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V F))
  have hL := ha.smul L.isSymbolAlong
  have hM := hb.smul M.isSymbolAlong
  rw [sub_add_cancel] at hL hM
  rw [show ℓ - 3 + (1 + 1 + 1) = ℓ by ring] at hC
  exact (hL.add hM).sub hC

/-- **The Oseen kernel is a symbol of order `-(d + 1)` at infinity**: for `t > 0`, its `j`-th
derivative is `O(‖x‖^(-(d + 1) - j))` as `x → ∞`, for every `j`. -/
theorem isSymbolAtInfinity_oseenKernel {t : ℝ} (ht : 0 < t) (k : ℕ) :
    IsSymbolAtInfinity k (-(Module.finrank ℝ E + 1 : ℝ))
      (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  have h2 := isSymbolAtInfinity_integral_heatKernel_div_pow (E := E) ht le_rfl k
  have h3 := isSymbolAtInfinity_integral_heatKernel_div_pow (E := E) ht (by norm_num : 2 ≤ 3) k
  rw [← hd, show -(d + 2 * (2 : ℕ) - 2) = -(d + 1) - 1 by push_cast; ring] at h2
  rw [← hd, show -(d + 2 * (3 : ℕ) - 2) = -(d + 1) - 3 by push_cast; ring] at h3
  -- The heat equation writes the heat term through the two time integrals.
  have hK : IsSymbolAtInfinity k (-(d + 1) - 1) fun x : E => -(heatKernel t x / (2 * t)) := by
    have hid := (ContinuousLinearMap.id ℝ E).isSymbolAlong (l := cobounded E) (n := k)
    have hsq := (hid.bilinear hid (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).mul h3
    rw [show 1 + 1 + (-(d + 1) - 3) = -(d + 1) - 1 by ring] at hsq
    convert (hsq.const_smul (1 / 8 : ℝ)).sub (h2.const_smul ((d + 2) / 4)) using 1
    ext x
    have hx : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    have h := integral_heatKernel_div_pow_succ_sub ht le_rfl x
    rw [Nat.cast_one, pow_one, ← hd] at h
    simp only [smul_eq_mul, ContinuousLinearMap.id_apply, hx]
    rw [mul_comm 2 t, ← div_div, ← h]
    ring
  let ev : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
  let M : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E →L[ℝ] E) E (traceCLM ℝ E) + ev +
      ((ContinuousLinearMap.compL ℝ (E →L[ℝ] E) (E →L[ℝ] E) E).flip
        (starL' ℝ).toContinuousLinearMap).comp ev
  let B : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (E →L[ℝ] E) E ℝ).flip.comp ev).flip.comp
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
  have h := isSymbolAtInfinity_smul_add_smul_sub_smul (V := E →L[ℝ] E) ev M B hK
    (h2.const_smul (1 / 4 : ℝ)) (h3.const_smul (1 / 8 : ℝ))
  convert h using 1
  ext x A
  simp [oseenKernel_apply, ev, M, B, ContinuousLinearMap.star_eq_adjoint, div_eq_inv_mul,
    mul_smul]

/-- Rescaling a derivative bound: if `f(x) = u⁻¹ ^ m g(u⁻¹ x)` and
`‖D^k g(y)‖ ≤ C (1 + ‖y‖)^(-m - k)`, then `‖D^k f(x)‖ ≤ C (‖x‖ + u)^(-(m + k))`. The target space is
kept abstract because instance search fails on the multilinear maps into the nested operator space
`(E →L[ℝ] E) →L[ℝ] E`. -/
private theorem norm_iteratedFDeriv_le_of_eq_smul_comp_smul {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : F → G} {k m : ℕ} {C u : ℝ}
    (hu : 0 < u) (hg : ContDiff ℝ k g) (hfg : ∀ x, f x = u⁻¹ ^ m • g (u⁻¹ • x))
    (hC : ∀ y, ‖iteratedFDeriv ℝ k g y‖ ≤ C * (1 + ‖y‖) ^ (-(m : ℝ) - k)) (x : F) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ C * (‖x‖ + u) ^ (-(m + k : ℝ)) := by
  have hsmooth : ContDiffAt ℝ k (fun y => g (u⁻¹ • y)) x :=
    (hg.comp (contDiff_const_smul _)).contDiffAt
  have hpow : u⁻¹ ^ (m + k) = u ^ (-(m + k : ℝ)) := by
    rw [rpow_neg hu.le, inv_pow, ← rpow_natCast, Nat.cast_add]
  have hnorm : u * (1 + ‖u⁻¹ • x‖) = ‖x‖ + u := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hu.le]
    field_simp
    ring
  rw [funext hfg, iteratedFDeriv_const_smul_apply' hsmooth, iteratedFDeriv_comp_const_smul _ hg,
    smul_smul, ← pow_add, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hu.le]
  calc u⁻¹ ^ (m + k) * ‖iteratedFDeriv ℝ k g (u⁻¹ • x)‖
      ≤ u⁻¹ ^ (m + k) * (C * (1 + ‖u⁻¹ • x‖) ^ (-(m : ℝ) - k)) := by
        gcongr
        exact hC _
    _ = C * (‖x‖ + u) ^ (-(m + k : ℝ)) := by
        rw [hpow, mul_left_comm, ← neg_add', ← mul_rpow hu.le (by positivity), hnorm]

/-- **Pointwise bounds on the derivatives of the Oseen kernel.** For every `k` there is a constant
`C`, independent of `t` and `x`, such that `‖D^k O_t(x)‖ ≤ C (‖x‖ + √t)^(-(d + 1 + k))` for all
`t > 0` and `x`. -/
theorem exists_norm_iteratedFDeriv_oseenKernel_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E,
      ‖iteratedFDeriv ℝ k (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) x‖ ≤
        C * (‖x‖ + √t) ^ (-(Module.finrank ℝ E + 1 + k : ℝ)) := by
  have hO := contDiff_oseenKernel (E := E) one_pos (n := k)
  obtain ⟨C, hC⟩ :=
    (isSymbolAtInfinity_oseenKernel (E := E) one_pos k).exists_norm_iteratedFDeriv_le hO le_rfl
  refine ⟨C, by simpa using (norm_nonneg _).trans (hC 0), fun t ht x => ?_⟩
  simpa using norm_iteratedFDeriv_le_of_eq_smul_comp_smul (m := Module.finrank ℝ E + 1)
    (sqrt_pos.2 ht) hO (oseenKernel_eq_smul_oseenKernel_one ht) (by simpa using hC) x

/-- **Pointwise bound on the Oseen kernel.** There is a constant `C`, independent of `t` and `x`,
such that `‖O_t(x)‖ ≤ C (‖x‖ + √t)^(-(d + 1))` for all `t > 0` and `x`. -/
theorem exists_norm_oseenKernel_le :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E,
      ‖oseenKernel t x‖ ≤ C * (‖x‖ + √t) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  simpa using exists_norm_iteratedFDeriv_oseenKernel_le (E := E) 0

variable [MeasurableSpace E] [BorelSpace E]

/-- **`Lʳ` bounds on the Oseen kernel.** There is a constant `C`, independent of `t` and `r`,
such that `‖O_t‖_r ≤ C t^(-1/2 - (d/2)(1 - 1/r))` for all `t > 0` and `1 ≤ r ≤ ∞`.
At `r = 1` this is the integrability `‖O_t‖₁ ≤ C t^(-1/2)`. -/
theorem exists_eLpNorm_oseenKernel_le :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃r : ℝ≥0∞⦄, 1 ≤ r →
      eLpNorm (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) r volume ≤
        ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 * (1 - 1 / r.toReal))) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_norm_oseenKernel_le (E := E)
  obtain ⟨M, hM, hMb⟩ := exists_eLpNorm_rpow_neg_norm_add_le (volume : Measure E)
    (s := Module.finrank ℝ E + 1) (by linarith)
  refine ⟨C₀ * M, by positivity, fun t ht r hr => ?_⟩
  -- The weight's scaling exponent at `c = √t`.
  have hexp : √t ^ ((Module.finrank ℝ E : ℝ) / r.toReal - (Module.finrank ℝ E + 1)) =
      t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 * (1 - 1 / r.toReal)) := by
    rw [sqrt_eq_rpow, ← rpow_mul ht.le]
    congr 1
    ring
  have hm : AEStronglyMeasurable (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) volume :=
    (continuous_oseenKernel ht).aestronglyMeasurable
  calc eLpNorm (oseenKernel t : E → (E →L[ℝ] E) →L[ℝ] E) r volume
      ≤ eLpNorm (C₀ • fun x : E => (‖x‖ + √t) ^ (-(Module.finrank ℝ E + 1 : ℝ))) r volume := by
        -- Naming the codomain fixes the operator-norm topology before `hm` is checked.
        refine eLpNorm_mono_real (F := (E →L[ℝ] E) →L[ℝ] E) hm fun x => ?_
        rw [Pi.smul_apply, smul_eq_mul]
        exact hb ht x
    _ ≤ _ := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC₀, mul_assoc,
          ENNReal.ofReal_mul hC₀, ← hexp]
        gcongr
        exact hMb (sqrt_pos.2 ht) hr

/-- **The `Lᵖ`–`L^q` estimate for `e^{tΔ} ℙ div`.** There is a constant `C`, independent of `t`,
`p`, `q` and `F`, such that, for all `t > 0`, all `1 ≤ p ≤ q ≤ ∞` and every matrix field `F`,
`‖O_t ⋆ F‖_q ≤ C t^(-1/2 - (d/2)(1/p - 1/q)) ‖F‖_p`. The endpoints `p = 1` and `q = ∞` are
included, although for `d ≥ 2` the Leray projection alone is unbounded there. -/
theorem exists_eLpNorm_oseenKernel_convolution_le :
    ∃ C, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃p q : ℝ≥0∞⦄, 1 ≤ p → p ≤ q →
      ∀ ⦃F : E → E →L[ℝ] E⦄, AEStronglyMeasurable F volume →
        eLpNorm (convolution (𝕜 := ℝ) (oseenKernel t) F
            (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) volume) q volume ≤
          ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 *
            (1 / p.toReal - 1 / q.toReal))) * eLpNorm F p volume := by
  obtain ⟨C, hC, hb⟩ := exists_eLpNorm_oseenKernel_le (E := E)
  refine ⟨C, hC, fun t ht p q hp hpq F hF => ?_⟩
  -- Young's inequality with the exponent `r` given by `1/r + 1/p = 1 + 1/q`.
  obtain ⟨hr, hrp, he⟩ := ENNReal.inv_one_add_inv_sub_inv_spec hp hpq
  set r : ℝ≥0∞ := (1 + q⁻¹ - p⁻¹)⁻¹
  -- The spaces are named, and the kernel's measurability is elaborated last, because unifying
  -- the operator-norm topology with the topology of the operator space needs them fixed first.
  have h := eLpNorm_convolution_le_of_inv_add_inv_eq (𝕜 := ℝ) (μ := volume)
    (E := (E →L[ℝ] E) →L[ℝ] E) (E' := E →L[ℝ] E) (F := E)
    (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) hr hp hrp
    (by exact (continuous_oseenKernel ht).aestronglyMeasurable) hF
  calc _ ≤ _ := h
    _ ≤ 1 * ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ) - Module.finrank ℝ E / 2 *
          (1 - 1 / r.toReal))) * eLpNorm F p volume := by
        gcongr
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le
        · exact hb ht hr
    _ = _ := by rw [one_mul, he]

end Kernel

end TauCeti
