/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Drift
public import TauCeti.Analysis.PDE.FredholmAlternative.Interval

/-!
# Constant drifts, exponential weights and the adjoint kernel

Let `Ω ⊆ ℝⁿ` be a bounded open set, `A` a constant matrix, `w ∈ ℝⁿ` and `c ∈ ℝ`, and consider the
constant-coefficient operator

`L u = -div (A ∇u) + ⟪(A + Aᵀ) w, ∇u⟫ + c u`

with energy form `B` (`TauCeti.PDE.energyFormH1`). Every constant drift has this form when the
symmetric part of `A` is invertible, for instance when `A` is uniformly elliptic. Multiplication
by the weight `ρ(x) = e^{⟪w, x⟫}` removes the drift: for `v, ψ ∈ H¹₀(Ω)`,

`B(ρ v, ρ⁻¹ ψ) = B₀(v, ψ)`,

where `B₀` is the energy form of `L₀ v = -div (A ∇v) + (c + ⟪A w, w⟫) v`
(`TauCeti.PDE.energyFormH1_toEuclideanLin_add_transpose_eq_of_ae_eq_exp_inner`). Pointwise the two
integrands differ by `⟪A w, ∇(v ψ)⟫`, whose integral vanishes since the constant drift `A w` is
divergence free and `v` vanishes on the boundary
(`TauCeti.PDE.energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule`).

Since multiplication by `ρ` and by `ρ⁻¹` are mutually inverse automorphisms of `H¹₀(Ω)`, this
identifies the kernels of the two problems, `ker B = ρ · ker B₀`
(`TauCeti.PDE.forall_energyFormH1_toEuclideanLin_add_transpose_eq_zero_iff`), and their adjoint
kernels, `{z | ∀ v, B(v, z) = 0} = ρ⁻¹ · {ψ | ∀ v, B₀(v, ψ) = 0}`
(`TauCeti.PDE.forall_energyFormH1_toEuclideanLin_add_transpose_flip_eq_zero_iff`). With the Fredholm
alternative this gives the solvability of the Dirichlet problem `L u = f`, `u ∈ H¹₀(Ω)`, for
uniformly elliptic `A`: it is solvable exactly when `∫_Ω f ρ⁻¹ ψ = 0` for every `ψ` in the adjoint
kernel of `B₀` (`TauCeti.PDE.exists_isWeakSolutionDirichlet_toEuclideanLin_add_transpose_iff`).

## The kernel and the adjoint kernel differ

The Fredholm compatibility condition is a condition against the **adjoint** kernel, which for a
non-symmetric form need not be the kernel. On `(0, π)` with `A = 1` and `w = β`, the operator

`L u = -u'' + 2 β u' - (1 + β²) u`

has `L₀ = -d²/dx² - 1`, whose Dirichlet kernel is spanned by `sin x`. So the kernel of `L` is
spanned by `e^{β x} sin x`
(`forall_energyFormH1_drift_eq_zero_iff_exists_value_ae_eq_intervalDomain_zero_pi`),
its adjoint kernel by `e^{-β x} sin x`
(`forall_energyFormH1_drift_flip_eq_zero_iff_exists_value_ae_eq_intervalDomain_zero_pi`),
and `L u = f` is solvable exactly when `∫_0^π f(x) e^{-β x} sin x dx = 0`
(`exists_isWeakSolutionDirichlet_drift_iff_setIntegral_eq_zero_intervalDomain_zero_pi`).
For `β ≠ 0` the two functions are not proportional, so by the equality case of the Cauchy–Schwarz
inequality there is an `f ∈ L²(0, π)` orthogonal to the kernel for which the problem has no solution
(`exists_forall_inner_eq_zero_and_not_exists_isWeakSolutionDirichlet_intervalDomain_zero_pi`),
and an `f` for which it is solvable although `f` is not orthogonal to the kernel
(`exists_isWeakSolutionDirichlet_and_exists_inner_ne_zero_intervalDomain_zero_pi`).
A compatibility condition stated against the kernel is neither necessary nor sufficient.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 6.2.3, Theorem 4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.6.
-/

public section

noncomputable section

open Bornology MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Matrix Real

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-! ### Multiplication by the weight -/

/-- On a bounded open set, `e^{⟪w, x⟫} u ∈ H¹(Ω)` for `u ∈ H¹(Ω)`, with weak gradient
`e^{⟪w, x⟫} (∇u + u w)`, and it lies in `H¹₀(Ω)` when `u` does. -/
private theorem exists_value_ae_eq_exp_inner_mul (hΩ : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (w : EuclideanSpace ℝ ι) (u : W1p mu Omega 2) :
    ∃ U : W1p mu Omega 2, (u ∈ w1p0Submodule mu Omega 2 → U ∈ w1p0Submodule mu Omega 2) ∧
      W1p.value U =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value u x) ∧
      W1p.gradient U =ᵐ[mu.restrict Omega]
        (fun x ↦ Real.exp ⟪w, x⟫_ℝ • (W1p.gradient u x + W1p.value u x • w)) := by
  have hρ : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ ι ↦ Real.exp ⟪w, y⟫_ℝ :=
    Real.contDiff_exp.comp (innerSL ℝ w).contDiff
  have hgrad : ∀ x, ∇ (fun y ↦ Real.exp ⟪w, y⟫_ℝ) x = Real.exp ⟪w, x⟫_ℝ • w := fun x ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((innerSL ℝ w).hasFDerivAt (x := x)).exp.congr_fderiv ?_
    ext y
    simp
  -- On `Ω ⊆ closedBall 0 R`, both `e^{⟪w, x⟫}` and its gradient are at most `M`.
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  have hb : ∀ x ∈ Omega, Real.exp ⟪w, x⟫_ℝ ≤ Real.exp (‖w‖ * R) := fun x hx ↦
    Real.exp_le_exp.2 ((real_inner_le_norm w x).trans
      (mul_le_mul_of_nonneg_left (by simpa using hR hx) (norm_nonneg w)))
  have hM : 0 ≤ (1 + ‖w‖) * Real.exp (‖w‖ * R) := by positivity
  have hρM : ∀ x ∈ Omega, |Real.exp ⟪w, x⟫_ℝ| ≤ (1 + ‖w‖) * Real.exp (‖w‖ * R) := fun x hx ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    nlinarith [hb x hx, Real.exp_pos (‖w‖ * R), norm_nonneg w]
  have hgradM : ∀ x ∈ Omega, ‖∇ (fun y ↦ Real.exp ⟪w, y⟫_ℝ) x‖ ≤
      (1 + ‖w‖) * Real.exp (‖w‖ * R) := fun x hx ↦ by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    nlinarith [hb x hx, Real.exp_pos (‖w‖ * R), norm_nonneg w, Real.exp_pos ⟪w, x⟫_ℝ]
  refine ⟨W1p.contDiffSMul _ hρ hM hρM hgradM u, W1p.contDiffSMul_mem_w1p0Submodule _ hM hρM hgradM,
    (W1p.value_contDiffSMul_ae _ hM hρM hgradM u).mono fun x hx ↦ by rw [hx, smul_eq_mul], ?_⟩
  filter_upwards [W1p.gradient_contDiffSMul_ae hρ hM hρM hgradM u] with x hx
  rw [hx, hgrad, smul_add, smul_comm (W1p.value u x)]

/-- If `V = e^{⟪w, x⟫} U` in `H¹(Ω)`, then `U = e^{-⟪w, x⟫} V`, with the corresponding weak
gradients. -/
private theorem ae_eq_exp_inner_neg_mul {U V : W1p mu Omega 2} {w : EuclideanSpace ℝ ι}
    (hv : W1p.value V =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value U x))
    (hg : W1p.gradient V =ᵐ[mu.restrict Omega]
      (fun x ↦ Real.exp ⟪w, x⟫_ℝ • (W1p.gradient U x + W1p.value U x • w))) :
    W1p.value U =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪-w, x⟫_ℝ * W1p.value V x) ∧
      W1p.gradient U =ᵐ[mu.restrict Omega]
        (fun x ↦ Real.exp ⟪-w, x⟫_ℝ • (W1p.gradient V x + W1p.value V x • -w)) := by
  have hexp : ∀ x, Real.exp ⟪-w, x⟫_ℝ * Real.exp ⟪w, x⟫_ℝ = 1 := fun x ↦ by
    rw [← Real.exp_add, inner_neg_left, neg_add_cancel, Real.exp_zero]
  refine ⟨hv.mono fun x hx ↦ ?_, (hv.and hg).mono fun x hx ↦ ?_⟩
  · beta_reduce at hx ⊢
    rw [hx, ← mul_assoc, hexp, one_mul]
  · beta_reduce at hx ⊢
    rw [hx.1, hx.2]
    simp only [smul_add, smul_smul, ← mul_assoc, hexp, one_mul, one_smul, smul_neg]
    abel

/-! ### Removing the drift -/

variable [DecidableEq ι]

/-- The integrands of `B(ρ v, ρ⁻¹ ψ)` and `B₀(v, ψ)` differ by `⟪A w, ∇(v ψ)⟫`. -/
private theorem energyFormH1_toEuclideanLin_add_transpose_eq {U Φ v ψ : W1p mu Omega 2}
    {A : Matrix ι ι ℝ} {w : EuclideanSpace ℝ ι} (c : ℝ)
    (hUv : W1p.value U =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value v x))
    (hUg : W1p.gradient U =ᵐ[mu.restrict Omega]
      (fun x ↦ Real.exp ⟪w, x⟫_ℝ • (W1p.gradient v x + W1p.value v x • w)))
    (hΦv : W1p.value Φ =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪-w, x⟫_ℝ * W1p.value ψ x))
    (hΦg : W1p.gradient Φ =ᵐ[mu.restrict Omega]
      (fun x ↦ Real.exp ⟪-w, x⟫_ℝ • (W1p.gradient ψ x + W1p.value ψ x • -w))) :
    energyFormH1 (fun _ ↦ A) (fun _ ↦ Matrix.toEuclideanLin (A + Aᵀ) w) (fun _ ↦ c) U Φ =
      energyFormH1 (fun _ ↦ A) 0 (fun _ ↦ c + ⟪Matrix.toEuclideanLin A w, w⟫_ℝ) v ψ +
        (energyFormH1 0 (fun _ ↦ Matrix.toEuclideanLin A w) 0 v ψ +
          energyFormH1 0 (fun _ ↦ Matrix.toEuclideanLin A w) 0 ψ v) := by
  have hint : ∀ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (u u' : W1p mu Omega 2),
      Integrable (fun x ↦ energyIntegrand A b c (jetField u x) (jetField u' x))
        (mu.restrict Omega) := fun A b c u u' ↦
    integrable_energyIntegrand_jetField (a := fun _ ↦ A) (b := fun _ ↦ b) (c := fun _ ↦ c)
      (by beta_reduce; exact memLp_top_const (μ := mu.restrict Omega) (energyIntegrand A b c))
      u u'
  rw [energyFormH1_def, energyFormH1_def, energyFormH1_def, energyFormH1_def]
  simp only [Pi.zero_apply]
  have hvψ := hint 0 (Matrix.toEuclideanLin A w) 0 v ψ
  have hψv := hint 0 (Matrix.toEuclideanLin A w) 0 ψ v
  rw [← integral_add hvψ hψv]
  refine (integral_congr_ae ?_).trans
    (integral_add (hint A 0 (c + ⟪Matrix.toEuclideanLin A w, w⟫_ℝ) v ψ) (hvψ.add hψv))
  filter_upwards [hUv, hUg, hΦv, hΦg] with x h1 h2 h3 h4
  have hleft : ∀ η, matrixBilinearForm A η w = ⟪Matrix.toEuclideanLin A w, η⟫_ℝ := fun η ↦ by
    simp [matrixBilinearForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
  have hright : ∀ ξ, matrixBilinearForm A w ξ = ⟪Matrix.toEuclideanLin Aᵀ w, ξ⟫_ℝ := fun ξ ↦ by
    simp [matrixBilinearForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hdiag : ⟪Matrix.toEuclideanLin Aᵀ w, w⟫_ℝ = ⟪Matrix.toEuclideanLin A w, w⟫_ℝ := by
    rw [← hright, hleft]
  have hzero : ∀ η ξ : EuclideanSpace ℝ ι, matrixBilinearForm (0 : Matrix ι ι ℝ) η ξ = 0 :=
    fun η ξ ↦ by simp
  simp only [energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply, h1, h2, h3, h4,
    hzero, map_add, map_smul, map_neg, add_apply, FunLike.coe_smul, neg_apply, Pi.smul_apply,
    smul_eq_mul, hleft, hright, LinearMap.add_apply, inner_add_left, inner_neg_left,
    inner_zero_left, hdiag, smul_neg, zero_mul, add_zero, zero_add]
  rw [Real.exp_neg]
  have := Real.exp_pos ⟪w, x⟫_ℝ
  field_simp
  ring

/-- **A constant drift is removed by an exponential weight.** On a bounded open set, let
`B` be the energy form of `-div (A ∇u) + ⟪(A + Aᵀ) w, ∇u⟫ + c u` and `B₀` that of
`-div (A ∇v) + (c + ⟪A w, w⟫) v`, for a constant matrix `A`, `w ∈ ℝⁿ` and `c ∈ ℝ`. If
`U = e^{⟪w, x⟫} v` and `Φ = e^{-⟪w, x⟫} ψ` in `H¹(Ω)`, with the corresponding weak gradients, and
one of `v` and `ψ` lies in `H¹₀(Ω)`, then `B(U, Φ) = B₀(v, ψ)`. -/
theorem energyFormH1_toEuclideanLin_add_transpose_eq_of_ae_eq_exp_inner
    {U Φ v ψ : W1p mu Omega 2} {A : Matrix ι ι ℝ} {w : EuclideanSpace ℝ ι} (c : ℝ)
    (hvψ : v ∈ w1p0Submodule mu Omega 2 ∨ ψ ∈ w1p0Submodule mu Omega 2)
    (hUv : W1p.value U =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value v x))
    (hUg : W1p.gradient U =ᵐ[mu.restrict Omega]
      (fun x ↦ Real.exp ⟪w, x⟫_ℝ • (W1p.gradient v x + W1p.value v x • w)))
    (hΦv : W1p.value Φ =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪-w, x⟫_ℝ * W1p.value ψ x))
    (hΦg : W1p.gradient Φ =ᵐ[mu.restrict Omega]
      (fun x ↦ Real.exp ⟪-w, x⟫_ℝ • (W1p.gradient ψ x + W1p.value ψ x • -w))) :
    energyFormH1 (fun _ ↦ A) (fun _ ↦ Matrix.toEuclideanLin (A + Aᵀ) w) (fun _ ↦ c) U Φ =
      energyFormH1 (fun _ ↦ A) 0 (fun _ ↦ c + ⟪Matrix.toEuclideanLin A w, w⟫_ℝ) v ψ := by
  rw [energyFormH1_toEuclideanLin_add_transpose_eq c hUv hUg hΦv hΦg, add_eq_left]
  rcases hvψ with h | h
  · rw [energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule _ h, neg_add_cancel]
  · rw [energyFormH1_zero_const_eq_neg_of_mem_w1p0Submodule _ h, add_neg_cancel]

/-- **The kernel of an operator with a constant drift.** On a bounded open set, `u ∈ H¹₀(Ω)` is a
weak solution of `-div (A ∇u) + ⟪(A + Aᵀ) w, ∇u⟫ + c u = 0` exactly when `u = e^{⟪w, x⟫} v` for a
weak solution `v ∈ H¹₀(Ω)` of `-div (A ∇v) + (c + ⟪A w, w⟫) v = 0`. -/
theorem forall_energyFormH1_toEuclideanLin_add_transpose_eq_zero_iff
    (hΩ : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (A : Matrix ι ι ℝ)
    (w : EuclideanSpace ℝ ι) (c : ℝ) (u : W1p0 mu Omega 2) :
    (∀ φ : W1p0 mu Omega 2, energyFormH1 (fun _ ↦ A) (fun _ ↦ Matrix.toEuclideanLin (A + Aᵀ) w)
        (fun _ ↦ c) (u : W1p mu Omega 2) (φ : W1p mu Omega 2) = 0) ↔
      ∃ v : W1p0 mu Omega 2, (∀ ψ : W1p0 mu Omega 2, energyFormH1 (fun _ ↦ A) 0
          (fun _ ↦ c + ⟪Matrix.toEuclideanLin A w, w⟫_ℝ) (v : W1p mu Omega 2)
          (ψ : W1p mu Omega 2) = 0) ∧
        W1p.value (u : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
          fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x := by
  constructor
  · intro hu
    obtain ⟨V, hV0, hVv, hVg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ (-w)
      (u : W1p mu Omega 2)
    obtain ⟨huv, hug⟩ := ae_eq_exp_inner_neg_mul hVv hVg
    rw [neg_neg] at huv hug
    refine ⟨⟨V, hV0 u.property⟩, fun ψ ↦ ?_, huv⟩
    obtain ⟨Φ, hΦ0, hΦv, hΦg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ (-w)
      (ψ : W1p mu Omega 2)
    rw [← energyFormH1_toEuclideanLin_add_transpose_eq_of_ae_eq_exp_inner c
      (.inl (hV0 u.property)) huv hug hΦv hΦg]
    exact hu ⟨Φ, hΦ0 ψ.property⟩
  · rintro ⟨v, hv, huv⟩ φ
    obtain ⟨U, -, hUv, hUg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ w
      (v : W1p mu Omega 2)
    have hUu : U = (u : W1p mu Omega 2) := W1p.ext_value (Lp.ext (hUv.trans huv.symm))
    obtain ⟨Ψ, hΨ0, hΨv, hΨg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ w
      (φ : W1p mu Omega 2)
    obtain ⟨hφv, hφg⟩ := ae_eq_exp_inner_neg_mul hΨv hΨg
    rw [← hUu, energyFormH1_toEuclideanLin_add_transpose_eq_of_ae_eq_exp_inner c (.inl v.property)
      hUv hUg hφv hφg]
    exact hv ⟨Ψ, hΨ0 φ.property⟩

/-- **The adjoint kernel of an operator with a constant drift.** On a bounded open set,
`u ∈ H¹₀(Ω)` is a weak solution of the homogeneous adjoint problem, `B(φ, u) = 0` for every
`φ ∈ H¹₀(Ω)`, where `B` is the energy form of `-div (A ∇u) + ⟪(A + Aᵀ) w, ∇u⟫ + c u`, exactly when
`u = e^{-⟪w, x⟫} v` for a weak solution `v ∈ H¹₀(Ω)` of the homogeneous adjoint problem of
`-div (A ∇v) + (c + ⟪A w, w⟫) v`. The weights of the kernel and of the adjoint kernel are
reciprocal. -/
theorem forall_energyFormH1_toEuclideanLin_add_transpose_flip_eq_zero_iff
    (hΩ : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (A : Matrix ι ι ℝ)
    (w : EuclideanSpace ℝ ι) (c : ℝ) (u : W1p0 mu Omega 2) :
    (∀ φ : W1p0 mu Omega 2, energyFormH1 (fun _ ↦ A) (fun _ ↦ Matrix.toEuclideanLin (A + Aᵀ) w)
        (fun _ ↦ c) (φ : W1p mu Omega 2) (u : W1p mu Omega 2) = 0) ↔
      ∃ v : W1p0 mu Omega 2, (∀ ψ : W1p0 mu Omega 2, energyFormH1 (fun _ ↦ A) 0
          (fun _ ↦ c + ⟪Matrix.toEuclideanLin A w, w⟫_ℝ) (ψ : W1p mu Omega 2)
          (v : W1p mu Omega 2) = 0) ∧
        W1p.value (u : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
          fun x ↦ Real.exp (-⟪w, x⟫_ℝ) * W1p.value (v : W1p mu Omega 2) x := by
  simp only [← inner_neg_left]
  constructor
  · intro hu
    obtain ⟨V, hV0, hVv, hVg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ w
      (u : W1p mu Omega 2)
    obtain ⟨huv, hug⟩ := ae_eq_exp_inner_neg_mul hVv hVg
    refine ⟨⟨V, hV0 u.property⟩, fun ψ ↦ ?_, huv⟩
    obtain ⟨Φ, hΦ0, hΦv, hΦg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ w
      (ψ : W1p mu Omega 2)
    rw [← energyFormH1_toEuclideanLin_add_transpose_eq_of_ae_eq_exp_inner c (.inl ψ.property)
      hΦv hΦg huv hug]
    exact hu ⟨Φ, hΦ0 ψ.property⟩
  · rintro ⟨v, hv, huv⟩ φ
    obtain ⟨U, -, hUv, hUg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ (-w)
      (v : W1p mu Omega 2)
    have hUu : U = (u : W1p mu Omega 2) := W1p.ext_value (Lp.ext (hUv.trans huv.symm))
    obtain ⟨Ψ, hΨ0, hΨv, hΨg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ (-w)
      (φ : W1p mu Omega 2)
    obtain ⟨hφv, hφg⟩ := ae_eq_exp_inner_neg_mul hΨv hΨg
    rw [neg_neg] at hφv hφg
    rw [← hUu, energyFormH1_toEuclideanLin_add_transpose_eq_of_ae_eq_exp_inner c
      (.inl (hΨ0 φ.property)) hφv hφg hUv hUg]
    exact hv ⟨Ψ, hΨ0 φ.property⟩

/-- **The compatibility condition for an operator with a constant drift.** On a bounded open set,
let `A` be a uniformly elliptic constant matrix. The Dirichlet problem
`-div (A ∇u) + ⟪(A + Aᵀ) w, ∇u⟫ + c u = f` in `Ω`, `u = 0` on `∂Ω`, with `f ∈ L²(Ω)`, has a weak
solution exactly when `∫_Ω f e^{-⟪w, x⟫} v = 0` for every weak solution `v ∈ H¹₀(Ω)` of the
homogeneous adjoint problem of the drift-free operator `-div (A ∇v) + (c + ⟪A w, w⟫) v`. -/
theorem exists_isWeakSolutionDirichlet_toEuclideanLin_add_transpose_iff
    (hΩ : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {A : Matrix ι ι ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun _ ↦ A) lam Lam)
    (w : EuclideanSpace ℝ ι) (c : ℝ) (f : Lp ℝ 2 (mu.restrict Omega)) :
    (∃ u : W1p0 mu Omega 2, IsWeakSolutionDirichlet (fun _ ↦ A)
        (fun _ ↦ Matrix.toEuclideanLin (A + Aᵀ) w) (fun _ ↦ c) f u) ↔
      ∀ v : W1p0 mu Omega 2, (∀ ψ : W1p0 mu Omega 2, energyFormH1 (fun _ ↦ A) 0
          (fun _ ↦ c + ⟪Matrix.toEuclideanLin A w, w⟫_ℝ) (ψ : W1p mu Omega 2)
          (v : W1p mu Omega 2) = 0) →
        ∫ x in Omega, f x * (Real.exp (-⟪w, x⟫_ℝ) * W1p.value (v : W1p mu Omega 2) x) ∂mu = 0 := by
  have h := hA.exists_forall_energyFormH1_eq_iff (mu := mu)
    (b := fun _ ↦ Matrix.toEuclideanLin (A + Aᵀ) w) (c := fun _ ↦ c) aestronglyMeasurable_const
    aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hΩ
    (dirichletForcing f)
  simp only [dirichletForcing_apply_eq_setIntegral] at h
  simp only [isWeakSolutionDirichlet_iff, h]
  constructor
  · intro H v hv
    obtain ⟨U, hU0, hUv, -⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ (-w)
      (v : W1p mu Omega 2)
    simp only [inner_neg_left] at hUv
    rw [← H ⟨U, hU0 v.property⟩
      ((forall_energyFormH1_toEuclideanLin_add_transpose_flip_eq_zero_iff hΩ A w c
        ⟨U, hU0 v.property⟩).2 ⟨v, hv, hUv⟩)]
    exact integral_congr_ae (hUv.mono fun x hx ↦ by simp only [hx])
  · intro H u hu
    obtain ⟨v, hv, huv⟩ :=
      (forall_energyFormH1_toEuclideanLin_add_transpose_flip_eq_zero_iff hΩ A w c u).1 hu
    rw [← H v hv]
    exact integral_congr_ae (huv.mono fun x hx ↦ by simp only [hx])

/-! ### The kernel and the adjoint kernel on `(0, π)` -/

section Interval

/-- The first Dirichlet sine mode of `(0, π)` is `sin x`. -/
private theorem sin_natCast_one_mul_pi (x : EuclideanSpace ℝ (Fin 1)) :
    Real.sin (((1 : ℕ) : ℝ) * π * (x 0 - 0) / (π - 0)) = Real.sin (x 0) := by
  rw [Nat.cast_one, one_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- The kernel of `-u'' - u` on `H¹₀(0, π)` is spanned by `sin x`. -/
private theorem forall_energyFormH1_neg_one_eq_zero_iff (v : W1p0 volume (intervalDomain 0 π) 2) :
    (∀ ψ : W1p0 volume (intervalDomain 0 π) 2, energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -1)
        (v : W1p volume (intervalDomain 0 π) 2) (ψ : W1p volume (intervalDomain 0 π) 2) = 0) ↔
      ∃ t : ℝ, W1p.value (v : W1p volume (intervalDomain 0 π) 2)
        =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ t * Real.sin (x 0) := by
  have h := forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain Real.pi_pos 1 v
  rw [show ((1 : ℕ) : ℝ) * π / (π - 0) = 1 by simp [Real.pi_ne_zero]] at h
  simpa only [one_pow, sin_natCast_one_mul_pi] using h

/-- The kernel of `-u'' - u` on `H¹₀(0, π)`, tested on the left. -/
private theorem forall_energyFormH1_neg_one_flip_eq_zero_iff
    (v : W1p0 volume (intervalDomain 0 π) 2) :
    (∀ ψ : W1p0 volume (intervalDomain 0 π) 2, energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -1)
        (ψ : W1p volume (intervalDomain 0 π) 2) (v : W1p volume (intervalDomain 0 π) 2) = 0) ↔
      ∃ t : ℝ, W1p.value (v : W1p volume (intervalDomain 0 π) 2)
        =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ t * Real.sin (x 0) := by
  simp only [energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one)
    (_ : W1p volume (intervalDomain 0 π) 2)]
  exact forall_energyFormH1_neg_one_eq_zero_iff v

/-- For `A = 1` and `w = β`, the drift `(A + Aᵀ) w` is `2 β` and the shifted mass is
`-(1 + β²) + β² = -1`. -/
private theorem toEuclideanLin_one_add_transpose_single (β : ℝ) :
    Matrix.toEuclideanLin ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1ᵀ) (EuclideanSpace.single 0 β) =
      EuclideanSpace.single 0 (2 * β) := by
  ext i
  fin_cases i
  simp [two_mul]

private theorem neg_one_add_sq_add_inner_toEuclideanLin_one_single (β : ℝ) :
    -(1 + β ^ 2) + ⟪Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (EuclideanSpace.single 0 β), EuclideanSpace.single 0 β⟫_ℝ = -1 := by
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, EuclideanSpace.inner_single_left, conj_trivial]
  simp
  ring

/-- **The kernel of `-u'' + 2βu' - (1 + β²) u` on `(0, π)`.** The weak solutions
`u ∈ H¹₀(0, π)` of the homogeneous Dirichlet problem are exactly the multiples of
`e^{β x} sin x`. -/
theorem forall_energyFormH1_drift_eq_zero_iff_exists_value_ae_eq_intervalDomain_zero_pi (β : ℝ)
    (u : W1p0 volume (intervalDomain 0 π) 2) :
    (∀ φ : W1p0 volume (intervalDomain 0 π) 2, energyFormH1 (fun _ ↦ 1)
        (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -(1 + β ^ 2))
        (u : W1p volume (intervalDomain 0 π) 2) (φ : W1p volume (intervalDomain 0 π) 2) = 0) ↔
      ∃ t : ℝ, W1p.value (u : W1p volume (intervalDomain 0 π) 2)
        =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ t * (Real.exp (β * x 0) * Real.sin (x 0)) := by
  rw [← toEuclideanLin_one_add_transpose_single,
    forall_energyFormH1_toEuclideanLin_add_transpose_eq_zero_iff isBounded_intervalDomain,
    neg_one_add_sq_add_inner_toEuclideanLin_one_single]
  simp only [EuclideanSpace.inner_single_left, conj_trivial]
  constructor
  · rintro ⟨v, hv, huv⟩
    obtain ⟨t, ht⟩ := (forall_energyFormH1_neg_one_eq_zero_iff v).1 hv
    refine ⟨t, ?_⟩
    filter_upwards [huv, ht] with x h1 h2
    rw [h1, h2]
    ring
  · rintro ⟨t, ht⟩
    obtain ⟨V, hV0, hVv, -⟩ := exists_value_ae_eq_exp_inner_mul (mu := volume)
      isBounded_intervalDomain (-EuclideanSpace.single 0 β)
      (u : W1p volume (intervalDomain 0 π) 2)
    simp only [inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial] at hVv
    have hexp : ∀ x : EuclideanSpace ℝ (Fin 1), Real.exp (-(β * x 0)) * Real.exp (β * x 0) = 1 :=
      fun x ↦ by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine ⟨⟨V, hV0 u.property⟩, (forall_energyFormH1_neg_one_eq_zero_iff _).2 ⟨t, ?_⟩, ?_⟩
    · filter_upwards [hVv, ht] with x h1 h2
      rw [h1, h2, mul_left_comm, ← mul_assoc (Real.exp _), hexp, one_mul]
    · filter_upwards [hVv] with x h1
      rw [h1, ← mul_assoc, mul_comm (Real.exp _), hexp, one_mul]

/-- **The adjoint kernel of `-u'' + 2βu' - (1 + β²) u` on `(0, π)`.** The weak solutions
`u ∈ H¹₀(0, π)` of the homogeneous adjoint problem, `B(φ, u) = 0` for every `φ ∈ H¹₀(0, π)`, are
exactly the multiples of `e^{-β x} sin x`. -/
theorem forall_energyFormH1_drift_flip_eq_zero_iff_exists_value_ae_eq_intervalDomain_zero_pi
    (β : ℝ) (u : W1p0 volume (intervalDomain 0 π) 2) :
    (∀ φ : W1p0 volume (intervalDomain 0 π) 2, energyFormH1 (fun _ ↦ 1)
        (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -(1 + β ^ 2))
        (φ : W1p volume (intervalDomain 0 π) 2) (u : W1p volume (intervalDomain 0 π) 2) = 0) ↔
      ∃ t : ℝ, W1p.value (u : W1p volume (intervalDomain 0 π) 2)
        =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ t * (Real.exp (-(β * x 0)) * Real.sin (x 0)) := by
  rw [← toEuclideanLin_one_add_transpose_single,
    forall_energyFormH1_toEuclideanLin_add_transpose_flip_eq_zero_iff isBounded_intervalDomain,
    neg_one_add_sq_add_inner_toEuclideanLin_one_single]
  simp only [EuclideanSpace.inner_single_left, conj_trivial]
  constructor
  · rintro ⟨v, hv, huv⟩
    obtain ⟨t, ht⟩ := (forall_energyFormH1_neg_one_flip_eq_zero_iff v).1 hv
    refine ⟨t, ?_⟩
    filter_upwards [huv, ht] with x h1 h2
    rw [h1, h2]
    ring
  · rintro ⟨t, ht⟩
    obtain ⟨V, hV0, hVv, -⟩ := exists_value_ae_eq_exp_inner_mul (mu := volume)
      isBounded_intervalDomain (EuclideanSpace.single 0 β) (u : W1p volume (intervalDomain 0 π) 2)
    simp only [EuclideanSpace.inner_single_left, conj_trivial] at hVv
    have hexp : ∀ x : EuclideanSpace ℝ (Fin 1), Real.exp (β * x 0) * Real.exp (-(β * x 0)) = 1 :=
      fun x ↦ by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    refine ⟨⟨V, hV0 u.property⟩, (forall_energyFormH1_neg_one_flip_eq_zero_iff _).2 ⟨t, ?_⟩, ?_⟩
    · filter_upwards [hVv, ht] with x h1 h2
      rw [h1, h2, mul_left_comm, ← mul_assoc (Real.exp _), hexp, one_mul]
    · filter_upwards [hVv] with x h1
      rw [h1, ← mul_assoc, mul_comm (Real.exp _), hexp, one_mul]

/-- **Solvability of `-u'' + 2βu' - (1 + β²) u = f` on `(0, π)`.** The Dirichlet problem with
`f ∈ L²(0, π)` has a weak solution exactly when `∫_0^π f(x) e^{-β x} sin x dx = 0`: the condition
is orthogonality to the adjoint kernel. -/
theorem exists_isWeakSolutionDirichlet_drift_iff_setIntegral_eq_zero_intervalDomain_zero_pi
    (β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1))))) :
    (∃ u : W1p0 volume (intervalDomain 0 π) 2, IsWeakSolutionDirichlet (fun _ ↦ 1)
        (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -(1 + β ^ 2)) f u) ↔
      ∫ x in intervalDomain 0 π, f x * (Real.exp (-(β * x 0)) * Real.sin (x 0)) = 0 := by
  rw [← toEuclideanLin_one_add_transpose_single,
    exists_isWeakSolutionDirichlet_toEuclideanLin_add_transpose_iff isBounded_intervalDomain
      (uniformlyEllipticOn_const_one_one _),
    neg_one_add_sq_add_inner_toEuclideanLin_one_single]
  simp only [EuclideanSpace.inner_single_left, conj_trivial]
  constructor
  · intro H
    obtain ⟨s, hs, -⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq Real.pi_pos 1
    simp only [sin_natCast_one_mul_pi] at hs
    refine (integral_congr_ae ?_).trans
      (H s ((forall_energyFormH1_neg_one_flip_eq_zero_iff s).2 ⟨1, by simpa using hs⟩))
    filter_upwards [hs] with x hx
    rw [hx]
  · intro H v hv
    obtain ⟨t, ht⟩ := (forall_energyFormH1_neg_one_flip_eq_zero_iff v).1 hv
    have hft : (fun x ↦ f x * (Real.exp (-(β * x 0)) *
        W1p.value (v : W1p volume (intervalDomain 0 π) 2) x))
          =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ t * (f x * (Real.exp (-(β * x 0)) * Real.sin (x 0))) := by
      filter_upwards [ht] with x hx
      rw [hx]
      ring
    rw [integral_congr_ae hft, integral_const_mul, H, mul_zero]

private theorem setIntegral_mul_eq_inner
    (F G : Lp ℝ 2 (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1))))) :
    ∫ x in intervalDomain 0 π, F x * G x = ⟪F, G⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [RCLike.inner_apply, mul_comm])

/-- A property that holds at most at one point of `(0, π)` does not hold almost everywhere
there. -/
private theorem not_ae_of_subsingleton {p : EuclideanSpace ℝ (Fin 1) → Prop}
    (hp : {x | x ∈ intervalDomain 0 π ∧ p x}.Subsingleton) :
    ¬ ∀ᵐ x ∂volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1))), p x := by
  intro hae
  rw [ae_restrict_iff' (intervalDomain 0 π).isOpen.measurableSet, ae_iff] at hae
  have h0 : volume (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1))) = 0 :=
    measure_mono_null (fun x hx ↦ by
      by_cases h : p x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr fun h' ↦ h (h' hx))
      (measure_union_null (hp.measure_zero volume) hae)
  rw [volume_intervalDomain, ENNReal.ofReal_eq_zero, sub_zero] at h0
  exact Real.pi_pos.not_ge h0

/-- An element of `H¹₀(0, π)` with value `e^{β x} sin x`. -/
private theorem exists_value_ae_eq_exp_mul_sin (β : ℝ) :
    ∃ p : W1p0 volume (intervalDomain 0 π) 2, W1p.value (p : W1p volume (intervalDomain 0 π) 2)
      =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.exp (β * x 0) * Real.sin (x 0) := by
  obtain ⟨s, hs, -⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq Real.pi_pos 1
  simp only [sin_natCast_one_mul_pi] at hs
  obtain ⟨P, hP0, hPv, -⟩ := exists_value_ae_eq_exp_inner_mul (mu := volume)
    isBounded_intervalDomain (EuclideanSpace.single 0 β) (s : W1p volume (intervalDomain 0 π) 2)
  refine ⟨⟨P, hP0 s.property⟩, ?_⟩
  filter_upwards [hPv, hs] with x h1 h2
  rw [h1, h2, EuclideanSpace.inner_single_left, conj_trivial]

/-- For `β ≠ 0`, `e^{β x} sin x` and `e^{-β x} sin x` are not proportional in `L²(0, π)`, so the
Cauchy–Schwarz inequality between them is strict. -/
private theorem sq_inner_ne_of_ae_eq_exp_mul_sin {β : ℝ} (hβ : β ≠ 0)
    {p q : W1p0 volume (intervalDomain 0 π) 2}
    (hp : W1p.value (p : W1p volume (intervalDomain 0 π) 2)
      =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.exp (β * x 0) * Real.sin (x 0))
    (hq : W1p.value (q : W1p volume (intervalDomain 0 π) 2)
      =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.exp (-β * x 0) * Real.sin (x 0)) :
    ⟪W1p.value (p : W1p volume (intervalDomain 0 π) 2),
        W1p.value (q : W1p volume (intervalDomain 0 π) 2)⟫_ℝ ^ 2 ≠
      ‖W1p.value (p : W1p volume (intervalDomain 0 π) 2)‖ ^ 2 *
        ‖W1p.value (q : W1p volume (intervalDomain 0 π) 2)‖ ^ 2 := by
  set P := W1p.value (p : W1p volume (intervalDomain 0 π) 2)
  set Q := W1p.value (q : W1p volume (intervalDomain 0 π) 2)
  have hsin : ∀ x ∈ intervalDomain 0 π, 0 < Real.sin (x 0) := fun x hx ↦
    Real.sin_pos_of_pos_of_lt_pi (mem_intervalDomain.1 hx).1 (mem_intervalDomain.1 hx).2
  have hne : ∀ {G : Lp ℝ 2 (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1))))}
      {γ : ℝ}, G =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        (fun x ↦ Real.exp (γ * x 0) * Real.sin (x 0)) → G ≠ 0 := by
    intro G γ hG h0
    refine not_ae_of_subsingleton (p := fun x ↦ Real.exp (γ * x 0) * Real.sin (x 0) = 0)
      (fun x hx y _ ↦ absurd hx.2 (mul_pos (Real.exp_pos _) (hsin x hx.1)).ne') ?_
    filter_upwards [hG, h0 ▸ Lp.coeFn_zero ℝ 2 _] with x h1 h2
    rw [← h1, h2, Pi.zero_apply]
  intro h
  have habs : ‖⟪P, Q⟫_ℝ‖ = ‖P‖ * ‖Q‖ := by
    rw [Real.norm_eq_abs, ← abs_of_nonneg (mul_nonneg (norm_nonneg P) (norm_nonneg Q)),
      ← sq_eq_sq_iff_abs_eq_abs, h, mul_pow]
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff (hne hp) (hne hq)).1 habs
  refine not_ae_of_subsingleton (p := fun x ↦ Real.exp (-β * x 0) = r * Real.exp (β * x 0))
    (fun x hx y hy ↦ ?_) ?_
  · have key : ∀ z : EuclideanSpace ℝ (Fin 1),
        Real.exp (-β * z 0) = r * Real.exp (β * z 0) → Real.exp (-(2 * β) * z 0) = r :=
      fun z hz ↦ by
        rw [show -(2 * β) * z 0 = -β * z 0 + -(β * z 0) by ring, Real.exp_add, hz, Real.exp_neg,
          mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    have h0 : x 0 = y 0 :=
      mul_left_cancel₀ (by simpa using hβ)
        (Real.exp_injective ((key x hx.2).trans (key y hy.2).symm))
    ext i
    fin_cases i
    exact h0
  · filter_upwards [hp, hq, hr ▸ Lp.coeFn_smul r P,
      ae_restrict_mem (intervalDomain 0 π).isOpen.measurableSet] with x h1 h2 h3 hx
    have := h2.symm.trans (h3.trans (by rw [Pi.smul_apply, h1, smul_eq_mul]))
    exact mul_right_cancel₀ (hsin x hx).ne' (this.trans (mul_assoc _ _ _).symm)

/-- **Orthogonality to the kernel is not sufficient.** For `β ≠ 0` there is an `f ∈ L²(0, π)`
orthogonal in `L²(0, π)` to every weak solution of the homogeneous problem for
`-u'' + 2βu' - (1 + β²) u` on `H¹₀(0, π)`, for which the Dirichlet problem with forcing `f` has no
weak solution. -/
theorem exists_forall_inner_eq_zero_and_not_exists_isWeakSolutionDirichlet_intervalDomain_zero_pi
    {β : ℝ} (hβ : β ≠ 0) :
    ∃ f : Lp ℝ 2 (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))),
      (∀ u : W1p0 volume (intervalDomain 0 π) 2,
        (∀ φ : W1p0 volume (intervalDomain 0 π) 2, energyFormH1 (fun _ ↦ 1)
          (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -(1 + β ^ 2))
          (u : W1p volume (intervalDomain 0 π) 2) (φ : W1p volume (intervalDomain 0 π) 2) = 0) →
        ⟪f, W1p.value (u : W1p volume (intervalDomain 0 π) 2)⟫_ℝ = 0) ∧
      ¬ ∃ u : W1p0 volume (intervalDomain 0 π) 2, IsWeakSolutionDirichlet (fun _ ↦ 1)
        (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -(1 + β ^ 2)) f u := by
  obtain ⟨p, hp⟩ := exists_value_ae_eq_exp_mul_sin β
  obtain ⟨q, hq⟩ := exists_value_ae_eq_exp_mul_sin (-β)
  set P := W1p.value (p : W1p volume (intervalDomain 0 π) 2)
  set Q := W1p.value (q : W1p volume (intervalDomain 0 π) 2)
  refine ⟨‖P‖ ^ 2 • Q - ⟪P, Q⟫_ℝ • P, fun u hu ↦ ?_, ?_⟩
  · obtain ⟨t, ht⟩ :=
      (forall_energyFormH1_drift_eq_zero_iff_exists_value_ae_eq_intervalDomain_zero_pi β u).1 hu
    have h : (fun x ↦ (‖P‖ ^ 2 • Q - ⟪P, Q⟫_ℝ • P) x *
        W1p.value (u : W1p volume (intervalDomain 0 π) 2) x)
          =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ t * ((‖P‖ ^ 2 • Q - ⟪P, Q⟫_ℝ • P) x * P x) := by
      filter_upwards [ht, hp] with x h1 h2
      rw [h1, h2]
      ring
    rw [← setIntegral_mul_eq_inner, integral_congr_ae h, integral_const_mul,
      setIntegral_mul_eq_inner, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm P Q]
    ring
  · rw [exists_isWeakSolutionDirichlet_drift_iff_setIntegral_eq_zero_intervalDomain_zero_pi]
    have h : (fun x ↦ (‖P‖ ^ 2 • Q - ⟪P, Q⟫_ℝ • P) x * (Real.exp (-(β * x 0)) * Real.sin (x 0)))
          =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ (‖P‖ ^ 2 • Q - ⟪P, Q⟫_ℝ • P) x * Q x := by
      filter_upwards [hq] with x h1
      rw [h1, neg_mul]
    rw [integral_congr_ae h, setIntegral_mul_eq_inner, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, sub_eq_zero, ← sq]
    exact fun h ↦ sq_inner_ne_of_ae_eq_exp_mul_sin hβ hp hq h.symm

/-- **Orthogonality to the kernel is not necessary.** For `β ≠ 0` there is an `f ∈ L²(0, π)` for
which the Dirichlet problem for `-u'' + 2βu' - (1 + β²) u = f` on `(0, π)` has a weak solution,
although `f` is not orthogonal in `L²(0, π)` to the weak solution `e^{β x} sin x` of the
homogeneous problem. -/
theorem exists_isWeakSolutionDirichlet_and_exists_inner_ne_zero_intervalDomain_zero_pi
    {β : ℝ} (hβ : β ≠ 0) :
    ∃ f : Lp ℝ 2 (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))),
      (∃ u : W1p0 volume (intervalDomain 0 π) 2, IsWeakSolutionDirichlet (fun _ ↦ 1)
        (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -(1 + β ^ 2)) f u) ∧
      ∃ u : W1p0 volume (intervalDomain 0 π) 2,
        (∀ φ : W1p0 volume (intervalDomain 0 π) 2, energyFormH1 (fun _ ↦ 1)
          (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -(1 + β ^ 2))
          (u : W1p volume (intervalDomain 0 π) 2) (φ : W1p volume (intervalDomain 0 π) 2) = 0) ∧
        ⟪f, W1p.value (u : W1p volume (intervalDomain 0 π) 2)⟫_ℝ ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_value_ae_eq_exp_mul_sin β
  obtain ⟨q, hq⟩ := exists_value_ae_eq_exp_mul_sin (-β)
  set P := W1p.value (p : W1p volume (intervalDomain 0 π) 2)
  set Q := W1p.value (q : W1p volume (intervalDomain 0 π) 2)
  refine ⟨‖Q‖ ^ 2 • P - ⟪P, Q⟫_ℝ • Q, ?_, p,
    (forall_energyFormH1_drift_eq_zero_iff_exists_value_ae_eq_intervalDomain_zero_pi β p).2
      ⟨1, by simpa only [one_mul] using hp⟩, ?_⟩
  · rw [exists_isWeakSolutionDirichlet_drift_iff_setIntegral_eq_zero_intervalDomain_zero_pi]
    have h : (fun x ↦ (‖Q‖ ^ 2 • P - ⟪P, Q⟫_ℝ • Q) x * (Real.exp (-(β * x 0)) * Real.sin (x 0)))
          =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ (‖Q‖ ^ 2 • P - ⟪P, Q⟫_ℝ • Q) x * Q x := by
      filter_upwards [hq] with x h1
      rw [h1, neg_mul]
    rw [integral_congr_ae h, setIntegral_mul_eq_inner, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm Q P, sub_ne_zero, ← sq]
    intro h
    rw [real_inner_comm P Q] at h
    exact sq_inner_ne_of_ae_eq_exp_mul_sin hβ hp hq (by linarith)

end Interval

end TauCeti.PDE
