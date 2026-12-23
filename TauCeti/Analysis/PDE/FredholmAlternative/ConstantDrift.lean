/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Drift
public import TauCeti.Analysis.PDE.FredholmAlternative.Interval
import TauCeti.Analysis.Calculus.Gradient.Exp
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple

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
non-symmetric form need not be the kernel. On `(a, b)` with `A = 1`, `w = β` and
`κ = (k π / (b - a))²` a Dirichlet eigenvalue, the operator

`L u = -u'' + 2 β u' - (κ + β²) u`

has `L₀ = -d²/dx² - κ`, whose Dirichlet kernel is spanned by `s(x) = sin (k π (x - a) / (b - a))`.
So the kernel of `L` is spanned by `e^{β x} s(x)`
(`forall_energyFormH1_drift_eq_zero_iff_exists_value_ae_eq_intervalDomain`),
its adjoint kernel by `e^{-β x} s(x)`
(`forall_energyFormH1_drift_flip_eq_zero_iff_exists_value_ae_eq_intervalDomain`),
and `L u = f` is solvable exactly when `∫_a^b f(x) e^{-β x} s(x) dx = 0`
(`exists_isWeakSolutionDirichlet_drift_iff_setIntegral_eq_zero_intervalDomain`).
On `(0, π)` with `k = 1`, where `s(x) = sin x`, and `β ≠ 0`, the functions `e^{β x} sin x` and
`e^{-β x} sin x` are not proportional, so by the equality case of the Cauchy–Schwarz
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
  have hρ : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ ι ↦ Real.exp ⟪w, y⟫_ℝ := by
    simpa only [one_mul] using contDiff_exp_inner 1 w
  have hgrad : ∀ x, ∇ (fun y ↦ Real.exp ⟪w, y⟫_ℝ) x = Real.exp ⟪w, x⟫_ℝ • w := fun x ↦ by
    simpa only [one_mul] using gradient_exp_inner 1 w x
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

/-- The weights `e^{-⟪w, x⟫}` and `e^{⟪w, x⟫}` are reciprocal. -/
private theorem exp_inner_neg_mul_exp_inner (w x : EuclideanSpace ℝ ι) :
    Real.exp ⟪-w, x⟫_ℝ * Real.exp ⟪w, x⟫_ℝ = 1 := by
  rw [← Real.exp_add, inner_neg_left, neg_add_cancel, Real.exp_zero]

/-- If `V = e^{⟪w, x⟫} U` in `H¹(Ω)`, then `U = e^{-⟪w, x⟫} V`, with the corresponding weak
gradients. -/
private theorem ae_eq_exp_inner_neg_mul {U V : W1p mu Omega 2} {w : EuclideanSpace ℝ ι}
    (hv : W1p.value V =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value U x))
    (hg : W1p.gradient V =ᵐ[mu.restrict Omega]
      (fun x ↦ Real.exp ⟪w, x⟫_ℝ • (W1p.gradient U x + W1p.value U x • w))) :
    W1p.value U =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪-w, x⟫_ℝ * W1p.value V x) ∧
      W1p.gradient U =ᵐ[mu.restrict Omega]
        (fun x ↦ Real.exp ⟪-w, x⟫_ℝ • (W1p.gradient V x + W1p.value V x • -w)) := by
  refine ⟨hv.mono fun x hx ↦ ?_, (hv.and hg).mono fun x hx ↦ ?_⟩
  · beta_reduce at hx ⊢
    rw [hx, ← mul_assoc, exp_inner_neg_mul_exp_inner, one_mul]
  · beta_reduce at hx ⊢
    rw [hx.1, hx.2]
    simp only [smul_add, smul_smul, ← mul_assoc, exp_inner_neg_mul_exp_inner, one_mul, one_smul,
      smul_neg]
    abel

/-- Transport of a kernel along the weight `e^{⟪w, x⟫}`: if `F(U, Φ) = G(v, ψ)` whenever
`U = e^{⟪w, x⟫} v` and `Φ = e^{-⟪w, x⟫} ψ` for `v, ψ ∈ H¹₀(Ω)`, then `u ∈ H¹₀(Ω)` satisfies
`F(u, φ) = 0` for every `φ ∈ H¹₀(Ω)` exactly when `u = e^{⟪w, x⟫} v` for a `v ∈ H¹₀(Ω)` with
`G(v, ψ) = 0` for every `ψ ∈ H¹₀(Ω)`. -/
private theorem forall_eq_zero_iff_exists_ae_eq_exp_inner_mul
    (hΩ : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (w : EuclideanSpace ℝ ι)
    {F G : W1p mu Omega 2 → W1p mu Omega 2 → ℝ}
    (hFG : ∀ {U Φ v ψ : W1p mu Omega 2}, v ∈ w1p0Submodule mu Omega 2 →
      ψ ∈ w1p0Submodule mu Omega 2 →
      W1p.value U =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value v x) →
      W1p.gradient U =ᵐ[mu.restrict Omega]
        (fun x ↦ Real.exp ⟪w, x⟫_ℝ • (W1p.gradient v x + W1p.value v x • w)) →
      W1p.value Φ =ᵐ[mu.restrict Omega] (fun x ↦ Real.exp ⟪-w, x⟫_ℝ * W1p.value ψ x) →
      W1p.gradient Φ =ᵐ[mu.restrict Omega]
        (fun x ↦ Real.exp ⟪-w, x⟫_ℝ • (W1p.gradient ψ x + W1p.value ψ x • -w)) →
      F U Φ = G v ψ)
    (u : W1p0 mu Omega 2) :
    (∀ φ : W1p0 mu Omega 2, F (u : W1p mu Omega 2) (φ : W1p mu Omega 2) = 0) ↔
      ∃ v : W1p0 mu Omega 2, (∀ ψ : W1p0 mu Omega 2,
          G (v : W1p mu Omega 2) (ψ : W1p mu Omega 2) = 0) ∧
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
    rw [← hFG (hV0 u.property) ψ.property huv hug hΦv hΦg]
    exact hu ⟨Φ, hΦ0 ψ.property⟩
  · rintro ⟨v, hv, huv⟩ φ
    obtain ⟨U, -, hUv, hUg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ w
      (v : W1p mu Omega 2)
    have hUu : U = (u : W1p mu Omega 2) := W1p.ext_value (Lp.ext (hUv.trans huv.symm))
    obtain ⟨Ψ, hΨ0, hΨv, hΨg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ w
      (φ : W1p mu Omega 2)
    obtain ⟨hφv, hφg⟩ := ae_eq_exp_inner_neg_mul hΨv hΨg
    rw [← hUu, hFG v.property (hΨ0 φ.property) hUv hUg hφv hφg]
    exact hv ⟨Ψ, hΨ0 φ.property⟩

/-- If the elements `v ∈ H¹₀(Ω)` satisfying `K` are the multiples of `S`, then the functions
`e^{⟪w, x⟫} v` for such `v` are the multiples of `e^{⟪w, x⟫} S`. -/
private theorem exists_and_ae_eq_exp_inner_mul_iff
    (hΩ : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (w : EuclideanSpace ℝ ι)
    {K : W1p0 mu Omega 2 → Prop} {S : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ v, K v ↔ ∃ t : ℝ,
      W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x ↦ t * S x)
    (u : W1p0 mu Omega 2) :
    (∃ v : W1p0 mu Omega 2, K v ∧ W1p.value (u : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
        fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x) ↔
      ∃ t : ℝ, W1p.value (u : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
        fun x ↦ t * (Real.exp ⟪w, x⟫_ℝ * S x) := by
  constructor
  · rintro ⟨v, hv, huv⟩
    obtain ⟨t, ht⟩ := (hK v).1 hv
    refine ⟨t, ?_⟩
    filter_upwards [huv, ht] with x h1 h2
    rw [h1, h2]
    ring
  · rintro ⟨t, ht⟩
    obtain ⟨V, hV0, hVv, hVg⟩ := exists_value_ae_eq_exp_inner_mul (mu := mu) hΩ (-w)
      (u : W1p mu Omega 2)
    obtain ⟨huv, -⟩ := ae_eq_exp_inner_neg_mul hVv hVg
    rw [neg_neg] at huv
    refine ⟨⟨V, hV0 u.property⟩, (hK _).2 ⟨t, ?_⟩, huv⟩
    filter_upwards [hVv, ht] with x h1 h2
    rw [h1, h2, mul_left_comm, ← mul_assoc (Real.exp _), exp_inner_neg_mul_exp_inner, one_mul]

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
          fun x ↦ Real.exp ⟪w, x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x :=
  forall_eq_zero_iff_exists_ae_eq_exp_inner_mul hΩ w (fun hv _ hUv hUg hΦv hΦg ↦
    energyFormH1_toEuclideanLin_add_transpose_eq_of_ae_eq_exp_inner c (.inl hv) hUv hUg hΦv hΦg) u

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
  refine forall_eq_zero_iff_exists_ae_eq_exp_inner_mul (F := fun U Φ ↦ energyFormH1 (fun _ ↦ A)
      (fun _ ↦ Matrix.toEuclideanLin (A + Aᵀ) w) (fun _ ↦ c) Φ U) (G := fun v ψ ↦
      energyFormH1 (fun _ ↦ A) 0 (fun _ ↦ c + ⟪Matrix.toEuclideanLin A w, w⟫_ℝ) ψ v)
    hΩ (-w) (fun _ hψ hUv hUg hΦv hΦg ↦ ?_) u
  rw [neg_neg] at hΦv hΦg
  exact energyFormH1_toEuclideanLin_add_transpose_eq_of_ae_eq_exp_inner c (.inl hψ) hΦv hΦg hUv hUg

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

/-! ### The kernel and the adjoint kernel on an interval -/

section Interval

variable {a b : ℝ}

/-- For `A = 1` and `w = β`, the drift `(A + Aᵀ) w` is `2 β`. -/
private theorem toEuclideanLin_one_add_transpose_single (β : ℝ) :
    Matrix.toEuclideanLin ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1ᵀ) (EuclideanSpace.single 0 β) =
      EuclideanSpace.single 0 (2 * β) := by
  ext i
  fin_cases i
  simp [two_mul]

/-- For `A = 1` and `w = β`, the shifted mass is `-(κ + β²) + β² = -κ`. -/
private theorem neg_add_sq_add_inner_toEuclideanLin_one_single (κ β : ℝ) :
    -(κ + β ^ 2) + ⟪Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (EuclideanSpace.single 0 β), EuclideanSpace.single 0 β⟫_ℝ = -κ := by
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, EuclideanSpace.inner_single_left, conj_trivial]
  simp
  ring

/-- The kernel of `-u'' - (k π / (b - a))² u` on `H¹₀(a, b)`, tested on the left: the form
is symmetric, so this is
`TauCeti.PDE.forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain`. -/
private theorem forall_energyFormH1_flip_eq_zero_iff_exists_value_ae_eq_intervalDomain
    (hab : a < b) (k : ℕ) (v : W1p0 volume (intervalDomain a b) 2) :
    (∀ ψ : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -(k * π / (b - a)) ^ 2)
          (ψ : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) = 0) ↔
      ∃ t : ℝ, W1p.value (v : W1p volume (intervalDomain a b) 2)
        =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ t * Real.sin (k * π * (x 0 - a) / (b - a)) := by
  simp only [energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one)
    (_ : W1p volume (intervalDomain a b) 2)]
  exact forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain hab k v

/-- **The kernel of `-u'' + 2βu' - ((k π / (b - a))² + β²) u` on `(a, b)`.** The weak solutions
`u ∈ H¹₀(a, b)` of the homogeneous Dirichlet problem are exactly the multiples of
`e^{β x} sin (k π (x - a) / (b - a))`. -/
theorem forall_energyFormH1_drift_eq_zero_iff_exists_value_ae_eq_intervalDomain (hab : a < b)
    (k : ℕ) (β : ℝ) (u : W1p0 volume (intervalDomain a b) 2) :
    (∀ φ : W1p0 volume (intervalDomain a b) 2, energyFormH1 (fun _ ↦ 1)
        (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -((k * π / (b - a)) ^ 2 + β ^ 2))
        (u : W1p volume (intervalDomain a b) 2) (φ : W1p volume (intervalDomain a b) 2) = 0) ↔
      ∃ t : ℝ, W1p.value (u : W1p volume (intervalDomain a b) 2)
        =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ t * (Real.exp (β * x 0) * Real.sin (k * π * (x 0 - a) / (b - a))) := by
  rw [← toEuclideanLin_one_add_transpose_single,
    forall_energyFormH1_toEuclideanLin_add_transpose_eq_zero_iff isBounded_intervalDomain,
    neg_add_sq_add_inner_toEuclideanLin_one_single,
    exists_and_ae_eq_exp_inner_mul_iff isBounded_intervalDomain _
      (forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain hab k)]
  simp only [EuclideanSpace.inner_single_left, conj_trivial]

/-- **The adjoint kernel of `-u'' + 2βu' - ((k π / (b - a))² + β²) u` on `(a, b)`.** The weak
solutions `u ∈ H¹₀(a, b)` of the homogeneous adjoint problem, `B(φ, u) = 0` for every
`φ ∈ H¹₀(a, b)`, are exactly the multiples of `e^{-β x} sin (k π (x - a) / (b - a))`. -/
theorem forall_energyFormH1_drift_flip_eq_zero_iff_exists_value_ae_eq_intervalDomain
    (hab : a < b) (k : ℕ) (β : ℝ) (u : W1p0 volume (intervalDomain a b) 2) :
    (∀ φ : W1p0 volume (intervalDomain a b) 2, energyFormH1 (fun _ ↦ 1)
        (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -((k * π / (b - a)) ^ 2 + β ^ 2))
        (φ : W1p volume (intervalDomain a b) 2) (u : W1p volume (intervalDomain a b) 2) = 0) ↔
      ∃ t : ℝ, W1p.value (u : W1p volume (intervalDomain a b) 2)
        =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ t * (Real.exp (-β * x 0) * Real.sin (k * π * (x 0 - a) / (b - a))) := by
  rw [← toEuclideanLin_one_add_transpose_single,
    forall_energyFormH1_toEuclideanLin_add_transpose_flip_eq_zero_iff isBounded_intervalDomain,
    neg_add_sq_add_inner_toEuclideanLin_one_single]
  simp only [← inner_neg_left]
  rw [exists_and_ae_eq_exp_inner_mul_iff isBounded_intervalDomain _
    (forall_energyFormH1_flip_eq_zero_iff_exists_value_ae_eq_intervalDomain hab k)]
  simp only [inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, ← neg_mul]

/-- **Solvability of `-u'' + 2βu' - ((k π / (b - a))² + β²) u = f` on `(a, b)`.** The Dirichlet
problem with `f ∈ L²(a, b)` has a weak solution exactly when
`∫_a^b f(x) e^{-β x} sin (k π (x - a) / (b - a)) dx = 0`: the condition is orthogonality to the
adjoint kernel. -/
theorem exists_isWeakSolutionDirichlet_drift_iff_setIntegral_eq_zero_intervalDomain (hab : a < b)
    (k : ℕ) (β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :
    (∃ u : W1p0 volume (intervalDomain a b) 2, IsWeakSolutionDirichlet (fun _ ↦ 1)
        (fun _ ↦ EuclideanSpace.single 0 (2 * β)) (fun _ ↦ -((k * π / (b - a)) ^ 2 + β ^ 2)) f
        u) ↔
      ∫ x in intervalDomain a b,
        f x * (Real.exp (-β * x 0) * Real.sin (k * π * (x 0 - a) / (b - a))) = 0 := by
  rw [← toEuclideanLin_one_add_transpose_single,
    exists_isWeakSolutionDirichlet_toEuclideanLin_add_transpose_iff isBounded_intervalDomain
      (uniformlyEllipticOn_const_one_one _),
    neg_add_sq_add_inner_toEuclideanLin_one_single]
  simp only [EuclideanSpace.inner_single_left, conj_trivial, ← neg_mul]
  constructor
  · intro H
    obtain ⟨s, hs, -⟩ := exists_value_ae_eq_sin_and_energyFormH1_eq hab k
    refine (integral_congr_ae ?_).trans
      (H s ((forall_energyFormH1_flip_eq_zero_iff_exists_value_ae_eq_intervalDomain hab k s).2
        ⟨1, by simpa only [one_mul] using hs⟩))
    filter_upwards [hs] with x hx
    rw [hx]
  · intro H v hv
    obtain ⟨t, ht⟩ :=
      (forall_energyFormH1_flip_eq_zero_iff_exists_value_ae_eq_intervalDomain hab k v).1 hv
    have hft : (fun x ↦ f x * (Real.exp (-β * x 0) *
        W1p.value (v : W1p volume (intervalDomain a b) 2) x))
          =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ t * (f x * (Real.exp (-β * x 0) * Real.sin (k * π * (x 0 - a) / (b - a)))) := by
      filter_upwards [ht] with x hx
      rw [hx]
      ring
    rw [integral_congr_ae hft, integral_const_mul, H, mul_zero]

/-! ### The kernel condition is neither necessary nor sufficient on `(0, π)` -/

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
  simp only [sin_one_mul_pi_div] at hs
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
  have hker := forall_energyFormH1_drift_eq_zero_iff_exists_value_ae_eq_intervalDomain
    Real.pi_pos 1 β
  have hsol := exists_isWeakSolutionDirichlet_drift_iff_setIntegral_eq_zero_intervalDomain
    Real.pi_pos 1 β
  simp only [sq_one_mul_pi_div, sin_one_mul_pi_div] at hker hsol
  set P := W1p.value (p : W1p volume (intervalDomain 0 π) 2)
  set Q := W1p.value (q : W1p volume (intervalDomain 0 π) 2)
  refine ⟨‖P‖ ^ 2 • Q - ⟪P, Q⟫_ℝ • P, fun u hu ↦ ?_, ?_⟩
  · obtain ⟨t, ht⟩ := (hker u).1 hu
    have h : (fun x ↦ (‖P‖ ^ 2 • Q - ⟪P, Q⟫_ℝ • P) x *
        W1p.value (u : W1p volume (intervalDomain 0 π) 2) x)
          =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ t * ((‖P‖ ^ 2 • Q - ⟪P, Q⟫_ℝ • P) x *
          (Real.exp (β * x 0) * Real.sin (x 0))) := by
      filter_upwards [ht] with x h1
      rw [h1]
      ring
    rw [← W1p.setIntegral_mul_eq_inner_value_of_ae_eq .rfl, integral_congr_ae h,
      integral_const_mul, W1p.setIntegral_mul_eq_inner_value_of_ae_eq hp, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm P Q]
    ring
  · rw [hsol, W1p.setIntegral_mul_eq_inner_value_of_ae_eq hq, inner_sub_left, real_inner_smul_left,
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
  have hker := forall_energyFormH1_drift_eq_zero_iff_exists_value_ae_eq_intervalDomain
    Real.pi_pos 1 β
  have hsol := exists_isWeakSolutionDirichlet_drift_iff_setIntegral_eq_zero_intervalDomain
    Real.pi_pos 1 β
  simp only [sq_one_mul_pi_div, sin_one_mul_pi_div] at hker hsol
  set P := W1p.value (p : W1p volume (intervalDomain 0 π) 2)
  set Q := W1p.value (q : W1p volume (intervalDomain 0 π) 2)
  refine ⟨‖Q‖ ^ 2 • P - ⟪P, Q⟫_ℝ • Q, ?_, p, (hker p).2 ⟨1, by simpa only [one_mul] using hp⟩, ?_⟩
  · rw [hsol, W1p.setIntegral_mul_eq_inner_value_of_ae_eq hq, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm Q P, sub_ne_zero, ← sq]
    intro h
    rw [real_inner_comm P Q] at h
    exact sq_inner_ne_of_ae_eq_exp_mul_sin hβ hp hq (by linarith)

end Interval

end TauCeti.PDE
