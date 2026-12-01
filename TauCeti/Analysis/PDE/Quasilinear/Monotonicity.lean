/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Strong monotonicity and Lipschitz dependence for quasilinear equations

On an open set `Ω ⊆ ℝⁿ` consider the quasilinear divergence-form operator
`Q u = -∂ᵢ(Aⁱʲ(x, u) ∂ⱼu)`, with weak form

`Q(u, φ) = ∫_Ω ⟨A(x, u) ∇u, ∇φ⟩ = TauCeti.PDE.energyFormH1 (fun x ↦ A x (u x)) 0 0 u φ`,

where `A(·, s)` is uniformly elliptic with constants `λ, Λ` for every `s` and Lipschitz in `s`,
`|ηᵀ (A(x, s) - A(x, t)) ξ| ≤ L |s - t| ‖η‖ ‖ξ‖`. The operator `Q` is not monotone in general:
the dependence of the coefficient on `u` adds the term `(A(x, u) - A(x, v)) ∇v` to the difference
`A(x, u) ∇u - A(x, v) ∇v`, and nothing controls it when `∇v` is large. Existence of weak
solutions holds without monotonicity
(`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq`), and so does
uniqueness (`TauCeti.PDE.eq_of_forall_energyFormH1_quasilinear_eq`), but neither gives a
quantitative dependence of the solution on the data.

This file proves that `Q` is **strongly monotone near a function with bounded gradient**. Suppose
`Ω` carries the Poincaré inequality `‖w‖₂ ≤ P ‖∇w‖₂` on `W^{1,2}_0(Ω)` and `‖∇v‖ ≤ K` almost
everywhere. Then for every `u` with `u - v ∈ W^{1,2}_0(Ω)`

`(λ - L K P) ‖∇(u - v)‖₂² ≤ Q(u, u - v) - Q(v, u - v)`

(`TauCeti.PDE.mul_norm_gradient_sub_sq_le_energyFormH1_quasilinear_sub`). When `L K P < λ` this
is a strong monotonicity estimate, and it gives **Lipschitz dependence of the solution on the
forcing** in `H¹`: if `u` and `v` are weak solutions of `Q u = ℓ` and `Q v = ℓ'` with the same
boundary values and `‖∇v‖ ≤ K`, then

`‖u - v‖_{H¹} ≤ (P² + 1) ‖ℓ - ℓ'‖ / (λ - L K P)`

(`TauCeti.PDE.norm_sub_le_of_forall_energyFormH1_quasilinear_eq`), with the bounded-domain form
`TauCeti.PDE.norm_sub_le_of_forall_energyFormH1_quasilinear_eq_of_subset_ball`.
Only `v` needs a bounded gradient. For a coefficient independent of `u` (`L = 0`) the smallness
condition `L K P < λ` holds for every `K`, but `∇v` must still be essentially bounded; the general
linear estimate is in `TauCeti/Analysis/PDE/DirichletProblem/ContinuousDependence.lean`.

The dependence on the **boundary values** is Lipschitz as well. If `u - g` and `v - g'` lie in
`W^{1,2}_0(Ω)`, then

`‖u - v‖_{H¹} ≤ (P² + 1) (‖ℓ - ℓ'‖ + (Λ + L K) ‖g - g'‖_{H¹}) / (λ - L K P) + ‖g - g'‖_{H¹}`

(`TauCeti.PDE.norm_sub_le_add_norm_sub_of_forall_energyFormH1_quasilinear_eq`, with the
bounded-domain form
`TauCeti.PDE.norm_sub_le_add_norm_sub_of_forall_energyFormH1_quasilinear_eq_of_subset_ball`), so
under the smallness condition the solution depends Lipschitz continuously on all of its data
`(ℓ, g)` in `H⁻¹(Ω) × H¹(Ω)`. For `g = g'` this is the estimate above.

## The argument

Write `d = g - g'` and `w = u - v - d ∈ W^{1,2}_0(Ω)`, so `∇u = ∇w + ∇d + ∇v`. Pointwise,

`⟨A(u) ∇u, ∇w⟩ - ⟨A(v) ∇v, ∇w⟩ = ⟨A(u) ∇w, ∇w⟩ + ⟨A(u) ∇d, ∇w⟩ + ⟨(A(u) - A(v)) ∇v, ∇w⟩
  ≥ λ |∇w|² - Λ |∇d| |∇w| - L K (|w| + |d|) |∇w|`,

by ellipticity, the upper bound `Λ` and the Lipschitz bound with `|u - v| = |w + d|`. Integrating,
the Cauchy–Schwarz and Poincaré inequalities bound `∫ |w| |∇w| ≤ ‖w‖₂ ‖∇w‖₂ ≤ P ‖∇w‖₂²`, which gives

`(λ - L K P) ‖∇w‖₂² ≤ Q(u, w) - Q(v, w) + (Λ ‖∇d‖₂ + L K ‖d‖₂) ‖∇w‖₂`

(`TauCeti.PDE.mul_norm_gradient_sub_sub_sq_le_energyFormH1_quasilinear_sub_add`); for `d = 0` it is
the strong monotonicity estimate. For the Lipschitz estimate, test both equations with `w`: the
difference of the two left-hand sides is `(ℓ - ℓ') w ≤ ‖ℓ - ℓ'‖ ‖w‖_{H¹}`, and
`‖w‖_{H¹}² = ‖w‖₂² + ‖∇w‖₂² ≤ (P² + 1) ‖∇w‖₂²`. Finally `‖u - v‖_{H¹} ≤ ‖w‖_{H¹} + ‖d‖_{H¹}`.

## References

* M. Chipot, *Elliptic Equations: An Introductory Course*, Birkhäuser, 2009, Chapter 11
  (quasilinear equations).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Matrix

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {A : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {lam Lam L : ℝ}

/-- The pointwise inequality behind strong monotonicity: if `M` is elliptic with constant `λ` and
bounded by `Λ`, `|gᵀ (M - N) h| ≤ L |a + c| ‖g‖ ‖h‖` with `0 ≤ L` and `‖h‖ ≤ K`, then
`gᵀ M (g + k + h) - gᵀ N h ≥ λ ‖g‖² - L K |a| ‖g‖ - (Λ ‖k‖ + L K |c|) ‖g‖`. -/
private theorem le_matrixBilinearForm_add_add_sub_of_norm_le {M N : Matrix ι ι ℝ}
    {g k h : EuclideanSpace ℝ ι} {a c K : ℝ} (hL : 0 ≤ L)
    (hM : lam * ‖g‖ ^ 2 ≤ M.toQuadraticForm' g) (hMk : |g ⬝ᵥ (M *ᵥ k)| ≤ Lam * ‖g‖ * ‖k‖)
    (hMN : |g ⬝ᵥ ((M - N) *ᵥ h)| ≤ L * |a + c| * ‖g‖ * ‖h‖) (hh : ‖h‖ ≤ K) :
    lam * ‖g‖ ^ 2 - L * K * (|a| * ‖g‖) - (Lam * ‖k‖ + L * K * |c|) * ‖g‖ ≤
      matrixBilinearForm M g (g + k + h) - matrixBilinearForm N g h := by
  have hK' : L * |a + c| * ‖g‖ * ‖h‖ ≤ L * K * (|a| * ‖g‖) + L * K * |c| * ‖g‖ := by
    calc L * |a + c| * ‖g‖ * ‖h‖ ≤ L * (|a| + |c|) * ‖g‖ * K := by
          gcongr
          exact abs_add_le a c
      _ = L * K * (|a| * ‖g‖) + L * K * |c| * ‖g‖ := by ring
  have hsplit : matrixBilinearForm M g (g + k + h) - matrixBilinearForm N g h =
      (matrixBilinearForm M g (g + h) - matrixBilinearForm N g h) + g ⬝ᵥ (M *ᵥ k) := by
    simp only [map_add, matrixBilinearForm_apply]
    ring
  rw [hsplit, matrixBilinearForm_add_sub_matrixBilinearForm]
  linarith [neg_abs_le (g ⬝ᵥ ((M - N) *ᵥ h)), neg_abs_le (g ⬝ᵥ (M *ᵥ k))]

/-- The pointwise form of the monotonicity estimate: almost everywhere on `Ω`, with
`w = u - v - d` and `‖∇v‖ ≤ K`, the difference of the two energy densities tested against `∇w`
is at least `λ ‖∇w‖² - L K |w| ‖∇w‖ - Λ ‖∇d‖ ‖∇w‖ - L K |d| ‖∇w‖`. -/
private theorem ae_le_matrixBilinearForm_sub {K : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x ↦ A x s) lam Lam)
    (hlip : ∀ x ∈ Omega, ∀ s t : ℝ, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((A x s - A x t) *ᵥ ξ)| ≤ L * |s - t| * ‖η‖ * ‖ξ‖)
    (hL : 0 ≤ L) {u v d : W1p mu Omega 2}
    (hvK : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient v x‖ ≤ K) :
    ∀ᵐ x ∂mu.restrict Omega,
      lam * ‖W1p.gradient (u - v - d) x‖ ^ 2 -
          L * K * (‖W1p.value (u - v - d) x‖ * ‖W1p.gradient (u - v - d) x‖) -
          Lam * (‖W1p.gradient d x‖ * ‖W1p.gradient (u - v - d) x‖) -
          L * K * (‖W1p.value d x‖ * ‖W1p.gradient (u - v - d) x‖) ≤
        matrixBilinearForm (A x (W1p.value u x)) (W1p.gradient (u - v - d) x)
            (W1p.gradient u x) -
          matrixBilinearForm (A x (W1p.value v x)) (W1p.gradient (u - v - d) x)
            (W1p.gradient v x) := by
  filter_upwards [W1p.value_sub_ae (u - v) d, W1p.value_sub_ae u v,
    Lp.coeFn_sub (W1p.gradient u - W1p.gradient v) (W1p.gradient d),
    Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v), hvK,
    ae_restrict_mem Omega.isOpen.measurableSet] with x hw hw' hgw hgw' hxK hxΩ
  set w := u - v - d
  have hgrad : W1p.gradient u x = W1p.gradient w x + W1p.gradient d x + W1p.gradient v x := by
    rw [W1p.gradient_sub, W1p.gradient_sub, hgw, Pi.sub_apply, hgw', Pi.sub_apply]
    abel
  have hval : W1p.value u x - W1p.value v x = W1p.value w x + W1p.value d x := by
    rw [hw, Pi.sub_apply, hw', Pi.sub_apply]
    ring
  have hMN := hlip x hxΩ (W1p.value u x) (W1p.value v x) (W1p.gradient w x)
    (W1p.gradient v x)
  rw [hval] at hMN
  rw [hgrad, Real.norm_eq_abs, Real.norm_eq_abs]
  have key := le_matrixBilinearForm_add_add_sub_of_norm_le hL
    ((hA _).lower_bound hxΩ (W1p.gradient w x))
    ((hA (W1p.value u x)).upper_bound hxΩ (W1p.gradient w x) (W1p.gradient d x)) hMN hxK
  linarith

/-- The integrated form of `ae_le_matrixBilinearForm_sub`: with `w = u - v - d`,

`λ ‖∇w‖₂² - L K ∫ |w| ‖∇w‖ - Λ ∫ ‖∇d‖ ‖∇w‖ - L K ∫ |d| ‖∇w‖ ≤ Q(u, w) - Q(v, w)`. -/
private theorem integral_le_energyFormH1_quasilinear_sub {K : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x ↦ A x s) lam Lam)
    (hlip : ∀ x ∈ Omega, ∀ s t : ℝ, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((A x s - A x t) *ᵥ ξ)| ≤ L * |s - t| * ‖η‖ * ‖ξ‖)
    (hL : 0 ≤ L) {u v d : W1p mu Omega 2}
    (hAu : AEStronglyMeasurable (fun x ↦ A x (W1p.value u x)) (mu.restrict Omega))
    (hAv : AEStronglyMeasurable (fun x ↦ A x (W1p.value v x)) (mu.restrict Omega))
    (hvK : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient v x‖ ≤ K) :
    lam * ‖W1p.gradient (u - v - d)‖ ^ 2 -
        L * K * ∫ x in Omega, ‖W1p.value (u - v - d) x‖ * ‖W1p.gradient (u - v - d) x‖ ∂mu -
        Lam * ∫ x in Omega, ‖W1p.gradient d x‖ * ‖W1p.gradient (u - v - d) x‖ ∂mu -
        L * K * ∫ x in Omega, ‖W1p.value d x‖ * ‖W1p.gradient (u - v - d) x‖ ∂mu ≤
      energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u (u - v - d) -
        energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v (u - v - d) := by
  set w := u - v - d
  -- Freezing the coefficient at `z` gives a uniformly elliptic matrix field.
  have hint (z : W1p mu Omega 2)
      (hz : AEStronglyMeasurable (fun x ↦ A x (W1p.value z x)) (mu.restrict Omega)) :
      Integrable (fun x ↦ matrixBilinearForm (A x (W1p.value z x)) (W1p.gradient w x)
        (W1p.gradient z x)) (mu.restrict Omega) := by
    exact (UniformlyEllipticOn.apply_of_forall hA
      (W1p.value z)).integrable_matrixBilinearForm_gradient hz z w
  have hsq : Integrable (fun x ↦ ‖W1p.gradient w x‖ ^ 2) (mu.restrict Omega) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  have hprod : Integrable (fun x ↦ ‖W1p.value w x‖ * ‖W1p.gradient w x‖) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value w)).norm.integrable_mul (Lp.memLp (W1p.gradient w)).norm
  have hdg : Integrable (fun x ↦ ‖W1p.gradient d x‖ * ‖W1p.gradient w x‖) (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient d)).norm.integrable_mul (Lp.memLp (W1p.gradient w)).norm
  have hdv : Integrable (fun x ↦ ‖W1p.value d x‖ * ‖W1p.gradient w x‖) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value d)).norm.integrable_mul (Lp.memLp (W1p.gradient w)).norm
  have h1 : Integrable (fun x ↦ lam * ‖W1p.gradient w x‖ ^ 2 -
      L * K * (‖W1p.value w x‖ * ‖W1p.gradient w x‖)) (mu.restrict Omega) :=
    (hsq.const_mul lam).sub (hprod.const_mul (L * K))
  have h2 : Integrable (fun x ↦ lam * ‖W1p.gradient w x‖ ^ 2 -
      L * K * (‖W1p.value w x‖ * ‖W1p.gradient w x‖) -
      Lam * (‖W1p.gradient d x‖ * ‖W1p.gradient w x‖)) (mu.restrict Omega) :=
    h1.sub (hdg.const_mul Lam)
  have hlow := h2.sub (hdv.const_mul (L * K))
  -- Integrate the pointwise inequality.
  have hmono := integral_mono_ae hlow ((hint u hAu).sub (hint v hAv))
    (ae_le_matrixBilinearForm_sub hA hlip hL hvK)
  -- Split both integrals by linearity, whatever the nesting of the terms.
  simp only [Pi.sub_apply, integral_sub, integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, h1,
    h2, hsq.const_mul lam, hprod.const_mul (L * K), hdg.const_mul Lam, hdv.const_mul (L * K),
    hint u hAu, hint v hAv] at hmono
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
  linarith

/-- **Strong monotonicity of the quasilinear operator near a function with bounded gradient, for
different boundary values.** Let `A(x, s)` be uniformly elliptic with constants `λ, Λ` on `Ω` for
every `s` and Lipschitz in `s` with constant `L ≥ 0`, uniformly in `x ∈ Ω`, and let `Ω` carry the
Poincaré inequality `‖w‖₂ ≤ P ‖∇w‖₂` on `W^{1,2}_0(Ω)`. Let `u, v, d ∈ W^{1,2}(Ω)`, with
`x ↦ A(x, u(x))` and `x ↦ A(x, v(x))` measurable, satisfy `w = u - v - d ∈ W^{1,2}_0(Ω)` and
`‖∇v‖ ≤ K` almost everywhere, with `K ≥ 0`. Then

`(λ - L K P) ‖∇w‖₂² ≤ ∫_Ω ⟨A(x, u) ∇u - A(x, v) ∇v, ∇w⟩ + (Λ ‖∇d‖₂ + L K ‖d‖₂) ‖∇w‖₂`.

For two solutions with boundary values `g` and `g'`, the difference `d = g - g'` of the boundary
values makes `w` an admissible test function. -/
theorem mul_norm_gradient_sub_sub_sq_le_energyFormH1_quasilinear_sub_add {P K : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x ↦ A x s) lam Lam)
    (hlip : ∀ x ∈ Omega, ∀ s t : ℝ, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((A x s - A x t) *ᵥ ξ)| ≤ L * |s - t| * ‖η‖ * ‖ξ‖)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hpoincare : ∀ w : W1p0 mu Omega 2,
      ‖W1p.value (w : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (w : W1p mu Omega 2)‖)
    {u v d : W1p mu Omega 2}
    (hAu : AEStronglyMeasurable (fun x ↦ A x (W1p.value u x)) (mu.restrict Omega))
    (hAv : AEStronglyMeasurable (fun x ↦ A x (W1p.value v x)) (mu.restrict Omega))
    (hvK : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient v x‖ ≤ K)
    (hw : u - v - d ∈ w1p0Submodule mu Omega 2) :
    (lam - L * K * P) * ‖W1p.gradient (u - v - d)‖ ^ 2 ≤
      energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u (u - v - d) -
          energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v (u - v - d) +
        (Lam * ‖W1p.gradient d‖ + L * K * ‖W1p.value d‖) * ‖W1p.gradient (u - v - d)‖ := by
  set w := u - v - d
  have hmono := integral_le_energyFormH1_quasilinear_sub (d := d) hA hlip hL hAu hAv hvK
  -- Cauchy–Schwarz and Poincaré: `∫ |w| ‖∇w‖ ≤ ‖w‖₂ ‖∇w‖₂ ≤ P ‖∇w‖₂²`.
  have hCS : ∫ x in Omega, ‖W1p.value w x‖ * ‖W1p.gradient w x‖ ∂mu ≤
      P * ‖W1p.gradient w‖ ^ 2 := by
    refine (Lp.integral_norm_mul_norm_le (W1p.value w) (W1p.gradient w)).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpoincare ⟨w, hw⟩) (norm_nonneg _)
  have hLK : L * K * ∫ x in Omega, ‖W1p.value w x‖ * ‖W1p.gradient w x‖ ∂mu ≤
      L * K * (P * ‖W1p.gradient w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hCS (mul_nonneg hL hK)
  -- Cauchy–Schwarz for the terms carrying `d`.
  have hLam : Lam * ∫ x in Omega, ‖W1p.gradient d x‖ * ‖W1p.gradient w x‖ ∂mu ≤
      Lam * (‖W1p.gradient d‖ * ‖W1p.gradient w‖) :=
    mul_le_mul_of_nonneg_left (Lp.integral_norm_mul_norm_le _ _) (hA 0).upper_nonneg
  have hLKd : L * K * ∫ x in Omega, ‖W1p.value d x‖ * ‖W1p.gradient w x‖ ∂mu ≤
      L * K * (‖W1p.value d‖ * ‖W1p.gradient w‖) :=
    mul_le_mul_of_nonneg_left (Lp.integral_norm_mul_norm_le _ _) (mul_nonneg hL hK)
  linarith [hmono, hLK, hLam, hLKd]

/-- **Strong monotonicity of the quasilinear operator near a function with bounded gradient.**
Let `A(x, s)` be uniformly elliptic with constants `λ, Λ` on `Ω` for every `s` and Lipschitz in
`s` with constant `L ≥ 0`, uniformly in `x ∈ Ω`, and let `Ω` carry the Poincaré inequality
`‖w‖₂ ≤ P ‖∇w‖₂` on `W^{1,2}_0(Ω)`. Let `u, v ∈ W^{1,2}(Ω)`, with `x ↦ A(x, u(x))` and
`x ↦ A(x, v(x))` measurable, satisfy `u - v ∈ W^{1,2}_0(Ω)` and `‖∇v‖ ≤ K` almost everywhere,
with `K ≥ 0`. Then

`(λ - L K P) ‖∇(u - v)‖₂² ≤ ∫_Ω ⟨A(x, u) ∇u - A(x, v) ∇v, ∇(u - v)⟩`. -/
theorem mul_norm_gradient_sub_sq_le_energyFormH1_quasilinear_sub {P K : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x ↦ A x s) lam Lam)
    (hlip : ∀ x ∈ Omega, ∀ s t : ℝ, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((A x s - A x t) *ᵥ ξ)| ≤ L * |s - t| * ‖η‖ * ‖ξ‖)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hpoincare : ∀ w : W1p0 mu Omega 2,
      ‖W1p.value (w : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (w : W1p mu Omega 2)‖)
    {u v : W1p mu Omega 2}
    (hAu : AEStronglyMeasurable (fun x ↦ A x (W1p.value u x)) (mu.restrict Omega))
    (hAv : AEStronglyMeasurable (fun x ↦ A x (W1p.value v x)) (mu.restrict Omega))
    (hvK : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient v x‖ ≤ K)
    (huv : u - v ∈ w1p0Submodule mu Omega 2) :
    (lam - L * K * P) * ‖W1p.gradient (u - v)‖ ^ 2 ≤
      energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u (u - v) -
        energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v (u - v) := by
  simpa [W1p.gradient_zero, W1p.value_zero] using
    mul_norm_gradient_sub_sub_sq_le_energyFormH1_quasilinear_sub_add (d := 0) hA hlip hL hK
      hpoincare hAu hAv hvK (by simpa using huv)

omit [DecidableEq ι] in
/-- Testing two weak equations `Q u = ℓ` and `Q v = ℓ'` with `w ∈ W^{1,2}_0(Ω)` bounds the
difference of the two energy forms by `‖ℓ - ℓ'‖ ‖w‖`. -/
private theorem energyFormH1_sub_le_opNorm_mul_norm {u v w : W1p mu Omega 2}
    {ℓ ℓ' : StrongDual ℝ (W1p0 mu Omega 2)} (hw : w ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ φ : W1p0 mu Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u φ = ℓ φ)
    (hv : ∀ φ : W1p0 mu Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v φ = ℓ' φ) :
    energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u w -
      energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v w ≤ ‖ℓ - ℓ'‖ * ‖w‖ := by
  set W : W1p0 mu Omega 2 := ⟨w, hw⟩
  have hW : ‖W‖ = ‖w‖ := (Submodule.norm_coe W).symm
  have he : (ℓ - ℓ') W = energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u w -
      energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v w :=
    (sub_apply ℓ ℓ' W).trans (congrArg₂ (· - ·) (hu W).symm (hv W).symm)
  calc _ = (ℓ - ℓ') W := he.symm
    _ ≤ ‖(ℓ - ℓ') W‖ := le_abs_self _
    _ ≤ ‖ℓ - ℓ'‖ * ‖W‖ := (ℓ - ℓ').le_opNorm W
    _ = ‖ℓ - ℓ'‖ * ‖w‖ := by rw [hW]

/-- The arithmetic of the Lipschitz estimate: if `c > 0`, `Q, D, N ≥ 0`, `c G² ≤ D N` and
`N² ≤ Q G²`, then `N ≤ Q D / c`. -/
private theorem le_div_of_mul_sq_le {c G D N Q : ℝ} (hc : 0 < c) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (hmono : c * G ^ 2 ≤ D * N) (hnorm : N ^ 2 ≤ Q * G ^ 2) : N ≤ Q * D / c := by
  rcases hN.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  rw [le_div_iff₀ hc]
  -- `c N² ≤ c Q G² ≤ Q D N`, and `N > 0`.
  have h : N * (N * c) ≤ N * (Q * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hnorm hc.le, mul_le_mul_of_nonneg_left hmono hQ]
  exact le_of_mul_le_mul_left h hpos

/-- **Lipschitz dependence on the forcing and the boundary values for quasilinear equations.**
Let `A(x, s)` be uniformly elliptic with constants `λ, Λ` on `Ω` for every `s` and Lipschitz in
`s` with constant `L ≥ 0`, uniformly in `x ∈ Ω`, and let `Ω` carry the Poincaré inequality
`‖w‖₂ ≤ P ‖∇w‖₂` on `W^{1,2}_0(Ω)`. Let `u, v ∈ W^{1,2}(Ω)` be weak solutions of

`-div(A(x, u) ∇u) = ℓ`, `-div(A(x, v) ∇v) = ℓ'`

with boundary values `g` and `g'`, `u - g, v - g' ∈ W^{1,2}_0(Ω)`, and with `x ↦ A(x, u(x))` and
`x ↦ A(x, v(x))` measurable. If `‖∇v‖ ≤ K` almost everywhere, with `K ≥ 0` and `L K P < λ`, then

`‖u - v‖_{H¹} ≤ (P² + 1) (‖ℓ - ℓ'‖ + (Λ + L K) ‖g - g'‖_{H¹}) / (λ - L K P) + ‖g - g'‖_{H¹}`. -/
theorem norm_sub_le_add_norm_sub_of_forall_energyFormH1_quasilinear_eq {P K : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x ↦ A x s) lam Lam)
    (hlip : ∀ x ∈ Omega, ∀ s t : ℝ, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((A x s - A x t) *ᵥ ξ)| ≤ L * |s - t| * ‖η‖ * ‖ξ‖)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hpoincare : ∀ w : W1p0 mu Omega 2,
      ‖W1p.value (w : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (w : W1p mu Omega 2)‖)
    (hLKP : L * K * P < lam)
    {g g' u v : W1p mu Omega 2} {ℓ ℓ' : StrongDual ℝ (W1p0 mu Omega 2)}
    (hAu : AEStronglyMeasurable (fun x ↦ A x (W1p.value u x)) (mu.restrict Omega))
    (hAv : AEStronglyMeasurable (fun x ↦ A x (W1p.value v x)) (mu.restrict Omega))
    (hvK : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient v x‖ ≤ K)
    (hug : u - g ∈ w1p0Submodule mu Omega 2) (hvg : v - g' ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ φ : W1p0 mu Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u φ = ℓ φ)
    (hv : ∀ φ : W1p0 mu Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v φ = ℓ' φ) :
    ‖u - v‖ ≤
      (P ^ 2 + 1) * (‖ℓ - ℓ'‖ + (Lam + L * K) * ‖g - g'‖) / (lam - L * K * P) + ‖g - g'‖ := by
  set d := g - g'
  set w := u - v - d
  have hw : w ∈ w1p0Submodule mu Omega 2 := by
    have h := (w1p0Submodule mu Omega 2).sub_mem hug hvg
    rwa [show u - g - (v - g') = w by simp only [w, d]; abel] at h
  have hLam := (hA 0).upper_nonneg
  -- The energy terms carrying `d` are bounded by `(Λ + L K) ‖d‖ ‖w‖`.
  have hd : (Lam * ‖W1p.gradient d‖ + L * K * ‖W1p.value d‖) * ‖W1p.gradient w‖ ≤
      (Lam + L * K) * ‖d‖ * ‖w‖ := by
    have := mul_nonneg hL hK
    calc (Lam * ‖W1p.gradient d‖ + L * K * ‖W1p.value d‖) * ‖W1p.gradient w‖
        ≤ (Lam * ‖d‖ + L * K * ‖d‖) * ‖w‖ := by
          gcongr
          exacts [W1p.norm_gradient_le d, W1p.norm_value_le d, W1p.norm_gradient_le w]
      _ = (Lam + L * K) * ‖d‖ * ‖w‖ := by ring
  have hwle : ‖w‖ ≤ (P ^ 2 + 1) * (‖ℓ - ℓ'‖ + (Lam + L * K) * ‖d‖) / (lam - L * K * P) := by
    refine le_div_of_mul_sq_le (sub_pos.2 hLKP) (by positivity) (by positivity) (norm_nonneg _)
      ?_ (W1p.norm_sq_le_mul_norm_gradient_sq_of_norm_value_le (hpoincare ⟨w, hw⟩))
    have hmono := mul_norm_gradient_sub_sub_sq_le_energyFormH1_quasilinear_sub_add hA hlip hL hK
      hpoincare hAu hAv hvK hw
    have hlin := energyFormH1_sub_le_opNorm_mul_norm hw hu hv
    linarith [hmono, hlin, hd]
  calc ‖u - v‖ = ‖w + d‖ := by simp only [w, sub_add_cancel]
    _ ≤ ‖w‖ + ‖d‖ := norm_add_le w d
    _ ≤ _ := by gcongr

/-- **Lipschitz dependence on the forcing for quasilinear equations.** Let `A(x, s)` be uniformly
elliptic with constants `λ, Λ` on `Ω` for every `s` and Lipschitz in `s` with constant `L ≥ 0`,
uniformly in `x ∈ Ω`, and let `Ω` carry the Poincaré inequality `‖w‖₂ ≤ P ‖∇w‖₂` on
`W^{1,2}_0(Ω)`. Let `u, v ∈ W^{1,2}(Ω)` be weak solutions of

`-div(A(x, u) ∇u) = ℓ`, `-div(A(x, v) ∇v) = ℓ'`

with the same boundary values `g`, `u - g, v - g ∈ W^{1,2}_0(Ω)`, and with `x ↦ A(x, u(x))` and
`x ↦ A(x, v(x))` measurable. If `‖∇v‖ ≤ K` almost everywhere, with `K ≥ 0` and `L K P < λ`, then

`‖u - v‖_{H¹} ≤ (P² + 1) ‖ℓ - ℓ'‖ / (λ - L K P)`. -/
theorem norm_sub_le_of_forall_energyFormH1_quasilinear_eq {P K : ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (fun x ↦ A x s) lam Lam)
    (hlip : ∀ x ∈ Omega, ∀ s t : ℝ, ∀ η ξ : EuclideanSpace ℝ ι,
      |η ⬝ᵥ ((A x s - A x t) *ᵥ ξ)| ≤ L * |s - t| * ‖η‖ * ‖ξ‖)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hpoincare : ∀ w : W1p0 mu Omega 2,
      ‖W1p.value (w : W1p mu Omega 2)‖ ≤ P * ‖W1p.gradient (w : W1p mu Omega 2)‖)
    (hLKP : L * K * P < lam)
    {g u v : W1p mu Omega 2} {ℓ ℓ' : StrongDual ℝ (W1p0 mu Omega 2)}
    (hAu : AEStronglyMeasurable (fun x ↦ A x (W1p.value u x)) (mu.restrict Omega))
    (hAv : AEStronglyMeasurable (fun x ↦ A x (W1p.value v x)) (mu.restrict Omega))
    (hvK : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient v x‖ ≤ K)
    (hug : u - g ∈ w1p0Submodule mu Omega 2) (hvg : v - g ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ φ : W1p0 mu Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u φ = ℓ φ)
    (hv : ∀ φ : W1p0 mu Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v φ = ℓ' φ) :
    ‖u - v‖ ≤ (P ^ 2 + 1) * ‖ℓ - ℓ'‖ / (lam - L * K * P) := by
  simpa using norm_sub_le_add_norm_sub_of_forall_energyFormH1_quasilinear_eq hA hlip hL hK
    hpoincare hLKP hAu hAv hvK hug hvg hu hv

/-- **Lipschitz dependence on the forcing and the boundary values on a bounded domain.** Let
`Ω ⊆ B(z, R) ⊆ ℝⁿ⁺¹`, let `A(x, s)` be uniformly elliptic with constants `λ, Λ` on `Ω` for every
`s` and Lipschitz in `s` with constant `L ≥ 0`, uniformly in `x ∈ Ω`. Let `u, v ∈ W^{1,2}(Ω)` be
weak solutions of `-div(A(x, u) ∇u) = ℓ` and `-div(A(x, v) ∇v) = ℓ'` with boundary values `g` and
`g'`, and with `x ↦ A(x, u(x))` and `x ↦ A(x, v(x))` measurable. If `‖∇v‖ ≤ K` almost
everywhere, with `K ≥ 0` and `2 L K R < λ`, then

`‖u - v‖_{H¹} ≤ ((2R)² + 1) (‖ℓ - ℓ'‖ + (Λ + L K) ‖g - g'‖_{H¹}) / (λ - 2 L K R) +
  ‖g - g'‖_{H¹}`. -/
theorem norm_sub_le_add_norm_sub_of_forall_energyFormH1_quasilinear_eq_of_subset_ball
    {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x ↦ A x s) lam Lam)
    (hlip : ∀ x ∈ Omega, ∀ s t : ℝ, ∀ η ξ : EuclideanSpace ℝ (Fin (n + 1)),
      |η ⬝ᵥ ((A x s - A x t) *ᵥ ξ)| ≤ L * |s - t| * ‖η‖ * ‖ξ‖)
    (hL : 0 ≤ L) {K : ℝ} (hK : 0 ≤ K) {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hLKR : L * K * (2 * R) < lam)
    {g g' u v : W1p volume Omega 2} {ℓ ℓ' : StrongDual ℝ (W1p0 volume Omega 2)}
    (hAu : AEStronglyMeasurable (fun x ↦ A x (W1p.value u x)) (volume.restrict Omega))
    (hAv : AEStronglyMeasurable (fun x ↦ A x (W1p.value v x)) (volume.restrict Omega))
    (hvK : ∀ᵐ x ∂volume.restrict Omega, ‖W1p.gradient v x‖ ≤ K)
    (hug : u - g ∈ w1p0Submodule volume Omega 2) (hvg : v - g' ∈ w1p0Submodule volume Omega 2)
    (hu : ∀ φ : W1p0 volume Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u φ = ℓ φ)
    (hv : ∀ φ : W1p0 volume Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v φ = ℓ' φ) :
    ‖u - v‖ ≤ ((2 * R) ^ 2 + 1) * (‖ℓ - ℓ'‖ + (Lam + L * K) * ‖g - g'‖) /
      (lam - L * K * (2 * R)) + ‖g - g'‖ :=
  norm_sub_le_add_norm_sub_of_forall_energyFormH1_quasilinear_eq hA hlip hL hK
    (fun w ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_ball hOmega w.property) hLKR hAu hAv
    hvK hug hvg hu hv

/-- **Lipschitz dependence on the forcing on a bounded domain.** Let `Ω ⊆ B(z, R) ⊆ ℝⁿ⁺¹`, let
`A(x, s)` be uniformly elliptic with constants `λ, Λ` on `Ω` for every `s` and Lipschitz in `s`
with constant `L ≥ 0`, uniformly in `x ∈ Ω`. Let `u, v ∈ W^{1,2}(Ω)` be weak solutions of
`-div(A(x, u) ∇u) = ℓ` and `-div(A(x, v) ∇v) = ℓ'` with the same boundary values `g`, and with
`x ↦ A(x, u(x))` and `x ↦ A(x, v(x))` measurable. If `‖∇v‖ ≤ K` almost everywhere, with `K ≥ 0`
and `2 L K R < λ`, then `‖u - v‖_{H¹} ≤ ((2R)² + 1) ‖ℓ - ℓ'‖ / (λ - 2 L K R)`. -/
theorem norm_sub_le_of_forall_energyFormH1_quasilinear_eq_of_subset_ball
    {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ s, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x ↦ A x s) lam Lam)
    (hlip : ∀ x ∈ Omega, ∀ s t : ℝ, ∀ η ξ : EuclideanSpace ℝ (Fin (n + 1)),
      |η ⬝ᵥ ((A x s - A x t) *ᵥ ξ)| ≤ L * |s - t| * ‖η‖ * ‖ξ‖)
    (hL : 0 ≤ L) {K : ℝ} (hK : 0 ≤ K) {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hLKR : L * K * (2 * R) < lam)
    {g u v : W1p volume Omega 2} {ℓ ℓ' : StrongDual ℝ (W1p0 volume Omega 2)}
    (hAu : AEStronglyMeasurable (fun x ↦ A x (W1p.value u x)) (volume.restrict Omega))
    (hAv : AEStronglyMeasurable (fun x ↦ A x (W1p.value v x)) (volume.restrict Omega))
    (hvK : ∀ᵐ x ∂volume.restrict Omega, ‖W1p.gradient v x‖ ≤ K)
    (hug : u - g ∈ w1p0Submodule volume Omega 2) (hvg : v - g ∈ w1p0Submodule volume Omega 2)
    (hu : ∀ φ : W1p0 volume Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value u x)) 0 0 u φ = ℓ φ)
    (hv : ∀ φ : W1p0 volume Omega 2,
      energyFormH1 (fun x ↦ A x (W1p.value v x)) 0 0 v φ = ℓ' φ) :
    ‖u - v‖ ≤ ((2 * R) ^ 2 + 1) * ‖ℓ - ℓ'‖ / (lam - L * K * (2 * R)) :=
  norm_sub_le_of_forall_energyFormH1_quasilinear_eq hA hlip hL hK
    (fun w ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_ball hOmega w.property) hLKR hAu hAv
    hvK hug hvg hu hv

end TauCeti.PDE
