/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Calculus.Dunkl.Basic
public import TauCeti.Analysis.Calculus.Dunkl.Kernel.Homogeneous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Dunkl.Eigenfunction
import TauCeti.Analysis.Calculus.Dunkl.Polynomial
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Normed.Group.Pi

/-!
# The type-A Dunkl kernel

For a multiplicity `k` with `0 ≤ re k` and a spectral parameter `z : ι → ℂ`, the Dunkl kernel
`E_k(z, ·)` is the unique entire function with
`Dᵢ E_k(z, ·) = zᵢ E_k(z, ·)` for every `i`, and `E_k(z, 0) = 1`.
It replaces the exponential `exp ⟨z, x⟩`, which it is for `k = 0`, in the harmonic analysis of the
Dunkl operators: it is the integral kernel of the Dunkl transform and of the Dunkl–Laplace
transform, and its average over the permutations is the type-A Bessel function.

The kernel is the sum of its homogeneous parts `TauCeti.dunklKernelPart`, which decay factorially.

## Main definitions

* `TauCeti.dunklKernel k z x`: the Dunkl kernel `E_k(z, x)`.

## Main results

* `TauCeti.analyticOnNhd_dunklKernel`: the kernel is entire in both arguments jointly.
* `TauCeti.dunklFun_dunklKernel`, `TauCeti.dunklKernel_zero_right`: the Dunkl equations and the
  normalization.
* `TauCeti.eqOn_dunklKernel`, `TauCeti.existsUnique_dunklFun_eq`: these determine the kernel, also
  among holomorphic functions defined only near the origin.
* `TauCeti.dunklKernel_comm`, `TauCeti.dunklKernel_smul_left`,
  `TauCeti.dunklKernel_comp_equiv`: symmetry, homogeneity and invariance under reindexing, in
  particular under permutations.
* `TauCeti.dunklKernel_add_const`: a diagonal translation multiplies the kernel by an exponential.
* `TauCeti.norm_dunklKernel_le`: exponential growth.
* `TauCeti.dunklKernel_zero`: at `k = 0` the kernel is `exp (∑ᵢ zᵢ xᵢ)`.

## References

* C. F. Dunkl, *Integral kernels with reflection group invariance*, Canad. J. Math. 43 (1991),
  1213–1227.
* M. F. E. de Jeu, *The Dunkl transform*, Invent. Math. 113 (1993), 147–162, for the growth
  estimate.
* E. M. Opdam, *Dunkl operators, Bessel functions and the discriminant of a finite Coxeter group*,
  Compositio Math. 85 (1993), 333–373, Proposition 6.7.
* M. Rösler, *Dunkl operators: theory and applications*, arXiv:math/0210366v1 (2002), §2.
-/

public section

open MvPolynomial Equiv Set

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℂ}

/-- The type-A Dunkl kernel `E_k(z, x)`, the sum of the homogeneous parts
`TauCeti.dunklKernelPart`. It is meaningful for `0 ≤ re k`. -/
noncomputable def dunklKernel (k : ℂ) (z x : ι → ℂ) : ℂ :=
  ∑' m, eval x (dunklKernelPart k m z)

/-- The hypothesis on the multiplicity, in the form used by the results over `ℝ` and `ℂ`. -/
private theorem rclikeRe_nonneg (hk : 0 ≤ k.re) : 0 ≤ RCLike.re k := by
  rwa [RCLike.re_eq_complex_re]

/-- The summable bound for the homogeneous parts on a ball in both arguments. -/
private theorem norm_eval_dunklKernelPart_le_of_norm_le (hk : 0 ≤ k.re) (m : ℕ) {z x : ι → ℂ}
    {A B : ℝ} (hz : ‖z‖ ≤ A) (hx : ‖x‖ ≤ B) :
    ‖eval x (dunklKernelPart k m z)‖ ≤
      √(Fintype.card ι).factorial * ((Fintype.card ι * (A * B)) ^ m / m.factorial) := by
  refine norm_eval_dunklKernelPart_le (rclikeRe_nonneg hk) m fun σ ↦
    (Pi.norm_sum_mul_le_card_mul_norm_mul_norm z (x ∘ σ)).trans ?_
  have := (norm_nonneg z).trans hz
  gcongr
  exact (pi_norm_comp_le x σ).trans hx

private theorem summable_bound (c M : ℝ) : Summable fun m : ℕ ↦ c * (M ^ m / m.factorial) :=
  (Real.summable_pow_div_factorial M).mul_left c

/-- The Dunkl kernel is the sum of its homogeneous parts. -/
theorem hasSum_dunklKernel (hk : 0 ≤ k.re) (z x : ι → ℂ) :
    HasSum (fun m ↦ eval x (dunklKernelPart k m z)) (dunklKernel k z x) :=
  (Summable.of_norm_bounded (summable_bound _ _) fun m ↦
    norm_eval_dunklKernelPart_le_of_norm_le hk m le_rfl le_rfl).hasSum

/-- **The Dunkl kernel is entire**, jointly in the spectral parameter and the variable. -/
theorem analyticOnNhd_dunklKernel (hk : 0 ≤ k.re) :
    AnalyticOnNhd ℂ (fun p : (ι → ℂ) × (ι → ℂ) ↦ dunklKernel k p.1 p.2) univ := by
  intro p _
  have hp : p ∈ Metric.ball (0 : (ι → ℂ) × (ι → ℂ)) (‖p‖ + 1) := by simp
  refine analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional
    (summable_bound (√(Fintype.card ι).factorial)
      (Fintype.card ι * ((‖p‖ + 1) * (‖p‖ + 1))))
    (fun m ↦ (analyticOnNhd_eval_dunklKernelPart (rclikeRe_nonneg hk) m).differentiableOn.mono
      (subset_univ _))
    Metric.isOpen_ball (fun m q hq ↦ ?_) p hp
  have hq' : ‖q‖ ≤ ‖p‖ + 1 := (mem_ball_zero_iff.1 hq).le
  exact norm_eval_dunklKernelPart_le_of_norm_le hk m ((norm_fst_le q).trans hq')
    ((norm_snd_le q).trans hq')

/-- The Dunkl kernel is an entire function of its second argument. -/
theorem differentiable_dunklKernel (hk : 0 ≤ k.re) (z : ι → ℂ) :
    Differentiable ℂ (dunklKernel k z) := fun x ↦
  (analyticOnNhd_dunklKernel hk (z, x) (mem_univ _)).differentiableAt.comp x
    ((differentiableAt_const z).prodMk differentiableAt_id)

/-- **The Dunkl equations**: `Dᵢ E_k(z, ·) = zᵢ E_k(z, ·)`. -/
@[simp]
theorem dunklFun_dunklKernel (hk : 0 ≤ k.re) (i : ι) (z x : ι → ℂ) :
    dunklFun k i (dunklKernel k z) x = z i * dunklKernel k z x := by
  let F : ℕ → (ι → ℂ) → ℂ := fun m y ↦ eval y (dunklKernelPart k m z)
  have hx : x ∈ Metric.ball (0 : ι → ℂ) (‖x‖ + 1) := by simp
  have hF (m : ℕ) : DifferentiableOn ℂ (F m) (Metric.ball 0 (‖x‖ + 1)) := fun y _ ↦
    ((analyticOnNhd_eval_dunklKernelPart (rclikeRe_nonneg hk) m (z, y)
      (mem_univ _)).differentiableAt.comp y
        ((differentiableAt_const z).prodMk differentiableAt_id)).differentiableWithinAt
  have hle (m : ℕ) (y : ι → ℂ) (hy : y ∈ Metric.ball (0 : ι → ℂ) (‖x‖ + 1)) :=
    norm_eval_dunklKernelPart_le_of_norm_le hk m (z := z) le_rfl (mem_ball_zero_iff.1 hy).le
  have hsum := summable_bound (√(Fintype.card ι).factorial)
    (Fintype.card ι * (‖z‖ * (‖x‖ + 1)))
  have hd : HasSum (fun m ↦ fderiv ℂ (F m) x) (fderiv ℂ (dunklKernel k z) x) := by
    have h := hsum.hasFDerivAt_tsum_of_norm_le hF Metric.isOpen_ball hle hx
    have hE : dunklKernel k z = fun y ↦ ∑' m, F m y :=
      funext fun y ↦ (hasSum_dunklKernel hk z y).tsum_eq.symm
    rw [hE, h.fderiv]
    exact (hsum.summable_norm_fderiv_of_norm_le hF Metric.isOpen_ball hle hx).of_norm.hasSum
  have h1 := hasSum_dunklFun k i (fun j ↦ hasSum_dunklKernel hk z _) hd
  -- The term of degree zero is killed, and the others are shifted by one degree.
  rw [← hasSum_nat_add_iff' 1] at h1
  simp only [F, dunklFun_eval, dunkl_dunklKernelPart_succ (rclikeRe_nonneg hk), smul_eval,
    Finset.sum_range_one, dunklKernelPart_degree_zero (rclikeRe_nonneg hk), dunkl_one, map_zero,
    sub_zero] at h1
  exact h1.unique ((hasSum_dunklKernel hk z x).mul_left (z i))

/-- The Dunkl kernel is normalized: `E_k(z, 0) = 1`. -/
@[simp]
theorem dunklKernel_zero_right (hk : 0 ≤ k.re) (z : ι → ℂ) : dunklKernel k z 0 = 1 := by
  refine (hasSum_dunklKernel hk z 0).unique ?_
  have h (m : ℕ) (hm : m ≠ 0) : eval 0 (dunklKernelPart k m z) = 0 := by
    simpa [hm] using (isHomogeneous_dunklKernelPart k m z).eval_smul 0 0
  simpa [dunklKernelPart_degree_zero (rclikeRe_nonneg hk)] using hasSum_single 0 h

/-- **Symmetry of the Dunkl kernel**: `E_k(z, x) = E_k(x, z)`. -/
theorem dunklKernel_comm (hk : 0 ≤ k.re) (z x : ι → ℂ) :
    dunklKernel k z x = dunklKernel k x z := by
  unfold dunklKernel
  exact tsum_congr fun m ↦ eval_dunklKernelPart_comm (rclikeRe_nonneg hk) m z x

/-- The Dunkl kernel with spectral parameter `0` is constant. -/
@[simp]
theorem dunklKernel_zero_left (hk : 0 ≤ k.re) (x : ι → ℂ) : dunklKernel k 0 x = 1 := by
  rw [dunklKernel_comm hk, dunklKernel_zero_right hk]

/-- **Uniqueness of the Dunkl kernel.** On an open set which is star-shaped about the origin and
invariant under the permutations of the coordinates, the Dunkl kernel is the only holomorphic
solution of the Dunkl equations with value `1` at the origin. -/
theorem eqOn_dunklKernel (hk : 0 ≤ k.re) {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) (hperm : ∀ σ : Perm ι, ∀ y ∈ U, y ∘ σ ∈ U) {f : (ι → ℂ) → ℂ}
    {z : ι → ℂ} (hf : DifferentiableOn ℂ f U)
    (hf' : ∀ i, ∀ y ∈ U, dunklFun k i f y = z i * f y) (h0 : f 0 = 1) :
    EqOn f (dunklKernel k z) U :=
  eqOn_of_dunklFun_eq (rclikeRe_nonneg hk) hU hstar hperm hf
    (differentiable_dunklKernel hk z).differentiableOn hf'
    (fun i y _ ↦ dunklFun_dunklKernel hk i z y) (by rw [h0, dunklKernel_zero_right hk])

/-- An entire function which satisfies the Dunkl equations and has value `1` at the origin is the
Dunkl kernel. -/
theorem eq_dunklKernel (hk : 0 ≤ k.re) {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : Differentiable ℂ f)
    (hf' : ∀ i y, dunklFun k i f y = z i * f y) (h0 : f 0 = 1) : f = dunklKernel k z :=
  eqOn_univ _ _ |>.1 <| eqOn_dunklKernel hk isOpen_univ (convex_univ.starConvex (mem_univ _))
    (fun _ _ _ ↦ mem_univ _) hf.differentiableOn (fun i y _ ↦ hf' i y) h0

/-- **Existence and uniqueness of the Dunkl kernel**: for `0 ≤ re k` and every `z` there is exactly
one entire function with `Dᵢ f = zᵢ f` for every `i` and `f 0 = 1`. -/
theorem existsUnique_dunklFun_eq (hk : 0 ≤ k.re) (z : ι → ℂ) :
    ∃! f : (ι → ℂ) → ℂ, Differentiable ℂ f ∧ (∀ i y, dunklFun k i f y = z i * f y) ∧ f 0 = 1 :=
  ⟨dunklKernel k z, ⟨differentiable_dunklKernel hk z, fun i y ↦ dunklFun_dunklKernel hk i z y,
    dunklKernel_zero_right hk z⟩, fun _ hf ↦ eq_dunklKernel hk hf.1 hf.2.1 hf.2.2⟩

/-- Scalars move between the arguments: `E_k(c z, x) = E_k(z, c x)`. -/
theorem dunklKernel_smul_left (hk : 0 ≤ k.re) (c : ℂ) (z x : ι → ℂ) :
    dunklKernel k (c • z) x = dunklKernel k z (c • x) := by
  unfold dunklKernel
  refine tsum_congr fun m ↦ ?_
  rw [dunklKernelPart_smul (rclikeRe_nonneg hk), smul_eval,
    (isHomogeneous_dunklKernelPart k m z).eval_smul]

/-- **Invariance**: `E_k(z ∘ e, x ∘ e) = E_k(z, x)` for every bijection `e` of the index types, for
instance a permutation of the coordinates. -/
@[simp]
theorem dunklKernel_comp_equiv {τ : Type*} [Fintype τ] [DecidableEq τ] (hk : 0 ≤ k.re) (e : ι ≃ τ)
    (z x : τ → ℂ) : dunklKernel k (z ∘ e) (x ∘ e) = dunklKernel k z x := by
  unfold dunklKernel
  exact tsum_congr fun m ↦ eval_comp_dunklKernelPart_comp (rclikeRe_nonneg hk) m e z x

/-- **Diagonal translation**: `E_k(z, x + s 𝟙) = exp (s ∑ᵢ zᵢ) E_k(z, x)`. -/
theorem dunklKernel_add_const (hk : 0 ≤ k.re) (z x : ι → ℂ) (s : ℂ) :
    dunklKernel k z (fun i ↦ x i + s) = Complex.exp (s * ∑ i, z i) * dunklKernel k z x := by
  let g : ℂ → ℂ := fun t ↦ Complex.exp (-(t * ∑ i, z i)) * dunklKernel k z (x + t • 1)
  have hg (t : ℂ) : HasDerivAt g 0 t := by
    have h1 : HasDerivAt (fun t : ℂ ↦ x + t • (1 : ι → ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).smul_const (1 : ι → ℂ)).const_add x
    have h2 : HasDerivAt (fun t : ℂ ↦ dunklKernel k z (x + t • 1))
        ((∑ i, z i) * dunklKernel k z (x + t • 1)) t := by
      have h := (differentiable_dunklKernel hk z (x + t • 1)).hasFDerivAt.comp_hasDerivAt t h1
      simp_rw [← sum_dunklFun k, dunklFun_dunklKernel hk, ← Finset.sum_mul] at h
      exact h
    have h3 : HasDerivAt (fun t : ℂ ↦ Complex.exp (-(t * ∑ i, z i)))
        (Complex.exp (-(t * ∑ i, z i)) * -∑ i, z i) t := by
      simpa using ((hasDerivAt_id t).mul_const (∑ i, z i)).neg.cexp
    exact (h3.fun_mul h2).congr_deriv (by ring)
  have h := is_const_of_hasDerivAt_zero hg s 0
  have hx : (fun i ↦ x i + s) = x + s • 1 := by
    ext
    simp
  simp only [g, zero_mul, neg_zero, Complex.exp_zero, one_mul, zero_smul, add_zero] at h
  rw [hx, ← h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- **Growth of the Dunkl kernel**: `|E_k(z, x)| ≤ √n! e^M`, where `n` is the number of coordinates
and `M` bounds the real parts of the pairings `∑ᵢ zᵢ x_{σ i}` of `z` with the permutations
of `x`. -/
theorem norm_dunklKernel_le (hk : 0 ≤ k.re) {z x : ι → ℂ} {M : ℝ}
    (hM : ∀ σ : Perm ι, (∑ i, z i * x (σ i)).re ≤ M) :
    ‖dunklKernel k z x‖ ≤ √(Fintype.card ι).factorial * Real.exp M := by
  simpa [dunklKernel_zero_right hk] using
    norm_le_of_dunklFun_eq (f := dunklKernel k z) (rclikeRe_nonneg hk) isOpen_univ
    (convex_univ.starConvex (mem_univ _)) (fun _ _ _ ↦ mem_univ _)
    (differentiable_dunklKernel hk z).differentiableOn
    (fun i y _ ↦ dunklFun_dunklKernel hk i z y) (mem_univ x)
    (by simpa only [RCLike.re_eq_complex_re] using hM)

/-- At multiplicity zero the Dunkl kernel is the exponential `exp (∑ᵢ zᵢ xᵢ)`. -/
@[simp]
theorem dunklKernel_zero (z x : ι → ℂ) :
    dunklKernel 0 z x = Complex.exp (∑ i, z i * x i) := by
  have hd (y : ι → ℂ) : HasFDerivAt (fun y : ι → ℂ ↦ Complex.exp (∑ i, z i * y i))
      (Complex.exp (∑ i, z i * y i) •
        ∑ i, z i • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)) y :=
    (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_apply i y).const_mul (z i)).cexp
  refine (congrFun (eq_dunklKernel (by simp) (fun y ↦ (hd y).differentiableAt)
    (fun i y ↦ ?_) (by simp)) x).symm
  simp [(hd y).fderiv, Pi.single_apply, mul_comm]

end TauCeti
