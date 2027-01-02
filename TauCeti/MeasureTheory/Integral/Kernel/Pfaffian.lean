/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Kernel
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Alternating.Inverse
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Integral.Bochner.Dirac

/-!
# Pfaffian projection kernels

A skew kernel `K : E → E → Matrix (Fin 2) (Fin 2) 𝕜` is a Pfaffian projection kernel of rank `n`
with respect to `μ` when `∫ K(z, z)₀₁ dμ(z) = n` and

`∫ K(z, x)₀σ K(z, y)₁₀ dμ(z) = K(x, y)σ₀`,  `∫ K(z, x)₀σ K(z, y)₁₁ dμ(z) = 0`.

These relations play the role of the reproducing identity of a projection kernel: expanding a
Pfaffian in one of its points gives the Pfaffian form of Gaudin's lemma,

`∫ pf [K] (x₁, …, xₖ, z) dμ(z) = (n - k) pf [K] (x₁, …, xₖ)`.

The kernels of the finite Pfaffian ensembles come from a scalar skew kernel `s` and finitely many
functions `fᵢ`. Put `Fᵢ(x) = ∫ s(x, z) fᵢ(z) dμ(z)` and `Aᵢⱼ = ∫ fᵢ Fⱼ dμ`. If `C` is the negative
of the inverse of `A`, then `(G x)ᵀ C G(y) - S(x, y)` is a Pfaffian projection kernel of rank the
number of functions, where `G(x)` has the columns `f(x)` and `F(x)`, and `s(x, y)` is the lower
right entry of `S(x, y)`, the other three being zero.

## Main definitions

* `TauCeti.IsPfaffianProjectionKernel K μ n`: `K` is a Pfaffian projection kernel of rank `n`.

## Main results

* `TauCeti.IsPfaffianProjectionKernel.integral_kernelPfaffian_snoc`: Gaudin's lemma.
* `TauCeti.IsPfaffianProjectionKernel.kernelPfaffian_nonneg`: nonnegativity of the Pfaffians at
  fewer points, and `TauCeti.IsPfaffianProjectionKernel.kernelPfaffian_nonneg_of_forall_gt` at any
  number of points when those at more than `n` points vanish.
* `TauCeti.IsPfaffianProjectionKernel.lintegral_ofReal_kernelPfaffian_snoc`: Gaudin's lemma for
  nonnegative Pfaffians, with values in `ℝ≥0∞`.
* `TauCeti.IsPfaffianProjectionKernel.aestronglyMeasurable_kernelPfaffian`,
  `TauCeti.IsPfaffianProjectionKernel.integrable_kernelPfaffian`: measurability and integrability
  of the Pfaffian at `n` points pass to fewer points.
* `TauCeti.IsPfaffianProjectionKernel.integral_kernelPfaffian`: the total masses of the Pfaffians.
* `TauCeti.IsPfaffianProjectionKernel.kernelPfaffian_eq_factorial_mul`: the total mass fixes the
  constant of a Pfaffian known up to a constant factor.
* `TauCeti.IsPfaffianProjectionKernel.comp_of_map_add_dirac`: removing a unit atom `a` of the
  measure lowers the rank by one if `K(a, a)₀₁ = 1` and the second rows of the blocks `K(a, x)` at
  the remaining points `x` vanish.
* `TauCeti.measurable_kernelPfaffian`: measurability of the Pfaffians in the points.
* `TauCeti.isPfaffianProjectionKernel_correctedPairKernel`: the kernel of a finite family of
  functions.
* `Matrix.correctedPairKernel_apply_one_one_eq_integral`: for such a kernel `K` on the line,
  `K(x, y)₁₁ + s(x, y)` is a primitive of `K(x, y)₀₁` in `x`, if the `fᵢ` are interval integrable
  with primitives `Fᵢ`.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  §5.1 (Theorem 5.1.4) and Chapter 6.
* C. A. Tracy and H. Widom, *Correlation functions, cluster functions, and spacing distributions
  for random matrices*, J. Stat. Phys. 92 (1998), 809–835.
-/

public section

noncomputable section

open MeasureTheory Matrix Finset
open scoped Nat

namespace TauCeti

variable {E 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace E] {μ : Measure E}
  {K : E → E → Matrix (Fin 2) (Fin 2) 𝕜} {n k : ℕ}

/-- A skew matrix kernel `K` is a **Pfaffian projection kernel** of rank `n` with respect to `μ`
when `K(z, z)₀₁` integrates to `n` and `z ↦ K(z, x)₀σ K(z, y)₁τ` integrates to `K(x, y)σ₀` for
`τ = 0` and to `0` for `τ = 1`. -/
structure IsPfaffianProjectionKernel (K : E → E → Matrix (Fin 2) (Fin 2) 𝕜) (μ : Measure E)
    (n : ℕ) : Prop where
  /-- The kernel is skew. -/
  transpose (x y : E) : (K y x)ᵀ = -K x y
  /-- The upper right entry on the diagonal is integrable. -/
  integrable_diag : Integrable (fun z ↦ K z z 0 1) μ
  /-- The upper right entry on the diagonal integrates to the rank. -/
  integral_diag : ∫ z, K z z 0 1 ∂μ = n
  /-- The products in the reproducing identity are integrable. -/
  integrable_mul (x y : E) (σ τ : Fin 2) : Integrable (fun z ↦ K z x 0 σ * K z y 1 τ) μ
  /-- The reproducing identity. -/
  integral_mul (x y : E) (σ τ : Fin 2) :
    ∫ z, K z x 0 σ * K z y 1 τ ∂μ = if τ = 0 then K x y σ 0 else 0

namespace IsPfaffianProjectionKernel

/-- The diagonal blocks of a Pfaffian projection kernel are alternating. -/
theorem apply_self (hK : IsPfaffianProjectionKernel K μ n) (x : E) (σ : Fin 2) :
    K x x σ σ = 0 :=
  self_eq_neg.1 (congrFun₂ (hK.transpose x x) σ σ)

/-- The kernel Pfaffian at `x₁, …, xₖ, z` as a sum over the entries of the matrix at the `xᵢ`. -/
private theorem kernelPfaffian_snoc (hK : IsPfaffianProjectionKernel K μ n) (x : Fin k → E)
    (z : E) :
    kernelPfaffian K (Fin.snoc x z : Fin (k + 1) → E) = K z z 0 1 * kernelPfaffian K x +
      ∑ p : Fin k ×ₗ Fin 2, ∑ q : Fin k ×ₗ Fin 2, pfaffianAdjugate (kernelPairMatrix K x) p q *
        (K z (x (ofLex p).1) 0 (ofLex p).2 * K z (x (ofLex q).1) 1 (ofLex q).2) := by
  have hs : (Fin.snoc x z : Fin (k + 1) → E) = Fin.cons z x ∘ finRotate (k + 1) :=
    Fin.snoc_eq_cons_rotate x z
  rw [hs, kernelPfaffian_comp_equiv hK.transpose, kernelPfaffian_cons]
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- The Pfaffian of a Pfaffian projection kernel is integrable in its last point. -/
theorem integrable_kernelPfaffian_snoc (hK : IsPfaffianProjectionKernel K μ n) (x : Fin k → E) :
    Integrable (fun z ↦ kernelPfaffian K (Fin.snoc x z : Fin (k + 1) → E)) μ := by
  simp_rw [hK.kernelPfaffian_snoc x]
  exact (hK.integrable_diag.mul_const _).add (integrable_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦ (hK.integrable_mul _ _ _ _).const_mul _)

/-- **Gaudin's integration lemma for Pfaffians.** Integrating the last of `k + 1` points out of
the Pfaffian of a Pfaffian projection kernel of rank `n` gives `n - k` times the Pfaffian at the
other `k` points. -/
theorem integral_kernelPfaffian_snoc (hK : IsPfaffianProjectionKernel K μ n) (x : Fin k → E) :
    ∫ z, kernelPfaffian K (Fin.snoc x z : Fin (k + 1) → E) ∂μ =
      ((n : 𝕜) - k) * kernelPfaffian K x := by
  set M := kernelPairMatrix K x
  have hM : Mᵀ = -M := kernelPairMatrix_transpose hK.transpose x
  have hM₀ (p) : M p p = 0 := self_eq_neg.1 (congrFun₂ hM p p)
  have hint (p q : Fin k ×ₗ Fin 2) : Integrable (fun z ↦ pfaffianAdjugate M p q *
      (K z (x (ofLex p).1) 0 (ofLex p).2 * K z (x (ofLex q).1) 1 (ofLex q).2)) μ :=
    (hK.integrable_mul _ _ _ _).const_mul _
  simp_rw [hK.kernelPfaffian_snoc x]
  rw [integral_add (hK.integrable_diag.mul_const _)
      (integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q),
    integral_mul_const, hK.integral_diag,
    integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  simp_rw [integral_finsetSum _ fun q _ ↦ hint _ q, integral_const_mul, hK.integral_mul]
  -- The columns of `P` pair with those of `M` to `-pf M`, as `P` is skew and `P * M = pf M • 1`.
  have hcol (q : Fin k ×ₗ Fin 2) : ∑ p, pfaffianAdjugate M p q * M p q = -kernelPfaffian K x := by
    have h := congrFun₂ (pfaffianAdjugate_mul_self hM hM₀) q q
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ← kernelPfaffian_def] at h
    rw [← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hP := congrFun₂ (pfaffianAdjugate_transpose M) q p
    rw [transpose_apply, Matrix.neg_apply] at hP
    rw [hP, neg_mul]
  have hq (q : Fin k ×ₗ Fin 2) : ∑ p : Fin k ×ₗ Fin 2, pfaffianAdjugate M p q *
      (if (ofLex q).2 = 0 then K (x (ofLex p).1) (x (ofLex q).1) (ofLex p).2 0 else 0) =
      if (ofLex q).2 = 0 then -kernelPfaffian K x else 0 := by
    split_ifs with h
    · rw [← hcol q]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [M, kernelPairMatrix_apply, h]
    · simp
  rw [Finset.sum_comm]
  simp_rw [hq]
  rw [← (toLex : Fin k × Fin 2 ≃ Fin k ×ₗ Fin 2).sum_comp, Fintype.sum_prod_type]
  simp
  ring

/-- If the Pfaffians of a Pfaffian projection kernel of rank `n` are nonnegative at `n` points,
they are nonnegative at `k ≤ n` points. -/
theorem kernelPfaffian_nonneg {K : E → E → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : IsPfaffianProjectionKernel K μ n)
    (hn : ∀ x : Fin n → E, 0 ≤ kernelPfaffian K x) (hk : k ≤ n) (x : Fin k → E) :
    0 ≤ kernelPfaffian K x := by
  induction hk using Nat.decreasingInduction with
  | self => exact hn x
  | of_succ k hk ih =>
    have h : 0 ≤ ∫ z, kernelPfaffian K (Fin.snoc x z : Fin (k + 1) → E) ∂μ :=
      integral_nonneg fun z ↦ ih _
    rw [hK.integral_kernelPfaffian_snoc x] at h
    exact nonneg_of_mul_nonneg_right h (sub_pos.2 (Nat.cast_lt.2 hk))

/-- If the Pfaffians of a Pfaffian projection kernel of rank `n` are nonnegative at `n` points and
vanish at more than `n` points, they are nonnegative at any number of points. -/
theorem kernelPfaffian_nonneg_of_forall_gt {K : E → E → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : IsPfaffianProjectionKernel K μ n)
    (hn : ∀ x : Fin n → E, 0 ≤ kernelPfaffian K x)
    (h0 : ∀ k > n, ∀ x : Fin k → E, kernelPfaffian K x = 0) (x : Fin k → E) :
    0 ≤ kernelPfaffian K x :=
  (le_or_gt k n).elim (fun hk ↦ hK.kernelPfaffian_nonneg hn hk x) fun hk ↦ (h0 k hk x).ge

/-- Gaudin's lemma for the nonnegative Pfaffians of a Pfaffian projection kernel, as an identity
of `ℝ≥0∞`-valued integrals. -/
theorem lintegral_ofReal_kernelPfaffian_snoc {K : E → E → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : IsPfaffianProjectionKernel K μ n)
    (hn : ∀ x : Fin n → E, 0 ≤ kernelPfaffian K x)
    (h0 : ∀ k > n, ∀ x : Fin k → E, kernelPfaffian K x = 0) (x : Fin k → E) :
    ∫⁻ z, ENNReal.ofReal (kernelPfaffian K (Fin.snoc x z : Fin (k + 1) → E)) ∂μ =
      (n - k : ℕ) * ENNReal.ofReal (kernelPfaffian K x) := by
  rcases lt_or_ge k n with hk | hk
  · rw [← ofReal_integral_eq_lintegral_ofReal (hK.integrable_kernelPfaffian_snoc x)
      (.of_forall fun z ↦ hK.kernelPfaffian_nonneg hn hk _), hK.integral_kernelPfaffian_snoc x,
      ← Nat.cast_sub hk.le, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · simp [Nat.sub_eq_zero_of_le hk, h0 (k + 1) (by omega)]

/-- If the Pfaffian of a Pfaffian projection kernel of rank `n` is almost everywhere strongly
measurable at `n` points, it is so at `k ≤ n` points. -/
theorem aestronglyMeasurable_kernelPfaffian [SigmaFinite μ]
    (hK : IsPfaffianProjectionKernel K μ n)
    (hm : AEStronglyMeasurable (fun x : Fin n → E ↦ kernelPfaffian K x) (Measure.pi fun _ ↦ μ))
    (hk : k ≤ n) :
    AEStronglyMeasurable (fun x : Fin k → E ↦ kernelPfaffian K x) (Measure.pi fun _ ↦ μ) := by
  induction hk using Nat.decreasingInduction with
  | self => exact hm
  | of_succ k hk ih =>
    have h := (ih.comp_measurePreserving
      (measurePreserving_finSnoc fun _ : Fin (k + 1) ↦ μ)).integral_prod_right'
    simp only [Function.comp_apply, hK.integral_kernelPfaffian_snoc, ← smul_eq_mul] at h
    exact (aestronglyMeasurable_fun_const_smul_iff₀
      (sub_ne_zero.2 (Nat.cast_injective.ne hk.ne'))).1 h

/-- If the Pfaffian of a Pfaffian projection kernel of rank `n` is integrable at `n` points, it is
integrable at `k ≤ n` points. -/
theorem integrable_kernelPfaffian [SigmaFinite μ] (hK : IsPfaffianProjectionKernel K μ n)
    (hi : Integrable (fun x : Fin n → E ↦ kernelPfaffian K x) (Measure.pi fun _ ↦ μ))
    (hk : k ≤ n) :
    Integrable (fun x : Fin k → E ↦ kernelPfaffian K x) (Measure.pi fun _ ↦ μ) := by
  induction hk using Nat.decreasingInduction with
  | self => exact hi
  | of_succ k hk ih =>
    have h := ((measurePreserving_finSnoc fun _ : Fin (k + 1) ↦ μ).integrable_comp
      ih.aestronglyMeasurable).2 ih
    have h' := h.integral_prod_left
    simp only [Function.comp_apply, hK.integral_kernelPfaffian_snoc] at h'
    exact (integrable_const_mul_iff (IsUnit.mk0 _
      (sub_ne_zero.2 (Nat.cast_injective.ne hk.ne'))) _).1 h'

/-- **The total masses of the Pfaffians.** If the Pfaffian of a Pfaffian projection kernel of rank
`n` is integrable at `n` points, then its integral over `k ≤ n` points is
`n (n - 1) ⋯ (n - k + 1)`. -/
theorem integral_kernelPfaffian [SigmaFinite μ] (hK : IsPfaffianProjectionKernel K μ n)
    (hi : Integrable (fun x : Fin n → E ↦ kernelPfaffian K x) (Measure.pi fun _ ↦ μ))
    (hk : k ≤ n) :
    ∫ x : Fin k → E, kernelPfaffian K x ∂(Measure.pi fun _ ↦ μ) = n.descFactorial k := by
  induction k with
  | zero => simp [measureReal_def, Measure.pi_empty_univ]
  | succ k ih =>
    have hS := measurePreserving_finSnoc fun _ : Fin (k + 1) ↦ μ
    have hi' := hK.integrable_kernelPfaffian hi hk
    have h := (hS.integrable_comp hi'.aestronglyMeasurable).2 hi'
    simp only [Function.comp_def] at h
    rw [← hS.map_eq, integral_map hS.aemeasurable (hS.map_eq ▸ hi'.aestronglyMeasurable),
      integral_prod _ h]
    simp_rw [hK.integral_kernelPfaffian_snoc]
    rw [integral_const_mul, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega)]

/-- **Normalization of the Pfaffian at `n` points.** If the Pfaffian of a Pfaffian projection kernel
of rank `n` at `n` points is a multiple of a function `p` with integral `1`, it is `n! p`. -/
theorem kernelPfaffian_eq_factorial_mul [SigmaFinite μ] (hK : IsPfaffianProjectionKernel K μ n)
    {p : (Fin n → E) → 𝕜} {b : 𝕜} (hp : ∫ x, p x ∂(Measure.pi fun _ ↦ μ) = 1)
    (hb : ∀ x : Fin n → E, kernelPfaffian K x = b * p x) (x : Fin n → E) :
    kernelPfaffian K x = n ! * p x := by
  have hi : Integrable p (Measure.pi fun _ ↦ μ) :=
    .of_integral_ne_zero (hp.trans_ne one_ne_zero)
  have h := hK.integral_kernelPfaffian (by simpa only [hb] using hi.const_mul b) le_rfl
  simp_rw [hb, integral_const_mul, hp, mul_one, Nat.descFactorial_self] at h
  rw [hb, h]

/-- **Removing an atom.** Let `K` be a Pfaffian projection kernel of rank `n + 1` with respect to
the sum of the image of `μ` under `e` and the unit mass at `a`. If `K(a, a)₀₁ = 1` and the second
rows of the blocks `K(a, e x)` vanish, the pullback of `K` along `e` is a Pfaffian projection kernel
of rank `n` with respect to `μ`. -/
theorem comp_of_map_add_dirac {F : Type*} [MeasurableSpace F]
    {K : F → F → Matrix (Fin 2) (Fin 2) 𝕜} {e : E → F} (he : AEMeasurable e μ) {a : F}
    (hK : IsPfaffianProjectionKernel K (μ.map e + Measure.dirac a) (n + 1))
    (ha : K a a 0 1 = 1) (h0 : ∀ x τ, K a (e x) 1 τ = 0) :
    IsPfaffianProjectionKernel (fun x y ↦ K (e x) (e y)) μ n := by
  have hi {g : F → 𝕜} (hg : Integrable g (μ.map e + Measure.dirac a)) :
      Integrable (fun x ↦ g (e x)) μ := hg.left_of_add_measure.comp_aemeasurable he
  refine ⟨fun x y ↦ hK.transpose (e x) (e y), hi hK.integrable_diag, ?_,
    fun x y σ τ ↦ hi (hK.integrable_mul (e x) (e y) σ τ), fun x y σ τ ↦ ?_⟩
  · have h := hK.integral_diag
    rw [hK.integrable_diag.integral_map_add_dirac he, ha, Nat.cast_add_one] at h
    exact add_right_cancel h
  · have h := hK.integral_mul (e x) (e y) σ τ
    rwa [(hK.integrable_mul (e x) (e y) σ τ).integral_map_add_dirac he, h0, mul_zero,
      add_zero] at h

end IsPfaffianProjectionKernel

/-- The kernel Pfaffian of a measurable kernel is a measurable function of the points. -/
theorem measurable_kernelPfaffian {κ R : Type*} [Fintype κ] [LinearOrder κ] [CommRing R]
    [MeasurableSpace R] [MeasurableAdd₂ R] [MeasurableMul₂ R]
    {K : E → E → Matrix (Fin 2) (Fin 2) R}
    (hK : ∀ σ τ, Measurable fun p : E × E ↦ K p.1 p.2 σ τ) :
    Measurable fun x : κ → E ↦ kernelPfaffian K x := by
  have h (p q : κ ×ₗ Fin 2) : Measurable fun x : κ → E ↦ kernelPairMatrix K x p q := by
    simp only [kernelPairMatrix_apply]
    exact (hK _ _).comp (by fun_prop : Measurable fun x : κ → E ↦ (x (ofLex p).1, x (ofLex q).1))
  simp only [kernelPfaffian_def, pfaffian_def, PerfectMatching.weight_def]
  refine Finset.measurable_fun_sum _ fun D _ ↦
    (Finset.measurable_fun_prod _ fun a _ ↦ ?_).const_mul _
  split_ifs
  exacts [h _ _, measurable_const]

/-- A corrected pair kernel of measurable functions and a measurable scalar kernel is
measurable. -/
theorem measurable_correctedPairKernel {ι R : Type*} [Fintype ι] [CommRing R]
    [MeasurableSpace R] [MeasurableAdd₂ R] [MeasurableSub₂ R] [MeasurableMul₂ R]
    {C : Matrix ι ι R} {G : E → Matrix ι (Fin 2) R} {s : E → E → R}
    (hG : ∀ i σ, Measurable fun x ↦ G x i σ) (hs : Measurable fun p : E × E ↦ s p.1 p.2)
    (σ τ : Fin 2) : Measurable fun p : E × E ↦ correctedPairKernel C G s p.1 p.2 σ τ := by
  have h : Measurable fun p : E × E ↦ ((G p.1)ᵀ * C * G p.2) σ τ := by
    simp only [Matrix.mul_apply, transpose_apply]
    exact Finset.measurable_fun_sum _ fun j _ ↦ (Finset.measurable_fun_sum _ fun i _ ↦
      ((hG i σ).comp measurable_fst).mul_const _).mul ((hG j τ).comp measurable_snd)
  simp only [correctedPairKernel_def, Matrix.sub_apply]
  refine h.sub ?_
  fin_cases σ <;> fin_cases τ <;> simp [hs]

section CorrectedPairKernel

variable {ι : Type*} [Fintype ι]

/-- The first row of the kernel at `z` in terms of `f z` and the matrix `C * G x`. -/
private theorem correctedPairKernel_apply_zero {X R : Type*} [CommRing R] (C : Matrix ι ι R)
    (s : X → X → R) (f F : ι → X → R) (z x : X) (σ : Fin 2) :
    correctedPairKernel C (fun x ↦ of fun i ↦ ![f i x, F i x]) s z x 0 σ =
      ∑ i, f i z * (C * of fun i ↦ ![f i x, F i x]) i σ := by
  rw [correctedPairKernel_def, Matrix.mul_assoc, Matrix.sub_apply, Matrix.mul_apply]
  fin_cases σ <;> simp

/-- The product of the two rows of the kernel at `z` as a linear combination of the functions
`fᵢ(z) Fⱼ(z)` and `s(y, z) fᵢ(z)`. -/
private theorem correctedPairKernel_apply_zero_mul_apply_one {X R : Type*} [CommRing R]
    (C : Matrix ι ι R) {s : X → X → R} (hs : ∀ x y, s y x = -s x y) (f F : ι → X → R)
    (x y z : X) (σ τ : Fin 2) :
    let G := fun x ↦ (of fun i ↦ ![f i x, F i x] : Matrix ι (Fin 2) R)
    correctedPairKernel C G s z x 0 σ * correctedPairKernel C G s z y 1 τ =
      ∑ i, ∑ j, (C * G x) i σ * (C * G y) j τ * (f i z * F j z) +
        ∑ i, (if τ = 0 then 0 else (C * G x) i σ) * (s y z * f i z) := by
  intro G
  have h1 : correctedPairKernel C G s z y 1 τ =
      ∑ i, F i z * (C * G y) i τ - if τ = 0 then 0 else s z y := by
    rw [correctedPairKernel_def, Matrix.mul_assoc, Matrix.sub_apply, Matrix.mul_apply]
    fin_cases τ <;> simp [G]
  rw [correctedPairKernel_apply_zero, h1, mul_sub, Finset.sum_mul_sum, sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · split_ifs with h
    · simp
    · rw [hs y z, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The lower right entry of a corrected pair kernel is a primitive of the upper right one**,
apart from the scalar kernel: if `C` is skew, the functions `fᵢ` are interval integrable between `y`
and `x` with respect to a measure `ν` on the line, and `∫_y^x fᵢ dν = Fᵢ(x) - Fᵢ(y)` for all `i`,
then `K(x, y)₁₁ = ∫_y^x K(t, y)₀₁ dν(t) - s(x, y)`. -/
theorem _root_.Matrix.correctedPairKernel_apply_one_one_eq_integral {ν : Measure ℝ}
    {C : Matrix ι ι 𝕜} (hC : Cᵀ = -C) (s : ℝ → ℝ → 𝕜) {f F : ι → ℝ → 𝕜} {x y : ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) ν y x)
    (hF : ∀ i, ∫ t in y..x, f i t ∂ν = F i x - F i y) :
    correctedPairKernel C (fun x ↦ of fun i ↦ ![f i x, F i x]) s x y 1 1 =
      (∫ t in y..x, correctedPairKernel C (fun x ↦ of fun i ↦ ![f i x, F i x]) s t y 0 1 ∂ν) -
        s x y := by
  set G : ℝ → Matrix ι (Fin 2) 𝕜 := fun x ↦ of fun i ↦ ![f i x, F i x]
  have h11 (z : ℝ) : ((G z)ᵀ * C * G y) 1 1 = ∑ i, F i z * (C * G y) i 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp [G]
  -- the sum vanishes at `z = y`, by skewness
  have h0 : ((G y)ᵀ * C * G y) 1 1 = 0 := by
    rw [mul_mul_apply]
    exact dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg hC _
  simp only [G, correctedPairKernel_apply_zero]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hf i).mul_const _]
  simp only [intervalIntegral.integral_mul_const, hF, sub_mul, Finset.sum_sub_distrib]
  rw [← h11 y, h0, sub_zero, ← h11 x, correctedPairKernel_def, Matrix.sub_apply]
  simp [G]

variable [DecidableEq ι] {C : Matrix ι ι 𝕜} {s : E → E → 𝕜} {f F : ι → E → 𝕜}

/-- **The Pfaffian projection kernel of a family of functions.** Let `s` be a scalar skew kernel,
`Fᵢ(x) = ∫ s(x, z) fᵢ(z) dμ(z)` and `C` a skew matrix with `[∫ fᵢ Fⱼ dμ] * C = -1`. Then the
kernel `(G x)ᵀ * C * G y - !![0, 0; 0, s x y]`, where `G x` has the columns `f x` and `F x`, is a
Pfaffian projection kernel of rank the number of functions. -/
theorem isPfaffianProjectionKernel_correctedPairKernel (hs : ∀ x y, s y x = -s x y)
    (hC : Cᵀ = -C) (hsf : ∀ i x, Integrable (fun z ↦ s x z * f i z) μ)
    (hF : ∀ i x, ∫ z, s x z * f i z ∂μ = F i x)
    (hfF : ∀ i j, Integrable (fun z ↦ f i z * F j z) μ)
    (hAC : (of fun i j ↦ ∫ z, f i z * F j z ∂μ) * C = -1) :
    IsPfaffianProjectionKernel
      (correctedPairKernel C (fun x ↦ of fun i ↦ ![f i x, F i x]) s) μ (Fintype.card ι) := by
  set G : E → Matrix ι (Fin 2) 𝕜 := fun x ↦ of fun i ↦ ![f i x, F i x]
  have hdiag (z : E) : correctedPairKernel C G s z z 0 1 =
      ∑ i, ∑ j, C i j * (f i z * F j z) := by
    simp only [G, correctedPairKernel_apply_zero, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have hprod (x y z : E) (σ τ : Fin 2) :=
    correctedPairKernel_apply_zero_mul_apply_one C hs f F x y z σ τ
  have hiC (i j : ι) : Integrable (fun z ↦ C i j * (f i z * F j z)) μ := (hfF i j).const_mul _
  have hi₁ (x y : E) (σ τ : Fin 2) (i j : ι) : Integrable (fun z ↦
      (C * G x) i σ * (C * G y) j τ * (f i z * F j z)) μ := (hfF i j).const_mul _
  have hi₂ (x y : E) (σ τ : Fin 2) (i : ι) : Integrable (fun z ↦
      (if τ = 0 then 0 else (C * G x) i σ) * (s y z * f i z)) μ := (hsf i y).const_mul _
  refine ⟨correctedPairKernel_transpose hC hs G, ?_, ?_, fun x y σ τ ↦ ?_, fun x y σ τ ↦ ?_⟩
  · simp_rw [hdiag]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hiC i j
  · simp_rw [hdiag]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hiC i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hiC _ j, integral_const_mul]
    simpa [trace_transpose_mul_eq_sum] using trace_transpose_mul_of_mul_eq_neg_one hC hAC
  · simp_rw [G, hprod]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi₁ x y σ τ i j).add
      (integrable_finsetSum _ fun i _ ↦ hi₂ x y σ τ i)
  · simp_rw [G, hprod]
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        hi₁ x y σ τ i j) (integrable_finsetSum _ fun i _ ↦ hi₂ x y σ τ i),
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi₁ x y σ τ i j,
      integral_finsetSum _ fun i _ ↦ hi₂ x y σ τ i]
    simp_rw [integral_finsetSum _ fun j _ ↦ hi₁ x y σ τ _ j, integral_const_mul, hF]
    have hquad : ∑ i, ∑ j, (C * G x) i σ * (C * G y) j τ * ∫ z, f i z * F j z ∂μ =
        ((G x)ᵀ * C * G y) σ τ := by
      rw [← transpose_mul_mul_mul_of_mul_eq_neg_one hC hAC, ← transpose_transpose (C * G y),
        mul_mul_transpose_apply]
      simp only [transpose_apply, of_apply, mul_right_comm]
    rw [hquad]
    split_ifs with h
    · subst h
      rw [correctedPairKernel_def, Matrix.sub_apply]
      fin_cases σ <;> simp [G]
    · obtain rfl : τ = 1 := by omega
      have h2 : ∑ i, (C * G x) i σ * F i y = -((G x)ᵀ * C * G y) σ 1 := by
        rw [← Matrix.neg_apply, ← Matrix.neg_mul, ← Matrix.mul_neg, ← hC, ← transpose_mul,
          Matrix.mul_apply]
        simp [G]
      rw [h2, add_neg_cancel]

end CorrectedPairKernel

end TauCeti
