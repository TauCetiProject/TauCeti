/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
public import TauCeti.Analysis.Fourier.HaagerupZsido.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.Fourier.HaagerupZsido.Fourier
import TauCeti.Analysis.Fourier.HaagerupZsido.Mass
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.FiniteResolution
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Group.Stone.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The pairwise Sylvester bound in operator norm, in every dimension

Let `A` and `B` be bounded self-adjoint operators on complex Hilbert spaces `E` and `F`, of any
dimension, and suppose that every point of the spectrum of `A` is at distance at least `δ` from
every point of the spectrum of `B`. No ordering or interval structure of the two spectra is
assumed. This file proves the theorem of Bhatia, Davis and McIntosh that every solution of the
Sylvester equation `A X - X B = C` satisfies

`δ ‖X‖ ≤ (π / 2) ‖C‖`.

In finite dimension, and for every unitarily invariant norm, this is
`TauCeti.UnitarilyInvariantSeminorm.mul_map_le_pi_div_two_mul_map_sylvester_apply`.

## The finite-spectrum case

The constant is the mass `∫ |r| = π / 2` of the real Haagerup–Zsidó kernel `r`, which inverts
the variable outside the unit interval: `∫ r(t) sin (a t / δ) dt = δ / a` for `|a| ≥ δ`
(`TauCeti.HaagerupZsido.integral_realKernel_mul_sin_mul_div`), so finite combinations of the
reciprocals `(αᵢ - βⱼ)⁻¹` are kernel integrals of sines
(`TauCeti.HaagerupZsido.sum_sum_inv_sub_mul_eq_inv_mul_integral_realKernel_mul`). For pairwise
orthogonal finite families `(uᵢ)` and `(vⱼ)` and real numbers with `|αᵢ - βⱼ| ≥ δ`, expanding
`sin (a - b) = sin a cos b - cos a sin b` and using `sin² + cos² = 1` gives the Hilbert-type
inequality

`δ ‖∑ᵢ ∑ⱼ (αᵢ - βⱼ)⁻¹ ⟪uᵢ, C vⱼ⟫‖ ≤ (π / 2) ‖C‖ ‖∑ᵢ uᵢ‖ ‖∑ⱼ vⱼ‖`

(`ContinuousLinearMap.mul_norm_sum_sum_inv_sub_mul_inner_le`). If `A = ∑ᵢ αᵢ Pᵢ` and
`B = ∑ⱼ βⱼ Qⱼ` are finite combinations of mutually orthogonal projections summing to the
identity, the coefficients of `X` are `⟪Pᵢ x, X Qⱼ y⟫ = (αᵢ - βⱼ)⁻¹ ⟪Pᵢ x, C Qⱼ y⟫`, so this
inequality with `uᵢ = Pᵢ x` and `vⱼ = Qⱼ y` bounds `⟪x, X y⟫`. This step works over `ℝ` or `ℂ`
and needs neither completeness nor finite dimension.

## Approximation

A self-adjoint operator `A` is the norm limit of finite sums `∑ t • P t` over finite spectral
resolutions `(P t)` labelled by points `t` of its spectrum
(`IsSelfAdjoint.exists_seq_tendsto_sum_smul_cfc`). The labels of the approximants of `A` and `B`
stay separated by `δ`, so the finite bound applies, and it passes to the limit.

## Main statements

* `ContinuousLinearMap.mul_norm_sum_sum_inv_sub_mul_inner_le`: the Hilbert-type inequality with
  constant `π / 2`.
* `ContinuousLinearMap.mul_norm_le_pi_div_two_mul_norm_sum_smul_sylvester_sum_smul_apply`: the
  pairwise Sylvester bound for finite combinations of orthogonal projections.
* `ContinuousLinearMap.mul_norm_le_pi_div_two_mul_norm_sylvester_apply`: the pairwise Sylvester
  bound `δ ‖X‖ ≤ (π / 2) ‖A X - X B‖` for bounded self-adjoint operators.
* `ContinuousLinearMap.integrable_reciprocalKernel_smul_exp_comp`: Bochner integrability of the
  Haagerup–Zsidó Sylvester integrand for bounded self-adjoint operators.
* `ContinuousLinearMap.sylvester_integral_reciprocalKernel`: the Haagerup–Zsidó integral
  representation `∫ k(δ t) e^{i t A} C e^{-i t B} dt` of the solution of `A X - X B = C`.

## References

* R. Bhatia, C. Davis, A. McIntosh, *Perturbation of spectral subspaces and solution of linear
  operator equations*, Linear Algebra Appl. **52/53** (1983), 45–67.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), §VII.2.
* U. Haagerup, L. Zsidó, the extremal kernel attaining the constant `π / 2`; see the account in
  S. Albeverio, K. A. Makarov, A. K. Motovilov, *Graph subspaces and the spectral shift function*,
  Canad. J. Math. **55** (2003), 449–503.
-/

public section

open MeasureTheory Finset Filter Topology TauCeti TauCeti.HaagerupZsido
open scoped InnerProductSpace Real

namespace ContinuousLinearMap

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {ι κ : Type*} {s : Finset ι} {t : Finset κ}

/-- Rotating each vector of a pairwise orthogonal family by an angle splits its squared norm
between the sine and cosine sums: `‖∑ sin aᵢ • uᵢ‖² + ‖∑ cos aᵢ • uᵢ‖² = ‖∑ uᵢ‖²`. -/
private theorem norm_sum_sin_smul_sq_add_norm_sum_cos_smul_sq {u : ι → E}
    (hu : (s : Set ι).Pairwise fun i j ↦ ⟪u i, u j⟫_𝕜 = 0) (a : ι → ℝ) :
    ‖∑ i ∈ s, (Real.sin (a i) : 𝕜) • u i‖ ^ 2 + ‖∑ i ∈ s, (Real.cos (a i) : 𝕜) • u i‖ ^ 2 =
      ‖∑ i ∈ s, u i‖ ^ 2 := by
  have h (c : ι → ℝ) : (s : Set ι).Pairwise fun i j ↦ ⟪(c i : 𝕜) • u i, (c j : 𝕜) • u j⟫_𝕜 = 0 :=
    fun i hi j hj hij ↦ by simp [inner_smul_left, inner_smul_right, hu hi hj hij]
  rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (h _),
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (h _),
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero hu, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, mul_pow, mul_pow, sq_abs,
    sq_abs, ← add_mul, Real.sin_sq_add_cos_sq, one_mul]

/-- The phase-twisted coefficient sum `∑ᵢ ∑ⱼ sin (aᵢ - bⱼ) ⟪uᵢ, C vⱼ⟫` of pairwise orthogonal
families is bounded by `‖C‖ ‖∑ uᵢ‖ ‖∑ vⱼ‖`, since `sin² + cos² = 1`. -/
private theorem norm_sum_sum_sin_sub_mul_inner_le {u : ι → E} {v : κ → F}
    (hu : (s : Set ι).Pairwise fun i j ↦ ⟪u i, u j⟫_𝕜 = 0)
    (hv : (t : Set κ).Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) (a : ι → ℝ) (b : κ → ℝ)
    (C : F →L[𝕜] E) :
    ‖∑ i ∈ s, ∑ j ∈ t, (Real.sin (a i - b j) : 𝕜) * ⟪u i, C (v j)⟫_𝕜‖ ≤
      ‖C‖ * (‖∑ i ∈ s, u i‖ * ‖∑ j ∈ t, v j‖) := by
  set p := ∑ i ∈ s, (Real.sin (a i) : 𝕜) • u i
  set q := ∑ i ∈ s, (Real.cos (a i) : 𝕜) • u i
  set p' := ∑ j ∈ t, (Real.cos (b j) : 𝕜) • v j
  set q' := ∑ j ∈ t, (Real.sin (b j) : 𝕜) • v j
  -- Expand `sin (aᵢ - bⱼ) = sin aᵢ cos bⱼ - cos aᵢ sin bⱼ`.
  have hexp : ∑ i ∈ s, ∑ j ∈ t, (Real.sin (a i - b j) : 𝕜) * ⟪u i, C (v j)⟫_𝕜 =
      ⟪p, C p'⟫_𝕜 - ⟪q, C q'⟫_𝕜 := by
    rw [Finset.sum_comm]
    simp only [p, q, p', q', map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, mul_sum, ← sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.sin_sub]
    push_cast
    ring
  have hu' := norm_sum_sin_smul_sq_add_norm_sum_cos_smul_sq hu a
  have hv' := norm_sum_sin_smul_sq_add_norm_sum_cos_smul_sq hv b
  have hinner (x : E) (y : F) : ‖⟪x, C y⟫_𝕜‖ ≤ ‖C‖ * (‖x‖ * ‖y‖) :=
    (norm_inner_le_norm _ _).trans <| by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
  -- Cauchy–Schwarz for the pairs `(‖p‖, ‖q‖)` and `(‖p'‖, ‖q'‖)`.
  have hcs : ‖p‖ * ‖p'‖ + ‖q‖ * ‖q'‖ ≤ ‖∑ i ∈ s, u i‖ * ‖∑ j ∈ t, v j‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, ← hu', ← hv']
    nlinarith [sq_nonneg (‖p‖ * ‖q'‖ - ‖q‖ * ‖p'‖)]
  rw [hexp]
  calc ‖⟪p, C p'⟫_𝕜 - ⟪q, C q'⟫_𝕜‖ ≤ ‖C‖ * (‖p‖ * ‖p'‖) + ‖C‖ * (‖q‖ * ‖q'‖) :=
        (norm_sub_le _ _).trans (add_le_add (hinner _ _) (hinner _ _))
    _ = ‖C‖ * (‖p‖ * ‖p'‖ + ‖q‖ * ‖q'‖) := by ring
    _ ≤ ‖C‖ * (‖∑ i ∈ s, u i‖ * ‖∑ j ∈ t, v j‖) := by gcongr

/-- **A Hilbert-type inequality with constant `π / 2`.** Let `(uᵢ)` and `(vⱼ)` be finite
pairwise orthogonal families, and let the real numbers `αᵢ` and `βⱼ` satisfy `|αᵢ - βⱼ| ≥ δ`.
Then for every bounded operator `C`,

`δ ‖∑ᵢ ∑ⱼ (αᵢ - βⱼ)⁻¹ ⟪uᵢ, C vⱼ⟫‖ ≤ (π / 2) ‖C‖ ‖∑ᵢ uᵢ‖ ‖∑ⱼ vⱼ‖`.

The coefficients `⟪uᵢ, C vⱼ⟫ / (αᵢ - βⱼ)` are those of the solution of a Sylvester equation
`A X - X B = C` in which `A` acts on `uᵢ` by `αᵢ` and `B` acts on `vⱼ` by `βⱼ`. -/
theorem mul_norm_sum_sum_inv_sub_mul_inner_le {u : ι → E} {v : κ → F}
    (hu : (s : Set ι).Pairwise fun i j ↦ ⟪u i, u j⟫_𝕜 = 0)
    (hv : (t : Set κ).Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) {α : ι → ℝ} {β : κ → ℝ} {δ : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ t, δ ≤ |α i - β j|) (C : F →L[𝕜] E) :
    δ * ‖∑ i ∈ s, ∑ j ∈ t, ((α i - β j)⁻¹ : ℝ) * ⟪u i, C (v j)⟫_𝕜‖ ≤
      π / 2 * (‖C‖ * (‖∑ i ∈ s, u i‖ * ‖∑ j ∈ t, v j‖)) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ (norm_nonneg _)).trans (by positivity)
  set K := ‖C‖ * (‖∑ i ∈ s, u i‖ * ‖∑ j ∈ t, v j‖)
  -- Each reciprocal is `δ⁻¹` times a kernel integral of a sine.
  rw [sum_sum_inv_sub_mul_eq_inv_mul_integral_realKernel_mul hδ h, norm_mul, norm_inv,
    RCLike.norm_ofReal, abs_of_pos hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  calc _ ≤ ∫ τ, |realKernel τ| * K :=
        norm_integral_le_of_norm_le (integrable_realKernel.abs.mul_const _)
          (.of_forall fun τ ↦ by
            rw [norm_mul, RCLike.norm_ofReal]
            simp only [sub_mul]
            exact mul_le_mul_of_nonneg_left
              (norm_sum_sum_sin_sub_mul_inner_le hu hv _ _ C) (abs_nonneg _))
    _ = π / 2 * K := by rw [integral_mul_const, integral_abs_realKernel]

/-- **The pairwise Sylvester bound for finite spectral decompositions.** Let
`A = ∑ᵢ αᵢ Pᵢ` and `B = ∑ⱼ βⱼ Qⱼ` be finite real combinations of symmetric operators `Pᵢ` and `Qⱼ`
with pairwise zero products, each family summing to the identity, so that `Pᵢ` and `Qⱼ` are
orthogonal projections onto mutually orthogonal subspaces. If `|αᵢ - βⱼ| ≥ δ` for all `i` and
`j`, then every `X` satisfies `δ ‖X‖ ≤ (π / 2) ‖A X - X B‖`. The spaces need not be complete or
finite-dimensional. -/
theorem mul_norm_le_pi_div_two_mul_norm_sum_smul_sylvester_sum_smul_apply {P : ι → E →L[𝕜] E}
    {Q : κ → F →L[𝕜] F} (hP : ∀ i ∈ s, (P i : E →ₗ[𝕜] E).IsSymmetric)
    (hQ : ∀ j ∈ t, (Q j : F →ₗ[𝕜] F).IsSymmetric)
    (hPP : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0)
    (hQQ : (t : Set κ).Pairwise fun i j ↦ Q i * Q j = 0) (hP1 : ∑ i ∈ s, P i = 1)
    (hQ1 : ∑ j ∈ t, Q j = 1) {α : ι → ℝ} {β : κ → ℝ} {δ : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ t, δ ≤ |α i - β j|) (X : F →L[𝕜] E) :
    δ * ‖X‖ ≤ π / 2 *
      ‖(∑ i ∈ s, (α i : 𝕜) • P i).sylvester (∑ j ∈ t, (β j : 𝕜) • Q j) X‖ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ (norm_nonneg _)).trans (by positivity)
  set A := ∑ i ∈ s, (α i : 𝕜) • P i
  set B := ∑ j ∈ t, (β j : 𝕜) • Q j
  set C := A.sylvester B X
  have hsym (i) (hi : i ∈ s) (x z : E) : ⟪P i x, z⟫_𝕜 = ⟪x, P i z⟫_𝕜 := hP i hi x z
  have hsym' (j) (hj : j ∈ t) (y w : F) : ⟪Q j y, w⟫_𝕜 = ⟪y, Q j w⟫_𝕜 := hQ j hj y w
  -- In the two decompositions, `C = A X - X B` has the coefficients `(αᵢ - βⱼ) Pᵢ X Qⱼ`.
  have hcoef (x : E) (y : F) (i) (hi : i ∈ s) (j) (hj : j ∈ t) :
      ⟪P i x, C (Q j y)⟫_𝕜 = ((α i - β j : ℝ) : 𝕜) * ⟪P i x, X (Q j y)⟫_𝕜 := by
    have hA : ⟪P i x, A (X (Q j y))⟫_𝕜 = (α i : 𝕜) * ⟪P i x, X (Q j y)⟫_𝕜 := by
      rw [hsym i hi, ← mul_apply_eq_comp,
        mul_sum_smul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hPP hP1 (fun k ↦ (α k : 𝕜)) hi,
        smul_apply, inner_smul_right, hsym i hi]
    have hB : ⟪P i x, X (B (Q j y))⟫_𝕜 = (β j : 𝕜) * ⟪P i x, X (Q j y)⟫_𝕜 := by
      rw [← mul_apply_eq_comp B,
        sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hQQ hQ1 (fun k ↦ (β k : 𝕜)) hj,
        smul_apply, map_smul, inner_smul_right]
    rw [show C = A ∘L X - X ∘L B from sylvester_apply A B X, sub_apply, comp_apply, comp_apply,
      inner_sub_right, hA, hB]
    push_cast
    ring
  -- The weak form of the bound, from the Hilbert-type inequality.
  have hweak (x : E) (y : F) : δ * ‖⟪x, X y⟫_𝕜‖ ≤ π / 2 * (‖C‖ * (‖x‖ * ‖y‖)) := by
    have hx : ∑ i ∈ s, P i x = x := by rw [← sum_apply, hP1, one_apply_eq_self]
    have hy : ∑ j ∈ t, Q j y = y := by rw [← sum_apply, hQ1, one_apply_eq_self]
    have hu : (s : Set ι).Pairwise fun i j ↦ ⟪P i x, P j x⟫_𝕜 = 0 := fun i hi j hj hij ↦ by
      beta_reduce
      rw [hsym i hi, ← mul_apply_eq_comp, hPP hi hj hij, zero_apply, inner_zero_right]
    have hv : (t : Set κ).Pairwise fun i j ↦ ⟪Q i y, Q j y⟫_𝕜 = 0 := fun i hi j hj hij ↦ by
      beta_reduce
      rw [hsym' i hi, ← mul_apply_eq_comp, hQQ hi hj hij, zero_apply, inner_zero_right]
    have hsum : ⟪x, X y⟫_𝕜 =
        ∑ i ∈ s, ∑ j ∈ t, ((α i - β j)⁻¹ : ℝ) * ⟪P i x, C (Q j y)⟫_𝕜 := by
      conv_lhs => rw [← hx, ← hy, map_sum, sum_inner]
      simp_rw [inner_sum]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : α i - β j ≠ 0 := abs_pos.mp (hδ.trans_le (h i hi j hj))
      rw [hcoef x y i hi j hj, ← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hne,
        RCLike.ofReal_one, one_mul]
    have := mul_norm_sum_sum_inv_sub_mul_inner_le hu hv h C
    rwa [hx, hy, ← hsum] at this
  -- Pass to the operator norm by testing against unit vectors.
  rw [mul_comm, ← le_div_iff₀ hδ]
  refine opNorm_le_of_re_inner_le (by positivity) fun y x hy hx ↦ ?_
  have hxy := hweak x y
  rw [hx, hy, mul_one, mul_one, ← norm_inner_symm] at hxy
  rw [le_div_iff₀ hδ, mul_comm]
  exact (mul_le_mul_of_nonneg_left (RCLike.re_le_norm _) hδ.le).trans hxy

end RCLike

section SelfAdjoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The pairwise Sylvester bound** of Bhatia, Davis and McIntosh. Let `A` and `B` be bounded
self-adjoint operators on complex Hilbert spaces of any dimension. If every point of the spectrum
of `A` is at distance at least `δ` from every point of the spectrum of `B`, then
`δ ‖X‖ ≤ (π / 2) ‖A X - X B‖` for every bounded `X`. In particular every solution of the Sylvester
equation `A X - X B = C` satisfies `δ ‖X‖ ≤ (π / 2) ‖C‖`. -/
theorem mul_norm_le_pi_div_two_mul_norm_sylvester_apply {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {δ : ℝ}
    (h : ∀ z ∈ spectrum ℂ A, ∀ w ∈ spectrum ℂ B, δ ≤ ‖z - w‖) (X : F →L[ℂ] E) :
    δ * ‖X‖ ≤ π / 2 * ‖A.sylvester B X‖ := by
  -- Approximate `A` and `B` by finite spectral resolutions labelled by points of their spectra.
  obtain ⟨σ, P, hσ, hP, hPP, hP1, -, hPA⟩ := hA.exists_seq_tendsto_sum_smul_cfc
  obtain ⟨τ, Q, hτ, hQ, hQQ, hQ1, -, hQB⟩ := hB.exists_seq_tendsto_sum_smul_cfc
  have hlim : Tendsto (fun n ↦ (∑ t ∈ σ n, (t : ℂ) • P n t).sylvester
      (∑ u ∈ τ n, (u : ℂ) • Q n u) X) atTop (𝓝 (A.sylvester B X)) := by
    have hA' := hPA id continuousOn_id
    have hB' := hQB id continuousOn_id
    simp only [cfc_id' ℝ A, cfc_id' ℝ B, id, ← Complex.coe_smul] at hA' hB'
    simp only [sylvester_apply]
    exact (((compL ℂ F E E).flip X).continuous.tendsto A |>.comp hA').sub
      ((compL ℂ F F E X).continuous.tendsto B |>.comp hB')
  refine ge_of_tendsto' ((hlim.norm).const_mul _) fun n ↦
    mul_norm_le_pi_div_two_mul_norm_sum_smul_sylvester_sum_smul_apply
      (fun t _ ↦ (hP n t).isSelfAdjoint.isSymmetric) (fun u _ ↦ (hQ n u).isSelfAdjoint.isSymmetric)
      (fun t _ t' _ htt' ↦ hPP n htt') (fun u _ u' _ huu' ↦ hQQ n huu') (hP1 n) (hQ1 n)
      (fun t ht u hu ↦ ?_) X
  have hδ := h _ ((spectrum.algebraMap_mem_iff ℂ).2 (hσ n t ht)) _
    ((spectrum.algebraMap_mem_iff ℂ).2 (hτ n u hu))
  simpa [← Complex.ofReal_sub, Complex.norm_real] using hδ

/-- Pointwise bound on the Haagerup–Zsidó Sylvester integrand for self-adjoint operators. -/
private theorem norm_reciprocalKernel_smul_exp_comp_le {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (C : F →L[ℂ] E) (δ t : ℝ) :
    ‖reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))‖ ≤
      ‖reciprocalKernel (δ * t)‖ * ‖C‖ := by
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : ‖NormedSpace.exp ((t : ℂ) • (Complex.I • A))‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [Semigroups.StronglyContinuousGroup.ofBoundedExp_apply] using
        ((Semigroups.StronglyContinuousGroup.isUnitary_ofBoundedExp A hA).norm_map t x).le
  have h2 : ‖NormedSpace.exp (-(t : ℂ) • (Complex.I • B))‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [Semigroups.StronglyContinuousGroup.ofBoundedExp_apply, neg_smul] using
        ((Semigroups.StronglyContinuousGroup.isUnitary_ofBoundedExp B hB).norm_map (-t) x).le
  calc ‖NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • B))‖
      ≤ ‖NormedSpace.exp ((t : ℂ) • (Complex.I • A))‖ *
          (‖C‖ * ‖NormedSpace.exp (-(t : ℂ) • (Complex.I • B))‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖C‖ * 1) := by gcongr
    _ = ‖C‖ := by ring

/-- Expansion of the Haagerup–Zsidó integrand for finite orthogonal decompositions. -/
private theorem reciprocalKernel_smul_exp_sum_smul_comp {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {P : ι → E →L[ℂ] E} {Q : κ → F →L[ℂ] F}
    (hPP : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0)
    (hQQ : (t : Set κ).Pairwise fun i j ↦ Q i * Q j = 0)
    (hP1 : ∑ i ∈ s, P i = 1) (hQ1 : ∑ j ∈ t, Q j = 1)
    (α : ι → ℝ) (β : κ → ℝ) (δ : ℝ) (C : F →L[ℂ] E) (v : ℝ) :
    reciprocalKernel v •
      (NormedSpace.exp (((v / δ : ℝ) : ℂ) • (Complex.I • ∑ i ∈ s, (α i : ℂ) • P i)) ∘L C ∘L
        NormedSpace.exp (-((v / δ : ℝ) : ℂ) • (Complex.I • ∑ j ∈ t, (β j : ℂ) • Q j))) =
      ∑ i ∈ s, ∑ j ∈ t,
        (Complex.exp ((((α i - β j) / δ : ℝ) : ℂ) * v * Complex.I) * reciprocalKernel v) •
          (P i ∘L C ∘L Q j) := by
  have hAexp : NormedSpace.exp (((v / δ : ℝ) : ℂ) • (Complex.I • ∑ i ∈ s, (α i : ℂ) • P i)) =
      ∑ i ∈ s, Complex.exp (((v / δ : ℝ) : ℂ) * (Complex.I * (α i : ℂ))) • P i := by
    rw [show ((v / δ : ℝ) : ℂ) • (Complex.I • ∑ i ∈ s, (α i : ℂ) • P i) =
      ∑ i ∈ s, (((v / δ : ℝ) : ℂ) * (Complex.I * (α i : ℂ))) • P i by
        simp only [Finset.smul_sum, smul_smul],
      NormedSpace.exp_sum_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hPP hP1]
    simp_rw [Complex.exp_eq_exp_ℂ]
  have hBexp : NormedSpace.exp (-((v / δ : ℝ) : ℂ) • (Complex.I • ∑ j ∈ t, (β j : ℂ) • Q j)) =
      ∑ j ∈ t, Complex.exp (-(((v / δ : ℝ) : ℂ) * (Complex.I * (β j : ℂ)))) • Q j := by
    rw [show -((v / δ : ℝ) : ℂ) • (Complex.I • ∑ j ∈ t, (β j : ℂ) • Q j) =
      ∑ j ∈ t, (-(((v / δ : ℝ) : ℂ) * (Complex.I * (β j : ℂ)))) • Q j by
        simp only [Finset.smul_sum, smul_smul, neg_smul, neg_mul],
      NormedSpace.exp_sum_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hQQ hQ1]
    simp_rw [Complex.exp_eq_exp_ℂ]
  rw [hAexp, hBexp]
  ext x
  simp only [smul_apply, comp_apply, map_sum, map_smul, sum_apply, smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [mul_assoc, ← Complex.exp_add, mul_comm (reciprocalKernel v)]
  congr 2
  push_cast
  ring

omit [CompleteSpace E] [CompleteSpace F] in
/-- Evaluating the Sylvester operator on the integrated finite-decomposition expansion recovers
`δ • C`. -/
private theorem sylvester_sum_integral_exp_mul_reciprocalKernel {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {P : ι → E →L[ℂ] E} {Q : κ → F →L[ℂ] F}
    (hPP : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0)
    (hQQ : (t : Set κ).Pairwise fun i j ↦ Q i * Q j = 0)
    (hP1 : ∑ i ∈ s, P i = 1) (hQ1 : ∑ j ∈ t, Q j = 1)
    {α : ι → ℝ} {β : κ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ t, δ ≤ |α i - β j|) (C : F →L[ℂ] E) :
    ∑ i ∈ s, (∑ k ∈ s, (α k : ℂ) • P k).sylvester (∑ l ∈ t, (β l : ℂ) • Q l) (∑ j ∈ t,
      (∫ v : ℝ, Complex.exp ((((α i - β j) / δ : ℝ) : ℂ) * v * Complex.I) * reciprocalKernel v) •
        (P i ∘L C ∘L Q j)) = (δ : ℂ) • C := by
  set A := ∑ k ∈ s, (α k : ℂ) • P k
  set B := ∑ l ∈ t, (β l : ℂ) • Q l
  have hC : ∑ i ∈ s, ∑ j ∈ t, P i ∘L C ∘L Q j = C := by
    ext x
    have hQx : ∑ j ∈ t, Q j x = x := by rw [← sum_apply, hQ1, one_apply_eq_self]
    have hPx (z : E) : ∑ i ∈ s, P i z = z := by rw [← sum_apply, hP1, one_apply_eq_self]
    simp only [sum_apply, comp_apply, ← map_sum, hQx, hPx]
  conv_rhs => rw [← hC, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hgap : 1 ≤ |(α i - β j) / δ| := by
    rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact hsep i hi j hj
  have hsyl : A.sylvester B (P i ∘L C ∘L Q j) = ((α i - β j : ℝ) : ℂ) • (P i ∘L C ∘L Q j) := by
    have hAi : A ∘L P i = (α i : ℂ) • P i := by
      rw [← mul_def]
      exact sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hPP hP1
        (fun k ↦ (α k : ℂ)) hi
    have hBj : Q j ∘L B = (β j : ℂ) • Q j := by
      rw [← mul_def]
      exact mul_sum_smul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one hQQ hQ1
        (fun k ↦ (β k : ℂ)) hj
    rw [sylvester_apply, ← comp_assoc, hAi, comp_assoc (P i), comp_assoc C, hBj,
      smul_comp, comp_smul, comp_smul, ← sub_smul]
    push_cast; rfl
  have hne : ((α i : ℂ) - (β j : ℂ)) ≠ 0 := by
    exact_mod_cast abs_pos.mp (hδ.trans_le (hsep i hi j hj))
  rw [map_smul, integral_exp_mul_I_mul_reciprocalKernel hgap, hsyl, smul_smul]
  congr 1; push_cast; field_simp [hδ.ne', hne]

/-- For finite spectral decompositions with `δ`-separated real labels, the rescaled
Haagerup–Zsidó integral solves the Sylvester equation. -/
private theorem sylvester_integral_reciprocalKernel_sum_smul {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {P : ι → E →L[ℂ] E} {Q : κ → F →L[ℂ] F}
    (hPP : (s : Set ι).Pairwise fun i j ↦ P i * P j = 0)
    (hQQ : (t : Set κ).Pairwise fun i j ↦ Q i * Q j = 0)
    (hP1 : ∑ i ∈ s, P i = 1) (hQ1 : ∑ j ∈ t, Q j = 1)
    {α : ι → ℝ} {β : κ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ t, δ ≤ |α i - β j|) (C : F →L[ℂ] E) :
    (∑ i ∈ s, (α i : ℂ) • P i).sylvester (∑ j ∈ t, (β j : ℂ) • Q j)
      (∫ u : ℝ, reciprocalKernel (δ * u) •
        (NormedSpace.exp ((u : ℂ) • (Complex.I • ∑ i ∈ s, (α i : ℂ) • P i)) ∘L C ∘L
          NormedSpace.exp (-(u : ℂ) • (Complex.I • ∑ j ∈ t, (β j : ℂ) • Q j)))) = C := by
  set A := ∑ i ∈ s, (α i : ℂ) • P i
  set B := ∑ j ∈ t, (β j : ℂ) • Q j
  have hsub : (∫ u : ℝ, reciprocalKernel (δ * u) •
      (NormedSpace.exp ((u : ℂ) • (Complex.I • A)) ∘L C ∘L
        NormedSpace.exp (-(u : ℂ) • (Complex.I • B)))) =
      (δ⁻¹ : ℝ) • ∫ v : ℝ, reciprocalKernel v •
        (NormedSpace.exp (((v / δ : ℝ) : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-((v / δ : ℝ) : ℂ) • (Complex.I • B))) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun v : ℝ ↦ reciprocalKernel v •
        (NormedSpace.exp (((v / δ : ℝ) : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-((v / δ : ℝ) : ℂ) • (Complex.I • B)))) δ
    rw [abs_of_pos (inv_pos.2 hδ)] at hcomp
    rw [← hcomp]
    exact integral_congr_ae (.of_forall fun u ↦ by simp [mul_div_cancel_left₀ _ hδ.ne'])
  have hint (i : ι) (j : κ) : Integrable fun v : ℝ ↦
      (Complex.exp ((((α i - β j) / δ : ℝ) : ℂ) * v * Complex.I) * reciprocalKernel v) •
        (P i ∘L C ∘L Q j) :=
    (integrable_reciprocalKernel.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun v ↦ by simp [Complex.norm_exp])).smul_const _
  rw [hsub, integral_congr_ae (.of_forall fun v ↦
    reciprocalKernel_smul_exp_sum_smul_comp hPP hQQ hP1 hQ1 α β δ C v)]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_smul_const]
  rw [← Complex.coe_smul, map_smul, map_sum,
    sylvester_sum_integral_exp_mul_reciprocalKernel hPP hQQ hP1 hQ1 hδ hsep C,
    smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne', Complex.ofReal_one, one_smul]

/-- Bochner integrability of the Haagerup–Zsidó Sylvester integrand for self-adjoint operators. -/
theorem integrable_reciprocalKernel_smul_exp_comp {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (C : F →L[ℂ] E) (δ : ℝ) :
    Integrable fun t : ℝ ↦ reciprocalKernel (δ * t) •
      (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
        NormedSpace.exp (-(t : ℂ) • (Complex.I • B))) := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp only [zero_mul, reciprocalKernel_def, realKernel_def, Real.sin_zero, zero_div,
      Complex.ofReal_zero, mul_zero, zero_smul]
    exact integrable_zero ℝ (F →L[ℂ] E) volume
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ _
  have hk : Integrable fun t : ℝ ↦ ‖reciprocalKernel (δ * t)‖ * ‖C‖ :=
    (integrable_reciprocalKernel.comp_mul_left' hδ).norm.mul_const ‖C‖
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
        NormedSpace.exp (-(t : ℂ) • (Complex.I • B)) := by
    fun_prop
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ reciprocalKernel (δ * t)) volume :=
    (measurable_reciprocalKernel.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  exact hk.mono' (hmeas.smul hcont.aestronglyMeasurable)
    (.of_forall fun t ↦ norm_reciprocalKernel_smul_exp_comp_le hA hB C δ t)

/-- Dominated convergence for the Haagerup–Zsidó Sylvester integral along norm-convergent
sequences of self-adjoint operators. -/
private theorem tendsto_integral_reciprocalKernel_smul_exp_comp
    {An : ℕ → E →L[ℂ] E} {Bn : ℕ → F →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hAn : ∀ n, IsSelfAdjoint (An n)) (hBn : ∀ n, IsSelfAdjoint (Bn n))
    (hA' : Tendsto An atTop (𝓝 A)) (hB' : Tendsto Bn atTop (𝓝 B))
    (C : F →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ ∫ t : ℝ, reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • An n)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • Bn n)))) atTop
      (𝓝 (∫ t : ℝ, reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • B))))) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ _
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ ↦ ‖reciprocalKernel (δ * t)‖ * ‖C‖)
    (fun n ↦ (integrable_reciprocalKernel_smul_exp_comp (hAn n) (hBn n) C δ).aestronglyMeasurable)
    ((integrable_reciprocalKernel.comp_mul_left' hδ.ne').norm.mul_const ‖C‖)
    (fun n ↦ .of_forall fun t ↦ norm_reciprocalKernel_smul_exp_comp_le (hAn n) (hBn n) C δ t)
    (.of_forall fun t ↦ ?_)
  have h1 : Tendsto (fun n ↦ NormedSpace.exp ((t : ℂ) • (Complex.I • An n))) atTop
      (𝓝 (NormedSpace.exp ((t : ℂ) • (Complex.I • A)))) :=
    (NormedSpace.exp_continuous.tendsto _).comp ((hA'.const_smul Complex.I).const_smul (t : ℂ))
  have h2 : Tendsto (fun n ↦ NormedSpace.exp (-(t : ℂ) • (Complex.I • Bn n))) atTop
      (𝓝 (NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))) :=
    (NormedSpace.exp_continuous.tendsto _).comp ((hB'.const_smul Complex.I).const_smul (-(t : ℂ)))
  have hL : Tendsto (fun n ↦ compL ℂ F E E (NormedSpace.exp ((t : ℂ) • (Complex.I • An n))))
      atTop (𝓝 (compL ℂ F E E (NormedSpace.exp ((t : ℂ) • (Complex.I • A))))) :=
    ((compL ℂ F E E).continuous.tendsto _).comp h1
  have hR : Tendsto (fun n ↦ C ∘L NormedSpace.exp (-(t : ℂ) • (Complex.I • Bn n)))
      atTop (𝓝 (C ∘L NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))) :=
    ((compL ℂ F F E C).continuous.tendsto _).comp h2
  exact ((continuous_fst.clm_apply continuous_snd).tendsto _ |>.comp
    (hL.prodMk_nhds hR)).const_smul _

/-- **The Haagerup–Zsidó integral solution of the Sylvester equation.** Let `A` and `B` be
bounded self-adjoint operators on complex Hilbert spaces whose spectra are pairwise separated by
at least `δ > 0`. Then `∫ k(δ t) • (e^{i t A} ∘L C ∘L e^{-i t B}) dt` solves `A X - X B = C`.
Integrability of the integrand holds without spectral separation; see
`integrable_reciprocalKernel_smul_exp_comp`. -/
theorem sylvester_integral_reciprocalKernel {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (C : F →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z ∈ spectrum ℂ A, ∀ w ∈ spectrum ℂ B, δ ≤ ‖z - w‖) :
    A.sylvester B (∫ t : ℝ, reciprocalKernel (δ * t) •
      (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
        NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))) = C := by
  obtain ⟨σ, P, hσ, hP, hPP, hP1, -, hPA⟩ := hA.exists_seq_tendsto_sum_smul_cfc
  obtain ⟨τ, Q, hτ, hQ, hQQ, hQ1, -, hQB⟩ := hB.exists_seq_tendsto_sum_smul_cfc
  let An (n : ℕ) : E →L[ℂ] E := ∑ t ∈ σ n, (t : ℂ) • P n t
  let Bn (n : ℕ) : F →L[ℂ] F := ∑ u ∈ τ n, (u : ℂ) • Q n u
  have hAn_sa (n : ℕ) : IsSelfAdjoint (An n) := by
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [Complex.coe_smul, star_smul, star_trivial, (hP n t).isSelfAdjoint.star_eq]
  have hBn_sa (n : ℕ) : IsSelfAdjoint (Bn n) := by
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Complex.coe_smul, star_smul, star_trivial, (hQ n u).isSelfAdjoint.star_eq]
  have hA' : Tendsto An atTop (𝓝 A) := by
    simpa only [cfc_id' ℝ A, id, ← Complex.coe_smul] using hPA id continuousOn_id
  have hB' : Tendsto Bn atTop (𝓝 B) := by
    simpa only [cfc_id' ℝ B, id, ← Complex.coe_smul] using hQB id continuousOn_id
  have hlim_X := tendsto_integral_reciprocalKernel_smul_exp_comp hAn_sa hBn_sa hA' hB' C hδ
  have hlim_syl : Tendsto (fun n ↦ (An n).sylvester (Bn n)
      (∫ t : ℝ, reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • An n)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • Bn n))))) atTop
      (𝓝 (A.sylvester B (∫ t : ℝ, reciprocalKernel (δ * t) •
        (NormedSpace.exp ((t : ℂ) • (Complex.I • A)) ∘L C ∘L
          NormedSpace.exp (-(t : ℂ) • (Complex.I • B)))))) := by
    simp only [sylvester_apply]
    have hL := ((compL ℂ F E E).continuous.tendsto _).comp hA'
    have hR := ((compL ℂ F F E).continuous.tendsto _).comp hlim_X
    exact ((continuous_fst.clm_apply continuous_snd).tendsto _ |>.comp (hL.prodMk_nhds hlim_X)).sub
      ((continuous_fst.clm_apply continuous_snd).tendsto _ |>.comp (hR.prodMk_nhds hB'))
  refine tendsto_nhds_unique hlim_syl (tendsto_const_nhds.congr fun n ↦ ?_)
  exact (sylvester_integral_reciprocalKernel_sum_smul
    (fun t _ t' _ htt' ↦ hPP n htt') (fun u _ u' _ huu' ↦ hQQ n huu') (hP1 n) (hQ1 n) hδ
    (fun t ht u hu ↦ by
      have hδ' := h _ ((spectrum.algebraMap_mem_iff ℂ).2 (hσ n t ht)) _
        ((spectrum.algebraMap_mem_iff ℂ).2 (hτ n u hu))
      simpa [← Complex.ofReal_sub, Complex.norm_real] using hδ') C).symm

end SelfAdjoint

end ContinuousLinearMap
