/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.NonlinearEquations.Broyden.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras
import TauCeti.Analysis.NonlinearEquations.Broyden.Convergence
import TauCeti.Analysis.NonlinearEquations.DennisMore
import TauCeti.Analysis.SpecificLimits.SqrtSubSq

/-!
# Superlinear convergence of Broyden's method

Let `E` be a finite-dimensional inner product space over `𝕜 = ℝ` or `ℂ`, `F` a normed space, and
`f : E → F` with `f x⋆ = 0`, derivative `f' x` on the ball `B(x⋆, κ)` with
`‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` there, and `f' x⋆ = A` a continuous linear equivalence. Starting
close enough to `x⋆` with an initial map `B₀` close enough to `A`, Broyden's method converges
superlinearly: `x_(k+1) - x⋆ = o(x_k - x⋆)`.

Bounded deterioration in the operator norm, which gives local linear convergence
(`TauCeti.broydenSeq_linear`), does not see the gain made along the step. The Hilbert–Schmidt
(Frobenius) norm does. Write `D_k = A⁻¹ (B_k - A)`, an operator on `E`, `s_k` for the step and
`θ_k = ‖D_k s_k‖ / ‖s_k‖`. Broyden's update commutes with composition by `A⁻¹`, so `D_(k+1)` is
`D_k` composed with the orthogonal projection onto `(𝕜 ∙ s_k)ᗮ`, plus a rank-one term of
Hilbert–Schmidt norm `c_k = ‖A⁻¹ (f(x_(k+1)) - f(x_k) - A s_k)‖ / ‖s_k‖`, which is at most
`‖A⁻¹‖ (|γ| / 2) (‖e_k‖ + ‖e_(k+1)‖)`. By Pythagoras across the line through `s_k`, the first
term has Hilbert–Schmidt norm `√(‖D_k‖²_HS - θ_k²)`
(`TauCeti.hilbertSchmidtNorm_broydenUpdate_le`). When the errors `e_k` are summable, so are the
`c_k`, the norms `‖D_k‖_HS` stay bounded, and telescoping shows that `∑ θ_k²` converges
(`TauCeti.summable_sq_of_le_sqrt_sub_sq_add`). Hence
`θ_k → 0`, so `‖(B_k - A) s_k‖ / ‖s_k‖ → 0`, which is the Dennis–Moré condition, and the
Dennis–Moré characterization (`TauCeti.superlinear_iff_dennisMore_isLittleO`) gives the
superlinear rate. The linear convergence theorem supplies summable errors.

## Main results

* `TauCeti.hilbertSchmidtNorm_broydenUpdate_le`: for an operator `B` of finite Hilbert–Schmidt
  energy, `‖B₊‖_HS ≤ √(‖B‖²_HS - (‖B s‖ / ‖s‖)²) + ‖y‖ / ‖s‖`.
* `TauCeti.broydenSeq_superlinear_of_summable`: every Broyden sequence whose errors are summable
  converges superlinearly.
* `TauCeti.broydenSeq_superlinear`: local superlinear convergence of Broyden's method.

## References

* C. T. Kelley, *Iterative Methods for Linear and Nonlinear Equations*, Frontiers in Applied
  Mathematics 16, SIAM, 1995, Lemma 7.2.1, p. 116, and Theorem 7.2.4, p. 123.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Theorem 11.5,
  pp. 282–283.
* C. G. Broyden, J. E. Dennis, Jr. and J. J. Moré, *On the local and superlinear convergence of
  quasi-Newton methods*, J. Inst. Math. Appl. 12 (1973), 223–245.
-/

public section

open ContinuousLinearMap Filter Metric Asymptotics
open scoped Topology ENNReal

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F]

/-- **Broyden's update in the Hilbert–Schmidt norm.** For an operator `B` of finite
Hilbert–Schmidt energy, a step `s` and a difference `y`, Broyden's update satisfies
`‖B₊‖_HS ≤ √(‖B‖²_HS - (‖B s‖ / ‖s‖)²) + ‖y‖ / ‖s‖`: the update keeps `B` on `(𝕜 ∙ s)ᗮ`, which
removes the part `‖B s‖ / ‖s‖` of `B` along `s`, and adds a rank-one operator of norm
`‖y‖ / ‖s‖`. -/
theorem hilbertSchmidtNorm_broydenUpdate_le [InnerProductSpace 𝕜 F] [CompleteSpace E]
    [CompleteSpace F] {ι : Type*}
    (B : E →L[𝕜] F) (s : E) (y : F) (b : HilbertBasis ι 𝕜 E)
    (hB : B.hilbertSchmidtEnergy b ≠ ∞) :
    (broydenUpdate B s y).hilbertSchmidtNorm ≤
      √(B.hilbertSchmidtNorm ^ 2 - (‖B s‖ / ‖s‖) ^ 2) + ‖y‖ / ‖s‖ := by
  have hP : (B ∘L (𝕜 ∙ s)ᗮ.starProjection).hilbertSchmidtEnergy b ≠ ∞ := by
    rw [← hilbertSchmidtEnergy_comp_starProjection_add_orthogonal B b (𝕜 ∙ s),
      ENNReal.add_ne_top] at hB
    exact hB.2
  rw [broydenUpdate_eq_comp_add, ← hilbertSchmidtNorm_rankOneDivNormSq (𝕜 := 𝕜) y s,
    ← sq_hilbertSchmidtNorm_comp_starProjection_orthogonal_singleton B s b hB,
    Real.sqrt_sq (hilbertSchmidtNorm_nonneg _)]
  exact hilbertSchmidtNorm_add_le _ _ b hP

variable [NormedSpace 𝕜 F] {f : E → F} {f' : E → E →L[𝕜] F} {xStar : E} {κ γ : ℝ}

/-- Let `f` have derivative `f' x` at every point of `B(x⋆, κ)`, with
`‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` there. For a sequence `x_k` in the ball with summable errors and a
continuous linear map `L`, the quotients `‖L (f(x_(k+1)) - f(x_k) - f' x⋆ s_k)‖ / ‖s_k‖` are
summable, where `s_k = x_(k+1) - x_k`: by the quadratic mean value inequality they are at most
`‖L‖ |γ| / 2 (‖x_k - x⋆‖ + ‖x_(k+1) - x⋆‖)`. -/
private lemma summable_norm_apply_sub_sub_div {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) (L : F →L[𝕜] G)
    {x : ℕ → E} (hball : ∀ k, x k ∈ ball xStar κ) (hsum : Summable fun k ↦ ‖x k - xStar‖) :
    Summable fun k ↦ ‖L (f (x (k + 1)) - f (x k) - f' xStar (x (k + 1) - x k))‖ /
      ‖x (k + 1) - x k‖ := by
  refine .of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (((hsum.add ((summable_nat_add_iff 1).2 hsum)).mul_left (‖L‖ * |γ| / 2)))
  have h := norm_sub_sub_fderiv_le hf hLip (hball k) (hball (k + 1))
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ((L.le_opNorm _).trans ?_)
  calc ‖L‖ * ‖f (x (k + 1)) - f (x k) - f' xStar (x (k + 1) - x k)‖
      ≤ ‖L‖ * (γ / 2 * (‖x k - xStar‖ + ‖x (k + 1) - xStar‖) * ‖x (k + 1) - x k‖) := by
        gcongr
    _ ≤ ‖L‖ * (|γ| / 2 * (‖x k - xStar‖ + ‖x (k + 1) - xStar‖) * ‖x (k + 1) - x k‖) := by
        gcongr
        exact le_abs_self γ
    _ = _ := by ring

/-- **The Dennis–Moré condition along a Broyden sequence.** Let `E` be finite-dimensional, let `f`
have derivative `f' x` at every point of `B(x⋆, κ)`, with `‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` there,
and let `f' x⋆ = A` be a continuous linear equivalence. If the iterates of the Broyden sequence
from `(x₀, B₀)` stay in `B(x⋆, κ)` and their errors are summable, then
`‖(B_k - A) s_k‖ / ‖s_k‖ → 0` for the steps `s_k = x_(k+1) - x_k`. The Hilbert–Schmidt norms are
those of the maps `A⁻¹ (B_k - A)` on `E`. -/
private lemma tendsto_dennisMore_broydenSeq [FiniteDimensional 𝕜 E] (A : E ≃L[𝕜] F)
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖)
    (hA : f' xStar = (A : E →L[𝕜] F)) {x₀ : E} {B₀ : E →L[𝕜] F}
    (hball : ∀ k, (broydenSeq f x₀ B₀ k).1 ∈ ball xStar κ)
    (hsum : Summable fun k ↦ ‖(broydenSeq f x₀ B₀ k).1 - xStar‖) :
    Tendsto (fun k ↦ ‖((broydenSeq f x₀ B₀ k).2 - A)
        ((broydenSeq f x₀ B₀ (k + 1)).1 - (broydenSeq f x₀ B₀ k).1)‖ /
      ‖(broydenSeq f x₀ B₀ (k + 1)).1 - (broydenSeq f x₀ B₀ k).1‖) atTop (𝓝 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  set x : ℕ → E := fun k ↦ (broydenSeq f x₀ B₀ k).1 with hx_def
  set B : ℕ → E →L[𝕜] F := fun k ↦ (broydenSeq f x₀ B₀ k).2 with hB_def
  set s : ℕ → E := fun k ↦ x (k + 1) - x k with hs_def
  set A' : E →L[𝕜] F := (A : E →L[𝕜] F)
  set L : F →L[𝕜] E := (A.symm : F →L[𝕜] E)
  set z : ℕ → F := fun k ↦ f (x (k + 1)) - f (x k) - A' (s k)
  -- `D_k = A⁻¹ (B_k - A)` satisfies `D_(k+1) = broydenUpdate D_k s_k (A⁻¹ z_k)`.
  have hupd (k : ℕ) : L ∘L (B (k + 1) - A') = broydenUpdate (L ∘L (B k - A')) (s k) (L (z k)) := by
    rw [← comp_broydenUpdate, ← broydenUpdate_sub]
    simp only [hx_def, hB_def, hs_def, broydenSeq_succ]
    rw [broydenStep_snd_eq_broydenUpdate]
  -- The norms `‖A⁻¹ z_k‖ / ‖s_k‖` of the rank-one parts are summable.
  have hc : Summable fun k ↦ ‖L (z k)‖ / ‖s k‖ := by
    simpa only [z, A', ← hA] using summable_norm_apply_sub_sub_div hf hLip L hball hsum
  -- The Hilbert–Schmidt recursion gives `∑ θ_k² < ∞` for `θ_k = ‖D_k s_k‖ / ‖s_k‖`.
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hθ2 : Summable fun k ↦ (‖(L ∘L (B k - A')) (s k)‖ / ‖s k‖) ^ 2 := by
    refine summable_sq_of_le_sqrt_sub_sq_add (a := fun k ↦ (L ∘L (B k - A')).hilbertSchmidtNorm)
      (fun k ↦ ?_) hc (fun k ↦ ?_)
    · rw [abs_of_nonneg (by positivity)]
      refine div_le_of_le_mul₀ (norm_nonneg _) (hilbertSchmidtNorm_nonneg _) ?_
      refine ((L ∘L (B k - A')).le_opNorm _).trans ?_
      gcongr
      exact norm_le_hilbertSchmidtNorm _ b (hilbertSchmidtEnergy_ne_top _ b)
    · rw [hupd]
      exact hilbertSchmidtNorm_broydenUpdate_le _ _ _ b (hilbertSchmidtEnergy_ne_top _ b)
  have hθ := (Real.continuous_sqrt.tendsto 0).comp hθ2.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hθ
  replace hθ := (hθ.congr fun k ↦ Real.sqrt_sq (by positivity)).const_mul ‖A'‖
  rw [mul_zero] at hθ
  -- Finally `‖(B_k - A) s_k‖ ≤ ‖A‖ ‖D_k s_k‖`, since `B_k - A = A D_k`.
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hθ
  have hBA : (B k - A') (s k) = A' ((L ∘L (B k - A')) (s k)) := by
    simp [A', L]
  rw [← mul_div_assoc, hBA]
  gcongr
  exact A'.le_opNorm _

/-- From a pair `(x_m, B_m)` with `B_m` not invertible the Broyden iterates are constant, and if
their errors are summable they are all `x⋆`; the superlinear rate then holds trivially. -/
private lemma broydenSeq_superlinear_of_not_isInvertible {x₀ : E} {B₀ : E →L[𝕜] F} {m : ℕ}
    (hm : ¬(broydenSeq f x₀ B₀ m).2.IsInvertible)
    (hsum : Summable fun k ↦ ‖(broydenSeq f x₀ B₀ k).1 - xStar‖) :
    (fun k ↦ (broydenSeq f x₀ B₀ (k + 1)).1 - xStar) =o[atTop]
      fun k ↦ (broydenSeq f x₀ B₀ k).1 - xStar := by
  have hconst (k : ℕ) : broydenSeq f x₀ B₀ (k + m) = broydenSeq f x₀ B₀ m := by
    rw [broydenSeq_add, broydenSeq_def, Prod.mk.eta,
      Function.iterate_fixed (broydenStep_of_not_isInvertible f hm)]
  have hzero : (broydenSeq f x₀ B₀ m).1 - xStar = 0 := by
    have h := (summable_nat_add_iff m).2 hsum
    simp only [hconst, summable_const_iff, norm_eq_zero] at h
    exact h
  refine (isLittleO_zero _ _).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop m] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [add_right_comm, hconst, hzero]

/-- **Superlinear convergence of a Broyden sequence with summable errors** (after Kelley,
Theorem 7.2.4). Let `E` be finite-dimensional and let `f` have derivative `f' x` at every point
of `B(x⋆, κ)`, `κ > 0`, with `‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` there and `f' x⋆ = A` a continuous
linear equivalence. If the errors `‖x_k - x⋆‖` of the Broyden sequence from `(x₀, B₀)` are
summable, then `x_(k+1) - x⋆ = o(x_k - x⋆)`. -/
theorem broydenSeq_superlinear_of_summable [FiniteDimensional 𝕜 E] (A : E ≃L[𝕜] F) (hκ : 0 < κ)
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖)
    (hA : f' xStar = (A : E →L[𝕜] F)) {x₀ : E} {B₀ : E →L[𝕜] F}
    (hsum : Summable fun k ↦ ‖(broydenSeq f x₀ B₀ k).1 - xStar‖) :
    (fun k ↦ (broydenSeq f x₀ B₀ (k + 1)).1 - xStar) =o[atTop]
      fun k ↦ (broydenSeq f x₀ B₀ k).1 - xStar := by
  by_cases hinv : ∀ k, (broydenSeq f x₀ B₀ k).2.IsInvertible
  swap
  · obtain ⟨m, hm⟩ := not_forall.1 hinv
    exact broydenSeq_superlinear_of_not_isInvertible hm hsum
  have hlim : Tendsto (fun k ↦ (broydenSeq f x₀ B₀ k).1) atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hsum.tendsto_atTop_zero
  -- The iterates lie in `B(x⋆, κ)` from some index `m` on; restart the sequence there.
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hlim.eventually (ball_mem_nhds xStar hκ))
  have hDM := tendsto_dennisMore_broydenSeq A hf hLip hA (x₀ := (broydenSeq f x₀ B₀ m).1)
    (B₀ := (broydenSeq f x₀ B₀ m).2) (fun k ↦ by rw [← broydenSeq_add]; exact hm _ (by omega))
    (by simpa only [← broydenSeq_add] using (summable_nat_add_iff m).2 hsum)
  simp only [← broydenSeq_add, add_right_comm _ 1 m] at hDM
  -- The Dennis–Moré condition `(B_k - A) s_k = o(s_k)`, in little-o form.
  replace hDM : Tendsto (fun k ↦ ‖((broydenSeq f x₀ B₀ k).2 - A)
      ((broydenSeq f x₀ B₀ (k + 1)).1 - (broydenSeq f x₀ B₀ k).1)‖ /
      ‖(broydenSeq f x₀ B₀ (k + 1)).1 - (broydenSeq f x₀ B₀ k).1‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat m).1 hDM
  rw [← isLittleO_iff_tendsto' (.of_forall fun k h ↦ by
    rw [norm_eq_zero.1 h, map_zero, norm_zero]), isLittleO_norm_norm] at hDM
  -- `f` is strictly differentiable at `x⋆`, since `f'` is continuous there.
  have hstrict : HasStrictFDerivAt f (A : E →L[𝕜] F) xStar := by
    have hcont : ContinuousAt f' xStar := continuousAt_of_locally_lipschitz hκ γ fun y hy ↦ by
      simpa only [dist_eq_norm] using hLip y (mem_ball.2 hy)
    rw [← hA]
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (eventually_of_mem (ball_mem_nhds _ hκ) hf) hcont
  have hstep (k : ℕ) := apply_broydenStep_fst_sub f (hinv k)
  simp only [← broydenSeq_succ] at hstep
  exact ((superlinear_iff_dennisMore_isLittleO hstrict A.antilipschitzWith (.of_forall hstep)
    hlim).2 hDM).1

/-- **Local superlinear convergence of Broyden's method** (Kelley, Theorem 7.2.4;
Nocedal–Wright, Theorem 11.5). Let `E` be finite-dimensional, `f x⋆ = 0`, and let `f` have
derivative `f' x` at every point of `B(x⋆, κ)`, `κ > 0`, with `‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖`
there and `f' x⋆ = A` a continuous linear equivalence. There are `δ, δ_B > 0` such that from
`x₀ ∈ B(x⋆, δ)` and `‖B₀ - A‖ < δ_B` every map `B_k` of the Broyden sequence is invertible,
`x_k → x⋆`, and `x_(k+1) - x⋆ = o(x_k - x⋆)`. -/
theorem broydenSeq_superlinear [FiniteDimensional 𝕜 E] (A : E ≃L[𝕜] F) (hκ : 0 < κ)
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) (hzero : f xStar = 0)
    (hA : f' xStar = (A : E →L[𝕜] F)) :
    ∃ δ > 0, ∃ δB > 0, ∀ (x₀ : E) (B₀ : E →L[𝕜] F), x₀ ∈ ball xStar δ →
      ‖B₀ - (A : E →L[𝕜] F)‖ < δB →
      (∀ k, (broydenSeq f x₀ B₀ k).2.IsInvertible) ∧
      Tendsto (fun k ↦ (broydenSeq f x₀ B₀ k).1) atTop (𝓝 xStar) ∧
      (fun k ↦ (broydenSeq f x₀ B₀ (k + 1)).1 - xStar) =o[atTop]
        (fun k ↦ (broydenSeq f x₀ B₀ k).1 - xStar) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨δ, hδ, δB, hδB, hlin⟩ :=
    broydenSeq_linear A hκ hf hLip hzero hA (r := 2⁻¹) (by norm_num)
  refine ⟨δ, hδ, δB, hδB, fun x₀ B₀ hx₀ hB₀ ↦ ?_⟩
  obtain ⟨hk, hlim⟩ := hlin x₀ B₀ hx₀ hB₀
  -- The errors contract by the factor `1 / 2`, so they are summable by the ratio test.
  have hsum : Summable fun k ↦ ‖(broydenSeq f x₀ B₀ k).1 - xStar‖ :=
    summable_of_ratio_norm_eventually_le (r := 2⁻¹) (by norm_num)
      (.of_forall fun k ↦ by simpa only [norm_norm] using (hk k).2)
  exact ⟨fun k ↦ (hk k).1, hlim,
    broydenSeq_superlinear_of_summable A hκ hf hLip hA hsum⟩

end TauCeti
