/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.NonlinearEquations.Broyden.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.MeanValue.Quadratic

/-!
# Bounded deterioration and local linear convergence of Broyden's method

Let `E` be an inner product space over `𝕜 = ℝ` or `ℂ`, `F` a normed space, and `f : E → F` with
derivative `f' x` at every point of the open ball `B(x⋆, κ)`, where

`‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` for `x ∈ B(x⋆, κ)`.

This is implied by Kelley's standard assumption that `f'` is Lipschitz with constant `γ` on the
ball. Writing `A = f' x⋆`, `e = x - x⋆` and `e₊ = x + s - x⋆`, the quadratic mean value
inequality gives `‖f (x + s) - f x - A s‖ ≤ (γ / 2) (‖e‖ + ‖e₊‖) ‖s‖`. Since
`B₊ - A` is Broyden's update of `B - A` for the step `s` and the difference `y - A s`
(`TauCeti.broydenUpdate_sub`), and the update raises the operator norm by at most
`‖y - A s‖ / ‖s‖` (`TauCeti.norm_broydenUpdate_le`), Broyden's update deteriorates as an
approximation of `A` by at most `(γ / 2) (‖e‖ + ‖e₊‖)`. This needs no zero of `f`, no
invertibility and no finite dimension.

If moreover `f x⋆ = 0`, `E` is complete and `A` is a continuous linear equivalence, then for every
`r > 0` there are `δ, δ_B > 0` such that the Broyden iterates from `x₀ ∈ B(x⋆, δ)` and
`‖B₀ - A‖ < δ_B` have invertible maps `B_k`, errors that contract by the factor `r` at every
step, and converge to `x⋆`. The proof keeps `‖B_k - A‖ + c ‖e_k‖` below `‖B₀ - A‖ + c ‖e₀‖` for
a suitable `c`, so that the maps `B_k` stay uniformly close to `A`.

## Main results

* `TauCeti.norm_sub_sub_fderiv_le`: the quadratic mean value inequality on the ball `B(x⋆, κ)`.
* `TauCeti.norm_broydenUpdate_sub_fderiv_le`: bounded deterioration,
  `‖B₊ - f' x⋆‖ ≤ ‖B - f' x⋆‖ + (γ / 2) (‖x - x⋆‖ + ‖x + s - x⋆‖)` for an arbitrary step `s`
  with `x, x + s ∈ B(x⋆, κ)`.
* `TauCeti.norm_broydenStep_fst_sub_le`: the error after one step of Broyden's method from
  `(x, B)` with `B` invertible is at most `‖B⁻¹‖ (‖B - f' x⋆‖ + (γ / 2) ‖x - x⋆‖) ‖x - x⋆‖`.
* `TauCeti.broydenSeq_linear`: local q-linear convergence of Broyden's method with any prescribed
  rate `r > 0`.

## References

* C. T. Kelley, *Iterative Methods for Linear and Nonlinear Equations*, Frontiers in Applied
  Mathematics 16, SIAM, 1995, Theorem 7.2.2 and (7.31), p. 121, and Theorem 7.2.3, p. 122.
-/

public section

open ContinuousLinearMap Filter Metric
open scoped Topology

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E → E →L[𝕜] F} {xStar : E}
  {κ γ : ℝ}

/-- **The quadratic mean value inequality on a ball**, for the real structure underlying the inner
product space `E` over `𝕜`. If `f` has derivative `f' x` at every `x` of the ball `B(x⋆, κ)`, with
`‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` there, then for `x, y` in the ball
`‖f y - f x - f' x⋆ (y - x)‖ ≤ (γ / 2) (‖x - x⋆‖ + ‖y - x⋆‖) ‖y - x‖`. -/
theorem norm_sub_sub_fderiv_le (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) {x y : E}
    (hx : x ∈ ball xStar κ) (hy : y ∈ ball xStar κ) :
    ‖f y - f x - f' xStar (y - x)‖ ≤ γ / 2 * (‖x - xStar‖ + ‖y - xStar‖) * ‖y - x‖ := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  exact (convex_ball xStar κ).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le
    (fun w hw ↦ (hf w hw).hasFDerivWithinAt) hLip hx hy

/-- **Bounded deterioration of Broyden's update** (after Kelley, Theorem 7.2.2). Let `f` have
derivative `f' x` at every `x` of the ball `B(x⋆, κ)`, with `‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` there.
For `x, x + s` in the ball and `y = f (x + s) - f x`, Broyden's update `B₊` of any `B` satisfies
`‖B₊ - f' x⋆‖ ≤ ‖B - f' x⋆‖ + (γ / 2) (‖x - x⋆‖ + ‖x + s - x⋆‖)`. -/
theorem norm_broydenUpdate_sub_fderiv_le (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) (B : E →L[𝕜] F)
    {x s : E} (hx : x ∈ ball xStar κ) (hxs : x + s ∈ ball xStar κ) :
    ‖broydenUpdate B s (f (x + s) - f x) - f' xStar‖ ≤
      ‖B - f' xStar‖ + γ / 2 * (‖x - xStar‖ + ‖x + s - xStar‖) := by
  rw [broydenUpdate_sub]
  refine (norm_broydenUpdate_le _ _ _).trans (add_le_add le_rfl ?_)
  have h := norm_sub_sub_fderiv_le hf hLip hx hxs
  rw [add_sub_cancel_left] at h
  rcases eq_or_ne s 0 with rfl | hs
  · -- For the zero step the left side is `0`, and `0 ≤ γ ‖x - x⋆‖` by the hypothesis on `f'`.
    have := (norm_nonneg _).trans (hLip x hx)
    rw [norm_zero, div_zero, add_zero]
    linarith
  · exact (div_le_iff₀ (norm_pos_iff.2 hs)).2 h

/-- **The error after one step of Broyden's method.** Let `f x⋆ = 0` and let `f` have derivative
`f' x` on `B(x⋆, κ)` with `‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` there. For `x` in the ball and an
invertible `B`, the new point `x₊ = x - B⁻¹ (f x)` satisfies
`‖x₊ - x⋆‖ ≤ ‖B⁻¹‖ (‖B - f' x⋆‖ + (γ / 2) ‖x - x⋆‖) ‖x - x⋆‖`. -/
theorem norm_broydenStep_fst_sub_le (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) (hzero : f xStar = 0)
    {p : E × (E →L[𝕜] F)} (hx : p.1 ∈ ball xStar κ) (hB : p.2.IsInvertible) :
    ‖(broydenStep f p).1 - xStar‖ ≤
      ‖p.2.inverse‖ * (‖p.2 - f' xStar‖ + γ / 2 * ‖p.1 - xStar‖) * ‖p.1 - xStar‖ := by
  obtain ⟨x, B⟩ := p
  have hrem := norm_sub_sub_fderiv_le hf hLip (mem_ball_self (pos_of_mem_ball hx)) hx
  rw [sub_self, norm_zero, zero_add, hzero, sub_zero] at hrem
  -- `x₊ - x⋆ = B⁻¹ ((B - f' x⋆) (x - x⋆) - (f x - f' x⋆ (x - x⋆)))`.
  have heq : (broydenStep f (x, B)).1 - xStar =
      B.inverse ((B - f' xStar) (x - xStar) - (f x - f' xStar (x - xStar))) := by
    rw [broydenStep_fst, sub_apply, sub_sub_sub_cancel_right, map_sub, hB.inverse_apply_self]
    abel
  rw [heq]
  calc _ ≤ ‖B.inverse‖ * ‖(B - f' xStar) (x - xStar) - (f x - f' xStar (x - xStar))‖ :=
        le_opNorm _ _
    _ ≤ ‖B.inverse‖ * (‖B - f' xStar‖ * ‖x - xStar‖ + γ / 2 * ‖x - xStar‖ * ‖x - xStar‖) := by
        gcongr
        exact norm_sub_le_of_le (le_opNorm _ _) hrem
    _ = _ := by ring

/-- One step of Broyden's method from a pair `(x, B)` with `‖x - x⋆‖ < δ ≤ κ` and
`‖B - f' x⋆‖ ≤ η`, when every such `B` is invertible with `‖B⁻¹‖ ≤ β` and
`β (η + (γ⁺ / 2) δ) ≤ r ≤ 1` with `γ⁺ = max γ 0`: the map `B` is invertible, the error contracts
by `r`, and the new map deteriorates by at most `(γ / 2) (‖e‖ + ‖e₊‖)`. -/
private lemma broydenStep_contract (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) (hzero : f xStar = 0)
    {η β δ r : ℝ} (hδκ : δ ≤ κ) (hr1 : r ≤ 1)
    (hinv : ∀ B : E →L[𝕜] F, ‖B - f' xStar‖ ≤ η → B.IsInvertible ∧ ‖B.inverse‖ ≤ β)
    (hrate : β * (η + max γ 0 / 2 * δ) ≤ r) {p : E × (E →L[𝕜] F)} (hp₁ : ‖p.1 - xStar‖ < δ)
    (hp₂ : ‖p.2 - f' xStar‖ ≤ η) :
    p.2.IsInvertible ∧ ‖(broydenStep f p).1 - xStar‖ ≤ r * ‖p.1 - xStar‖ ∧
      ‖(broydenStep f p).2 - f' xStar‖ ≤
        ‖p.2 - f' xStar‖ + γ / 2 * (‖p.1 - xStar‖ + ‖(broydenStep f p).1 - xStar‖) := by
  obtain ⟨hB, hβ⟩ := hinv p.2 hp₂
  have hx : p.1 ∈ ball xStar κ := mem_ball_iff_norm.2 (hp₁.trans_le hδκ)
  have hstep := norm_broydenStep_fst_sub_le hf hLip hzero hx hB
  -- The factor in front of `‖x - x⋆‖` is at most `β (η + (γ⁺ / 2) δ) ≤ r`.
  have hfac : ‖p.2.inverse‖ * (‖p.2 - f' xStar‖ + γ / 2 * ‖p.1 - xStar‖) ≤ r := by
    have hγ : γ / 2 ≤ max γ 0 / 2 := by
      gcongr
      exact le_max_left _ _
    have hδ : 0 ≤ δ := (norm_nonneg _).trans hp₁.le
    have hsum : ‖p.2 - f' xStar‖ + γ / 2 * ‖p.1 - xStar‖ ≤ η + max γ 0 / 2 * δ :=
      add_le_add hp₂ (mul_le_mul hγ hp₁.le (norm_nonneg _) (by positivity))
    refine ((mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans ?_).trans hrate
    exact mul_le_mul_of_nonneg_right hβ (add_nonneg ((norm_nonneg _).trans hp₂) (by positivity))
  have hcontr : ‖(broydenStep f p).1 - xStar‖ ≤ r * ‖p.1 - xStar‖ :=
    hstep.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
  refine ⟨hB, hcontr, ?_⟩
  have hxnext : p.1 + -p.2.inverse (f p.1) ∈ ball xStar κ := by
    rw [← sub_eq_add_neg, ← broydenStep_fst, mem_ball_iff_norm]
    exact hcontr.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hr1).trans_lt
      (hp₁.trans_le hδκ))
  have h := norm_broydenUpdate_sub_fderiv_le hf hLip p.2 hx hxnext
  rwa [← sub_eq_add_neg, ← broydenStep_snd, ← broydenStep_fst] at h

/-- The invariant behind local linear convergence. Under the hypotheses of
`broydenStep_contract`, with `0 ≤ r`, `0 ≤ c` and `γ + c r ≤ c`, the Broyden iterates from
`‖x₀ - x⋆‖ < δ` with `‖B₀ - f' x⋆‖ + c ‖x₀ - x⋆‖ ≤ η` satisfy `‖e_k‖ ≤ r ^ k ‖e₀‖`, stay in
`B(x⋆, δ)`, and keep `‖B_k - f' x⋆‖ ≤ η`, because `‖B_k - f' x⋆‖ + c r ^ k ‖e₀‖` never exceeds
its initial value. -/
private lemma broydenSeq_invariant (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) (hzero : f xStar = 0)
    {η β δ r c : ℝ} (hδκ : δ ≤ κ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hinv : ∀ B : E →L[𝕜] F, ‖B - f' xStar‖ ≤ η → B.IsInvertible ∧ ‖B.inverse‖ ≤ β)
    (hrate : β * (η + max γ 0 / 2 * δ) ≤ r) (hc0 : 0 ≤ c) (hc : γ + c * r ≤ c) {x₀ : E}
    {B₀ : E →L[𝕜] F} (hx₀ : ‖x₀ - xStar‖ < δ) (hB₀ : ‖B₀ - f' xStar‖ + c * ‖x₀ - xStar‖ ≤ η)
    (k : ℕ) :
    ‖(broydenSeq f x₀ B₀ k).1 - xStar‖ ≤ r ^ k * ‖x₀ - xStar‖ ∧
      ‖(broydenSeq f x₀ B₀ k).1 - xStar‖ < δ ∧ ‖(broydenSeq f x₀ B₀ k).2 - f' xStar‖ ≤ η := by
  set e₀ := ‖x₀ - xStar‖
  -- The invariant, from which the ball and the bound `η` follow.
  have hball (k : ℕ) (he : ‖(broydenSeq f x₀ B₀ k).1 - xStar‖ ≤ r ^ k * e₀)
      (hE : ‖(broydenSeq f x₀ B₀ k).2 - f' xStar‖ + c * (r ^ k * e₀) ≤
        ‖B₀ - f' xStar‖ + c * e₀) :
      ‖(broydenSeq f x₀ B₀ k).1 - xStar‖ < δ ∧ ‖(broydenSeq f x₀ B₀ k).2 - f' xStar‖ ≤ η := by
    have ha : 0 ≤ r ^ k * e₀ := by positivity
    refine ⟨he.trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ hr0 hr1)).trans_lt hx₀), ?_⟩
    nlinarith [mul_nonneg hc0 ha]
  have key (k : ℕ) : ‖(broydenSeq f x₀ B₀ k).1 - xStar‖ ≤ r ^ k * e₀ ∧
      ‖(broydenSeq f x₀ B₀ k).2 - f' xStar‖ + c * (r ^ k * e₀) ≤ ‖B₀ - f' xStar‖ + c * e₀ := by
    induction k with
    | zero => simp [e₀]
    | succ k ih =>
      obtain ⟨he, hE⟩ := ih
      obtain ⟨hp₁, hp₂⟩ := hball k he hE
      obtain ⟨-, hcontr, hdet⟩ :=
        broydenStep_contract hf hLip hzero hδκ hr1 hinv hrate hp₁ hp₂
      rw [broydenSeq_succ, pow_succ', mul_assoc]
      set a := r ^ k * e₀
      have ha : 0 ≤ a := by positivity
      have he' := hcontr.trans (mul_le_mul_of_nonneg_left he hr0)
      refine ⟨he', ?_⟩
      -- `(γ / 2) (‖e_k‖ + ‖e_{k+1}‖) + c r a ≤ max γ 0 a + c r a ≤ c a`.
      have h2 : r * a ≤ a := mul_le_of_le_one_left ha hr1
      have h3 := mul_le_mul_of_nonneg_right hc ha
      rcases le_total 0 γ with hγ | hγ
      · have h1 : γ / 2 * (‖(broydenSeq f x₀ B₀ k).1 - xStar‖ +
            ‖(broydenStep f (broydenSeq f x₀ B₀ k)).1 - xStar‖) ≤ γ / 2 * (a + r * a) := by
          gcongr
        nlinarith [mul_le_mul_of_nonneg_left h2 hγ]
      · nlinarith [mul_le_mul_of_nonneg_left h2 hc0,
          norm_nonneg ((broydenSeq f x₀ B₀ k).1 - xStar),
          norm_nonneg ((broydenStep f (broydenSeq f x₀ B₀ k)).1 - xStar)]
  exact ⟨(key k).1, hball k (key k).1 (key k).2⟩

/-- Under the hypotheses of `broydenSeq_invariant` with `r < 1`, every map `B_k` is invertible,
the errors contract by `r` at every step, and the iterates converge to `x⋆`. -/
private lemma broydenSeq_linear_of_le (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) (hzero : f xStar = 0)
    {η β δ r c : ℝ} (hδκ : δ ≤ κ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hinv : ∀ B : E →L[𝕜] F, ‖B - f' xStar‖ ≤ η → B.IsInvertible ∧ ‖B.inverse‖ ≤ β)
    (hrate : β * (η + max γ 0 / 2 * δ) ≤ r) (hc0 : 0 ≤ c) (hc : γ + c * r ≤ c) {x₀ : E}
    {B₀ : E →L[𝕜] F} (hx₀ : ‖x₀ - xStar‖ < δ) (hB₀ : ‖B₀ - f' xStar‖ + c * ‖x₀ - xStar‖ ≤ η) :
    (∀ k, (broydenSeq f x₀ B₀ k).2.IsInvertible ∧
        ‖(broydenSeq f x₀ B₀ (k + 1)).1 - xStar‖ ≤ r * ‖(broydenSeq f x₀ B₀ k).1 - xStar‖) ∧
      Tendsto (fun k ↦ (broydenSeq f x₀ B₀ k).1) atTop (𝓝 xStar) := by
  have hinvar := broydenSeq_invariant hf hLip hzero hδκ hr0 hr1.le hinv hrate hc0 hc hx₀ hB₀
  refine ⟨fun k ↦ ?_, ?_⟩
  · obtain ⟨-, hp₁, hp₂⟩ := hinvar k
    obtain ⟨hB, hcontr, -⟩ := broydenStep_contract hf hLip hzero hδκ hr1.le hinv hrate hp₁ hp₂
    rw [broydenSeq_succ]
    exact ⟨hB, hcontr⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hinvar k).1) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖x₀ - xStar‖

/-- **Local q-linear convergence of Broyden's method** (after Kelley, Theorem 7.2.3). Let `E` be
complete, `f x⋆ = 0`, and let `f` have derivative `f' x` at every point of `B(x⋆, κ)`, `κ > 0`,
with `‖f' x - f' x⋆‖ ≤ γ ‖x - x⋆‖` there and `f' x⋆ = A` a continuous linear equivalence. For
every `r > 0` there are `δ, δ_B > 0` such that from `x₀ ∈ B(x⋆, δ)` and `‖B₀ - A‖ < δ_B` every
map `B_k` of the Broyden sequence is invertible, `‖x_{k+1} - x⋆‖ ≤ r ‖x_k - x⋆‖`, and
`x_k → x⋆`. -/
theorem broydenSeq_linear [CompleteSpace E] (A : E ≃L[𝕜] F) (hκ : 0 < κ)
    (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ‖f' x - f' xStar‖ ≤ γ * ‖x - xStar‖) (hzero : f xStar = 0)
    (hA : f' xStar = (A : E →L[𝕜] F)) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∃ δB > 0, ∀ (x₀ : E) (B₀ : E →L[𝕜] F), x₀ ∈ ball xStar δ →
      ‖B₀ - (A : E →L[𝕜] F)‖ < δB →
      (∀ k, (broydenSeq f x₀ B₀ k).2.IsInvertible ∧
        ‖(broydenSeq f x₀ B₀ (k + 1)).1 - xStar‖ ≤ r * ‖(broydenSeq f x₀ B₀ k).1 - xStar‖) ∧
      Tendsto (fun k ↦ (broydenSeq f x₀ B₀ k).1) atTop (𝓝 xStar) := by
  -- Work with the constant `g = max γ 0 ≥ 0` and the rate `ρ = min r 2⁻¹ ≤ r`.
  set g := max γ 0
  have hg : 0 ≤ g := le_max_right _ _
  set ρ := min r 2⁻¹
  have hρ : 0 < ρ := lt_min hr (by norm_num)
  have hρ2 : ρ ≤ 2⁻¹ := min_le_right _ _
  -- `m` bounds `‖A⁻¹‖`; `η = ρ / (4 m)` bounds `‖B_k - A‖`; `δ` is the radius for `x₀`.
  set m := ‖(A.symm : F →L[𝕜] E)‖ + 1
  have hm : 0 < m := by positivity
  set η := ρ / (4 * m)
  have hη : 0 < η := by positivity
  have hmη : m * η = ρ / 4 := by
    simp only [η]
    field_simp
  set δ := min κ (η / (4 * (g + 1)))
  have hδ : 0 < δ := lt_min hκ (by positivity)
  have hgδ : g * δ ≤ η / 4 :=
    calc g * δ ≤ (g + 1) * (η / (4 * (g + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hδ.le (by positivity)
      _ = η / 4 := by
        field_simp
  have hinv (B : E →L[𝕜] F) (hB : ‖B - f' xStar‖ ≤ η) : B.IsInvertible ∧ ‖B.inverse‖ ≤ 2 * m := by
    have hAm : ‖(A : E →L[𝕜] F).inverse‖ ≤ m := by simp [m, inverse_equiv]
    rw [hA] at hB
    have h1 : m * ‖B - A‖ ≤ ρ / 4 := hmη ▸ mul_le_mul_of_nonneg_left hB hm.le
    refine ⟨isInvertible_equiv.of_mul_norm_sub_lt hAm (by linarith),
      (isInvertible_equiv.norm_inverse_le_of_mul_norm_sub_lt hAm (by linarith)).trans ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hrate : 2 * m * (η + g / 2 * δ) ≤ ρ := by
    nlinarith [mul_le_mul_of_nonneg_left hgδ hm.le]
  refine ⟨δ, hδ, η / 2, by positivity, fun x₀ B₀ hx₀ hB₀ ↦ ?_⟩
  rw [mem_ball_iff_norm] at hx₀
  obtain ⟨hk, hlim⟩ := broydenSeq_linear_of_le hf hLip hzero (min_le_left _ _) hρ.le
    (by linarith) hinv hrate (c := 2 * g) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hρ2 hg, le_max_left γ 0]) hx₀
    (by rw [hA]; nlinarith [mul_le_mul_of_nonneg_left hx₀.le hg])
  exact ⟨fun k ↦ ⟨(hk k).1, (hk k).2.trans (by gcongr; exact min_le_left _ _)⟩, hlim⟩

end TauCeti
