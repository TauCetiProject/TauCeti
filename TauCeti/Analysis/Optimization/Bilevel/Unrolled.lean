/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
import Mathlib.Algebra.Ring.GeomSum

/-!
# Unrolled iterations of a parametrized map from a fixed point

Let `Φ : Λ × W → W` be a family of maps on a real normed space `W`, indexed by a hyperparameter
`l : Λ`, and let `E : Λ × W → ℝ` be an outer objective. Unrolled differentiation computes the
derivative in `l` of the `t`-th iterate of `Φ (l, ·)` from a fixed start `w₀`. This file shows
that when `w₀` is a fixed point of `Φ (l₀, ·)`, this derivative at `l₀` is the truncated
Neumann series `(∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ`, and that the derivative of
`l ↦ E (l, w_t l)` at `l₀` is the truncated Neumann hypergradient with `t` terms.

The derivative in the hyperparameter is `TauCeti.parameterFDeriv`, and the derivative in the
state is `spatialFDeriv`.

## Main definitions

* `TauCeti.unrolled`: the `t`-th iterate of `Φ (l, ·)` from `w₀`, as a function of `l`.
* `TauCeti.neumannHypergradient`: the truncated Neumann hypergradient
  `∂_l E + ∂_w E ∘ (∑_{i < k} (∂_w Φ)^i) ∘ ∂_l Φ` with `k` terms.

## Main statements

* `TauCeti.neumannHypergradient_zero`: with no terms, the truncated Neumann hypergradient is
  the derivative of `E` in the hyperparameter.
* `TauCeti.hasFDerivAt_unrolled`: from a fixed point `w₀` of `Φ (l₀, ·)`, the `t`-th iterate
  has derivative `(∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ` at `l₀`.
* `TauCeti.hasFDerivAt_comp_unrolled`: under the same hypotheses, `l ↦ E (l, w_t l)` has
  derivative `neumannHypergradient Φ E t w₀ l₀` at `l₀`.
* `TauCeti.hasFDerivAt_unrolled_of_isFixedPt`: the two statements together.

## References

* J. Lorraine, P. Vicol, D. Duvenaud, *Optimizing millions of hyperparameters by implicit
  differentiation*, arXiv:1911.02590v1, 2019, Theorem 2 (for unrolled gradient steps from an
  optimum).
-/

public section

noncomputable section

open ContinuousLinearMap

namespace TauCeti

section Unrolled

variable {Λ : Type*}

/-- The `t`-th iterate of `Φ (l, ·)` from `w₀`, as a function of the hyperparameter `l`. -/
def unrolled {W : Type*} (Φ : Λ × W → W) (w₀ : W) (t : ℕ) (l : Λ) : W :=
  (fun w ↦ Φ (l, w))^[t] w₀

/-- The zeroth iterate is the starting point. -/
@[simp]
theorem unrolled_zero {W : Type*} (Φ : Λ × W → W) (w₀ : W) (l : Λ) :
    unrolled Φ w₀ 0 l = w₀ :=
  (rfl)

/-- The next iterate applies `Φ (l, ·)` to the current one. -/
@[simp]
theorem unrolled_succ {W : Type*} (Φ : Λ × W → W) (w₀ : W) (t : ℕ) (l : Λ) :
    unrolled Φ w₀ (t + 1) l = Φ (l, unrolled Φ w₀ t l) :=
  Function.iterate_succ_apply' _ t w₀

/-- From a fixed point `w₀` of `Φ (l₀, ·)`, every iterate at `l₀` is `w₀`. -/
theorem unrolled_of_isFixedPt {W : Type*} {Φ : Λ × W → W} {l₀ : Λ} {w₀ : W}
    (hfix : Φ (l₀, w₀) = w₀) (t : ℕ) : unrolled Φ w₀ t l₀ = w₀ :=
  Function.iterate_fixed hfix t

/-- **Unrolling from a fixed point.** If `w₀` is a fixed point of `Φ (l₀, ·)` and `Φ` is
differentiable at `(l₀, w₀)`, then the `t`-th iterate from `w₀` has derivative
`(∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ` at `l₀`, all at `(l₀, w₀)`. -/
theorem hasFDerivAt_unrolled {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Λ]
    [NormedSpace 𝕜 Λ] {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {Φ : Λ × W → W} {l₀ : Λ} {w₀ : W} (hΦ : DifferentiableAt 𝕜 Φ (l₀, w₀))
    (hfix : Φ (l₀, w₀) = w₀) (t : ℕ) :
    HasFDerivAt (unrolled Φ w₀ t)
      ((∑ j ∈ Finset.range t, spatialFDeriv (𝕜 := 𝕜) Φ w₀ l₀ ^ j) ∘L
        parameterFDeriv (𝕜 := 𝕜) Φ w₀ l₀) l₀ := by
  induction t with
  | zero =>
    rw [funext (unrolled_zero Φ w₀)]
    simpa using hasFDerivAt_const w₀ l₀
  | succ t ih =>
    have hΦt : DifferentiableAt 𝕜 Φ (l₀, unrolled Φ w₀ t l₀) := by
      rwa [unrolled_of_isFixedPt hfix]
    have h := hΦt.hasFDerivAt_comp_graph ih
    rw [unrolled_of_isFixedPt hfix] at h
    rw [funext (unrolled_succ Φ w₀ t)]
    refine h.congr_fderiv ?_
    rw [geom_sum_succ]
    ext v
    simp [add_comm]

end Unrolled

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The truncated Neumann hypergradient with `k` terms at `(l, w)`:
`∂_l E + ∂_w E ∘ (∑_{i < k} (∂_w Φ)^i) ∘ ∂_l Φ`, all at `(l, w)`. -/
def neumannHypergradient {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Λ × W → W) (E : Λ × W → ℝ) (k : ℕ) (w : W) (l : Λ) : StrongDual ℝ Λ :=
  parameterFDeriv (𝕜 := ℝ) E w l + spatialFDeriv (𝕜 := ℝ) E w l ∘L
    ((∑ i ∈ Finset.range k, spatialFDeriv (𝕜 := ℝ) Φ w l ^ i) ∘L
      parameterFDeriv (𝕜 := ℝ) Φ w l)

/-- The truncated Neumann hypergradient, unfolded. -/
theorem neumannHypergradient_def {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Λ × W → W) (E : Λ × W → ℝ) (k : ℕ) (w : W) (l : Λ) :
    neumannHypergradient Φ E k w l =
      parameterFDeriv (𝕜 := ℝ) E w l + spatialFDeriv (𝕜 := ℝ) E w l ∘L
        ((∑ i ∈ Finset.range k, spatialFDeriv (𝕜 := ℝ) Φ w l ^ i) ∘L
          parameterFDeriv (𝕜 := ℝ) Φ w l) :=
  (rfl)

/-- With no terms, the truncated Neumann hypergradient is the derivative of `E` in the
hyperparameter. -/
@[simp]
theorem neumannHypergradient_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Λ × W → W) (E : Λ × W → ℝ) (w : W) (l : Λ) :
    neumannHypergradient Φ E 0 w l = parameterFDeriv (𝕜 := ℝ) E w l := by
  simp [neumannHypergradient_def]

/-- **The hypergradient of unrolling from a fixed point.** If `w₀` is a fixed point of
`Φ (l₀, ·)` and `Φ`, `E` are differentiable at `(l₀, w₀)`, then `l ↦ E (l, w_t l)`, with `w_t`
the `t`-th iterate from `w₀`, has derivative `neumannHypergradient Φ E t w₀ l₀` at `l₀`. -/
theorem hasFDerivAt_comp_unrolled {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Φ : Λ × W → W} {E : Λ × W → ℝ} {l₀ : Λ} {w₀ : W} (hΦ : DifferentiableAt ℝ Φ (l₀, w₀))
    (hfix : Φ (l₀, w₀) = w₀) (hE : DifferentiableAt ℝ E (l₀, w₀)) (t : ℕ) :
    HasFDerivAt (fun x ↦ E (x, unrolled Φ w₀ t x)) (neumannHypergradient Φ E t w₀ l₀) l₀ := by
  have hEt : DifferentiableAt ℝ E (l₀, unrolled Φ w₀ t l₀) := by
    rwa [unrolled_of_isFixedPt hfix]
  have h := hEt.hasFDerivAt_comp_graph (hasFDerivAt_unrolled hΦ hfix t)
  rwa [unrolled_of_isFixedPt hfix, ← neumannHypergradient_def] at h

/-- **Unrolling from a fixed point is the truncated Neumann series** (Lorraine, Vicol and
Duvenaud 2019, Theorem 2, for unrolled gradient steps from an optimum). If `w₀` is a fixed point
of `Φ (l₀, ·)` and `Φ`, `E` are differentiable at `(l₀, w₀)`, then the `t`-th iterate from `w₀`
has derivative `(∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ` at `l₀`, and `l ↦ E (l, unrolled Φ w₀ t l)` has
derivative `neumannHypergradient Φ E t w₀ l₀`. -/
theorem hasFDerivAt_unrolled_of_isFixedPt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Φ : Λ × W → W} {E : Λ × W → ℝ} {l₀ : Λ} {w₀ : W} (hΦ : DifferentiableAt ℝ Φ (l₀, w₀))
    (hfix : Φ (l₀, w₀) = w₀) (hE : DifferentiableAt ℝ E (l₀, w₀)) (t : ℕ) :
    HasFDerivAt (unrolled Φ w₀ t)
        ((∑ j ∈ Finset.range t, spatialFDeriv (𝕜 := ℝ) Φ w₀ l₀ ^ j) ∘L
          parameterFDeriv (𝕜 := ℝ) Φ w₀ l₀) l₀ ∧
      HasFDerivAt (fun x ↦ E (x, unrolled Φ w₀ t x)) (neumannHypergradient Φ E t w₀ l₀) l₀ :=
  ⟨hasFDerivAt_unrolled hΦ hfix t, hasFDerivAt_comp_unrolled hΦ hfix hE t⟩

end TauCeti
