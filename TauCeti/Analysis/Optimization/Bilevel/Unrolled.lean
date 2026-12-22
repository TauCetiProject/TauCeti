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

Let `Φ : Λ × W → W` be a family of maps on a topological vector space `W` over a nontrivially
normed field `𝕜`, indexed by a hyperparameter `l : Λ`, and let `E : Λ × W → 𝕜` be an outer
objective.
Unrolled differentiation computes the derivative in `l` of the `t`-th iterate of `Φ (l, ·)` from a
fixed start `w₀`. This file shows that when `w₀` is a fixed point of `Φ (l₀, ·)`, this derivative
at `l₀` is the truncated Neumann series `(∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ`, and that the derivative
of `l ↦ E (l, w_t l)` at `l₀` is the truncated Neumann hypergradient with `t` terms.

The derivative in the hyperparameter is `TauCeti.parameterFDeriv`, and the derivative in the
state is `spatialFDeriv`.

## Main definitions

* `TauCeti.unrolled`: the `t`-th iterate of `Φ (l, ·)` from `w₀`, as a function of `l`.
* `TauCeti.neumannHypergradient`: the truncated Neumann hypergradient
  `∂_l E + ∂_w E ∘ (∑_{i < k} (∂_w Φ)^i) ∘ ∂_l Φ` with `k` terms.

## Main statements

* `TauCeti.neumannHypergradient_zero`: with no terms, the truncated Neumann hypergradient is
  the derivative of `E` in the hyperparameter.
* `TauCeti.neumannHypergradient_succ`: one more term adds `∂_w E ∘ (∂_w Φ)^k ∘ ∂_l Φ`.
* `TauCeti.hasFDerivAt_unrolled_of_isFixedPt`: from a fixed point `w₀` of `Φ (l₀, ·)`, the
  `t`-th iterate has derivative `(∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ` at `l₀`.
* `TauCeti.hasFDerivAt_comp_unrolled_of_isFixedPt`: under the same hypotheses, for a
  vector-valued `E`, `l ↦ E (l, w_t l)` has derivative
  `∂_l E + ∂_w E ∘ (∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ` at `l₀`.
* `TauCeti.hasFDerivAt_comp_unrolled_neumannHypergradient_of_isFixedPt`: for a scalar `E`, this
  derivative is `neumannHypergradient Φ E t w₀ l₀`.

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

/-- The `t`-th iterate of `Φ (l, ·)` from `w₀`, unfolded to `Function.iterate`. -/
theorem unrolled_def {W : Type*} (Φ : Λ × W → W) (w₀ : W) (t : ℕ) (l : Λ) :
    unrolled Φ w₀ t l = (fun w ↦ Φ (l, w))^[t] w₀ :=
  (rfl)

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
theorem hasFDerivAt_unrolled_of_isFixedPt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [ContinuousAdd Λ] [ContinuousSMul 𝕜 Λ]
    {W : Type*} [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W]
    [ContinuousSMul 𝕜 W] {Φ : Λ × W → W} {l₀ : Λ} {w₀ : W} (hΦ : DifferentiableAt 𝕜 Φ (l₀, w₀))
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

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {Λ : Type*} [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
  {W : Type*} [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W]

/-- The truncated Neumann hypergradient with `k` terms at `(l, w)`:
`∂_l E + ∂_w E ∘ (∑_{i < k} (∂_w Φ)^i) ∘ ∂_l Φ`, all at `(l, w)`. -/
def neumannHypergradient (Φ : Λ × W → W) (E : Λ × W → 𝕜) (k : ℕ) (w : W) (l : Λ) :
    StrongDual 𝕜 Λ :=
  parameterFDeriv (𝕜 := 𝕜) E w l + spatialFDeriv (𝕜 := 𝕜) E w l ∘L
    ((∑ i ∈ Finset.range k, spatialFDeriv (𝕜 := 𝕜) Φ w l ^ i) ∘L
      parameterFDeriv (𝕜 := 𝕜) Φ w l)

/-- The truncated Neumann hypergradient, unfolded. -/
theorem neumannHypergradient_def (Φ : Λ × W → W) (E : Λ × W → 𝕜) (k : ℕ) (w : W) (l : Λ) :
    neumannHypergradient Φ E k w l =
      parameterFDeriv (𝕜 := 𝕜) E w l + spatialFDeriv (𝕜 := 𝕜) E w l ∘L
        ((∑ i ∈ Finset.range k, spatialFDeriv (𝕜 := 𝕜) Φ w l ^ i) ∘L
          parameterFDeriv (𝕜 := 𝕜) Φ w l) :=
  (rfl)

/-- With no terms, the truncated Neumann hypergradient is the derivative of `E` in the
hyperparameter. -/
@[simp]
theorem neumannHypergradient_zero (Φ : Λ × W → W) (E : Λ × W → 𝕜) (w : W) (l : Λ) :
    neumannHypergradient Φ E 0 w l = parameterFDeriv (𝕜 := 𝕜) E w l := by
  simp [neumannHypergradient_def]

/-- The truncated Neumann hypergradient with `k + 1` terms adds the term
`∂_w E ∘ (∂_w Φ)^k ∘ ∂_l Φ` to the one with `k` terms. -/
theorem neumannHypergradient_succ (Φ : Λ × W → W) (E : Λ × W → 𝕜) (k : ℕ) (w : W) (l : Λ) :
    neumannHypergradient Φ E (k + 1) w l =
      neumannHypergradient Φ E k w l + spatialFDeriv (𝕜 := 𝕜) E w l ∘L
        ((spatialFDeriv (𝕜 := 𝕜) Φ w l ^ k) ∘L parameterFDeriv (𝕜 := 𝕜) Φ w l) := by
  rw [neumannHypergradient_def, neumannHypergradient_def, Finset.sum_range_succ, add_comp,
    comp_add, add_assoc]

variable [ContinuousAdd Λ] [ContinuousSMul 𝕜 Λ] [ContinuousSMul 𝕜 W]

/-- **The chain rule for unrolling from a fixed point.** If `w₀` is a fixed point of
`Φ (l₀, ·)` and `Φ`, `E` are differentiable at `(l₀, w₀)`, then `l ↦ E (l, w_t l)`, with `w_t`
the `t`-th iterate from `w₀`, has derivative `∂_l E + ∂_w E ∘ (∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ`
at `l₀`, all at `(l₀, w₀)`. -/
theorem hasFDerivAt_comp_unrolled_of_isFixedPt {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousSMul 𝕜 Y]
    {Φ : Λ × W → W} {E : Λ × W → Y} {l₀ : Λ} {w₀ : W} (hΦ : DifferentiableAt 𝕜 Φ (l₀, w₀))
    (hfix : Φ (l₀, w₀) = w₀) (hE : DifferentiableAt 𝕜 E (l₀, w₀)) (t : ℕ) :
    HasFDerivAt (fun x ↦ E (x, unrolled Φ w₀ t x))
      (parameterFDeriv (𝕜 := 𝕜) E w₀ l₀ + spatialFDeriv (𝕜 := 𝕜) E w₀ l₀ ∘L
        ((∑ j ∈ Finset.range t, spatialFDeriv (𝕜 := 𝕜) Φ w₀ l₀ ^ j) ∘L
          parameterFDeriv (𝕜 := 𝕜) Φ w₀ l₀)) l₀ := by
  have hEt : DifferentiableAt 𝕜 E (l₀, unrolled Φ w₀ t l₀) := by
    rwa [unrolled_of_isFixedPt hfix]
  have h := hEt.hasFDerivAt_comp_graph (hasFDerivAt_unrolled_of_isFixedPt hΦ hfix t)
  rwa [unrolled_of_isFixedPt hfix] at h

/-- **The hypergradient of unrolling from a fixed point.** If `w₀` is a fixed point of
`Φ (l₀, ·)` and `Φ`, `E` are differentiable at `(l₀, w₀)`, then `l ↦ E (l, w_t l)`, with `w_t`
the `t`-th iterate from `w₀`, has derivative `neumannHypergradient Φ E t w₀ l₀` at `l₀`. -/
theorem hasFDerivAt_comp_unrolled_neumannHypergradient_of_isFixedPt
    {Φ : Λ × W → W} {E : Λ × W → 𝕜} {l₀ : Λ} {w₀ : W} (hΦ : DifferentiableAt 𝕜 Φ (l₀, w₀))
    (hfix : Φ (l₀, w₀) = w₀) (hE : DifferentiableAt 𝕜 E (l₀, w₀)) (t : ℕ) :
    HasFDerivAt (fun x ↦ E (x, unrolled Φ w₀ t x)) (neumannHypergradient Φ E t w₀ l₀) l₀ := by
  rw [neumannHypergradient_def]
  exact hasFDerivAt_comp_unrolled_of_isFixedPt hΦ hfix hE t

end TauCeti
