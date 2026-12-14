/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Unrolled iterations of a parametrized map from a fixed point

Let `Φ : Λ × W → W` be a family of maps on a real normed space `W`, indexed by a hyperparameter
`l : Λ`, and let `E : Λ × W → ℝ` be an outer objective. Unrolled differentiation computes the
derivative in `l` of the `t`-th iterate of `Φ (l, ·)` from a fixed start `w₀`. This file shows
that when `w₀` is a fixed point of `Φ (l₀, ·)`, this derivative at `l₀` is the truncated
Neumann series `(∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ`, and that the derivative of
`l ↦ E (l, w_t l)` at `l₀` is the truncated Neumann hypergradient with `t` terms.

The derivative in the hyperparameter, `parameterFDeriv`, is the restriction of the Fréchet
derivative to the first factor of `Λ × W`, the counterpart of `spatialFDeriv`, which restricts
it to the second factor.

## Main definitions

* `TauCeti.parameterFDeriv`: the derivative of a map on `Λ × W` in the first variable.
* `TauCeti.unrolled`: the `t`-th iterate of `Φ (l, ·)` from `w₀`, as a function of `l`.
* `TauCeti.neumannHypergradient`: the truncated Neumann hypergradient
  `∂_l E + ∂_w E ∘ (∑_{i < k} (∂_w Φ)^i) ∘ ∂_l Φ` with `k` terms.

## Main statements

* `DifferentiableAt.hasFDerivAt_comp_graph`: the chain rule for `x ↦ Φ (x, u x)`, in terms of
  `parameterFDeriv` and `spatialFDeriv`.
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

end Unrolled

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The derivative of a map on `Λ × W` in the first variable at `(l, w)`: the restriction of its
Fréchet derivative to the first factor. It is `0` where the map is not differentiable. -/
def parameterFDeriv {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : Λ × W → F) (w : W) (l : Λ) : Λ →L[ℝ] F :=
  (fderiv ℝ Φ (l, w)).comp (ContinuousLinearMap.inl ℝ Λ W)

section ParameterFDeriv

variable {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative in the first variable applied to `h` is the derivative applied to `(h, 0)`. -/
@[simp]
theorem parameterFDeriv_apply (Φ : Λ × W → F) (w : W) (l h : Λ) :
    parameterFDeriv Φ w l h = fderiv ℝ Φ (l, w) (h, 0) :=
  (rfl)

/-- The derivative of a map on `Λ × W` in the direction `(h, k)` is the sum of its derivative
in the first variable applied to `h` and its derivative in the second variable applied to `k`. -/
theorem fderiv_apply_eq_parameterFDeriv_add_spatialFDeriv (Φ : Λ × W → F) (l : Λ) (w : W)
    (h : Λ) (k : W) :
    fderiv ℝ Φ (l, w) (h, k) = parameterFDeriv Φ w l h + spatialFDeriv (𝕜 := ℝ) Φ w l k := by
  rw [parameterFDeriv_apply, spatialFDeriv_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- **The chain rule along a graph.** If `Φ` is differentiable at `(l, u l)` and `u` has
derivative `u'` at `l`, then `x ↦ Φ (x, u x)` has derivative `∂_l Φ + ∂_w Φ ∘ u'` at `l`. -/
theorem _root_.DifferentiableAt.hasFDerivAt_comp_graph {Φ : Λ × W → F} {u : Λ → W}
    {u' : Λ →L[ℝ] W} {l : Λ} (hΦ : DifferentiableAt ℝ Φ (l, u l)) (hu : HasFDerivAt u u' l) :
    HasFDerivAt (fun x ↦ Φ (x, u x))
      (parameterFDeriv Φ (u l) l + spatialFDeriv (𝕜 := ℝ) Φ (u l) l ∘L u') l :=
  (hΦ.hasFDerivAt.comp_graph hu).congr_fderiv <| by
    ext h
    simp only [comp_apply, add_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderiv_apply_eq_parameterFDeriv_add_spatialFDeriv]

end ParameterFDeriv

/-- The truncated Neumann hypergradient with `k` terms at `(l, w)`:
`∂_l E + ∂_w E ∘ (∑_{i < k} (∂_w Φ)^i) ∘ ∂_l Φ`, all at `(l, w)`. -/
def neumannHypergradient {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Λ × W → W) (E : Λ × W → ℝ) (k : ℕ) (w : W) (l : Λ) : StrongDual ℝ Λ :=
  parameterFDeriv E w l + spatialFDeriv (𝕜 := ℝ) E w l ∘L
    ((∑ i ∈ Finset.range k, spatialFDeriv (𝕜 := ℝ) Φ w l ^ i) ∘L parameterFDeriv Φ w l)

/-- The truncated Neumann hypergradient, unfolded. -/
theorem neumannHypergradient_def {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Λ × W → W) (E : Λ × W → ℝ) (k : ℕ) (w : W) (l : Λ) :
    neumannHypergradient Φ E k w l = parameterFDeriv E w l + spatialFDeriv (𝕜 := ℝ) E w l ∘L
      ((∑ i ∈ Finset.range k, spatialFDeriv (𝕜 := ℝ) Φ w l ^ i) ∘L parameterFDeriv Φ w l) :=
  (rfl)

/-- **Unrolling from a fixed point.** If `w₀` is a fixed point of `Φ (l₀, ·)` and `Φ` is
differentiable at `(l₀, w₀)`, then the `t`-th iterate from `w₀` has derivative
`(∑_{j < t} (∂_w Φ)^j) ∘ ∂_l Φ` at `l₀`, all at `(l₀, w₀)`. -/
theorem hasFDerivAt_unrolled {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Φ : Λ × W → W} {l₀ : Λ} {w₀ : W} (hΦ : DifferentiableAt ℝ Φ (l₀, w₀))
    (hfix : Φ (l₀, w₀) = w₀) (t : ℕ) :
    HasFDerivAt (unrolled Φ w₀ t)
      ((∑ j ∈ Finset.range t, spatialFDeriv (𝕜 := ℝ) Φ w₀ l₀ ^ j) ∘L
        parameterFDeriv Φ w₀ l₀) l₀ := by
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_comp, funext (unrolled_zero Φ w₀)]
    exact hasFDerivAt_const w₀ l₀
  | succ t ih =>
    have hΦt : DifferentiableAt ℝ Φ (l₀, unrolled Φ w₀ t l₀) := by
      rwa [unrolled_of_isFixedPt hfix]
    have h := hΦt.hasFDerivAt_comp_graph ih
    rw [unrolled_of_isFixedPt hfix] at h
    rw [funext (unrolled_succ Φ w₀ t)]
    refine h.congr_fderiv ?_
    rw [geom_sum_succ, add_comp, mul_def, comp_assoc, one_def, id_comp, add_comm]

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
          parameterFDeriv Φ w₀ l₀) l₀ ∧
      HasFDerivAt (fun x ↦ E (x, unrolled Φ w₀ t x)) (neumannHypergradient Φ E t w₀ l₀) l₀ :=
  ⟨hasFDerivAt_unrolled hΦ hfix t, hasFDerivAt_comp_unrolled hΦ hfix hE t⟩

end TauCeti
