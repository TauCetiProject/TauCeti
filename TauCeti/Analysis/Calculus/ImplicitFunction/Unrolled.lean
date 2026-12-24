/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Differentiating unrolled iterates started at a fixed point

For a family of self-maps `Φ (l, ·)` of `X` indexed by a parameter `l : P`, the unrolled iterate
`TauCeti.unrolled Φ w₀ n l` applies `Φ (l, ·)` `n` times to the initial point `w₀`. Differentiating
it in `l` is iterative (or unrolled) differentiation. In the uniformly contracting setting of
`TauCeti.fixedPointMap` (each `Φ (l, ·)` a contraction of a complete space `X`), it is used to
approximate the derivative of the fixed point, given exactly by
`TauCeti.hasFDerivAt_fixedPointMap`, by derivatives of finitely many iterates.

When `w₀` is a fixed point of `Φ (l₀, ·)` and `Φ` is differentiable at `(l₀, w₀)`, every iterate
takes the value `w₀` at `l₀`, so the chain rule only evaluates `Φ` at `(l₀, w₀)`. The derivative
of the `n`-th iterate at `l₀` is then the truncated Neumann series `(∑_{j < n} (∂₂Φ)^j) ∘ ∂₁Φ`,
with the partial derivatives at `(l₀, w₀)`. These finite identities need no completeness or
contraction. Only when the Neumann series converges, for instance when `X` is complete and
`‖∂₂Φ‖ < 1`, are they the first `n` terms of `(1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ = ∑_j (∂₂Φ)^j ∘ ∂₁Φ`.
If the outer objective `E` is also differentiable at `(l₀, w₀)`, then
`l ↦ E (l, unrolled Φ w₀ n l)` has as derivative at `l₀` the truncated Neumann hypergradient
`TauCeti.neumannHypergradient 𝕜 Φ E n w₀ l₀ = ∂₁E + ∂₂E ∘ (∑_{j < n} (∂₂Φ)^j) ∘ ∂₁Φ`.
When `Φ` is a gradient step of a training loss and `w₀` one of its minimizers, `n = 0` and
`n = 1` give the first-order and the one-step architecture gradients of differentiable
architecture search.

## Main definitions

* `TauCeti.unrolled`: the `n`-th iterate of `Φ (l, ·)` from `w₀`, as a function of `l`.
* `TauCeti.neumannHypergradient`: the hypergradient with the inverse of `1 - ∂₂Φ` replaced by its
  Neumann series truncated after `k` terms, all partial derivatives at one point.

## Main results

* `Function.IsFixedPt.hasFDerivAt_unrolled`: from a fixed point, the derivative of the `n`-th
  iterate is the Neumann series truncated after `n` terms, applied to `∂₁Φ`.
* `Function.IsFixedPt.hasFDerivAt_comp_unrolled`: from a fixed point, the derivative of the
  outer objective along the `n`-th iterate is the truncated Neumann hypergradient.

## References

* J. Lorraine, P. Vicol, D. Duvenaud, *Optimizing millions of hyperparameters by implicit
  differentiation*, arXiv:1911.02590, Theorem 2, display (7) and its appendix version, for
  unrolled gradient steps started at an optimum. The main-text display sums over `j < i` for
  the `(i + 1)`-st iterate, one term short; the appendix has the range `j ≤ i`, as here.
* H. Liu, K. Simonyan, Y. Yang, *DARTS: Differentiable architecture search*, arXiv:1806.09055,
  §2.3, displays (5)–(7), for the first-order and one-step approximations.
-/

public section

open ContinuousLinearMap Finset

namespace TauCeti

section Unrolled

variable {P X : Type*} (Φ : P × X → X) (w₀ : X)

/-- The `n`-th iterate of the map `Φ (l, ·)` started at `w₀`, as a function of the parameter
`l`. -/
def unrolled (n : ℕ) (l : P) : X :=
  (fun x ↦ Φ (l, x))^[n] w₀

theorem unrolled_def (n : ℕ) (l : P) : unrolled Φ w₀ n l = (fun x ↦ Φ (l, x))^[n] w₀ :=
  (rfl)

@[simp]
theorem unrolled_zero (l : P) : unrolled Φ w₀ 0 l = w₀ :=
  (rfl)

@[simp]
theorem unrolled_succ (n : ℕ) (l : P) : unrolled Φ w₀ (n + 1) l = Φ (l, unrolled Φ w₀ n l) :=
  Function.iterate_succ_apply' _ _ _

end Unrolled


variable (𝕜 : Type*) {P X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The **truncated Neumann hypergradient** with `k` terms at `(l, v)`: the derivative
`∂₁E + ∂₂E ∘ (1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ` of the outer objective along a fixed point, with
`(1 - ∂₂Φ)⁻¹` replaced by `∑_{i < k} (∂₂Φ)^i`. All partial derivatives are taken at `(l, v)`,
and are the junk value `0` where the map is not differentiable there. -/
noncomputable def neumannHypergradient (Φ : P × X → X) (E : P × X → Y) (k : ℕ) (v : X) (l : P) :
    P →L[𝕜] Y :=
  fderiv 𝕜 E (l, v) ∘L .inl 𝕜 P X +
    spatialFDeriv (𝕜 := 𝕜) E v l ∘L
      ((∑ i ∈ range k, spatialFDeriv (𝕜 := 𝕜) Φ v l ^ i) ∘L (fderiv 𝕜 Φ (l, v) ∘L .inl 𝕜 P X))

variable {𝕜} {Φ : P × X → X} {E : P × X → Y}

theorem neumannHypergradient_def (k : ℕ) (v : X) (l : P) :
    neumannHypergradient 𝕜 Φ E k v l =
      fderiv 𝕜 E (l, v) ∘L .inl 𝕜 P X +
        spatialFDeriv (𝕜 := 𝕜) E v l ∘L
          ((∑ i ∈ range k, spatialFDeriv (𝕜 := 𝕜) Φ v l ^ i) ∘L
            (fderiv 𝕜 Φ (l, v) ∘L .inl 𝕜 P X)) :=
  (rfl)

/-- With no Neumann terms, the hypergradient is the parameter derivative of the outer objective
at the frozen point: the first-order approximation. -/
@[simp]
theorem neumannHypergradient_zero (v : X) (l : P) :
    neumannHypergradient 𝕜 Φ E 0 v l = fderiv 𝕜 E (l, v) ∘L .inl 𝕜 P X := by
  simp [neumannHypergradient_def]

/-- With one Neumann term, the hypergradient is `∂₁E + ∂₂E ∘ ∂₁Φ`: the one-step
approximation. -/
@[simp]
theorem neumannHypergradient_one (v : X) (l : P) :
    neumannHypergradient 𝕜 Φ E 1 v l =
      fderiv 𝕜 E (l, v) ∘L .inl 𝕜 P X +
        spatialFDeriv (𝕜 := 𝕜) E v l ∘L (fderiv 𝕜 Φ (l, v) ∘L .inl 𝕜 P X) := by
  simp [neumannHypergradient_def, one_def]

end TauCeti

namespace Function.IsFixedPt

open TauCeti

section Unrolled

variable {P X : Type*} {Φ : P × X → X} {w₀ : X}

/-- Iterates started at a fixed point of `Φ (l, ·)` stay there. -/
theorem unrolled_eq {l : P} (h : IsFixedPt (fun x ↦ Φ (l, x)) w₀) (n : ℕ) :
    unrolled Φ w₀ n l = w₀ :=
  iterate_fixed h.eq n

end Unrolled

variable {𝕜 P X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {Φ : P × X → X} {E : P × X → Y} {l₀ : P} {w₀ : X}

/-- **Unrolled differentiation from a fixed point.** If `w₀` is a fixed point of `Φ (l₀, ·)` and
`Φ` is differentiable at `(l₀, w₀)`, then the `n`-th iterate of `Φ (l, ·)` from `w₀` has derivative
`(∑_{j < n} (∂₂Φ)^j) ∘ ∂₁Φ` at `l₀`, with the partial derivatives at `(l₀, w₀)`. -/
theorem hasFDerivAt_unrolled (hw₀ : IsFixedPt (fun x ↦ Φ (l₀, x)) w₀)
    (hΦ : DifferentiableAt 𝕜 Φ (l₀, w₀)) (n : ℕ) :
    HasFDerivAt (unrolled Φ w₀ n)
      ((∑ j ∈ range n, spatialFDeriv (𝕜 := 𝕜) Φ w₀ l₀ ^ j) ∘L
        (fderiv 𝕜 Φ (l₀, w₀) ∘L .inl 𝕜 P X)) l₀ := by
  induction n with
  | zero =>
    rw [show unrolled Φ w₀ 0 = fun _ ↦ w₀ from funext (unrolled_zero Φ w₀)]
    simpa using hasFDerivAt_const w₀ l₀
  | succ n ih =>
    rw [show unrolled Φ w₀ (n + 1) = fun l ↦ Φ (l, unrolled Φ w₀ n l) from
      funext (unrolled_succ Φ w₀ n)]
    -- Every iterate passes through `w₀` at `l₀`, so the chain rule uses `Φ` only at `(l₀, w₀)`.
    have hΦ' : HasFDerivAt Φ (fderiv 𝕜 Φ (l₀, w₀)) (l₀, unrolled Φ w₀ n l₀) := by
      rw [hw₀.unrolled_eq]
      exact hΦ.hasFDerivAt
    refine (HasFDerivAt.superposition (A := fun l x ↦ Φ (l, x)) hΦ' ih).congr_fderiv ?_
    rw [← spatialFDeriv_def, geom_sum_succ]
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, one_def, add_comm]

/-- **The hypergradient of unrolled differentiation from a fixed point.** If `w₀` is a fixed point
of `Φ (l₀, ·)` and `Φ` and `E` are differentiable at `(l₀, w₀)`, then the outer objective
`l ↦ E (l, unrolled Φ w₀ n l)` along the `n`-th iterate has derivative
`neumannHypergradient 𝕜 Φ E n w₀ l₀` at `l₀`. -/
theorem hasFDerivAt_comp_unrolled (hw₀ : IsFixedPt (fun x ↦ Φ (l₀, x)) w₀)
    (hΦ : DifferentiableAt 𝕜 Φ (l₀, w₀)) (hE : DifferentiableAt 𝕜 E (l₀, w₀)) (n : ℕ) :
    HasFDerivAt (fun l ↦ E (l, unrolled Φ w₀ n l)) (neumannHypergradient 𝕜 Φ E n w₀ l₀) l₀ := by
  have hE' : HasFDerivAt E (fderiv 𝕜 E (l₀, w₀)) (l₀, unrolled Φ w₀ n l₀) := by
    rw [hw₀.unrolled_eq]
    exact hE.hasFDerivAt
  rw [neumannHypergradient_def, spatialFDeriv_def E]
  exact HasFDerivAt.superposition (A := fun l x ↦ E (l, x)) hE'
    (hw₀.hasFDerivAt_unrolled hΦ n)

end Function.IsFixedPt
