/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# The gradient step of a parametrized family as a fixed-point map

Let `g : P × W → ℝ` be a family of objectives on a real Hilbert space `W`, indexed by a parameter
in a real normed space `P`, and let `ξ` be a step size. One step of gradient descent on each
slice gives the family
`Φ (l, v) = gradientStep (fun y ↦ g (l, y)) ξ v = v - ξ • ∇ (fun y ↦ g (l, y)) v`
of maps `W → W`. A local minimizer of the slice `g (l, ·)` is a fixed point of `Φ (l, ·)`. So
when every `Φ (l, ·)` is a contraction, `TauCeti.fixedPointMap` of `Φ` is the map of local
minimizers. The inner solution of a bilevel problem whose inner objective is `g` is then the fixed
point of one training step, and the fixed-point hypergradient of
`TauCeti.hasFDerivAt_comp_fixedPointMap` applies to it.

The partial derivatives of `Φ` are explicit where `g` is `C²`. The weight derivative is
`1 - ξ • H` with `H` the Hessian operator of the slice. The parameter derivative is `-ξ` times the
parameter derivative of the gradient `l ↦ ∇ (fun y ↦ g (l, y)) v`, which is the mixed second
derivative of `g` read in `W` through the Riesz isomorphism.

## Main results

* `TauCeti.contDiffAt_gradientStep_slice`: `Φ` is `Cⁿ` where `g` is `C^{n+1}`.
* `TauCeti.hasFDerivAt_gradientStep_slice`: where `g` is `C²`, the derivative of `Φ` is
  `snd - ξ • D`, with `D` the derivative of the parametrized gradient field.
* `TauCeti.spatialFDeriv_gradientStep_slice`: the weight derivative of `Φ` is
  `1 - ξ • hessianOperator (fun y ↦ g (l, y)) v`.
* `TauCeti.fderiv_gradientStep_slice_comp_inl`: the parameter derivative of `Φ` is
  `-(ξ • fderiv ℝ (fun l' ↦ ∇ (fun y ↦ g (l', y)) v) l)`.
* `TauCeti.fixedPointMap_gradientStep_slice_eq_of_isLocalMin`: for contracting steps, the fixed
  point of `Φ (l, ·)` is any local minimizer of the slice `g (l, ·)`.
* `TauCeti.hasFDerivAt_comp_of_isLocalMin_of_contractingWith_gradientStep`: the outer objective
  along local minimizers of the slices has the fixed-point hypergradient of `Φ` as its
  derivative.

## References

* H. Liu, K. Simonyan and Y. Yang, *DARTS: Differentiable Architecture Search*, ICLR 2019, §2.3:
  the one-step approximation of the inner solution by a gradient step.
* R. Grazzi, L. Franceschi, M. Pontil and S. Salzo,
  [On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218),
  ICML 2020, §2 and Appendix B: the inner solution as the fixed point of a gradient step.
-/

public section

open ContinuousLinearMap
open scoped NNReal Gradient Topology

namespace TauCeti

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {g : P × W → ℝ} {ξ : ℝ}

/-- The gradient field `p ↦ ∇ (fun y ↦ g (p.1, y)) p.2` of the slices is `Cᵐ` where `g` is
`Cⁿ` with `m + 1 ≤ n`. -/
private theorem contDiffAt_gradient_slice {m n : WithTop ℕ∞} {z : P × W}
    (hg : ContDiffAt ℝ n g z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun p : P × W ↦ ∇ (fun y ↦ g (p.1, y)) p.2) z := by
  refine ContDiffAt.gradient (f := fun p y ↦ g (p.1, y)) (g := Prod.snd) ?_ contDiffAt_snd hmn
  have h : ContDiffAt ℝ n (fun q : (P × W) × W ↦ (q.1.1, q.2)) (z, z.2) := by fun_prop
  exact hg.comp (z, z.2) h

/-- The gradient step of the slices of a `C^{n+1}` family is `Cⁿ`. -/
theorem contDiffAt_gradientStep_slice {n : WithTop ℕ∞} {z : P × W}
    (hg : ContDiffAt ℝ (n + 1) g z) :
    ContDiffAt ℝ n (fun p : P × W ↦ gradientStep (fun y ↦ g (p.1, y)) ξ p.2) z := by
  simp only [gradientStep_def]
  exact contDiffAt_snd.sub (contDiffAt_const.smul (contDiffAt_gradient_slice hg le_rfl))

/-- Where the family `g` is `C²`, the gradient step of its slices,
`(l, v) ↦ v - ξ • ∇ (fun y ↦ g (l, y)) v`, has derivative `snd - ξ • D`, where `D` is the
derivative of the gradient field `p ↦ ∇ (fun y ↦ g (p.1, y)) p.2`. -/
theorem hasFDerivAt_gradientStep_slice {z : P × W} (hg : ContDiffAt ℝ 2 g z) :
    HasFDerivAt (fun p : P × W ↦ gradientStep (fun y ↦ g (p.1, y)) ξ p.2)
      (snd ℝ P W - ξ • fderiv ℝ (fun p : P × W ↦ ∇ (fun y ↦ g (p.1, y)) p.2) z) z := by
  have hd := (contDiffAt_gradient_slice (m := 1) hg le_rfl).differentiableAt one_ne_zero
  simp only [gradientStep_def]
  exact (hasFDerivAt_snd).sub (hd.hasFDerivAt.const_smul ξ)

/-- Where the family `g` is `C²`, the weight derivative of the gradient step of its slices is
`1 - ξ • H`, with `H` the Hessian operator of the slice `g (l, ·)` at `v`. -/
theorem spatialFDeriv_gradientStep_slice {l : P} {v : W} (hg : ContDiffAt ℝ 2 g (l, v)) :
    spatialFDeriv (𝕜 := ℝ) (fun p : P × W ↦ gradientStep (fun y ↦ g (p.1, y)) ξ p.2) v l =
      1 - ξ • hessianOperator (fun y ↦ g (l, y)) v := by
  rw [← fderiv_timeSlice (hasFDerivAt_gradientStep_slice hg).differentiableAt]
  have hs : ContDiffAt ℝ 2 (fun y ↦ g (l, y)) v := hg.comp v (by fun_prop)
  simp only [gradientStep_def]
  have h : HasFDerivAt (fun y ↦ y - ξ • ∇ (fun y ↦ g (l, y)) y)
      (.id ℝ W - ξ • hessianOperator (fun y ↦ g (l, y)) v) v :=
    (hasFDerivAt_id v).sub (hs.hasFDerivAt_gradient.const_smul ξ)
  rw [h.fderiv, one_def]

/-- Where the family `g` is `C²`, the parameter derivative of the gradient step of its slices is
`-ξ` times the parameter derivative of the gradient `l' ↦ ∇ (fun y ↦ g (l', y)) v`. -/
theorem fderiv_gradientStep_slice_comp_inl {l : P} {v : W} (hg : ContDiffAt ℝ 2 g (l, v)) :
    fderiv ℝ (fun p : P × W ↦ gradientStep (fun y ↦ g (p.1, y)) ξ p.2) (l, v) ∘L .inl ℝ P W =
      -(ξ • fderiv ℝ (fun l' ↦ ∇ (fun y ↦ g (l', y)) v) l) := by
  rw [← fderiv_slice_left (hasFDerivAt_gradientStep_slice hg).differentiableAt]
  have hd : DifferentiableAt ℝ (fun l' ↦ ∇ (fun y ↦ g (l', y)) v) l :=
    (ContDiffAt.gradient (m := 1) (f := fun l' y ↦ g (l', y)) (g := fun _ ↦ v) hg
      contDiffAt_const le_rfl).differentiableAt one_ne_zero
  simp only [gradientStep_def]
  rw [((hd.hasFDerivAt.fun_const_smul ξ).const_sub v).fderiv]

variable {q : ℝ≥0} (hc : ∀ l, ContractingWith q fun v ↦ gradientStep (fun y ↦ g (l, y)) ξ v)
include hc

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If every gradient step `gradientStep (fun y ↦ g (l, y)) ξ` is a contraction, the fixed point
of the gradient step family at `l` is any local minimizer of the slice `g (l, ·)`: a local
minimizer is a fixed point of the gradient step, and the fixed point of a contraction is
unique. -/
theorem fixedPointMap_gradientStep_slice_eq_of_isLocalMin {l : P} {x : W}
    (hx : IsLocalMin (fun y ↦ g (l, y)) x) :
    fixedPointMap (fun p : P × W ↦ gradientStep (fun y ↦ g (p.1, y)) ξ p.2) hc l = x :=
  ((eq_fixedPointMap_iff _ hc).2 (hx.gradientStep_eq ξ)).symm

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {E : P × W → Y}

/-- **The hypergradient along local minimizers, as a fixed-point hypergradient.** Let every
gradient step `gradientStep (fun y ↦ g (l', y)) ξ` be a contraction, let `w l'` be a local
minimizer of `g (l', ·)` for every `l'` near `l`, and let `g` be `C²` and `E` differentiable at
`(l, w l)`. With `Φ (l', v) = gradientStep (fun y ↦ g (l', y)) ξ v`, the outer objective
`l' ↦ E (l', w l')` has derivative `∂₁E + ∂₂E ∘ (1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ` at `l`, all partial
derivatives at `(l, w l)`. -/
theorem hasFDerivAt_comp_of_isLocalMin_of_contractingWith_gradientStep {w : P → W} {l : P}
    (hw : ∀ᶠ l' in 𝓝 l, IsLocalMin (fun y ↦ g (l', y)) (w l')) (hg : ContDiffAt ℝ 2 g (l, w l))
    (hE : DifferentiableAt ℝ E (l, w l)) :
    HasFDerivAt (fun l' ↦ E (l', w l'))
      (fderiv ℝ E (l, w l) ∘L .inl ℝ P W +
        spatialFDeriv (𝕜 := ℝ) E (w l) l ∘L
          ((1 - spatialFDeriv (𝕜 := ℝ)
              (fun p : P × W ↦ gradientStep (fun y ↦ g (p.1, y)) ξ p.2) (w l) l).inverse ∘L
            (fderiv ℝ (fun p : P × W ↦ gradientStep (fun y ↦ g (p.1, y)) ξ p.2) (l, w l) ∘L
              .inl ℝ P W))) l := by
  have hfix : ∀ᶠ l' in 𝓝 l, fixedPointMap
      (fun p : P × W ↦ gradientStep (fun y ↦ g (p.1, y)) ξ p.2) hc l' = w l' :=
    hw.mono fun _ h ↦ fixedPointMap_gradientStep_slice_eq_of_isLocalMin hc h
  have hΦ := (hasFDerivAt_gradientStep_slice (ξ := ξ) hg).differentiableAt
  rw [← hfix.self_of_nhds] at hΦ hE ⊢
  exact (hasFDerivAt_comp_fixedPointMap hc hΦ hE).congr_of_eventuallyEq
    (hfix.mono fun _ h ↦ by simp only [h])

end TauCeti
