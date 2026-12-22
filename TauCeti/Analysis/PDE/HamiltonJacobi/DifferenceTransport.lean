/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# The transport equation for the difference of two Hamilton–Jacobi solutions

Let `u` and `v` solve `∂ₜu + H(∇ₓu) = 0` at a point `(t, x)` where both are differentiable,
with `H` of class `C¹`. Subtracting the two equations and writing
`H p - H q = b (p - q)` with the averaged derivative `b = ∫₀¹ DH(q + r (p - q)) dr`, the
`TauCeti.hadamardFactor` of `H` from `q = ∇ₓv` to `p = ∇ₓu`, shows that `w = u - v` solves the
linear transport equation `∂ₜw + b(∇ₓw) = 0` there. So does `φ ∘ w` for every function `φ`
differentiable at `w(t, x)`, by the chain rule. On an open set `Ω ⊆ ℝ × E`, for
finite-dimensional `E` and an additive Haar (Lebesgue) measure `μ` on `ℝ × E`, Rademacher's theorem
(`LipschitzOnWith.ae_differentiableWithinAt_of_mem` together with `Ω ∈ 𝓝 p`) supplies the almost
everywhere differentiability hypotheses of `ContDiff.ae_deriv_comp_sub_add_hadamardFactor_eq_zero`
for Lipschitz solutions.

These are steps 1 and 2 of Evans's proof of the uniqueness of semiconcave weak solutions
(Evans, §3.3.3(b), Theorem 7, equations (39) and (40)). The comparison argument applies them with
`φ = 1 - ψ` for a smooth Lipschitz cutoff `ψ : ℝ → ℝ` taking values in `[0, 1]` and equal to `1`
near `0`, as provided by `TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith` in
`TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff`.

## Main statements

* `DifferentiableAt.deriv_comp_add_apply_gradient_comp_eq_zero`: a differentiable function of a
  solution of a linear transport equation solves it.
* `ContDiff.deriv_sub_add_hadamardFactor_eq_zero`: the difference of two solutions of the
  Hamilton–Jacobi equation solves the transport equation with the averaged drift.
* `ContDiff.ae_deriv_comp_sub_add_hadamardFactor_eq_zero`: the almost everywhere version for
  almost everywhere differentiable solutions and every differentiable `φ`.

## Provenance

Adapted from `HamiltonJacobi.Weak.transport_sub_eq_zero`, `transport_comp_eq_zero` and
`ae_transport_comp_sub_eq_zero` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit
`3109340`, `PDE/Hyperbolic/HamiltonJacobi/Weak/Transport.lean`, Apache-2.0. Here the functions are
families `u : ℝ → E → ℝ` with the partial derivative `deriv` in time, as `TauCeti.hopfLax` is; the
drift is Tau Ceti's `TauCeti.hadamardFactor` rather than a new averaged derivative; and the almost
everywhere statement takes almost everywhere differentiability on an arbitrary set as its
hypothesis, instead of Lipschitz bounds.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), proof of Theorem 7, steps 1 and 2.
-/

public section

noncomputable section

open Set Function MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The chain rule for a linear transport equation.** If `w` solves `∂ₜw + ℓ(∇ₓw) = 0` at a
point `(t, x)` where its time and space slices are differentiable, for a continuous linear
functional `ℓ`, then so does `φ ∘ w` for every `φ` differentiable at `w t x`. -/
theorem _root_.DifferentiableAt.deriv_comp_add_apply_gradient_comp_eq_zero {w : ℝ → E → ℝ}
    {t : ℝ} {x : E} (hwt : DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hwx : DifferentiableAt ℝ (w t) x) {ℓ : E →L[ℝ] ℝ}
    (heq : deriv (fun s ↦ w s x) t + ℓ (gradient (w t) x) = 0) {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (w t x)) :
    deriv (fun s ↦ φ (w s x)) t + ℓ (gradient (fun y ↦ φ (w t y)) x) = 0 := by
  have ht := (hφ.hasDerivAt.comp t hwt.hasDerivAt).deriv
  have hx := (hφ.hasDerivAt.comp_hasGradientAt hwx.hasGradientAt).gradient
  rw [comp_def] at ht hx
  rw [ht, hx, map_smul, smul_eq_mul, ← mul_add, heq, mul_zero]

/-- **The difference of two Hamilton–Jacobi solutions solves a transport equation.** Let `H` be
`C¹`. If the time and space slices of `u` and `v` are differentiable at `(t, x)` and both solve
`∂ₜu + H(∇ₓu) = 0` there, then `w = u - v` solves `∂ₜw + b(∇ₓw) = 0` at `(t, x)`, where `b` is
the derivative of `H` averaged along the segment from `∇ₓv` to `∇ₓu`. -/
theorem _root_.ContDiff.deriv_sub_add_hadamardFactor_eq_zero {H : E → ℝ} (hH : ContDiff ℝ 1 H)
    {u v : ℝ → E → ℝ} {t : ℝ} {x : E} (hut : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hux : DifferentiableAt ℝ (u t) x) (hvt : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hvx : DifferentiableAt ℝ (v t) x)
    (hu_eq : deriv (fun s ↦ u s x) t + H (gradient (u t) x) = 0)
    (hv_eq : deriv (fun s ↦ v s x) t + H (gradient (v t) x) = 0) :
    deriv (fun s ↦ u s x - v s x) t +
      hadamardFactor H (gradient (v t) x) (gradient (u t) x)
        (gradient (fun y ↦ u t y - v t y) x) = 0 := by
  have ht : deriv (fun s ↦ u s x - v s x) t =
      deriv (fun s ↦ u s x) t - deriv (fun s ↦ v s x) t :=
    (hut.hasDerivAt.sub hvt.hasDerivAt).deriv
  have hx : gradient (fun y ↦ u t y - v t y) x = gradient (u t) x - gradient (v t) x :=
    gradient_sub hux hvx
  rw [ht, hx, ← hH.sub_eq_hadamardFactor_apply]
  linarith

/-- **The transport equation for cutoffs of the difference, almost everywhere.** Let `H` be `C¹`
and let `u`, `v` be differentiable and solve `∂ₜu + H(∇ₓu) = 0` almost everywhere on a set
`Ω ⊆ ℝ × E`, as Lipschitz solutions are on an open `Ω` with `E` finite-dimensional and `μ` an
additive Haar measure on `ℝ × E`, by Rademacher's theorem
(`LipschitzOnWith.ae_differentiableWithinAt_of_mem` together with `Ω ∈ 𝓝 p`). For every
differentiable `φ`, the function `w = φ ∘ (u - v)` solves `∂ₜw + b(∇ₓw) = 0` almost everywhere on
`Ω`, where `b` is the derivative of `H` averaged along the segment from `∇ₓv` to `∇ₓu`. -/
theorem _root_.ContDiff.ae_deriv_comp_sub_add_hadamardFactor_eq_zero [MeasurableSpace E]
    {μ : Measure (ℝ × E)} {H : E → ℝ} (hH : ContDiff ℝ 1 H) {u v : ℝ → E → ℝ} {Ω : Set (ℝ × E)}
    (hu : ∀ᵐ p ∂μ, p ∈ Ω → DifferentiableAt ℝ (uncurry u) p)
    (hv : ∀ᵐ p ∂μ, p ∈ Ω → DifferentiableAt ℝ (uncurry v) p)
    (hu_eq : ∀ᵐ p ∂μ, p ∈ Ω → deriv (fun s ↦ u s p.2) p.1 + H (gradient (u p.1) p.2) = 0)
    (hv_eq : ∀ᵐ p ∂μ, p ∈ Ω → deriv (fun s ↦ v s p.2) p.1 + H (gradient (v p.1) p.2) = 0)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    ∀ᵐ p ∂μ, p ∈ Ω → deriv (fun s ↦ φ (u s p.2 - v s p.2)) p.1 +
      hadamardFactor H (gradient (v p.1) p.2) (gradient (u p.1) p.2)
        (gradient (fun y ↦ φ (u p.1 y - v p.1 y)) p.2) = 0 := by
  filter_upwards [hu, hv, hu_eq, hv_eq] with p hdu hdv hpu hpv hp
  obtain ⟨t, x⟩ := p
  have hd := (hdu hp).sub (hdv hp)
  exact hd.hasFDerivAt_slice_fst.differentiableAt.deriv_comp_add_apply_gradient_comp_eq_zero
    (w := fun s y ↦ u s y - v s y) hd.hasFDerivAt_slice_snd.differentiableAt
    (hH.deriv_sub_add_hadamardFactor_eq_zero (hdu hp).hasFDerivAt_slice_fst.differentiableAt
      (hdu hp).hasFDerivAt_slice_snd.differentiableAt
      (hdv hp).hasFDerivAt_slice_fst.differentiableAt
      (hdv hp).hasFDerivAt_slice_snd.differentiableAt (hpu hp) (hpv hp)) (hφ _)

end TauCeti
