/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The transport equation for the difference of two Hamilton–Jacobi solutions

Let `u` and `v` solve `∂ₜu + H(∇ₓu) = 0` at a point `(t, x)` where both are differentiable,
with `H` of class `C¹`. Subtracting the two equations and writing
`H p - H q = ⟨b, p - q⟩` with the averaged derivative `b = ∫₀¹ DH(q + r (p - q)) dr`, the
`TauCeti.hadamardFactor` of `H` from `q = ∇ₓv` to `p = ∇ₓu`, shows that `w = u - v` solves the
linear transport equation `∂ₜw + b(∇ₓw) = 0` there. So does `φ ∘ w` for every function `φ`
differentiable at `w(t, x)`, by the chain rule. For Lipschitz solutions of the equation almost
everywhere, Rademacher's theorem (`LipschitzOnWith.ae_differentiableWithinAt_of_mem`) makes these
identities hold almost everywhere.

These are steps 1 and 2 of Evans's proof of the uniqueness of semiconcave weak solutions
(Evans, §3.3.3(b), Theorem 7, equations (39) and (40)). The comparison argument applies them with
`φ` a smooth cutoff vanishing near `0`, which `TauCeti.exists_contDiff_cutoff` provides, and
starts from a time slice on which `|u - v|` is small, which
`TauCeti.abs_sub_le_mul_of_apply_zero_eq` gives for solutions with the same initial values.

## Main statements

* `TauCeti.deriv_comp_add_eq_zero`: a differentiable function of a solution of a linear
  transport equation solves it.
* `TauCeti.deriv_sub_add_hadamardFactor_eq_zero`: the difference of two solutions of the
  Hamilton–Jacobi equation solves the transport equation with the averaged drift.
* `TauCeti.ae_deriv_comp_sub_add_hadamardFactor_eq_zero`: the almost everywhere version for
  almost everywhere differentiable solutions and every differentiable `φ`.
* `TauCeti.abs_sub_le_mul_of_apply_zero_eq`: Lipschitz functions with the same initial values
  differ by at most `(K₁ + K₂) |t|` at time `t`.
* `TauCeti.exists_contDiff_cutoff`: a smooth Lipschitz function with values in `[0, 1]` that
  vanishes exactly near `0`, on a set between `[-a, a]` and `(-2a, 2a)`.

## Provenance

Adapted from `HamiltonJacobi.Weak.transport_sub_eq_zero`, `transport_comp_eq_zero`,
`ae_transport_comp_sub_eq_zero`, `abs_sub_le_of_initial_eq` and `exists_smooth_difference_cutoff`
of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Weak/Transport.lean` and `.../Weak/Cutoff.lean`, Apache-2.0. Here
the functions are families `u : ℝ → E → ℝ` with the partial derivative `deriv` in time, as
`TauCeti.hopfLax` is; the drift is Tau Ceti's `TauCeti.hadamardFactor` rather than a new
averaged derivative; and the almost everywhere statement takes almost everywhere
differentiability on an arbitrary set as its hypothesis, instead of Lipschitz bounds.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), proof of Theorem 7, steps 1, 2 and 7.
-/

public section

noncomputable section

open Set Function MeasureTheory Metric
open scoped NNReal ContDiff

namespace TauCeti

/-- **A smooth cutoff of the difference.** For `a > 0` there is a smooth Lipschitz function
`χ : ℝ → [0, 1]` that vanishes on `[-a, a]` and only inside `(-2a, 2a)`. -/
theorem exists_contDiff_cutoff {a : ℝ} (ha : 0 < a) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∃ K, LipschitzWith K χ) ∧ (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
      (∀ s, |s| ≤ a → χ s = 0) ∧ ∀ s, χ s = 0 → |s| < 2 * a := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨a, 2 * a, ha, by linarith⟩
  obtain ⟨K, hK⟩ := ψ.contDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport
    (n := 1) one_ne_zero
  refine ⟨fun s ↦ 1 - ψ s, contDiff_const.sub ψ.contDiff, ⟨0 + K, (LipschitzWith.const 1).sub hK⟩,
    fun s ↦ ⟨sub_nonneg.2 ψ.le_one, sub_le_self _ ψ.nonneg⟩, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · change 1 - ψ s = 0
    rw [ψ.one_of_mem_closedBall (by simpa [ψ, Real.dist_eq] using hs), sub_self]
  · change 1 - ψ s = 0 at hs
    by_contra h
    rw [ψ.zero_of_le_dist (by simpa [ψ, Real.dist_eq] using le_of_not_gt h), sub_zero] at hs
    exact one_ne_zero hs

/-- **Lipschitz functions with the same initial value stay close.** If `u` and `v` are Lipschitz
on a set containing `(0, x)` and `(t, x)`, with constants `Ku` and `Kv`, and `u 0 x = v 0 x`, then
`|u t x - v t x| ≤ (Ku + Kv) |t|`. -/
theorem abs_sub_le_mul_of_apply_zero_eq {F : Type*} [PseudoMetricSpace F] {u v : ℝ → F → ℝ}
    {S : Set (ℝ × F)} {Ku Kv : ℝ≥0} (hu : LipschitzOnWith Ku (uncurry u) S)
    (hv : LipschitzOnWith Kv (uncurry v) S) {t : ℝ} {x : F} (h0 : (0, x) ∈ S)
    (ht : (t, x) ∈ S) (huv : u 0 x = v 0 x) : |u t x - v t x| ≤ (Ku + Kv) * |t| := by
  have hd : dist (t, x) (0, x) = |t| := by simp [Prod.dist_eq]
  have h₁ := hu.dist_le_mul _ ht _ h0
  have h₂ := hv.dist_le_mul _ ht _ h0
  simp only [uncurry_apply_pair, hd, Real.dist_eq] at h₁ h₂
  rw [huv] at h₁
  have h₃ := abs_sub_le (u t x) (v 0 x) (v t x)
  rw [abs_sub_comm (v 0 x)] at h₃
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The chain rule for a linear transport equation.** If `w` solves `∂ₜw + ℓ(∇ₓw) = 0` at a
point `(t, x)` where its time and space slices are differentiable, for a continuous linear
functional `ℓ`, then so does `φ ∘ w` for every `φ` differentiable at `w t x`. -/
theorem deriv_comp_add_eq_zero {w : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hwt : DifferentiableAt ℝ (fun s ↦ w s x) t) (hwx : DifferentiableAt ℝ (w t) x)
    {ℓ : E →L[ℝ] ℝ} (heq : deriv (fun s ↦ w s x) t + ℓ (gradient (w t) x) = 0) {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (w t x)) :
    deriv (fun s ↦ φ (w s x)) t + ℓ (gradient (fun y ↦ φ (w t y)) x) = 0 := by
  have ht := (hφ.hasDerivAt.comp t hwt.hasDerivAt).deriv
  have hx : fderiv ℝ (fun y ↦ φ (w t y)) x = deriv φ (w t x) • fderiv ℝ (w t) x :=
    (hφ.hasDerivAt.comp_hasFDerivAt x hwx.hasFDerivAt).fderiv
  rw [comp_def] at ht
  rw [ht, gradient, hx, map_smul, ← gradient]
  simp only [map_smul, smul_eq_mul]
  rw [← mul_add, heq, mul_zero]

/-- **The difference of two Hamilton–Jacobi solutions solves a transport equation.** Let `H` be
`C¹`. If the time and space slices of `u` and `v` are differentiable at `(t, x)` and both solve
`∂ₜu + H(∇ₓu) = 0` there, then `w = u - v` solves `∂ₜw + b(∇ₓw) = 0` at `(t, x)`, where `b` is
the derivative of `H` averaged along the segment from `∇ₓv` to `∇ₓu`. -/
theorem deriv_sub_add_hadamardFactor_eq_zero {H : E → ℝ} (hH : ContDiff ℝ 1 H)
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
  have hx : gradient (fun y ↦ u t y - v t y) x = gradient (u t) x - gradient (v t) x := by
    rw [gradient, fderiv_fun_sub hux hvx, map_sub, ← gradient, ← gradient]
  rw [ht, hx, ← hH.sub_eq_hadamardFactor_apply]
  linarith

omit [CompleteSpace E] in
/-- The time slice of a family `w : ℝ → E → ℝ` is differentiable where `uncurry w` is. -/
private theorem differentiableAt_apply_left {w : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hw : DifferentiableAt ℝ (uncurry w) (t, x)) : DifferentiableAt ℝ (fun s ↦ w s x) t :=
  (hasDerivAt_slice_left (u := uncurry w) hw).differentiableAt

omit [CompleteSpace E] in
/-- The space slice of a family `w : ℝ → E → ℝ` is differentiable where `uncurry w` is. -/
private theorem differentiableAt_apply_right {w : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hw : DifferentiableAt ℝ (uncurry w) (t, x)) : DifferentiableAt ℝ (w t) x :=
  (hw.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).differentiableAt

/-- **The transport equation for cutoffs of the difference, almost everywhere.** Let `H` be `C¹`
and let `u`, `v` be differentiable and solve `∂ₜu + H(∇ₓu) = 0` almost everywhere on a set
`Ω ⊆ ℝ × E`, as Lipschitz solutions are by Rademacher's theorem. For every differentiable `φ`,
the function `w = φ ∘ (u - v)` solves `∂ₜw + b(∇ₓw) = 0` almost everywhere on `Ω`, where `b` is
the derivative of `H` averaged along the segment from `∇ₓv` to `∇ₓu`. -/
theorem ae_deriv_comp_sub_add_hadamardFactor_eq_zero [MeasurableSpace E] {μ : Measure (ℝ × E)}
    {H : E → ℝ} (hH : ContDiff ℝ 1 H) {u v : ℝ → E → ℝ} {Ω : Set (ℝ × E)}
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
  exact deriv_comp_add_eq_zero (w := fun s y ↦ u s y - v s y)
    (differentiableAt_apply_left (w := fun s y ↦ u s y - v s y) hd)
    (differentiableAt_apply_right (w := fun s y ↦ u s y - v s y) hd)
    (deriv_sub_add_hadamardFactor_eq_zero hH (differentiableAt_apply_left (hdu hp))
      (differentiableAt_apply_right (hdu hp)) (differentiableAt_apply_left (hdv hp))
      (differentiableAt_apply_right (hdv hp)) (hpu hp) (hpv hp)) (hφ _)

end TauCeti
