/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.MeanValue.Quadratic
public import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The quadratic correction for differentiable maps

This file connects the quadratic correction of
`TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic` with differential calculus: the
correction depends smoothly on parameters, and for a differentiable map `f` the hypotheses of the
correction are bounds on the derivative of `f`.

## Smooth dependence on parameters

Let `e p + D p x + N p x = 0` be a family of equations parametrized by `p` in a Banach space `P`,
for an unknown `x` in a Banach space `E`, both over an `RCLike` field `𝕜`, with additive right
inverses `Q p` of `D p : E → F p` satisfying `‖Q p y‖ ≤ C ‖y‖` and remainders `N p` satisfying the
quadratic estimate `‖N p x - N p y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` on the ball of radius `δ`, with
`C` and `L` independent of `p`. If moreover `N p 0 = 0` and the residuals are small,
`2 C ‖e p‖ ≤ δ` and `2 C² L ‖e p‖ < 1`, then by `TauCeti.exists_mem_range_norm_le_add_add_eq_zero`
each equation has a small solution `x p` in the range of `Q p`. Two solutions in that range of norm
at most `r` coincide whenever `r ≤ δ` and `C L r < 1` (`TauCeti.eq_of_add_add_eq_zero`). In
gluing constructions `p` is a finite-dimensional gluing or obstruction parameter and `x p` the
correction of an approximate solution; the finite-dimensional reduction needs `x` to be as smooth
in `p` as the data.

This file proves that it is. Let `x p` be solutions in the range of `Q p`, all of norm at most `r`,
where `r < δ` and `C L r < 1`. If the map `(p, z) ↦ Q p (e p + N p z)` is `C^n` at `(p₀, x p₀)`,
then `x` is `C^n` at `p₀` (`TauCeti.contDiffAt_of_eventually_add_add_eq_zero`, which only needs
the hypotheses for `p` near `p₀`). Consequently `x` is `C^n` on an open set `U` of parameters if
that map is `C^n` at every `(p, x p)` with `p ∈ U` (`TauCeti.contDiffOn_of_forall_add_add_eq_zero`),
and globally `C^n` if it is so at every `(p, x p)` (`TauCeti.contDiff_of_forall_add_add_eq_zero`).
No smoothness of `p ↦ D p` is needed, and the range of `Q p` may move with `p`.

The solutions in the range of `Q p` are the zeros of `f (p, z) = z + Q p (e p + N p z)`
(`TauCeti.mem_range_and_add_add_eq_zero_iff`). The quadratic estimate makes
`z ↦ Q p₀ (e p₀ + N p₀ z)` Lipschitz with constant `C L r'` on the ball of radius `r'`, for every
`r'` between `r` and `δ`, so its derivative `A` at `x p₀` has norm at most `C L r < 1`
(`TauCeti.norm_le_of_hasFDerivAt_apply_add_apply`), and
the partial derivative `1 + A` of `f` in `z` is invertible by the Neumann series. For `n ≠ 0`,
Mathlib's implicit function theorem `ContDiffAt.implicitFunction` then gives a `C^n` local
solution, and it agrees with `x` near `p₀` because `x` is continuous
(`TauCeti.continuousAt_of_eventually_add_add_eq_zero`). For `n = 0` the same continuity theorem,
applied at every point near `p₀`, shows that `x` is continuous near `p₀`.

## Zeros of a map near an approximate zero

Let `f : E → F` have derivative `f' w` on the closed ball of radius `δ` around `0`, and let `Q` be
a right inverse of `f' 0` with `‖Q y‖ ≤ C ‖y‖`. Expanding `f` around the approximate zero `0`,

`f x = f 0 + f' 0 x + N x`,  `N x = f x - f 0 - f' 0 x`,

the equation `f x = 0` takes the form `e + D x + N x = 0` with `e = f 0` and `D = f' 0`. If the
derivative is Lipschitz at `0`, `‖f' w - f' 0‖ ≤ L ‖w‖` on the ball, the quadratic mean value
inequality `Convex.norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le` is exactly the quadratic
estimate `‖N x - N y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` on the ball. Hence, when `E` is complete,
`2 C ‖f 0‖ ≤ δ` and `2 C² L ‖f 0‖ < 1`, the map `f` has a zero `x` in the range of `Q` with
`‖x‖ ≤ 2 C ‖f 0‖`
(`TauCeti.exists_mem_range_norm_le_apply_eq_zero_of_norm_hasFDerivWithin_sub_le`), and two zeros
of `f` in the range of `Q` of norm at most `r ≤ δ` coincide when `C L r < 1`
(`TauCeti.eq_of_apply_eq_zero_of_norm_hasFDerivWithin_sub_le`). The quadratic estimate of `N`
itself is `TauCeti.norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le`, so every theorem of
`TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic` applies to `f`. This is the Newton
step of a gluing construction, with the approximate solution translated to the origin.

The zeros outside the range of `Q` are described by their kernel components `x - Q (f' 0 x)`,
which lie in the kernel of `f' 0`. Two zeros of norm at most `r ≤ δ` satisfy
`(1 - C L r) ‖x - y‖ ≤ ‖(x - Q (f' 0 x)) - (y - Q (f' 0 y))‖`
(`TauCeti.one_sub_mul_norm_sub_le_norm_sub_sub_of_apply_eq_zero`), and when `E` is complete every
`k` in the kernel with `‖k‖ ≤ κ` is the kernel component of a zero `x` with `‖x - k‖ ≤ ρ`, as soon
as `κ + ρ ≤ δ`, `2 C L (κ + ρ) ≤ 1` and `2 C ‖f 0‖ + C L κ² ≤ ρ`
(`TauCeti.exists_norm_sub_le_apply_eq_zero_and_sub_apply_eq`). So the zeros near `0` form a
Lipschitz graph over a ball in the kernel of `f' 0`: every zero near an approximate zero is
reached by the construction once its kernel component is prescribed.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Appendix A.3.
-/

public section

open Filter Metric Set
open scoped NNReal Topology ContDiff

namespace TauCeti

section Derivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [FunLike G F E]
  [AddMonoidHomClass G F E] {Q : G} {N : E → F} {e : F} {C L : ℝ≥0} {δ : ℝ}

/-- Let `Q` be additive with `‖Q y‖ ≤ C ‖y‖`, and let `N` satisfy the quadratic estimate
`‖N x - N y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` on the closed ball of radius `δ`. Then the derivative
`A` of the map `z ↦ Q (e + N z)` at a point `x` with `‖x‖ ≤ r < δ` has norm at most `C L r`. -/
theorem norm_le_of_hasFDerivAt_apply_add_apply (hQ : ∀ y, ‖Q y‖ ≤ C * ‖y‖)
    (hN : ∀ x ∈ closedBall (0 : E) δ, ∀ y ∈ closedBall (0 : E) δ,
      ‖N x - N y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    {A : E →L[𝕜] E} {x : E} {r : ℝ} (hA : HasFDerivAt (fun z ↦ Q (e + N z)) A x)
    (hx : ‖x‖ ≤ r) (hrδ : r < δ) : ‖A‖ ≤ C * L * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have hAle (r' : ℝ) (hr' : r' ∈ Ioo r δ) : ‖A‖ ≤ C * L * r' := by
    have hr'0 : 0 ≤ r' := hr.trans hr'.1.le
    have h := hA.le_of_lipschitzOn
      (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (hx.trans_lt hr'.1)))
      (lipschitzOnWith_apply_add_apply hQ hN hr'.2.le)
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  exact ge_of_tendsto (((continuous_const.mul continuous_id).tendsto r).mono_left
    nhdsWithin_le_nhds) (by filter_upwards [Ioo_mem_nhdsGT hrδ] with r' hr' using hAle r' hr')

end Derivative

section Parametric

variable {𝕜 : Type*} [RCLike 𝕜] {P E : Type*} {F G : P → Type*}
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [∀ p, SeminormedAddCommGroup (F p)] [∀ p, FunLike (G p) (F p) E]
  [∀ p, AddMonoidHomClass (G p) (F p) E]
  {Q : ∀ p, G p} {D N : ∀ p, E → F p} {e : ∀ p, F p} {C L : ℝ≥0} {δ : ℝ}

/-- **Smooth dependence on a parameter.** Let `e p + D p x + N p x = 0` be a family of equations
over Banach spaces `P` and `E` over an `RCLike` field `𝕜`, with right inverses `Q p` of `D p` and
remainders `N p` satisfying the bounds with constants `C` and `L` uniform in `p` near `p₀`. Let
`x p` be solutions in the range of `Q p`, of norm at most `r` for `p` near `p₀`, where `r < δ` and
`C L r < 1`. If the map `(p, z) ↦ Q p (e p + N p z)` is `C^n` at `(p₀, x p₀)`, then `x` is `C^n`
at `p₀`. -/
theorem contDiffAt_of_eventually_add_add_eq_zero {n : ℕ∞ω} {p₀ : P}
    (hDQ : ∀ᶠ p in 𝓝 p₀, ∀ y, D p (Q p y) = y) (hQ : ∀ᶠ p in 𝓝 p₀, ∀ y, ‖Q p y‖ ≤ C * ‖y‖)
    (hN : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ closedBall (0 : E) δ, ∀ y ∈ closedBall (0 : E) δ,
      ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    {x : P → E} {r : ℝ} (hrδ : r < δ) (hr : C * L * r < 1) (hx : ∀ᶠ p in 𝓝 p₀, ‖x p‖ ≤ r)
    (hxQ : ∀ᶠ p in 𝓝 p₀, x p ∈ range (Q p))
    (hxe : ∀ᶠ p in 𝓝 p₀, e p + D p (x p) + N p (x p) = 0)
    (hT : ContDiffAt 𝕜 n (fun v : P × E ↦ Q v.1 (e v.1 + N v.1 v.2)) (p₀, x p₀)) :
    ContDiffAt 𝕜 n x p₀ := by
  have hcont : ContinuousAt x p₀ :=
    continuousAt_of_eventually_add_add_eq_zero hDQ hQ hN hrδ.le hr hx hxQ hxe
      (hT.continuousAt.comp (f := fun p : P ↦ (p, x p₀))
        (continuousAt_id.prodMk continuousAt_const))
  rcases eq_or_ne n 0 with rfl | hn
  · -- For `n = 0`, the map is continuous near `(p₀, x p₀)`, so `x` is continuous near `p₀`.
    obtain ⟨u, hu, hTu⟩ := contDiffAt_zero.1 hT
    refine contDiffAt_zero.2 ⟨{p | ContinuousAt x p}, ?_, fun p hp ↦ hp.continuousWithinAt⟩
    filter_upwards [hDQ.eventually_nhds, hQ.eventually_nhds, hN.eventually_nhds, hx.eventually_nhds,
      hxQ.eventually_nhds, hxe.eventually_nhds,
      (continuousAt_id.prodMk hcont).eventually (eventually_mem_nhds_iff.2 hu)]
      with p hDQp hQp hNp hxp hxQp hxep hup
    exact continuousAt_of_eventually_add_add_eq_zero hDQp hQp hNp hrδ.le hr hxp hxQp hxep
      ((hTu.continuousAt hup).comp (f := fun p' : P ↦ (p', x p))
        (continuousAt_id.prodMk continuousAt_const))
  -- The solutions in the range of `Q p` are the zeros of `f (p, z) = z + Q p (e p + N p z)`.
  have hzero {p : P} (hDQp : ∀ y, D p (Q p y) = y) (z : E) :
      z + Q p (e p + N p z) = 0 ↔ z ∈ range (Q p) ∧ e p + D p z + N p z = 0 := by
    rw [mem_range_and_add_add_eq_zero_iff hDQp]
    exact eq_neg_iff_add_eq_zero.symm
  have hf : ContDiffAt 𝕜 n (fun v : P × E ↦ v.2 + Q v.1 (e v.1 + N v.1 v.2)) (p₀, x p₀) :=
    contDiffAt_snd.add hT
  have hfu : x p₀ + Q p₀ (e p₀ + N p₀ (x p₀)) = 0 :=
    (hzero hDQ.self_of_nhds (x p₀)).2 ⟨hxQ.self_of_nhds, hxe.self_of_nhds⟩
  -- The derivative `A` of the fixed-point map in `z` has norm less than one.
  have hTd := (hT.differentiableAt hn).hasFDerivAt
  set A : E →L[𝕜] E := fderiv 𝕜 (fun v : P × E ↦ Q v.1 (e v.1 + N v.1 v.2)) (p₀, x p₀) ∘L
    ContinuousLinearMap.inr 𝕜 P E with hAdef
  have hA : HasFDerivAt (fun z ↦ Q p₀ (e p₀ + N p₀ z)) A (x p₀) :=
    hTd.comp (x p₀) (hasFDerivAt_prodMk_right p₀ (x p₀))
  have hAlt : ‖A‖ < 1 := (norm_le_of_hasFDerivAt_apply_add_apply hQ.self_of_nhds
    hN.self_of_nhds hA hx.self_of_nhds hrδ).trans_lt hr
  -- Hence the partial derivative `1 + A` of `f` in `z` is invertible.
  have hinv : (fderiv 𝕜 (fun v : P × E ↦ v.2 + Q v.1 (e v.1 + N v.1 v.2)) (p₀, x p₀) ∘L
      ContinuousLinearMap.inr 𝕜 P E).IsInvertible := by
    have hfd : HasFDerivAt (fun v : P × E ↦ v.2 + Q v.1 (e v.1 + N v.1 v.2))
        (ContinuousLinearMap.snd 𝕜 P E +
          fderiv 𝕜 (fun v : P × E ↦ Q v.1 (e v.1 + N v.1 v.2)) (p₀, x p₀)) (p₀, x p₀) :=
      hasFDerivAt_snd.add hTd
    rw [hfd.fderiv, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.snd_comp_inr, ← hAdef]
    obtain ⟨w, hw⟩ := isUnit_one_sub_of_norm_lt_one (x := -A) (by rwa [norm_neg])
    refine ⟨ContinuousLinearEquiv.unitsEquiv 𝕜 E w, ?_⟩
    ext z
    simp [hw]
  -- The implicit function agrees with the continuous family `x` near `p₀`.
  have hev : x =ᶠ[𝓝 p₀] hf.implicitFunction hn hinv := by
    filter_upwards [(continuousAt_id.prodMk hcont).tendsto.eventually
      (hf.eventually_apply_eq_iff_implicitFunction hn hinv), hDQ, hxQ, hxe]
      with p hp hDQp hxQp hxep
    exact (hp.1 (by rw [hfu]; exact (hzero hDQp (x p)).2 ⟨hxQp, hxep⟩)).symm
  exact (hf.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq hev

/-- **Smooth dependence on a parameter** on an open set `U` of parameters: a family of solutions
`x p` in the range of `Q p` for `p ∈ U`, of norm at most `r < δ` with `C L r < 1`, is `C^n` on `U`
when the map `(p, z) ↦ Q p (e p + N p z)` is `C^n` at `(p, x p)` for every `p ∈ U`, and the
bounds on `Q p` and `N p` hold for `p ∈ U`. -/
theorem contDiffOn_of_forall_add_add_eq_zero {n : ℕ∞ω} {U : Set P} (hU : IsOpen U)
    (hDQ : ∀ p ∈ U, ∀ y, D p (Q p y) = y) (hQ : ∀ p ∈ U, ∀ y, ‖Q p y‖ ≤ C * ‖y‖)
    (hN : ∀ p ∈ U, ∀ x ∈ closedBall (0 : E) δ, ∀ y ∈ closedBall (0 : E) δ,
      ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    {x : P → E} {r : ℝ} (hrδ : r < δ) (hr : C * L * r < 1) (hx : ∀ p ∈ U, ‖x p‖ ≤ r)
    (hxQ : ∀ p ∈ U, x p ∈ range (Q p)) (hxe : ∀ p ∈ U, e p + D p (x p) + N p (x p) = 0)
    (hT : ∀ p ∈ U, ContDiffAt 𝕜 n (fun v : P × E ↦ Q v.1 (e v.1 + N v.1 v.2)) (p, x p)) :
    ContDiffOn 𝕜 n x U := fun p hp ↦
  have hUp := hU.mem_nhds hp
  (contDiffAt_of_eventually_add_add_eq_zero (eventually_of_mem hUp hDQ) (eventually_of_mem hUp hQ)
    (eventually_of_mem hUp hN) hrδ hr (eventually_of_mem hUp hx) (eventually_of_mem hUp hxQ)
    (eventually_of_mem hUp hxe) (hT p hp)).contDiffWithinAt

variable (hDQ : ∀ p y, D p (Q p y) = y) (hQ : ∀ p y, ‖Q p y‖ ≤ C * ‖y‖)
  (hN : ∀ p, ∀ x ∈ closedBall (0 : E) δ, ∀ y ∈ closedBall (0 : E) δ,
    ‖N p x - N p y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
include hDQ hQ hN

/-- **Smooth dependence on a parameter**, global form: a family of solutions `x p` in the range of
`Q p`, of norm at most `r < δ` with `C L r < 1`, is `C^n` when the map
`(p, z) ↦ Q p (e p + N p z)` is `C^n` at `(p, x p)` for every `p`. -/
theorem contDiff_of_forall_add_add_eq_zero {n : ℕ∞ω} {x : P → E} {r : ℝ}
    (hrδ : r < δ) (hr : C * L * r < 1) (hx : ∀ p, ‖x p‖ ≤ r) (hxQ : ∀ p, x p ∈ range (Q p))
    (hxe : ∀ p, e p + D p (x p) + N p (x p) = 0)
    (hT : ∀ p, ContDiffAt 𝕜 n (fun v : P × E ↦ Q v.1 (e v.1 + N v.1 v.2)) (p, x p)) :
    ContDiff 𝕜 n x :=
  contDiffOn_univ.1 <| contDiffOn_of_forall_add_add_eq_zero isOpen_univ (fun p _ ↦ hDQ p)
    (fun p _ ↦ hQ p) (fun p _ ↦ hN p) hrδ hr (fun p _ ↦ hx p) (fun p _ ↦ hxQ p)
    (fun p _ ↦ hxe p) fun p _ ↦ hT p

end Parametric

section Map

variable {𝕜 : Type*} [RCLike 𝕜] {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FunLike G F E] [AddMonoidHomClass G F E] {Q : G}
  {f : E → F} {f' : E → E →L[𝕜] F} {C L : ℝ≥0} {δ : ℝ}

/-- The equation `f x = 0` in the form `e + D x + N x = 0` of the quadratic correction, with
`e = f 0`, `D = f' 0` and `N x = f x - f 0 - f' 0 x`. -/
private lemma add_add_sub_sub_eq_zero_iff {x : E} :
    f 0 + f' 0 x + (f x - f 0 - f' 0 x) = 0 ↔ f x = 0 := by
  rw [show f 0 + f' 0 x + (f x - f 0 - f' 0 x) = f x by abel]

/-- **The quadratic estimate of the remainder of a map.** If `f` has derivative `f' w` within the
closed ball of radius `δ` around `0` at every point `w` of the ball and `‖f' w - f' 0‖ ≤ L ‖w‖`
there, then the remainder `N x = f x - f 0 - f' 0 x` satisfies the quadratic estimate
`‖N x - N y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` on the ball. This is the hypothesis `hN` of the
theorems of `TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic` for `e = f 0` and
`D = f' 0`. -/
theorem norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le
    (hf : ∀ w ∈ closedBall (0 : E) δ, HasFDerivWithinAt f (f' w) (closedBall 0 δ) w)
    (hf' : ∀ w ∈ closedBall (0 : E) δ, ‖f' w - f' 0‖ ≤ L * ‖w‖) :
    ∀ x ∈ closedBall (0 : E) δ, ∀ y ∈ closedBall (0 : E) δ,
      ‖(f x - f 0 - f' 0 x) - (f y - f 0 - f' 0 y)‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  intro x hx y hy
  have h := (convex_closedBall (0 : E) δ).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le
    (z := 0) hf (fun w hw ↦ by simpa using hf' w hw) hy hx
  simp only [sub_zero] at h
  convert h using 2
  · rw [map_sub]
    abel
  · ring

/-- **A zero of a map near an approximate zero.** Let `f` have derivative `f' w` within the closed
ball of radius `δ` around `0` at every point `w` of the ball, Lipschitz at `0`:
`‖f' w - f' 0‖ ≤ L ‖w‖`. Let `Q` be a right inverse of `f' 0` with `‖Q y‖ ≤ C ‖y‖`. If `E` is
complete, `2 C ‖f 0‖ ≤ δ` and `2 C² L ‖f 0‖ < 1`, then `f` has a zero `x` in the range of `Q` with
`‖x‖ ≤ 2 C ‖f 0‖`. -/
theorem exists_mem_range_norm_le_apply_eq_zero_of_norm_hasFDerivWithin_sub_le
    [CompleteSpace E]
    (hf : ∀ w ∈ closedBall (0 : E) δ, HasFDerivWithinAt f (f' w) (closedBall 0 δ) w)
    (hf' : ∀ w ∈ closedBall (0 : E) δ, ‖f' w - f' 0‖ ≤ L * ‖w‖) (hDQ : ∀ y, f' 0 (Q y) = y)
    (hQ : ∀ y, ‖Q y‖ ≤ C * ‖y‖) (hδ : 2 * C * ‖f 0‖ ≤ δ) (he : 2 * C ^ 2 * L * ‖f 0‖ < 1) :
    ∃ x ∈ range Q, ‖x‖ ≤ 2 * C * ‖f 0‖ ∧ f x = 0 := by
  obtain ⟨x, hxQ, hx, hxe⟩ := exists_mem_range_norm_le_add_add_eq_zero (D := f' 0)
    (N := fun x ↦ f x - f 0 - f' 0 x) hDQ hQ
    (norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le hf hf') (by simp) hδ he
  exact ⟨x, hxQ, hx, add_add_sub_sub_eq_zero_iff.1 hxe⟩

/-- **Uniqueness of the zero of a map near an approximate zero.** Let `f` have derivative `f' w`
within the closed ball of radius `δ` around `0` at every point `w` of the ball, Lipschitz at `0`:
`‖f' w - f' 0‖ ≤ L ‖w‖`, and let `Q` be a right inverse of `f' 0` with `‖Q y‖ ≤ C ‖y‖`. Two zeros
of `f` in the range of `Q`, of norm at most `r ≤ δ`, coincide when `C L r < 1`. -/
theorem eq_of_apply_eq_zero_of_norm_hasFDerivWithin_sub_le
    (hf : ∀ w ∈ closedBall (0 : E) δ, HasFDerivWithinAt f (f' w) (closedBall 0 δ) w)
    (hf' : ∀ w ∈ closedBall (0 : E) δ, ‖f' w - f' 0‖ ≤ L * ‖w‖) (hDQ : ∀ y, f' 0 (Q y) = y)
    (hQ : ∀ y, ‖Q y‖ ≤ C * ‖y‖) {r : ℝ} (hrδ : r ≤ δ) (hr : C * L * r < 1) {x y : E}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxQ : x ∈ range Q) (hxf : f x = 0) (hyQ : y ∈ range Q)
    (hyf : f y = 0) : x = y :=
  TauCeti.eq_of_add_add_eq_zero (D := f' 0) (N := fun x ↦ f x - f 0 - f' 0 x) hDQ hQ
    (norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le hf hf') hrδ hr hx hy hxQ
    (add_add_sub_sub_eq_zero_iff.2 hxf) hyQ (add_add_sub_sub_eq_zero_iff.2 hyf)

/-- **Zeros of a map are determined by their kernel components.** Let `f` have derivative `f' w`
within the closed ball of radius `δ` around `0` at every point `w` of the ball, Lipschitz at `0`:
`‖f' w - f' 0‖ ≤ L ‖w‖`, and let `Q` be additive with `‖Q y‖ ≤ C ‖y‖`. Two zeros `x` and `y` of
`f` of norm at most `r ≤ δ` satisfy `(1 - C L r) ‖x - y‖ ≤ ‖(x - Q (f' 0 x)) - (y - Q (f' 0 y))‖`.
When `Q` is a right inverse of `f' 0`, the kernel components `x - Q (f' 0 x)` lie in the kernel of
`f' 0`, and for `C L r < 1` a zero of norm at most `r` is determined by its kernel component. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_apply_eq_zero
    (hf : ∀ w ∈ closedBall (0 : E) δ, HasFDerivWithinAt f (f' w) (closedBall 0 δ) w)
    (hf' : ∀ w ∈ closedBall (0 : E) δ, ‖f' w - f' 0‖ ≤ L * ‖w‖)
    (hQ : ∀ y, ‖Q y‖ ≤ C * ‖y‖) {r : ℝ} (hrδ : r ≤ δ) {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hxf : f x = 0) (hyf : f y = 0) :
    (1 - C * L * r) * ‖x - y‖ ≤ ‖(x - Q (f' 0 x)) - (y - Q (f' 0 y))‖ := by
  refine le_trans ?_ (one_sub_mul_norm_sub_le_norm_sub_sub_of_add_add_eq_zero (D := f' 0)
    (N := fun x ↦ f x - f 0 - f' 0 x) hQ (norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le hf hf')
    (mem_closedBall_zero_iff.2 (hx.trans hrδ)) (mem_closedBall_zero_iff.2 (hy.trans hrδ))
    (add_add_sub_sub_eq_zero_iff.2 hxf) (add_add_sub_sub_eq_zero_iff.2 hyf))
  -- The weight `1 - C L (‖x‖ + ‖y‖) / 2` is at least `1 - C L r`.
  have hxy : (L : ℝ) / 2 * (‖x‖ + ‖y‖) ≤ L * r := by
    have := mul_le_mul_of_nonneg_left (add_le_add hx hy) (L.coe_nonneg)
    linarith
  have hC := mul_le_mul_of_nonneg_left hxy C.coe_nonneg
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-- **A zero of a map with a prescribed kernel component.** Let `E` be complete, let `f` have
derivative `f' w` within the closed ball of radius `δ` around `0` at every point `w` of the ball,
Lipschitz at `0`: `‖f' w - f' 0‖ ≤ L ‖w‖`, and let `Q` be a right inverse of `f' 0` with
`‖Q y‖ ≤ C ‖y‖`. Let `k` lie in the kernel of `f' 0` with `‖k‖ ≤ κ`. If `κ + ρ ≤ δ`,
`2 C L (κ + ρ) ≤ 1` and `2 C ‖f 0‖ + C L κ² ≤ ρ`, then `f` has a zero `x` with `‖x - k‖ ≤ ρ`
whose kernel component `x - Q (f' 0 x)` is `k`. -/
theorem exists_norm_sub_le_apply_eq_zero_and_sub_apply_eq [CompleteSpace E]
    (hf : ∀ w ∈ closedBall (0 : E) δ, HasFDerivWithinAt f (f' w) (closedBall 0 δ) w)
    (hf' : ∀ w ∈ closedBall (0 : E) δ, ‖f' w - f' 0‖ ≤ L * ‖w‖) (hDQ : ∀ y, f' 0 (Q y) = y)
    (hQ : ∀ y, ‖Q y‖ ≤ C * ‖y‖) {k : E} (hk : f' 0 k = 0) {κ ρ : ℝ} (hkκ : ‖k‖ ≤ κ)
    (hδ : κ + ρ ≤ δ) (hκρ : 2 * C * L * (κ + ρ) ≤ 1) (hρ : 2 * C * ‖f 0‖ + C * L * κ ^ 2 ≤ ρ) :
    ∃ x, ‖x - k‖ ≤ ρ ∧ f x = 0 ∧ x - Q (f' 0 x) = k := by
  obtain ⟨x, hx, hxe, hxk⟩ := exists_norm_sub_le_add_add_eq_zero_and_sub_apply_eq (D := f' 0)
    (N := fun x ↦ f x - f 0 - f' 0 x) hDQ hQ
    (norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le hf hf') (by simp) (map_add _) hk hkκ hδ
    hκρ hρ
  exact ⟨x, hx, add_add_sub_sub_eq_zero_iff.1 hxe, hxk⟩

end Map

end TauCeti
