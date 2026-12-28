/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Derivatives of functions that are odd or even near a point

The derivative of a function that is odd near `x` takes the same value at `-x` and `x`, and the
derivative of a function that is even near `x` takes opposite values there; more generally the
`k`-th derivatives at `-x` and `x` differ by the sign `(-1)^(k+1)`, respectively `(-1)^k`.
Consequently, when the codomain has no additive torsion, the derivatives of even order at `0` of
a function that is odd near `0` vanish, and so do those of odd order of a function that is even
near `0`; the first derivative at `0` of an even function, or of an even map between normed
spaces, vanishes in characteristic other than `2`. The second derivative at `0` of a map between
normed spaces that is odd near `0` vanishes as well.
Along a curve that is odd near `0`, the third derivative of a composition at `0` reduces to the
third derivative of the outer map in the direction of the velocity, once the first derivative of
the outer map has been projected away. A family of maps that is odd near `(t, 0)`
vanishes at `0` for all parameters near `t`.

Conversely, over `ℝ` or `ℂ`, an antiderivative of a function that is odd about a point is even about
it, and an antiderivative of a function that is even about a point is odd about it if it vanishes
there.

## Main results

* `TauCeti.deriv_neg_eq_of_eventually_odd`: `f'(-x) = f'(x)` for `f` odd near `x`.
* `TauCeti.deriv_neg_eq_neg_of_eventually_even`: `f'(-x) = -f'(x)` for `f` even near `x`.
* `TauCeti.iteratedDeriv_neg_eq_of_eventually_odd`,
  `TauCeti.iteratedDeriv_neg_eq_of_eventually_even`: `f⁽ᵏ⁾(-x) = (-1)^(k+1) f⁽ᵏ⁾(x)` for `f` odd
  near `x`, and `f⁽ᵏ⁾(-x) = (-1)^k f⁽ᵏ⁾(x)` for `f` even near `x`.
* `TauCeti.iteratedDeriv_eq_zero_of_eventually_odd`,
  `TauCeti.iteratedDeriv_eq_zero_of_eventually_even`: `f⁽ᵏ⁾(0) = 0` for `k` even and `f` odd
  near `0`, and for `k` odd and `f` even near `0`.
* `Function.Even.deriv_zero`: `f'(0) = 0` for `f` even, in characteristic other than `2`.
* `Function.Even.fderiv_zero`: `Df(0) = 0` for a map `f` between normed spaces that is even, in
  characteristic other than `2`.
* `TauCeti.fderiv_fderiv_apply_eq_zero_of_eventually_odd`: `D²g(0) (v, w) = 0` for a map `g`
  odd near `0`.
* `TauCeti.iteratedDeriv_three_comp_of_eventually_odd`: `(L ∘ g ∘ f)'''(0) = L (D³g(0) (v, v, v))`
  for `f` odd near `0` with `f'(0) = v`, when `L` vanishes on the range of `Dg(0)`.
* `TauCeti.eventually_apply_zero_eq_zero_of_eventually_odd`: a family odd near `(t, 0)` vanishes
  at `0` for parameters near `t`.
* `TauCeti.apply_const_sub_eq_of_hasDerivAt`: `F (c - y) = F y` if `F'` is odd about `c / 2`.
* `TauCeti.apply_const_sub_eq_neg_of_hasDerivAt`: `F (c - y) = -F y` if `F'` is even about `c / 2`
  and `F (c / 2) = 0`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : 𝕜 → F}

/-- If `f` is odd near `x`, then `f'(-x) = f'(x)`. -/
theorem deriv_neg_eq_of_eventually_odd {x : 𝕜} (h : ∀ᶠ y in 𝓝 x, f (-y) = -f y) :
    deriv f (-x) = deriv f x := by
  have h' : f =ᶠ[𝓝 x] fun y => -f (-y) := h.mono fun y hy => by beta_reduce; rw [hy, neg_neg]
  rw [h'.deriv_eq, deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- If `f` is even near `x`, then `f'(-x) = -f'(x)`. -/
theorem deriv_neg_eq_neg_of_eventually_even {x : 𝕜} (h : ∀ᶠ y in 𝓝 x, f (-y) = f y) :
    deriv f (-x) = -deriv f x := by
  have h' : f =ᶠ[𝓝 x] fun y => f (-y) := h.mono fun y hy => hy.symm
  rw [h'.deriv_eq, deriv_comp_neg, neg_neg]

/-- If `f` is odd near `x`, then `f⁽ᵏ⁾(-x) = (-1)^(k+1) f⁽ᵏ⁾(x)`. -/
theorem iteratedDeriv_neg_eq_of_eventually_odd {x : 𝕜} (h : ∀ᶠ y in 𝓝 x, f (-y) = -f y)
    (k : ℕ) : iteratedDeriv k f (-x) = (-1 : 𝕜) ^ (k + 1) • iteratedDeriv k f x := by
  have h' : f =ᶠ[𝓝 x] fun y => -f (-y) := h.mono fun y hy => by beta_reduce; rw [hy, neg_neg]
  rw [h'.iteratedDeriv_eq, iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, smul_neg, smul_smul,
    ← pow_add, (Odd.neg_one_pow ⟨k, by ring⟩ : (-1 : 𝕜) ^ (k + 1 + k) = -1), neg_one_smul,
    neg_neg]

/-- If `f` is even near `x`, then `f⁽ᵏ⁾(-x) = (-1)^k f⁽ᵏ⁾(x)`. -/
theorem iteratedDeriv_neg_eq_of_eventually_even {x : 𝕜} (h : ∀ᶠ y in 𝓝 x, f (-y) = f y)
    (k : ℕ) : iteratedDeriv k f (-x) = (-1 : 𝕜) ^ k • iteratedDeriv k f x := by
  have h' : f =ᶠ[𝓝 x] fun y => f (-y) := h.mono fun y hy => hy.symm
  rw [h'.iteratedDeriv_eq, iteratedDeriv_comp_neg, smul_smul, ← pow_add,
    (Even.neg_one_pow ⟨k, rfl⟩ : (-1 : 𝕜) ^ (k + k) = 1), one_smul]

/-- The derivatives of even order at `0` of a function that is odd near `0` vanish. -/
theorem iteratedDeriv_eq_zero_of_eventually_odd [IsAddTorsionFree F]
    (h : ∀ᶠ y in 𝓝 0, f (-y) = -f y) {k : ℕ} (hk : Even k) : iteratedDeriv k f 0 = 0 := by
  have h₀ := iteratedDeriv_neg_eq_of_eventually_odd h k
  rw [neg_zero, hk.add_one.neg_one_pow, neg_one_smul] at h₀
  exact self_eq_neg.1 h₀

/-- The derivatives of odd order at `0` of a function that is even near `0` vanish. -/
theorem iteratedDeriv_eq_zero_of_eventually_even [IsAddTorsionFree F]
    (h : ∀ᶠ y in 𝓝 0, f (-y) = f y) {k : ℕ} (hk : Odd k) : iteratedDeriv k f 0 = 0 := by
  have h₀ := iteratedDeriv_neg_eq_of_eventually_even h k
  rw [neg_zero, hk.neg_one_pow, neg_one_smul] at h₀
  exact self_eq_neg.1 h₀

/-- The second derivative at `0` of a map between normed spaces that is odd near `0` vanishes. -/
theorem fderiv_fderiv_apply_eq_zero_of_eventually_odd {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [IsAddTorsionFree G] {g : E → G}
    (h : ∀ᶠ x in 𝓝 0, g (-x) = -g x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 g) 0 v w = 0 := by
  -- Near `0`, `g = -(g ∘ (-1))`, and `-1` in both slots leaves `D²g(0)` unchanged.
  have h' : g =ᶠ[𝓝 0] -(g ∘ ContinuousLinearEquiv.neg 𝕜) := h.mono fun x hx ↦ by simp [hx]
  have h₂ := congrArg (· ![v, w]) (h'.iteratedFDeriv 𝕜 2).self_of_nhds
  simp only [iteratedFDeriv_neg_apply, ContinuousLinearEquiv.iteratedFDeriv_comp_right,
    neg_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply] at h₂
  exact self_eq_neg.1 (by simpa using h₂)

/-- **The third derivative along an odd curve.** If `f` is a `C³` curve through `0`, odd near `0`,
with velocity `v`, and `L` vanishes on the range of `Dg(0)`, then the third derivative of
`x ↦ L (g (f x))` at `0` is `L (D³g(0) (v, v, v))`. -/
theorem iteratedDeriv_three_comp_of_eventually_odd {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H] [IsAddTorsionFree F] {g : F → G}
    {L : G →L[𝕜] H} {v : F} (hg : ContDiffAt 𝕜 3 g 0) (hf : ContDiffAt 𝕜 3 f 0) (hf0 : f 0 = 0)
    (hfv : deriv f 0 = v) (h : ∀ᶠ y in 𝓝 0, f (-y) = -f y) (hL : ∀ y, L (fderiv 𝕜 g 0 y) = 0) :
    iteratedDeriv 3 (fun x ↦ L (g (f x))) 0 = L (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) 0 v v v) := by
  -- An odd curve has no acceleration at `0`, which kills the two middle terms.
  rw [← hf0] at hg hL
  rw [iteratedDeriv_three_comp_of_apply_fderiv_eq_zero hg hf hL,
    iteratedDeriv_eq_zero_of_eventually_odd h even_two, hf0, hfv]
  simp

/-- A family that is odd near `(t, 0)` vanishes at `0` for all parameters near `t`. -/
theorem eventually_apply_zero_eq_zero_of_eventually_odd {S V W : Type*} [TopologicalSpace S]
    [TopologicalSpace V] [NegZeroClass V] [AddGroup W] [IsAddTorsionFree W] {g : S → V → W}
    {t : S} (h : ∀ᶠ p in 𝓝 (t, (0 : V)), g p.1 (-p.2) = -g p.1 p.2) :
    ∀ᶠ s in 𝓝 t, g s 0 = 0 := by
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually h] with s hs
  rw [id, neg_zero] at hs
  exact self_eq_neg.1 hs

/-- An antiderivative of a function that is odd about `c / 2` is even about `c / 2`. -/
theorem apply_const_sub_eq_of_hasDerivAt {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F F' : 𝕜 → E} {c : 𝕜} (hF : ∀ y, HasDerivAt F (F' y) y)
    (h : ∀ y, F' (c - y) = -F' y) (y : 𝕜) : F (c - y) = F y := by
  have := is_const_of_hasDerivAt_zero (f := fun y ↦ F (c - y) - F y) (fun y ↦
    (((hF (c - y)).comp_const_sub c y).fun_sub (hF y)).congr_deriv (by simp [h])) y (c / 2)
  rwa [sub_half, sub_self, sub_eq_zero] at this

/-- An antiderivative of a function that is even about `c / 2` is odd about `c / 2` if it vanishes
there. -/
theorem apply_const_sub_eq_neg_of_hasDerivAt {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {F F' : 𝕜 → E} {c : 𝕜} (hF : ∀ y, HasDerivAt F (F' y) y)
    (h : ∀ y, F' (c - y) = F' y) (h0 : F (c / 2) = 0) (y : 𝕜) : F (c - y) = -F y := by
  have := is_const_of_hasDerivAt_zero (f := fun y ↦ F (c - y) + F y) (fun y ↦
    (((hF (c - y)).comp_const_sub c y).fun_add (hF y)).congr_deriv (by simp [h])) y (c / 2)
  rwa [sub_half, h0, add_zero, ← eq_neg_iff_add_eq_zero] at this

end TauCeti

/-- The derivative at `0` of an even map between normed spaces vanishes over a field of
characteristic other than `2`, with no differentiability assumption (by totalization of
`fderiv`). -/
theorem Function.Even.fderiv_zero {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} (hf : f.Even) : fderiv 𝕜 f 0 = 0 := by
  have h := TauCeti.fderiv_comp_neg (𝕜 := 𝕜) f 0
  simp only [hf _, neg_zero] at h
  ext v
  have hv : fderiv 𝕜 f 0 v = -fderiv 𝕜 f 0 v := DFunLike.congr_fun h v
  have h2 : (2 : 𝕜) • fderiv 𝕜 f 0 v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 hv
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The derivative of an even function vanishes at `0` over a field of characteristic other than
`2`, with no differentiability assumption (by totalization of `deriv`). -/
theorem Function.Even.deriv_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : f.Even) : deriv f 0 = 0 := by
  rw [← fderiv_apply_one_eq_deriv, hf.fderiv_zero, zero_apply]
