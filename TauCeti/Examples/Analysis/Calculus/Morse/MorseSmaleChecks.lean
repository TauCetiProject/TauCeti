/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Smul
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.SplitModel
import Mathlib.Analysis.Normed.MulAction
import TauCeti.Analysis.Calculus.Gradient

/-!
# Checks for the Morse–Smale condition and its genericity

The genericity theorems for the Morse–Smale condition on a finite-dimensional real inner product
space (`TauCeti.exists_isMorseSmale_perturb` and the single-pair statement
`TauCeti.ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`)
perturb a function by compactly supported admissible functions. This file checks the conventions
of these statements on small examples.

* **The saddle `x² - y²` on the plane** (`TauCeti.Examples.MorseSmale.saddle`). Its gradient is
  `(2x, -2y)` (`TauCeti.Examples.MorseSmale.gradient_saddle`), so `-∇f = (-2x, 2y)` and its
  negative gradient flow is `(e^{-2t} x, e^{2t} y)`
  (`TauCeti.Examples.MorseSmale.negativeGradientFlow_saddle_apply`). The stable set of the origin
  is the `x`-axis and its unstable set the `y`-axis
  (`TauCeti.Examples.MorseSmale.stableSet_saddle_zero`,
  `TauCeti.Examples.MorseSmale.unstableSet_saddle_zero`). They span the plane, and this is the
  case `p = q` of the Morse–Smale condition, the only case for this function
  (`TauCeti.Examples.MorseSmale.isMorseSmale_saddle`). The function is twice the split quadratic
  model `(x² - y²) / 2`, which is Morse–Smale on every product of Hilbert spaces
  (`TauCeti.isMorseSmale_splitQuadratic`), and the Morse–Smale condition is invariant under
  rescaling (`TauCeti.isMorseSmale_const_smul_iff`).
* **No saddle connections.** Along a trajectory between two saddles of the plane, both of Morse
  index `1`, the unstable curve of the first and the stable curve of the second contain the flow
  direction, so their tangent lines coincide and do not span the plane. So a Morse–Smale function
  on the plane has no trajectory between two distinct saddles; this is the case of equal indices of
  `TauCeti.IsMorseSmale.unstableSet_inter_stableSet_eq_empty`.
* **The regularity threshold.** The single-pair statement needs `C^r` regularity with
  `r ≥ max(ind p - ind q, 0) + 2`, with the index difference truncated at `0` in `ℕ`. For two
  saddles this is `2`, and for `ind p = 0` and `ind q = 1` it is again `2`, not `-1 + 2 = 1`: the
  perturbed flow and its derivative in the parameter need `C²`.
* **Infinite dimensions.** On an infinite-dimensional normed space a continuous compactly supported
  function vanishes (`HasCompactSupport.eq_zero_or_finiteDimensional`), so every admissible
  perturbation is `0` there and the genericity theorems have no content: their finite-dimensional
  hypothesis is essential.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Theorem 2.2.5 and Lemma 2.2.8 (genericity of the Morse–Smale condition).
-/

public section

open Set
open scoped Gradient NNReal ENat

namespace TauCeti.Examples.MorseSmale

/-! ### The saddle `x² - y²` -/

/-- The saddle `f(x, y) = x² - y²` on the Euclidean plane. -/
noncomputable def saddle (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  z.fst ^ 2 - z.snd ^ 2

/-- Evaluation of the saddle. -/
@[simp]
theorem saddle_apply (z : WithLp 2 (ℝ × ℝ)) : saddle z = z.fst ^ 2 - z.snd ^ 2 :=
  (rfl)

/-- The saddle is twice the split quadratic model `(x² - y²) / 2`. -/
theorem saddle_eq_two_smul_splitQuadratic : saddle = (2 : ℝ) • splitQuadratic := by
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, saddle_apply, splitQuadratic_apply, Real.norm_eq_abs,
    sq_abs]
  ring

/-- The gradient of the saddle is `(2x, -2y)`, so `-∇f = (-2x, 2y)`. -/
theorem gradient_saddle (z : WithLp 2 (ℝ × ℝ)) :
    ∇ saddle z = WithLp.toLp 2 (2 * z.fst, -(2 * z.snd)) := by
  rw [saddle_eq_two_smul_splitQuadratic, gradient_const_smul, gradient_splitQuadratic]
  apply WithLp.ofLp_injective
  ext <;> simp

/-- The gradient of the saddle is `2`-Lipschitz: it is twice the gradient `(x, -y)` of the split
quadratic model, an isometry. -/
theorem lipschitzWith_gradient_saddle : LipschitzWith 2 (∇ saddle) := by
  have h : ∇ saddle = fun z ↦ (2 : ℝ) • ∇ (splitQuadratic (Eₛ := ℝ) (Eᵤ := ℝ)) z := by
    funext z
    simp [saddle_eq_two_smul_splitQuadratic, gradient_const_smul]
  rw [h]
  refine ((lipschitzWith_smul (β := WithLp 2 (ℝ × ℝ)) (2 : ℝ)).comp
    (lipschitzWith_gradient_splitQuadratic (Eₛ := ℝ) (Eᵤ := ℝ))).weaken ?_
  norm_num

/-- Statements about the negative gradient flow of the saddle reduce to the split quadratic model,
for any Lipschitz witness of the gradient. -/
private theorem saddle_of_two_smul_splitQuadratic
    {P : (g : WithLp 2 (ℝ × ℝ) → ℝ) → LipschitzWith 2 (∇ g) → Prop}
    (h : ∀ hg : LipschitzWith 2 (∇ ((2 : ℝ) • splitQuadratic (Eₛ := ℝ) (Eᵤ := ℝ))),
      P ((2 : ℝ) • splitQuadratic) hg) :
    P saddle lipschitzWith_gradient_saddle := by
  have key : ∀ (g : WithLp 2 (ℝ × ℝ) → ℝ) (hg : LipschitzWith 2 (∇ g)),
      g = (2 : ℝ) • splitQuadratic → P g hg := by
    rintro _ hg rfl
    exact h hg
  exact key _ _ saddle_eq_two_smul_splitQuadratic

/-- The negative gradient flow of the saddle is `(x, y) ↦ (e^{-2t} x, e^{2t} y)`. -/
theorem negativeGradientFlow_saddle_apply (t : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    negativeGradientFlow saddle lipschitzWith_gradient_saddle t z =
      WithLp.toLp 2 (Real.exp (-(2 * t)) * z.fst, Real.exp (2 * t) * z.snd) := by
  refine saddle_of_two_smul_splitQuadratic (P := fun g hg ↦ negativeGradientFlow g hg t z =
    WithLp.toLp 2 (Real.exp (-(2 * t)) * z.fst, Real.exp (2 * t) * z.snd)) fun hg ↦ ?_
  rw [negativeGradientFlow_const_smul 2 lipschitzWith_gradient_splitQuadratic hg,
    Flow.timeChange_apply, negativeGradientFlow_splitQuadratic, splitQuadraticFlow_apply]
  simp

/-- The stable set of the origin for the saddle is the `x`-axis. -/
theorem stableSet_saddle_zero :
    Flow.stableSet (negativeGradientFlow saddle lipschitzWith_gradient_saddle) 0 =
      {z | z.snd = 0} := by
  refine saddle_of_two_smul_splitQuadratic (P := fun g hg ↦
    Flow.stableSet (negativeGradientFlow g hg) 0 = {z | z.snd = 0}) fun hg ↦ ?_
  rw [negativeGradientFlow_const_smul 2 lipschitzWith_gradient_splitQuadratic hg,
    Flow.stableSet_timeChange _ two_pos, negativeGradientFlow_splitQuadratic,
    Flow.stableSet_splitQuadraticFlow_zero]

/-- The unstable set of the origin for the saddle is the `y`-axis. -/
theorem unstableSet_saddle_zero :
    Flow.unstableSet (negativeGradientFlow saddle lipschitzWith_gradient_saddle) 0 =
      {z | z.fst = 0} := by
  refine saddle_of_two_smul_splitQuadratic (P := fun g hg ↦
    Flow.unstableSet (negativeGradientFlow g hg) 0 = {z | z.fst = 0}) fun hg ↦ ?_
  rw [negativeGradientFlow_const_smul 2 lipschitzWith_gradient_splitQuadratic hg,
    Flow.unstableSet_timeChange _ two_pos, negativeGradientFlow_splitQuadratic,
    Flow.unstableSet_splitQuadraticFlow_zero]

/-- **The saddle is Morse–Smale.** Its only critical point is the origin, where the stable
`x`-axis and the unstable `y`-axis span the plane. -/
theorem isMorseSmale_saddle : IsMorseSmale saddle lipschitzWith_gradient_saddle :=
  saddle_of_two_smul_splitQuadratic (P := fun g hg ↦ IsMorseSmale g hg) fun hg ↦
    (isMorseSmale_const_smul_iff two_ne_zero lipschitzWith_gradient_splitQuadratic hg).2
      isMorseSmale_splitQuadratic

/-! ### No saddle connections on a Morse–Smale plane -/

/-- A `C²` Morse–Smale function on the plane has no trajectory between two distinct saddles, of
Morse index `1`. -/
example {f : EuclideanSpace ℝ (Fin 2) → ℝ} {K : ℝ≥0} {hf : LipschitzWith K (∇ f)}
    (hMS : IsMorseSmale f hf) (hfs : ContDiff ℝ 2 f) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q) (hpq : p ≠ q)
    (hp₁ : morseIndex f p = 1) (hq₁ : morseIndex f q = 1) :
    Flow.unstableSet (negativeGradientFlow f hf) p ∩
      Flow.stableSet (negativeGradientFlow f hf) q = ∅ :=
  hMS.unstableSet_inter_stableSet_eq_empty hp hq hfs hpq (hp₁.trans hq₁.symm).le

/-! ### The regularity threshold -/

/-- For two saddles the regularity threshold `max(ind p - ind q, 0) + 2` is `2`. -/
example : (((1 - 1 : ℕ) : WithTop ℕ∞) + 2) = 2 := by
  norm_num

/-- For `ind p = 0` and `ind q = 1` the truncated threshold is `2`, not `-1 + 2 = 1`. -/
example : (((0 - 1 : ℕ) : WithTop ℕ∞) + 2) = 2 ∧ ((-1 + 2 : ℤ) = 1) := by
  norm_num

/-! ### Infinite dimensions -/

/-- On an infinite-dimensional normed space every admissible perturbation vanishes. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f h : E → ℝ}
    (hh : IsAdmissiblePerturbation f h) (hE : ¬FiniteDimensional ℝ E) : h = 0 :=
  (hh.hasCompactSupport.eq_zero_or_finiteDimensional ℝ hh.contDiff.continuous).resolve_right hE

end TauCeti.Examples.MorseSmale
