/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial cutoffs built from the smooth transition function

For the smooth transition function `ψ = Real.smoothTransition` and constants `a`, `b` and `c`,
the **radial cutoff** `x ↦ ψ(a + b ‖x - c‖²)` on a real inner product space is a smooth function
of the distance to `c`. Taking `b > 0` gives a cutoff that vanishes near `c` and is one far away,
and `b < 0` one that is one near `c` and vanishes far away. This file records its smoothness, its
derivative, its support, and the decay of its derivative like `‖x - c‖⁻¹` uniformly in `b`, which
bounds the cutoffs of cylindrical ends uniformly in the height. The same facts are stated for
the radial cutoff read through a continuous linear map, as for a radial cutoff on `ℂ` read in
real coordinates through `Complex.equivRealProdCLM`.

## Main declarations

* `Real.smoothTransition.contDiff_add_mul_norm_sub_sq` and
  `Real.smoothTransition.hasFDerivAt_add_mul_norm_sub_sq`: on a real inner product space the radial
  cutoff `x ↦ ψ(a + b ‖x - c‖²)` is smooth, with derivative `ψ'(a + b ‖x - c‖²) b 2 ⟪x - c, ·⟫`.
* `Real.smoothTransition.fderiv_add_mul_norm_sub_sq_eq_zero`: its derivative vanishes where its
  argument lies outside `(0, 1)`.
* `Real.smoothTransition.norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_le`:
  `‖x - c‖ ‖d(ψ(a + b ‖x - c‖²))‖ ≤ 2 L (1 + |a|)` for a bound `L` of `ψ'`, uniformly in `b`.
* `Real.smoothTransition.tsupport_add_mul_norm_sub_sq_subset`: it is supported where
  `0 ≤ a + b ‖x - c‖²`.
* `Real.smoothTransition.contDiff_add_mul_norm_sub_sq_comp`,
  `Real.smoothTransition.fderiv_add_mul_norm_sub_sq_comp`,
  `Real.smoothTransition.fderiv_add_mul_norm_sub_sq_comp_eq_zero` and
  `Real.smoothTransition.norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_comp_le`: the same for the
  radial cutoff read through a continuous linear map `A`, with the bound
  `‖A y - c‖ ‖d(ψ(a + b ‖A y - c‖²))‖ ≤ 2 L (1 + |a|) ‖A‖`.
-/

public section

namespace Real.smoothTransition

/-- The radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` is supported where its argument is nonnegative. -/
theorem tsupport_add_mul_norm_sub_sq_subset {E : Type*} [SeminormedAddCommGroup E] (c : E)
    (a b : ℝ) :
    tsupport (fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) ⊆
      {x | 0 ≤ a + b * ‖x - c‖ ^ 2} := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const (by fun_prop))
  by_contra h
  exact hx (zero_of_nonpos (not_le.1 h).le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` is smooth. -/
theorem contDiff_add_mul_norm_sub_sq (c : E) (a b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2) :=
  smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))))

/-- The derivative of the radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` at `x` is
`ψ'(a + b ‖x - c‖²) b 2 ⟪x - c, ·⟫`. -/
theorem hasFDerivAt_add_mul_norm_sub_sq (c : E) (a b : ℝ) (x : E) :
    HasFDerivAt (fun y ↦ smoothTransition (a + b * ‖y - c‖ ^ 2))
      (deriv smoothTransition (a + b * ‖x - c‖ ^ 2) • b • 2 • innerSL ℝ (x - c)) x := by
  simpa using (((hasFDerivAt_id x).sub_const c).norm_sq.const_mul b |>.const_add a).smoothTransition

/-- The radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` has derivative zero where its argument lies outside
`(0, 1)`, since `ψ'` vanishes there. -/
theorem fderiv_add_mul_norm_sub_sq_eq_zero {c : E} {a b : ℝ} {x : E}
    (h : a + b * ‖x - c‖ ^ 2 ≤ 0 ∨ 1 ≤ a + b * ‖x - c‖ ^ 2) :
    fderiv ℝ (fun y ↦ smoothTransition (a + b * ‖y - c‖ ^ 2)) x = 0 := by
  rw [(hasFDerivAt_add_mul_norm_sub_sq c a b x).fderiv]
  rcases h with h | h
  · rw [deriv_of_nonpos h, zero_smul]
  · rw [deriv_of_one_le h, zero_smul]

/-- The derivative of the radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` decays like `‖x - c‖⁻¹`, with a
constant depending only on `a` and a bound `L` for `ψ'`, uniformly in `b`. -/
theorem norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_le {L : ℝ}
    (hL : ∀ t, ‖deriv smoothTransition t‖ ≤ L) (c : E) (a b : ℝ) (x : E) :
    ‖x - c‖ * ‖fderiv ℝ (fun y ↦ smoothTransition (a + b * ‖y - c‖ ^ 2)) x‖ ≤
      2 * L * (1 + |a|) := by
  set g := a + b * ‖x - c‖ ^ 2
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  by_cases hg : g ≤ 0 ∨ 1 ≤ g
  · rw [fderiv_add_mul_norm_sub_sq_eq_zero hg, norm_zero, mul_zero]
    positivity
  push Not at hg
  -- Where `ψ'` does not vanish, `0 < g < 1`, so `|b| ‖x - c‖² ≤ 1 + |a|`.
  have hbw : |b| * ‖x - c‖ ^ 2 ≤ 1 + |a| := by
    have : |b * ‖x - c‖ ^ 2| ≤ 1 + |a| := by
      rw [abs_le]
      constructor <;> cases abs_cases a <;> nlinarith [hg.1, hg.2]
    rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x - c‖ ^ 2)] at this
  rw [(hasFDerivAt_add_mul_norm_sub_sq c a b x).fderiv]
  have hnorm : ‖deriv smoothTransition g • b • (2 : ℕ) • innerSL ℝ (x - c)‖ ≤
      L * (|b| * (2 * ‖x - c‖)) := by
    have h₂ : ‖(2 : ℕ) • innerSL ℝ (x - c)‖ ≤ 2 * ‖x - c‖ := by
      refine norm_nsmul_le.trans ?_
      rw [Nat.cast_ofNat, innerSL_apply_norm]
    rw [norm_smul, norm_smul, ← Real.norm_eq_abs b]
    exact mul_le_mul (hL _) (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)) (by positivity) hL0
  calc ‖x - c‖ * ‖deriv smoothTransition g • b • (2 : ℕ) • innerSL ℝ (x - c)‖
      ≤ ‖x - c‖ * (L * (|b| * (2 * ‖x - c‖))) := by gcongr
    _ = 2 * L * (|b| * ‖x - c‖ ^ 2) := by ring
    _ ≤ 2 * L * (1 + |a|) := by gcongr

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` read through a continuous linear map is smooth. -/
theorem contDiff_add_mul_norm_sub_sq_comp (A : F →L[ℝ] E) (c : E) (a b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n ((fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) ∘ A) :=
  (contDiff_add_mul_norm_sub_sq c a b).comp A.contDiff

/-- The derivative of the radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` read through a continuous linear
map `A` is that of the radial cutoff, composed with `A`. -/
theorem fderiv_add_mul_norm_sub_sq_comp (A : F →L[ℝ] E) (c : E) (a b : ℝ) (y : F) :
    fderiv ℝ ((fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) ∘ A) y =
      (fderiv ℝ (fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) (A y)).comp A :=
  ((hasFDerivAt_add_mul_norm_sub_sq c a b (A y)).differentiableAt.hasFDerivAt.comp y
    A.hasFDerivAt).fderiv

/-- The radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` read through a continuous linear map `A` has
derivative zero where its argument lies outside `(0, 1)`. -/
theorem fderiv_add_mul_norm_sub_sq_comp_eq_zero (A : F →L[ℝ] E) {c : E} {a b : ℝ} {y : F}
    (h : a + b * ‖A y - c‖ ^ 2 ≤ 0 ∨ 1 ≤ a + b * ‖A y - c‖ ^ 2) :
    fderiv ℝ ((fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) ∘ A) y = 0 := by
  rw [fderiv_add_mul_norm_sub_sq_comp, fderiv_add_mul_norm_sub_sq_eq_zero h,
    ContinuousLinearMap.zero_comp]

/-- The derivative of the radial cutoff `x ↦ ψ(a + b ‖x - c‖²)` read through a continuous linear
map `A` decays like `‖A y - c‖⁻¹`, with a constant depending only on `a`, `‖A‖` and a bound `L`
for `ψ'`, uniformly in `b`. -/
theorem norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_comp_le {L : ℝ}
    (hL : ∀ t, ‖deriv smoothTransition t‖ ≤ L) (A : F →L[ℝ] E) (c : E) (a b : ℝ) (y : F) :
    ‖A y - c‖ * ‖fderiv ℝ ((fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) ∘ A) y‖ ≤
      2 * L * (1 + |a|) * ‖A‖ := by
  rw [fderiv_add_mul_norm_sub_sq_comp]
  calc ‖A y - c‖ * ‖(fderiv ℝ (fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) (A y)).comp A‖
      ≤ ‖A y - c‖ * (‖fderiv ℝ (fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) (A y)‖ * ‖A‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖A y - c‖ * ‖fderiv ℝ (fun x ↦ smoothTransition (a + b * ‖x - c‖ ^ 2)) (A y)‖ * ‖A‖ :=
        (mul_assoc _ _ _).symm
    _ ≤ 2 * L * (1 + |a|) * ‖A‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_le hL c a b (A y))
          (norm_nonneg _)

end Real.smoothTransition
