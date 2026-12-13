/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.BirthDeath
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Even
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.Morse.Cerf.Trajectory

/-!
# The critical values at a birth

Let `g s : ℝ → ℝ` be a one-parameter family of functions of one variable with a birth–death point
at `(t, x)`: `(g t)'(x) = (g t)''(x) = 0`, `(g t)'''(x) > 0` and `∂ₛ (g s)'(x) < 0` at `s = t`.
This is the reduced family of a birth–death point after the splitting lemma
(`TauCeti.exists_normalized_splitting_chart_of_ker_eq_span_singleton`). For `s > t` close to `t`,
`g s` has exactly two critical points `p < q` near `x`, a local maximum and a local minimum
(`TauCeti.exists_pos_eventually_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve`), as the model
`y ↦ y³ / 3 - σ y` of `TauCeti.birthDeathPotential` has the two critical points `∓√σ` for `σ > 0`,
with the critical values `± 2 σ √σ / 3`.

Cerf's normal form says that near `(t, x)` the family is the model after a change of the
parameter `s ↦ σ(s)`, a change of the variable depending on `s`, and the addition of a constant
`c(s)`. A normal form preserves critical values, so `σ(s)` and `c(s)` are determined for `s > t`
by matching the critical values of `g s` with those of the model:

`g s p = 2 σ(s) √σ(s) / 3 + c(s)`, `g s q = -2 σ(s) √σ(s) / 3 + c(s)`.

This file proves that these `σ` and `c` extend smoothly across `s = t`, with `σ(t) = 0` and
`σ'(t) > 0`, so that `σ` is a genuine change of parameter
(`TauCeti.exists_contDiff_birthDeathPotential_add_eq`). A family of class `C^{2k + 8}` near
`(t, x)` gives `σ` and `c` of class `C^{k + 1}`; this regularity count is not optimal. The change of
the variable is constructed in `TauCeti.Analysis.Calculus.Morse.Cerf.NormalForm`.

## Proof

Translate `(t, x)` to the origin and fix `s > 0`. Hadamard division and Taylor's formula write
`(g s)'(a) = a² Q(a) + s M(s, a)` with `2 Q(0) = (g 0)'''(0) > 0` and `M(0, 0) = ∂ₛ (g s)'(0) < 0`.
In the blown-up coordinates `s = r²`, `a = r b`, the critical points are the zeros of
`b² Q(r b) + M(r², r b)`, which at `r = 0` has the simple zero `b₀ = √(-M(0, 0) / Q(0))`. The
implicit function theorem gives a smooth curve `β` of zeros with `β(0) = b₀`, and the two critical
points of `g (r²)` are `± r β(± r)`. The critical value `V(r) = g (r²) (r β(r))` at the second one
is smooth in `r`, and `V(-r)` is the critical value at the first one. Whitney's theorem on even
functions (`Function.Even.exists_contDiff_apply_sq_eq`) applied to the even and odd parts of `V`
writes

`V(r) = C(r²) + r³ W(r²)`

(`ContDiff.exists_contDiff_eq_apply_sq_add_pow_smul_apply_sq`), since `V'(0) = 0`. Differentiating
along the critical curve, where the partial derivative in the variable vanishes, gives
`3 W(0) = 2 b₀ ∂ₛ (g s)'(0) < 0`, by the symmetry of second derivatives. Then
`c = C` and `σ(s) = s (-(3/2) W(s))^{2/3}` match the critical values: `σ(s) √σ(s)` is
`-(3/2) s √s W(s)`, and `σ'(0) = (-(3/2) W(0))^{2/3} > 0`.

## Main results

* `TauCeti.deriv_eq_of_eventually_eq_apply_add`: translating a birth–death point to the origin,
  and changing the family away from it, does not change the derivatives describing it.
* `TauCeti.exists_contDiffAt_eventually_deriv_sq_mul_eq_zero`: the curve of critical points in the
  blown-up coordinates `t = r²`, `a = r b`.
* `TauCeti.exists_contDiff_birthDeathPotential_add_eq`: the critical values of a family near a
  birth are those of the birth–death model, for a smooth change of parameter and a smooth additive
  constant.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* H. Whitney, *Differentiable even functions*, Duke Math. J. **10** (1943), 159–160.
-/

public section

open Filter Function Set
open scoped Topology

namespace TauCeti

variable {g : ℝ → ℝ → ℝ}

/-! ### Derivatives of products with the variable -/

/-- The derivative of `x ↦ x * f x` is `f a + a f'(a)`. -/
private theorem hasDerivAt_mul_self {f : ℝ → ℝ} {a : ℝ} (hf : DifferentiableAt ℝ f a) :
    HasDerivAt (fun x ↦ x * f x) (f a + a * deriv f a) a := by
  convert (hasDerivAt_id' a).mul hf.hasDerivAt using 1
  ring

/-- The derivative of `x ↦ x * f x` at `0` is `f 0`. -/
private theorem deriv_mul_self_zero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    deriv (fun x ↦ x * f x) 0 = f 0 := by
  simpa using (hasDerivAt_mul_self hf).deriv

/-! ### Moving a birth–death point -/

/-- **Moving a birth–death point to the origin.** If `g' s a = g (t + s) (x + a)` for `(s, a)` near
the origin, then the derivatives describing a birth–death point, `(g' 0)'(0)`, `(g' 0)''(0)`,
`(g' 0)'''(0)` and `∂ₛ (g' s)'(0)` at `s = 0`, are those of `g` at `(t, x)`. -/
theorem deriv_eq_of_eventually_eq_apply_add {g' : ℝ → ℝ → ℝ} {t x : ℝ}
    (h : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), g' p.1 p.2 = g (t + p.1) (x + p.2)) :
    deriv (g' 0) 0 = deriv (g t) x ∧ deriv (deriv (g' 0)) 0 = deriv (deriv (g t)) x ∧
      deriv (deriv (deriv (g' 0))) 0 = deriv (deriv (deriv (g t))) x ∧
      deriv (fun s ↦ deriv (g' s) 0) 0 = deriv (fun s ↦ deriv (g s) x) t := by
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), g' s =ᶠ[𝓝 0] fun a ↦ g (t + s) (x + a) := by
    rw [nhds_prod_eq] at h
    exact h.curry
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (g' s) =ᶠ[𝓝 0] fun a ↦ deriv (g (t + s)) (x + a) :=
    hs.mono fun s hs ↦ hs.deriv.trans (.of_forall fun a ↦ deriv_comp_const_add ..)
  have hd1 : deriv (g' 0) =ᶠ[𝓝 0] fun a ↦ deriv (g t) (x + a) := by
    simpa using hd.self_of_nhds
  have hd2 : deriv (deriv (g' 0)) =ᶠ[𝓝 0] fun a ↦ deriv (deriv (g t)) (x + a) :=
    hd1.deriv.trans (.of_forall fun a ↦ deriv_comp_const_add ..)
  have hμ : (fun s ↦ deriv (g' s) 0) =ᶠ[𝓝 0] fun s ↦ deriv (g (t + s)) x :=
    hd.mono fun s hs ↦ by simpa using hs.eq_of_nhds
  refine ⟨by simpa using hd1.eq_of_nhds, by simpa using hd2.eq_of_nhds, ?_, ?_⟩
  · rw [hd2.deriv_eq, deriv_comp_const_add, add_zero]
  · rw [hμ.deriv_eq, deriv_comp_const_add (f := fun s ↦ deriv (g s) x), add_zero]

/-! ### The differential near a birth–death point -/

/-- **The differential at a birth–death point.** If `(g 0)'(0) = (g 0)''(0) = 0`, the partial
derivative `(g t)'(a)` is `a² Q(a) + t M(t, a)` with `2 Q(0) = (g 0)'''(0)` and
`M(0, 0) = ∂ₜ (g t)'(0)`: Hadamard division in the parameter, and the Taylor remainder of
`(g 0)'` at `0`. -/
private theorem exists_deriv_eq_sq_mul_add_mul {m : ℕ} (hg : ContDiff ℝ (m + 4 : ℕ) (uncurry g))
    (h1 : deriv (g 0) 0 = 0) (h2 : deriv (deriv (g 0)) 0 = 0) :
    ∃ (Q : ℝ → ℝ) (M : ℝ × ℝ → ℝ), ContDiff ℝ (m + 1 : ℕ) Q ∧ ContDiff ℝ (m + 1 : ℕ) M ∧
      (∀ t a, deriv (g t) a = a ^ 2 * Q a + t * M (t, a)) ∧
      2 * Q 0 = deriv (deriv (deriv (g 0))) 0 ∧
      M (0, 0) = deriv (fun t ↦ deriv (g t) 0) 0 := by
  set D : ℝ × ℝ → ℝ := fun p ↦ deriv (g p.1) p.2
  have hD : ContDiff ℝ (m + 3 : ℕ) D := by
    have h := ContDiff.fderiv (𝕜 := ℝ) (f := fun (p : ℝ × ℝ) (a : ℝ) ↦ g p.1 a) (g := Prod.snd)
      (m := (m + 4 : ℕ)) (n := (m + 3 : ℕ))
      (hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      (by norm_cast)
    exact h.clm_apply contDiff_const
  -- Hadamard division in the parameter.
  obtain ⟨M', hM', hM'eq⟩ := ContDiff.exists_contDiff_sub_eq_smul (P := ℝ) (k := (m + 2 : ℕ))
    (Φ := fun q : ℝ × ℝ ↦ D (q.2, q.1)) (by exact_mod_cast hD.comp (by fun_prop))
  -- The second-order vanishing of `(g 0)'` at `0`.
  obtain ⟨Q, hQ, hQeq, hQ0⟩ := ContDiff.exists_contDiff_eq_sq_smul (m := m) (f := deriv (g 0))
    (hD.comp (contDiff_const.prodMk contDiff_id)) h1 h2
  refine ⟨Q, fun p ↦ M' (p.2, p.1), hQ,
    (hM'.comp (contDiff_snd.prodMk contDiff_fst)).of_le (by norm_cast; omega), fun t a ↦ ?_,
    (smul_eq_mul _ _).symm.trans hQ0, ?_⟩
  · have h := hM'eq a t
    simp only [D, smul_eq_mul] at h
    rw [show deriv (g t) a = deriv (g 0) a + t * M' (a, t) by linarith, hQeq, smul_eq_mul]
  · have hM0 : (fun t ↦ deriv (g t) 0) = fun t ↦ t * M' (0, t) := by
      funext t
      have h := hM'eq 0 t
      simp only [D, smul_eq_mul] at h
      rw [← h, h1, sub_zero]
    have hMd : Differentiable ℝ M' := hM'.differentiable (by simp)
    rw [hM0, deriv_mul_self_zero (f := fun t ↦ M' (0, t)) (by fun_prop)]

/-- **The critical points in the blown-up coordinate.** If `(g t)'(a) = a² Q(a) + t M(t, a)` with
`Q(0) > 0 > M(0, 0)`, the substitution `t = r²`, `a = r b` turns the equation `(g t)'(a) = 0` into
`r² H(r, b) = 0` with `H(r, b) = b² Q(r b) + M(r², r b)`. Since `H(0, b) = Q(0) b² + M(0, 0)` has
the simple zero `b₀ = √(-M(0, 0) / Q(0))`, the implicit function theorem gives a curve `β` of
zeros of `H` through `(0, b₀)`, and `r β(r)` is a zero of `a ↦ a² Q(a) + r² M(r², a)` for every
small `r`. -/
private theorem exists_curve_sq_mul_add_mul_eq_zero {m : ℕ} {Q : ℝ → ℝ} {M : ℝ × ℝ → ℝ}
    (hQ : ContDiff ℝ (m + 1 : ℕ) Q) (hM : ContDiff ℝ (m + 1 : ℕ) M) (hQ0 : 0 < Q 0)
    (hM0 : M (0, 0) < 0) :
    ∃ β : ℝ → ℝ, ContDiffAt ℝ (m + 1 : ℕ) β 0 ∧ β 0 = √(-M (0, 0) / Q 0) ∧
      ∀ᶠ r in 𝓝 0, (r * β r) ^ 2 * Q (r * β r) + r ^ 2 * M (r ^ 2, r * β r) = 0 := by
  set b₀ := √(-M (0, 0) / Q 0)
  have hb₀ : 0 < b₀ := Real.sqrt_pos.2 (div_pos (neg_pos.2 hM0) hQ0)
  have hb₀sq : b₀ ^ 2 * Q 0 + M (0, 0) = 0 := by
    rw [Real.sq_sqrt (div_pos (neg_pos.2 hM0) hQ0).le]
    field_simp
    ring
  set H : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 * Q (p.1 * p.2) + M (p.1 ^ 2, p.1 * p.2)
  have hH : ContDiff ℝ (m + 1 : ℕ) H :=
    ((contDiff_snd.pow 2).mul (hQ.comp (contDiff_fst.mul contDiff_snd))).add
      (hM.comp ((contDiff_fst.pow 2).prodMk (contDiff_fst.mul contDiff_snd)))
  -- The partial derivative of `H` in `b` at `(0, b₀)` is `2 b₀ Q(0) ≠ 0`.
  have hHd : HasDerivAt (fun b ↦ H (0, b)) (2 * b₀ * Q 0) b₀ := by
    have h : (fun b ↦ H (0, b)) = fun b ↦ b ^ 2 * Q 0 + M (0, 0) := by
      funext b
      simp [H]
    rw [h]
    simpa using ((hasDerivAt_pow 2 b₀).mul_const (Q 0)).add_const (M (0, 0))
  have hfd : (fderiv ℝ H (0, b₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = 2 * b₀ * Q 0 :=
    ((hH.differentiable (by simp) (0, b₀)).hasFDerivAt.comp b₀
      (hasFDerivAt_prodMk_right (0 : ℝ) b₀)).hasDerivAt.unique hHd
  have hinv : (fderiv ℝ H (0, b₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have hc : 2 * b₀ * Q 0 ≠ 0 := by positivity
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hc),
      ContinuousLinearMap.ext_ring ?_⟩
    simp [hfd]
  have hcd : ContDiffAt ℝ (m + 1 : ℕ) H (0, b₀) := hH.contDiffAt
  refine ⟨hcd.implicitFunction (by simp) hinv, hcd.contDiffAt_implicitFunction _ _,
    hcd.implicitFunction_apply_self _ _, ?_⟩
  filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with r hr
  have h0 : H (0, b₀) = 0 := by simp [H, hb₀sq]
  set β := hcd.implicitFunction (by simp) hinv
  calc (r * β r) ^ 2 * Q (r * β r) + r ^ 2 * M (r ^ 2, r * β r) = r ^ 2 * H (r, β r) := by
        simp only [H]
        ring
    _ = 0 := by rw [hr, h0, mul_zero]

/-- **The critical curve at a birth.** At a birth–death point at the origin of a family of class
`C^{m + 4}` near the origin, with `(g 0)'(0) = (g 0)''(0) = 0` and `(g 0)'''(0) > 0 > ∂ₜ (g t)'(0)`,
there is a function `β` of class `C^{m + 1}` near `0` with `β(0) > 0` such that `r β(r)` is a
critical point of `g (r²)` for every small `r`: in the blown-up coordinates `t = r²`, `a = r b`, the
critical points of the family near the origin include the curve `b = β(r)`. -/
theorem exists_contDiffAt_eventually_deriv_sq_mul_eq_zero {m : ℕ}
    (hg : ContDiffAt ℝ (m + 4 : ℕ) (uncurry g) (0, 0)) (h1 : deriv (g 0) 0 = 0)
    (h2 : deriv (deriv (g 0)) 0 = 0) (h3 : 0 < deriv (deriv (deriv (g 0))) 0)
    (hμ : deriv (fun t ↦ deriv (g t) 0) 0 < 0) :
    ∃ β : ℝ → ℝ, ContDiffAt ℝ (m + 1 : ℕ) β 0 ∧ 0 < β 0 ∧
      ∀ᶠ r in 𝓝 0, deriv (g (r ^ 2)) (r * β r) = 0 := by
  -- Replace the family by a globally smooth one agreeing with it near the origin.
  obtain ⟨G, hG, -, hGg⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional _
  obtain ⟨e1, e2, e3, e4⟩ := deriv_eq_of_eventually_eq_apply_add (g' := fun s a ↦ G (s, a))
    (t := 0) (x := 0) (hGg.mono fun p hp ↦ by rw [zero_add, zero_add]; exact hp)
  obtain ⟨Q, M, hQ, hM, hfac, hQ0, hM0⟩ := exists_deriv_eq_sq_mul_add_mul (g := fun s a ↦ G (s, a))
    hG (e1.trans h1) (e2.trans h2)
  have hQpos : 0 < Q 0 := by linarith
  have hMneg : M (0, 0) < 0 := by rw [hM0, e4]; exact hμ
  obtain ⟨β, hβ, hβ0, hcurve⟩ := exists_curve_sq_mul_add_mul_eq_zero hQ hM hQpos hMneg
  refine ⟨β, hβ, hβ0 ▸ Real.sqrt_pos.2 (div_pos (neg_pos.2 hMneg) hQpos), ?_⟩
  have hT : Tendsto (fun r : ℝ ↦ (r ^ 2, r * β r)) (𝓝 0) (𝓝 (0, 0)) := by
    have h : ContinuousAt (fun r : ℝ ↦ (r ^ 2, r * β r)) 0 :=
      (continuousAt_id.pow 2).prodMk (continuousAt_id.mul hβ.continuousAt)
    simpa using h.tendsto
  filter_upwards [hcurve, hT.eventually hGg.eventuallyEq_nhds] with r hr hrG
  have hd : deriv (fun b ↦ G (r ^ 2, b)) (r * β r) = deriv (g (r ^ 2)) (r * β r) :=
    (hrG.comp_tendsto ((by fun_prop : Continuous fun b : ℝ ↦ (r ^ 2, b)).tendsto _)).deriv_eq
  rw [← hd, hfac, hr]

/-! ### The critical value along the critical curve -/

/-- **The critical value along the critical curve.** Let `r ↦ (r², r β(r))` be a curve of critical
points of the family, `(g (r²))'(r β(r)) = 0`. The critical value `V(r) = g (r²) (r β(r))` has
derivative `2 r P(r)`, where `P(r) = ∂ₜ g (r², r β(r))`, since the partial derivative in the space
variable vanishes along the curve; and `P'(0) = β(0) ∂ₜ (g t)'(0)`, by the symmetry of the
second derivative. -/
private theorem criticalValue_hasDerivAt {m : ℕ} (hg : ContDiff ℝ (m + 4 : ℕ) (uncurry g))
    {β : ℝ → ℝ} (hβ : ContDiffAt ℝ (m + 1 : ℕ) β 0)
    (hcrit : ∀ᶠ r in 𝓝 0, deriv (g (r ^ 2)) (r * β r) = 0) :
    ContDiffAt ℝ (m + 1 : ℕ) (fun r ↦ g (r ^ 2) (r * β r)) 0 ∧
      (∀ᶠ r in 𝓝 0, HasDerivAt (fun r ↦ g (r ^ 2) (r * β r))
        (2 * r * fderiv ℝ (uncurry g) (r ^ 2, r * β r) (1, 0)) r) ∧
      HasDerivAt (fun r ↦ fderiv ℝ (uncurry g) (r ^ 2, r * β r) (1, 0))
        (β 0 * deriv (fun t ↦ deriv (g t) 0) 0) 0 := by
  have hGd : Differentiable ℝ (uncurry g) := hg.differentiable (by simp)
  -- The derivative of a slice `g t` is the partial derivative of `uncurry g`.
  have hpart : ∀ t a, deriv (g t) a = fderiv ℝ (uncurry g) (t, a) (0, 1) := fun t a ↦
    deriv_slice_right_eq_fderiv_apply_zero_one (hGd _) ((hGd _).comp a (by fun_prop))
  have hG2 : Differentiable ℝ (fderiv ℝ (uncurry g)) :=
    (hg.fderiv_right (m := (m + 3 : ℕ)) (by norm_cast)).differentiable (by simp)
  have hγ : ∀ᶠ r in 𝓝 0, HasDerivAt (fun r ↦ (r ^ 2, r * β r)) (2 * r, β r + r * deriv β r) r := by
    filter_upwards [hβ.eventually (by simp)] with r hr
    simpa using (hasDerivAt_pow 2 r).prodMk (hasDerivAt_mul_self (hr.differentiableAt (by simp)))
  refine ⟨hg.contDiffAt.of_le (by norm_cast; omega) |>.comp 0
      ((contDiffAt_id.pow 2).prodMk (contDiffAt_id.mul hβ)), ?_, ?_⟩
  · filter_upwards [hγ, hcrit] with r hr hr0
    have h := (hGd _).hasFDerivAt.comp_hasDerivAt r hr
    rw [hpart] at hr0
    have hv : ((2 * r, β r + r * deriv β r) : ℝ × ℝ) =
        (2 * r) • ((1, 0) : ℝ × ℝ) + (β r + r * deriv β r) • ((0, 1) : ℝ × ℝ) := by simp
    refine h.congr_deriv ?_
    rw [hv, map_add, map_smul, map_smul, hr0]
    simp
  · have h0 := hγ.self_of_nhds
    simp only [mul_zero, zero_mul, add_zero] at h0
    -- The derivatives of fixed partial derivatives of `uncurry g` along curves.
    have hP := ((hG2 _).hasFDerivAt.comp_hasDerivAt 0 h0).clm_apply
      (hasDerivAt_const 0 ((1, 0) : ℝ × ℝ))
    have hμ := ((hG2 _).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).clm_apply (hasDerivAt_const 0 ((0, 1) : ℝ × ℝ))
    simp only [comp_apply, map_zero, add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hP hμ
    have hμ' : deriv (fun t ↦ deriv (g t) 0) 0 =
        fderiv ℝ (fderiv ℝ (uncurry g)) (0, 0) (1, 0) (0, 1) := by
      rw [show (fun t ↦ deriv (g t) 0) = fun t ↦ fderiv ℝ (uncurry g) (t, 0) (0, 1) from
        funext fun t ↦ hpart t 0]
      exact hμ.deriv
    have hsymm := (hg.contDiffAt (x := (0, 0))).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast (by omega : 2 ≤ m + 4))
    have hv : ((0, β 0) : ℝ × ℝ) = β 0 • ((0, 1) : ℝ × ℝ) := by simp
    convert hP using 1
    rw [hμ', hv, map_smul, smul_apply, hsymm, smul_eq_mul]

/-- **The leading odd coefficient of the critical value.** If `V(r) = C(r²) + r³ W(r²)` with `W` of
class `C¹` and `V'(r) = 2 r P(r)` near `0`, then `3 W(0) = 2 P'(0)`: the odd part `r³ W(r²)` of `V`
has derivative `r (P(r) - P(-r))`, so `3 W(r²) + 2 r² W'(r²) = (P(r) - P(-r)) / r` for small
`r ≠ 0`, and both sides converge as `r → 0`. -/
private theorem three_mul_eq_two_mul_of_hasDerivAt {V P C W : ℝ → ℝ} {p' : ℝ}
    (hW : ContDiff ℝ 1 W) (hVCW : ∀ r, V r = C (r ^ 2) + r ^ 3 * W (r ^ 2))
    (hVd : ∀ᶠ r in 𝓝 0, HasDerivAt V (2 * r * P r) r) (hP : HasDerivAt P p' 0) :
    3 * W 0 = 2 * p' := by
  have hWd : Differentiable ℝ W := hW.differentiable one_ne_zero
  -- The slope of `D(r) = P(r) - P(-r)` at `0` tends to `2 P'(0)`.
  have hD : HasDerivAt (fun r ↦ P r - P (-r)) (2 * p') 0 := by
    have hP' : HasDerivAt P p' (-0) := by simpa using hP
    have h : HasDerivAt (fun r ↦ P r - P (-r)) (p' - p' * -1) 0 :=
      hP.sub (hP'.comp (0 : ℝ) (hasDerivAt_neg 0))
    exact h.congr_deriv (by ring)
  have hL : Tendsto (fun r ↦ 3 * W (r ^ 2) + 2 * r ^ 2 * deriv W (r ^ 2)) (𝓝[≠] 0)
      (𝓝 (3 * W 0)) := by
    have hc : Continuous fun r : ℝ ↦ 3 * W (r ^ 2) + 2 * r ^ 2 * deriv W (r ^ 2) := by
      have := hWd.continuous
      have := hW.continuous_deriv le_rfl
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hVd' : ∀ᶠ r in 𝓝 0, HasDerivAt V (2 * -r * P (-r)) (-r) :=
    (continuous_neg.tendsto' 0 0 neg_zero).eventually hVd
  have heq : (fun r ↦ 3 * W (r ^ 2) + 2 * r ^ 2 * deriv W (r ^ 2)) =ᶠ[𝓝[≠] 0]
      fun r ↦ r⁻¹ • ((P (0 + r) - P (-(0 + r))) - (P 0 - P (-0))) := by
    filter_upwards [nhdsWithin_le_nhds (hVd.and hVd'), self_mem_nhdsWithin] with r ⟨h₁, h₂⟩ hr
    -- Two derivatives of the odd part `V r - V (-r) = 2 r³ W(r²)`.
    have hodd : (fun r ↦ V r - V (-r)) = fun r ↦ 2 * (r ^ 3 * W (r ^ 2)) := by
      funext r
      rw [hVCW, hVCW]
      ring_nf
    have hd₁ : HasDerivAt (fun r ↦ V r - V (-r)) (2 * r * P r - 2 * -r * P (-r) * -1) r :=
      h₁.sub (h₂.comp r (hasDerivAt_neg r))
    have hd₂ := ((hasDerivAt_pow 3 r).mul ((hWd (r ^ 2)).hasDerivAt.comp r
      (hasDerivAt_pow 2 r))).const_mul 2
    rw [hodd] at hd₁
    have h := hd₁.unique hd₂
    simp only [Function.comp_apply, Nat.cast_ofNat] at h
    have hr : r ≠ 0 := hr
    simp only [smul_eq_mul, zero_add, neg_zero, sub_self, sub_zero]
    rw [eq_inv_mul_iff_mul_eq₀ hr]
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hr)
    linear_combination (norm := ring_nf) -h
  exact tendsto_nhds_unique (hL.congr' heq) (by simpa using hD.tendsto_slope_zero)

/-! ### The parameter of the normal form -/

/-- **The parameter matching an odd coefficient.** If `W(0) < 0`, the function
`σ(t) = t (-(3/2) W(t))^{2/3}` is as smooth as `W` near `0`, vanishes at `0` with positive
derivative, and for small `t ≥ 0` the critical values `∓ 2 σ √σ / 3` of the birth–death potential
`x³ / 3 - σ x` at `±√σ` are `± t √t W(t)`. -/
private theorem exists_contDiff_two_mul_mul_sqrt_div_three_eq {k : ℕ} {W : ℝ → ℝ}
    (hW : ContDiff ℝ (k + 1 : ℕ) W) (hW0 : W 0 < 0) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ (k + 1 : ℕ) σ ∧ σ 0 = 0 ∧ 0 < deriv σ 0 ∧
      ∀ᶠ t in 𝓝 0, 0 ≤ t → 2 * σ t * √(σ t) / 3 = -(√t ^ 3 * W t) := by
  set X : ℝ → ℝ := fun y ↦ -(3 / 2) * W y
  have hX : ContDiff ℝ (k + 1 : ℕ) X := contDiff_const.mul hW
  have hX0 : 0 < X 0 := by simp only [X]; linarith
  set Y : ℝ → ℝ := fun y ↦ X y ^ (3⁻¹ : ℝ)
  have hY : ContDiffAt ℝ (k + 1 : ℕ) Y 0 := hX.contDiffAt.rpow_const_of_ne hX0.ne'
  have hσ₀ : ContDiffAt ℝ (k + 1 : ℕ) (fun y ↦ y * Y y ^ 2) 0 := contDiffAt_id.mul (hY.pow 2)
  obtain ⟨σ, hσ, -, hσeq⟩ := hσ₀.exists_contDiff_eventuallyEq_of_finiteDimensional (k + 1)
  refine ⟨σ, hσ, by simpa using hσeq.eq_of_nhds, ?_, ?_⟩
  · rw [hσeq.deriv_eq, deriv_mul_self_zero ((hY.pow 2).differentiableAt (by simp))]
    exact pow_pos (Real.rpow_pos_of_pos hX0 _) 2
  · filter_upwards [hσeq, (hX.continuous.tendsto 0).eventually_const_lt hX0] with t hσt hXt ht
    have hYt : 0 < Y t := Real.rpow_pos_of_pos hXt _
    have hY3 : Y t ^ 3 = X t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXt.le]
      norm_num
    have hsq : √(σ t) = √t * Y t := by
      rw [hσt, Real.sqrt_mul ht, Real.sqrt_sq hYt.le]
    have hst := Real.sq_sqrt ht
    rw [hsq, hσt]
    simp only [X] at hY3
    linear_combination (2 / 3 * t * √t) * hY3 + (√t * W t) * hst

/-! ### The critical values at a birth -/

/-- **The critical curve and its critical value.** At a birth–death point of a `C^{2k + 8}` family,
with `(g 0)'''(0) > 0 > ∂ₜ (g t)'(0)`, the critical points of `g (r²)` near `0` include `r β(r)`
for a continuous `β` with `β(0) > 0`, and the critical value there is `C(r²) + r³ W(r²)` with `C` of
class `C^{k + 2}`, `W` of class `C^{k + 1}` and `W(0) < 0`. Moreover `(g t)'(0) < 0` for small
`t > 0`. -/
private theorem exists_criticalCurve {k : ℕ} (hg : ContDiff ℝ (2 * k + 8 : ℕ) (uncurry g))
    (h1 : deriv (g 0) 0 = 0) (h2 : deriv (deriv (g 0)) 0 = 0)
    (h3 : 0 < deriv (deriv (deriv (g 0))) 0) (hμ : deriv (fun t ↦ deriv (g t) 0) 0 < 0) :
    ∃ β C W : ℝ → ℝ, ContDiff ℝ (k + 2 : ℕ) C ∧ ContDiff ℝ (k + 1 : ℕ) W ∧ W 0 < 0 ∧
      0 < β 0 ∧ ContinuousAt β 0 ∧ (∀ᶠ t in 𝓝[>] 0, deriv (g t) 0 < 0) ∧
      ∀ᶠ r in 𝓝 0, deriv (g (r ^ 2)) (r * β r) = 0 ∧
        g (r ^ 2) (r * β r) = C (r ^ 2) + r ^ 3 * W (r ^ 2) := by
  have hg' : ContDiff ℝ (2 * k + 4 + 4 : ℕ) (uncurry g) := by
    rwa [show 2 * k + 4 + 4 = 2 * k + 8 by omega]
  obtain ⟨Q, M, -, hM, hfac, -, hM0⟩ := exists_deriv_eq_sq_mul_add_mul hg' h1 h2
  have hMneg : M (0, 0) < 0 := hM0 ▸ hμ
  obtain ⟨β, hβ, hβpos, hcrit⟩ :=
    exists_contDiffAt_eventually_deriv_sq_mul_eq_zero hg'.contDiffAt h1 h2 h3 hμ
  obtain ⟨hVc, hVd, hP⟩ := criticalValue_hasDerivAt hg' hβ hcrit
  obtain ⟨V, hV, -, hVeq⟩ := hVc.exists_contDiff_eventuallyEq_of_finiteDimensional _
  have hVd' : ∀ᶠ r in 𝓝 0, HasDerivAt V
      (2 * r * fderiv ℝ (uncurry g) (r ^ 2, r * β r) (1, 0)) r := by
    filter_upwards [hVd, hVeq.eventuallyEq_nhds] with r hr hr'
    exact hr.congr_of_eventuallyEq hr'
  have hV0 : deriv V 0 = 0 := by simpa using hVd'.self_of_nhds.deriv
  obtain ⟨C, W, hC, hW, hVCW⟩ :=
    ContDiff.exists_contDiff_eq_apply_sq_add_pow_smul_apply_sq (k := k + 1) (f := V) hV hV0
  have hW0 := three_mul_eq_two_mul_of_hasDerivAt (hW.of_le (by simp)) (fun r ↦ by
    simpa using hVCW r) hVd' hP
  refine ⟨β, C, W, hC, hW, by nlinarith [mul_pos hβpos (neg_pos.2 hμ)], hβpos,
    hβ.continuousAt, ?_, ?_⟩
  · have hMc : ContinuousAt (fun t ↦ M (t, 0)) 0 := (hM.continuous.comp (by fun_prop)).continuousAt
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hMc.eventually_lt
      continuousAt_const hMneg)] with t ht hMt
    rw [hfac]
    simpa using mul_neg_of_pos_of_neg ht hMt
  · filter_upwards [hcrit, hVeq] with r hr hr'
    exact ⟨hr, by rw [← hr', hVCW, smul_eq_mul]⟩

/-- If the zeros of `φ` in `(-r₀, r₀)` are `p₀ < 0 < q₀`, then for `r ≤ r₀` and any zeros
`p < 0 < q` of `φ` in `(-r, r)`, the zeros of `φ` in `(-r, r)` are exactly `p` and `q`. -/
private theorem setOf_eq_pair_of_subset {φ : ℝ → ℝ} {r r₀ p q p₀ q₀ : ℝ} (hrr₀ : r ≤ r₀)
    (hset : {y ∈ Ioo (-r₀) r₀ | φ y = 0} = {p₀, q₀}) (hp₀ : p₀ < 0) (hq₀ : 0 < q₀)
    (hp : p ∈ Ioo (-r) r) (hq : q ∈ Ioo (-r) r) (hp0 : p < 0) (hq0 : 0 < q) (hφp : φ p = 0)
    (hφq : φ q = 0) : {y ∈ Ioo (-r) r | φ y = 0} = {p, q} := by
  have hsub : Ioo (-r) r ⊆ Ioo (-r₀) r₀ := Ioo_subset_Ioo (neg_le_neg hrr₀) hrr₀
  have hmem : ∀ y ∈ Ioo (-r) r, φ y = 0 → y = p₀ ∨ y = q₀ := fun y hy hφy ↦ by
    have h : y ∈ ({p₀, q₀} : Set ℝ) := by
      rw [← hset]
      exact ⟨hsub hy, hφy⟩
    simpa using h
  have hpp : p = p₀ := (hmem p hp hφp).resolve_right fun h ↦ by linarith
  have hqq : q = q₀ := (hmem q hq hφq).resolve_left fun h ↦ by linarith
  ext y
  constructor
  · rintro ⟨hy, hφy⟩
    rcases hmem y hy hφy with rfl | rfl
    exacts [Or.inl hpp.symm, Or.inr hqq.symm]
  · rintro (rfl | rfl)
    exacts [⟨hp, hφp⟩, ⟨hq, hφq⟩]

/-- **The critical values at a birth, at the origin.** This is
`TauCeti.exists_contDiff_birthDeathPotential_add_eq` at `(t, x) = (0, 0)`. -/
private theorem exists_contDiff_birthDeathPotential_add_eq_zero {k : ℕ}
    (hg : ContDiff ℝ (2 * k + 8 : ℕ) (uncurry g)) (h1 : deriv (g 0) 0 = 0)
    (h2 : deriv (deriv (g 0)) 0 = 0) (h3 : 0 < deriv (deriv (deriv (g 0))) 0)
    (hμ : deriv (fun t ↦ deriv (g t) 0) 0 < 0) :
    ∃ σ c : ℝ → ℝ, ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧ σ 0 = 0 ∧
      0 < deriv σ 0 ∧ ∀ᶠ r in 𝓝[>] 0, ∀ᶠ t in 𝓝[>] 0, ∃ p q, p < q ∧
        {y ∈ Ioo (-r) r | deriv (g t) y = 0} = {p, q} ∧
        g t p = birthDeathPotential (σ t) (-√(σ t)) + c t ∧
        g t q = birthDeathPotential (σ t) √(σ t) + c t := by
  obtain ⟨β, C, W, hC, hW, hW0, hβ0, hβc, hneg, hev⟩ := exists_criticalCurve hg h1 h2 h3 hμ
  obtain ⟨σ, hσ, hσ0, hσd, hσev⟩ := exists_contDiff_two_mul_mul_sqrt_div_three_eq hW hW0
  obtain ⟨r₀, hr₀, hpair⟩ := exists_pos_eventually_setOf_deriv_eq_zero_eq_pair_and_isIntegralCurve
    (hg.contDiffAt.of_le (by exact_mod_cast (by omega : 3 ≤ 2 * k + 8))) h1 h2 h3
  refine ⟨σ, C, hσ, hC.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2)), hσ0, hσd, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r ⟨hr, hrr₀⟩
  -- Along `t → 0⁺`, the square roots `±√t` tend to `0`, and so do the critical points `±√t β(±√t)`.
  have hs : Tendsto (fun t : ℝ ↦ √t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs' : Tendsto (fun t : ℝ ↦ -√t) (𝓝[>] 0) (𝓝 0) := by simpa using hs.neg
  have hβs := hβc.tendsto.comp hs
  have hβs' := hβc.tendsto.comp hs'
  have hq : Tendsto (fun t ↦ √t * β √t) (𝓝[>] 0) (𝓝 0) := by simpa using hs.mul hβs
  have hp : Tendsto (fun t ↦ -√t * β (-√t)) (𝓝[>] 0) (𝓝 0) := by simpa using hs'.mul hβs'
  filter_upwards [hq.eventually (Ioo_mem_nhds (neg_neg_of_pos hr) hr),
    hp.eventually (Ioo_mem_nhds (neg_neg_of_pos hr) hr), hβs.eventually_const_lt hβ0,
    hβs'.eventually_const_lt hβ0, self_mem_nhdsWithin, nhdsWithin_le_nhds hσev, hneg,
    nhdsWithin_le_nhds hpair, hs.eventually hev, hs'.eventually hev] with t hqr hpr hβq hβp ht
    hσt hgt hpairt ⟨hcq, hvq⟩ ⟨hcp, hvp⟩
  simp only [comp_apply] at hβq hβp
  have ht0 : 0 < t := ht
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht0.le
  rw [hsq] at hcq hvq
  rw [neg_sq, hsq] at hcp hvp
  have hq0 : 0 < √t * β √t := mul_pos (Real.sqrt_pos.2 ht0) hβq
  have hp0 : -√t * β (-√t) < 0 := by
    rw [neg_mul]
    exact neg_neg_of_pos (mul_pos (Real.sqrt_pos.2 ht0) hβp)
  obtain ⟨p₀, q₀, hp₀, hq₀, hset, -⟩ := hpairt hgt
  simp only [zero_sub, zero_add] at hp₀ hq₀ hset
  refine ⟨-√t * β (-√t), √t * β √t, by linarith, setOf_eq_pair_of_subset hrr₀ hset hp₀.2 hq₀.1
    hpr hqr hp0 hq0 hcp hcq, ?_, ?_⟩
  · rw [hvp, birthDeathPotential_neg_sqrt, hσt ht0.le]
    ring
  · rw [hvq, birthDeathPotential_sqrt, hσt ht0.le]
    ring

/-- **The critical values at a birth, for a globally smooth family.** This is
`TauCeti.exists_contDiff_birthDeathPotential_add_eq` for a family that is `C^{2k + 8}`
everywhere, deduced from the case of the origin by translation. -/
private theorem exists_contDiff_birthDeathPotential_add_eq_of_contDiff {k : ℕ} {t x : ℝ}
    (hg : ContDiff ℝ (2 * k + 8 : ℕ) (uncurry g)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hμ : deriv (fun s ↦ deriv (g s) x) t < 0) :
    ∃ σ c : ℝ → ℝ, ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧ σ t = 0 ∧
      0 < deriv σ t ∧ ∀ᶠ r in 𝓝[>] 0, ∀ᶠ s in 𝓝[>] t, ∃ p q, p < q ∧
        {y ∈ Ioo (x - r) (x + r) | deriv (g s) y = 0} = {p, q} ∧
        g s p = birthDeathPotential (σ s) (-√(σ s)) + c s ∧
        g s q = birthDeathPotential (σ s) √(σ s) + c s := by
  -- Translate the birth–death point to the origin.
  set g' : ℝ → ℝ → ℝ := fun s a ↦ g (t + s) (x + a)
  have hg' : ContDiff ℝ (2 * k + 8 : ℕ) (uncurry g') :=
    hg.comp ((contDiff_const.add contDiff_fst).prodMk (contDiff_const.add contDiff_snd))
  obtain ⟨e1, e2, e3, e4⟩ :=
    deriv_eq_of_eventually_eq_apply_add (g' := g') (.of_forall fun _ ↦ rfl)
  obtain ⟨σ, c, hσ, hc, hσ0, hσd, hev⟩ := exists_contDiff_birthDeathPotential_add_eq_zero hg'
    (e1.trans h1) (e2.trans h2) (e3 ▸ h3) (e4 ▸ hμ)
  have htend : Tendsto (fun s ↦ s - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right t).tendsto' t 0 (sub_self t)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs ↦ sub_pos.2 hs⟩
  refine ⟨fun s ↦ σ (s - t), fun s ↦ c (s - t), hσ.comp (contDiff_id.sub contDiff_const),
    hc.comp (contDiff_id.sub contDiff_const), by simpa using hσ0, by
      simpa [deriv_comp_sub_const] using hσd, ?_⟩
  filter_upwards [hev] with r hr
  filter_upwards [htend.eventually hr] with s ⟨p, q, hpq, hset, hp, hq⟩
  have hs : t + (s - t) = s := add_sub_cancel t s
  simp only [g', hs] at hp hq hset
  refine ⟨x + p, x + q, by linarith, ?_, hp, hq⟩
  ext y
  have hy := Set.ext_iff.1 hset (y - x)
  simp only [mem_Ioo, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    deriv_comp_const_add, add_sub_cancel] at hy ⊢
  rw [show (y - x = p ↔ y = x + p) by constructor <;> intro h <;> linarith,
    show (y - x = q ↔ y = x + q) by constructor <;> intro h <;> linarith] at hy
  rw [← hy]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h₃⟩

/-- **The critical values at a birth match Cerf's model.** Let `g s : ℝ → ℝ` be a one-parameter
family of functions of one variable, jointly of class `C^{2k + 8}`, with a birth–death point at
`(t, x)`: `(g t)'(x) = (g t)''(x) = 0`, `(g t)'''(x) > 0` and `∂ₛ (g s)'(x) < 0` at `s = t`. Then
there are a parameter change `σ` with `σ(t) = 0` and `σ'(t) > 0` and a function `c`, both of class
`C^{k + 1}`, such that for every `s > t` close to `t` the two critical points `p < q` of `g s` near
`x` have the critical values of the birth–death model `y ↦ y³ / 3 - σ(s) y` at its critical points
`∓√σ(s)`, shifted by `c(s)`:

`g s p = 2 σ(s) √σ(s) / 3 + c(s)`, `g s q = -2 σ(s) √σ(s) / 3 + c(s)`.

These two equations determine `σ(s) ≥ 0` and `c(s)` for `s > t`, so `σ` and `c` are the parameter
and the additive constant of any normal form `g s (φ s y) = y³ / 3 - σ(s) y + c(s)` of the family
near `(t, x)`; their smoothness across `s = t`, where the two critical values merge, is the content
of this theorem. The signs of `(g t)'''(x)` and of `∂ₛ (g s)'(x)` are those of the model; the
other cases reduce to this one by `y ↦ -y` and `s ↦ -s`. -/
theorem exists_contDiff_birthDeathPotential_add_eq {k : ℕ} {t x : ℝ}
    (hg : ContDiffAt ℝ (2 * k + 8 : ℕ) (uncurry g) (t, x)) (h1 : deriv (g t) x = 0)
    (h2 : deriv (deriv (g t)) x = 0) (h3 : 0 < deriv (deriv (deriv (g t))) x)
    (hμ : deriv (fun s ↦ deriv (g s) x) t < 0) :
    ∃ σ c : ℝ → ℝ, ContDiff ℝ (k + 1 : ℕ) σ ∧ ContDiff ℝ (k + 1 : ℕ) c ∧ σ t = 0 ∧
      0 < deriv σ t ∧ ∀ᶠ r in 𝓝[>] 0, ∀ᶠ s in 𝓝[>] t, ∃ p q, p < q ∧
        {y ∈ Ioo (x - r) (x + r) | deriv (g s) y = 0} = {p, q} ∧
        g s p = birthDeathPotential (σ s) (-√(σ s)) + c s ∧
        g s q = birthDeathPotential (σ s) √(σ s) + c s := by
  -- Replace the family by a globally smooth one agreeing with it near `(t, x)`.
  obtain ⟨G, hG, -, hGeq⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional _
  obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff.1 hGeq
  have hloc : ∀ s, |s - t| < ε → ∀ a, |a - x| < ε → (fun b ↦ G (s, b)) =ᶠ[𝓝 a] g s := by
    intro s hs a ha
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (show dist a x < ε by
      rwa [Real.dist_eq]))] with b hb
    exact hεG (by rw [Prod.dist_eq, Real.dist_eq]; exact max_lt hs hb)
  have hd : ∀ s, |s - t| < ε → ∀ a, |a - x| < ε → deriv (fun b ↦ G (s, b)) a = deriv (g s) a :=
    fun s hs a ha ↦ (hloc s hs a ha).deriv_eq
  have htx := hloc t (by simpa using hε) x (by simpa using hε)
  have hμ' : (fun s ↦ deriv (fun b ↦ G (s, b)) x) =ᶠ[𝓝 t] fun s ↦ deriv (g s) x := by
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    exact hd s (by rwa [← Real.dist_eq]) x (by simpa using hε)
  obtain ⟨σ, c, hσ, hc, hσ0, hσd, hev⟩ :=
    exists_contDiff_birthDeathPotential_add_eq_of_contDiff (g := fun s b ↦ G (s, b)) hG
      (htx.deriv_eq ▸ h1) (htx.deriv.deriv_eq ▸ h2) (htx.deriv.deriv.deriv_eq ▸ h3)
      (hμ'.deriv_eq ▸ hμ)
  refine ⟨σ, c, hσ, hc, hσ0, hσd, ?_⟩
  filter_upwards [hev, Ioo_mem_nhdsGT hε] with r hr hrε
  filter_upwards [hr, Ioo_mem_nhdsGT (show t < t + ε by linarith)] with s ⟨p, q, hpq, hset, hp, hq⟩
    hs
  have hsε : |s - t| < ε := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hIoo : ∀ y ∈ Ioo (x - r) (x + r), |y - x| < ε := fun y hy ↦ by
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hrε.2]
  have hset' : {y ∈ Ioo (x - r) (x + r) | deriv (g s) y = 0} =
      {y ∈ Ioo (x - r) (x + r) | deriv (fun b ↦ G (s, b)) y = 0} := by
    ext y
    exact and_congr_right fun hy ↦ by rw [hd s hsε y (hIoo y hy)]
  have hmem : ∀ y ∈ ({p, q} : Set ℝ), |y - x| < ε := fun y hy ↦ by
    rw [← hset] at hy
    exact hIoo y hy.1
  refine ⟨p, q, hpq, hset'.trans hset, ?_, ?_⟩
  · rw [← hp, (hloc s hsε p (hmem p (by simp))).eq_of_nhds]
  · rw [← hq, (hloc s hsε q (hmem q (by simp))).eq_of_nhds]

end TauCeti
