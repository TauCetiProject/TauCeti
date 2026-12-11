/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Struve.Lommel
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Calculus.DSlope.Analytic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.OnePair
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# The Lommel function `S_{μ,ν}`

The Lommel function `S_{μ,ν}` is the solution of the inhomogeneous Bessel equation with power
forcing,

`w′′ + w′/z + (1 − ν²/z²) w = z^{μ−1}`

(DLMF 11.9.1), obtained from `s_{μ,ν}` (`Complex.lommelSmallS`) by adding a solution of Bessel's
equation (DLMF 11.9.5):

`S_{μ,ν}(z) = s_{μ,ν}(z) + 2^{μ−1} Γ(a) Γ(b) (sin(½(μ − ν)π) J_ν(z) − cos(½(μ − ν)π) Y_ν(z))`,

with `a = ½(μ − ν + 1)` and `b = ½(μ + ν + 1)`. This formula is `Complex.lommelCapitalSFormula`.
At the exceptional parameters `μ ± ν ∈ {−1, −3, −5, …}`, where `a` or `b` is a pole of `Γ`, the
Lommel function `Complex.lommelCapitalS` is defined as the limit of the formula in `μ`. For `z`
in the slit plane these singularities are removable; elsewhere (for instance at `z = 0`, where
the formula may diverge) the value at the exceptional parameters is unspecified.

## Main results

* `Complex.analyticAt_uncurry_lommelCapitalS`: `S_{μ,ν}(z)` is jointly analytic in `μ` and in `z`
  in the slit plane; in particular `μ ↦ S_{μ,ν}(z)` is entire
  (`Complex.differentiable_lommelCapitalS`), and it is the limit of the formula at every `μ`
  (`Complex.tendsto_lommelCapitalSFormula`).
* `Complex.lommelCapitalS_neg`: the symmetry `S_{μ,−ν} = S_{μ,ν}` (DLMF 11.9.6).
* `Complex.lommelCapitalS_ode`: Lommel's equation (DLMF 11.9.1), at all parameters, on the slit
  plane.
* `Complex.lommelCapitalS_add_two`: `S_{μ+2,ν}(z) = z^{μ+1} − ((μ + 1)² − ν²) S_{μ,ν}(z)`, at all
  parameters, on the slit plane (Gradshteyn–Ryzhik 8.575).

## Proof outline

With the Lommel kernel `L_{a,b}` (`Complex.lommelKernel` at `σ = −1`), the formula is
`2^{μ−1} Γ(a) Γ(b) N(a, b, z)` with the numerator
`N(a, b, z) = L_{a,b}(z) − cos(aπ) J_{b−a}(z) − sin(aπ) Y_{b−a}(z)`. Throughout, `z` is in the
slit plane. The numerator vanishes at `a = −n`, where the series of `L_{−n,b}` reduces to that of
`(−1)ⁿ J_{b+n}`, and it is symmetric in `a` and `b`, by the connection formulas
`Complex.besselJ_neg_left` and `Complex.besselY_neg_left`. So at every `μ₀` the numerator
vanishes to at least the order of the pole of `Γ(a) Γ(b)`, and the formula is, near `μ₀`, an
analytic function times an iterated divided difference in `μ` of the numerator, which is jointly
analytic by `TauCeti.analyticAt_dslope_update`. Lommel's equation and the recurrence hold at the
regular parameters by those of `s_{μ,ν}`, `J_ν` and `Y_ν`, and extend to the exceptional ones by
continuity in `μ`.

The numerator and the extension by continuity are adapted from B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file `DLMF/Struve/Lommel.lean` (`lommelNumerator`,
`lommelCapital_parameter_limit`, `lommelCapital_ode`, `lommelCapital_add_two`), with AI
assistance (Claude); the joint analyticity replaces its locally uniform limits.

## References

* *NIST Digital Library of Mathematical Functions*, §11.9, <https://dlmf.nist.gov/11.9>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §3.10.1.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  8.570–8.577.
-/

public section

noncomputable section

open Filter
open scoped Real Topology

namespace Complex

/-- The right side of DLMF 11.9.5,
`s_{μ,ν}(z) + 2^{μ−1} Γ(a) Γ(b) (sin(½(μ − ν)π) J_ν(z) − cos(½(μ − ν)π) Y_ν(z))` with
`a = ½(μ − ν + 1)`, `b = ½(μ + ν + 1)`. It is the Lommel function `S_{μ,ν}` at the regular
parameters `μ ± ν ∉ {−1, −3, −5, …}`. -/
def lommelCapitalSFormula (μ ν z : ℂ) : ℂ :=
  lommelSmallS μ ν z + 2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
    (sin ((μ - ν) * π / 2) * besselJ ν z - cos ((μ - ν) * π / 2) * besselY ν z)

open scoped Classical in
/-- The Lommel function `S_{μ,ν}(z)` (DLMF 11.9.5): the formula
`Complex.lommelCapitalSFormula` at the regular parameters, and `limUnder` of the formula in `μ`
at the exceptional parameters `μ ± ν ∈ {−1, −3, −5, …}`. For `z` in the slit plane this limit
exists (`Complex.tendsto_lommelCapitalSFormula`); otherwise, e.g. for `lommelCapitalS (-1) 0 0`,
the value is unspecified. -/
def lommelCapitalS (μ ν z : ℂ) : ℂ :=
  if ∃ n : ℕ, μ - ν = -(2 * n + 1) ∨ μ + ν = -(2 * n + 1) then
    limUnder (𝓝[≠] μ) (fun μ' => lommelCapitalSFormula μ' ν z)
  else lommelCapitalSFormula μ ν z

/-- The defining formula `Complex.lommelCapitalSFormula`. -/
theorem lommelCapitalSFormula_def (μ ν z : ℂ) :
    lommelCapitalSFormula μ ν z =
      lommelSmallS μ ν z + 2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
        (sin ((μ - ν) * π / 2) * besselJ ν z - cos ((μ - ν) * π / 2) * besselY ν z) :=
  (rfl)

/-- At the regular parameters `μ ± ν ∉ {−1, −3, −5, …}`, the Lommel function `S_{μ,ν}` is given
by the formula DLMF 11.9.5. -/
theorem lommelCapitalS_eq_lommelCapitalSFormula {μ ν : ℂ}
    (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) (z : ℂ) :
    lommelCapitalS μ ν z = lommelCapitalSFormula μ ν z := by
  have h : ¬∃ n : ℕ, μ - ν = -(2 * n + 1) ∨ μ + ν = -(2 * n + 1) := by
    rintro ⟨n, hn | hn⟩
    exacts [h₁ n hn, h₂ n hn]
  rw [lommelCapitalS, ite_eq_right h]

/-! ### The numerator -/

/-- The numerator `N(a, b, z) = L_{a,b}(z) − cos(aπ) J_{b−a}(z) − sin(aπ) Y_{b−a}(z)` of the
formula, with the Lommel kernel `L_{a,b}` at `σ = −1`. -/
private def lommelNumerator (a b z : ℂ) : ℂ :=
  lommelKernel (-1) a b z - (cos (a * π) * besselJ (b - a) z + sin (a * π) * besselY (b - a) z)

/-- The formula as `2^{μ−1} Γ(a) Γ(b) N(a, b, z)`. -/
private theorem lommelCapitalSFormula_eq (μ ν z : ℂ) :
    lommelCapitalSFormula μ ν z = 2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) *
      Gamma ((μ + ν + 1) / 2) * lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z := by
  have hν : (μ + ν + 1) / 2 - (μ - ν + 1) / 2 = ν := by ring
  have he : (μ - ν + 1) / 2 * π = (μ - ν) * π / 2 + π / 2 := by ring
  have hab : (μ - ν + 1) / 2 + (μ + ν + 1) / 2 = μ + 1 := by ring
  have ha : (μ - ν + 1) / 2 + 1 = (μ - ν + 3) / 2 := by ring
  have hb : (μ + ν + 1) / 2 + 1 = (μ + ν + 3) / 2 := by ring
  rw [lommelCapitalSFormula, lommelNumerator, hν, he, cos_add_pi_div_two, sin_add_pi_div_two,
    lommelSmallS_def, lommelKernel_def, hab, ha, hb, neg_one_mul]
  ring

/-- For `z ≠ 0`, the numerator vanishes at `a = −n`: the series of `L_{−n,b}` is that of
`(−1)ⁿ J_{b+n}`. -/
private theorem lommelNumerator_neg_natCast (n : ℕ) (b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    lommelNumerator (-n) b z = 0 := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h1 : -(n : ℂ) + 1 = 1 - n := by ring
  have h2 : b + 1 + n = b - -n + 1 := by ring
  have hp : (z / 2) ^ (b - -n) = (z / 2) ^ (-n + b) * (z / 2) ^ (2 * n) := by
    rw [← cpow_natCast, ← cpow_add _ _ hz2]
    push_cast
    ring_nf
  have hc : cos (-(n : ℂ) * π) = (-1) ^ n := by
    have h := cos_int_mul_pi n
    push_cast at h
    rw [neg_mul, cos_neg, h, zpow_natCast]
  have hs : sin (-(n : ℂ) * π) = 0 := by rw [neg_mul, sin_neg, sin_nat_mul_pi, neg_zero]
  rw [lommelNumerator, lommelKernel_def, h1, regularizedHGFun_one_pair_one_sub_natCast, h2, hc, hs,
    besselJ_def]
  beta_reduce
  rw [hp, neg_one_mul, neg_pow, pow_mul]
  ring

/-- The numerator is symmetric in its parameters, by the connection formulas for `J_{−ν}` and
`Y_{−ν}`. -/
private theorem lommelNumerator_comm (a b z : ℂ) :
    lommelNumerator a b z = lommelNumerator b a z := by
  have hs : sin (b * π) = sin (a * π + (b - a) * π) := by ring_nf
  have hc : cos (b * π) = cos (a * π + (b - a) * π) := by ring_nf
  rw [lommelNumerator, lommelNumerator, lommelKernel_comm, show a - b = -(b - a) by ring,
    besselJ_neg_left, besselY_neg_left, hs, hc, sin_add, cos_add]
  linear_combination (cos (a * π) * besselJ (b - a) z + sin (a * π) * besselY (b - a) z) *
    sin_sq_add_cos_sq ((b - a) * π)

/-- The symmetry `S_{μ,−ν} = S_{μ,ν}` of the formula DLMF 11.9.5. -/
theorem lommelCapitalSFormula_neg (μ ν z : ℂ) :
    lommelCapitalSFormula μ (-ν) z = lommelCapitalSFormula μ ν z := by
  rw [lommelCapitalSFormula_eq, lommelCapitalSFormula_eq, sub_neg_eq_add, ← sub_eq_add_neg,
    lommelNumerator_comm]
  ring

/-- The symmetry `S_{μ,−ν} = S_{μ,ν}` of the Lommel function (DLMF 11.9.6). -/
@[simp]
theorem lommelCapitalS_neg (μ ν z : ℂ) : lommelCapitalS μ (-ν) z = lommelCapitalS μ ν z := by
  unfold lommelCapitalS
  simp only [lommelCapitalSFormula_neg]
  split_ifs with h h' h'
  · rfl
  · refine absurd (h.imp fun n hn => ?_) h'
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at hn
    exact hn.symm
  · refine absurd (h'.imp fun n hn => ?_) h
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    exact hn.symm
  · rfl

/-! ### The order of the poles of `Γ(a) Γ(b)` -/

open scoped Classical in
/-- Near any `μ₀`, `1/Γ(½(μ + c))` is `(μ − μ₀)^m q(μ)` with `q` analytic and nonzero at `μ₀`,
where `m = 1` if `½(μ₀ + c)` is a pole of `Γ` and `m = 0` otherwise. -/
private theorem exists_inv_Gamma_eq_pow_mul (c μ₀ : ℂ) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q μ₀ ∧
    q μ₀ ≠ 0 ∧ ∀ μ, (Gamma ((μ + c) / 2))⁻¹ =
      (μ - μ₀) ^ (if ∃ n : ℕ, (μ₀ + c) / 2 = -n then 1 else 0) * q μ := by
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    refine ⟨fun μ => (ascPochhammer ℂ n).eval ((μ + c) / 2) *
      (Gamma ((μ + c) / 2 + (n + 1 : ℕ)))⁻¹ / 2, ?_, ?_, fun μ => ?_⟩
    · refine Differentiable.analyticAt (Differentiable.div_const (Differentiable.mul ?_ ?_) _) _
      · exact (Polynomial.differentiable (ascPochhammer ℂ n)).comp (by fun_prop)
      · exact differentiable_one_div_Gamma.comp (by fun_prop)
    · have h1 : -(n : ℂ) + (n + 1 : ℕ) = 1 := by push_cast; ring
      have h2 : (descPochhammer ℂ n).eval (n : ℂ) ≠ 0 := by
        rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
        exact_mod_cast n.factorial_ne_zero
      simp only [hn, h1, Gamma_one, inv_one, mul_one, ascPochhammer_eval_neg_eq_descPochhammer]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2) two_ne_zero
    · have h1 : (μ + c) / 2 + n = (μ - μ₀) / 2 := by linear_combination hn
      rw [inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast _ (n + 1),
        ascPochhammer_succ_eval, h1]
      ring
  · simp only [not_exists] at h
    refine ⟨fun μ => (Gamma ((μ + c) / 2))⁻¹,
      (differentiable_one_div_Gamma.comp (by fun_prop)).analyticAt _,
      inv_ne_zero (Gamma_ne_zero h), fun μ => by simp⟩

/-- `μ − ν = −(2n + 1)` exactly when `a = ½(μ − ν + 1) = −n`, and `1/Γ(a)` vanishes there. -/
private theorem inv_Gamma_eq_zero_of_sub {μ ν : ℂ} {n : ℕ} (h : μ - ν = -(2 * n + 1)) :
    (Gamma ((μ + (1 - ν)) / 2))⁻¹ = 0 := by
  rw [show (μ + (1 - ν)) / 2 = -n by linear_combination h / 2, Gamma_neg_nat_eq_zero, inv_zero]

/-- `μ + ν = −(2n + 1)` exactly when `b = ½(μ + ν + 1) = −n`, and `1/Γ(b)` vanishes there. -/
private theorem inv_Gamma_eq_zero_of_add {μ ν : ℂ} {n : ℕ} (h : μ + ν = -(2 * n + 1)) :
    (Gamma ((μ + (1 + ν)) / 2))⁻¹ = 0 := by
  rw [show (μ + (1 + ν)) / 2 = -n by linear_combination h / 2, Gamma_neg_nat_eq_zero, inv_zero]

/-- The exceptional parameters are isolated: near any `μ₀`, every `μ ≠ μ₀` is regular. -/
private theorem eventually_regular (ν μ₀ : ℂ) : ∀ᶠ μ in 𝓝[≠] μ₀,
    (∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, μ + ν ≠ -(2 * n + 1) := by
  obtain ⟨qA, hqA, hqA0, hA⟩ := exists_inv_Gamma_eq_pow_mul (1 - ν) μ₀
  obtain ⟨qB, hqB, hqB0, hB⟩ := exists_inv_Gamma_eq_pow_mul (1 + ν) μ₀
  filter_upwards [nhdsWithin_le_nhds (hqA.continuousAt.eventually_ne hqA0),
    nhdsWithin_le_nhds (hqB.continuousAt.eventually_ne hqB0), self_mem_nhdsWithin]
    with μ hμA hμB hμ
  have hx : ∀ m : ℕ, (μ - μ₀) ^ m ≠ 0 := fun m => pow_ne_zero _ (sub_ne_zero.2 hμ)
  refine ⟨fun n h => ?_, fun n h => ?_⟩
  · exact mul_ne_zero (hx _) hμA ((hA μ).symm.trans (inv_Gamma_eq_zero_of_sub h))
  · exact mul_ne_zero (hx _) hμB ((hB μ).symm.trans (inv_Gamma_eq_zero_of_add h))

/-! ### Joint analyticity of the divided differences of the numerator -/

/-- The divided difference in the first variable of a function on `ℂ × ℂ` analytic at `p` and at
`(c, p.2)` is analytic at `p`: `TauCeti.analyticAt_dslope_update` transported to `ℂ × ℂ`. -/
private theorem analyticAt_dslope_fst {f : ℂ × ℂ → ℂ} {c : ℂ} {p : ℂ × ℂ}
    (hp : AnalyticAt ℂ f p) (hc : AnalyticAt ℂ f (c, p.2)) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => dslope (fun w => f (w, q.2)) c q.1) p := by
  let e := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  have he : ∀ (q : ℂ × ℂ) (w : ℂ), e (Function.update (e.symm q) 0 w) = (w, q.2) := by
    intro q w
    simp [e]
  have h := TauCeti.analyticAt_dslope_update (f := f ∘ e) (x := e.symm p) 0 c
    ((by simpa using hp : AnalyticAt ℂ f (e (e.symm p))).comp
      ((e : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ).analyticAt _))
    ((by simpa [he] using hc : AnalyticAt ℂ f (e (Function.update (e.symm p) 0 c))).comp
      ((e : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ).analyticAt _))
  refine (h.comp ((e.symm : ℂ × ℂ →L[ℂ] (Fin 2 → ℂ)).analyticAt p)).congr
    (Eventually.of_forall fun q => ?_)
  simp [e]

/-- Along `a = ½(μ − ν + 1)`, `b = ½(μ + ν + 1)`, the numerator is jointly analytic in `μ` and in
`z` in the slit plane. -/
private theorem analyticAt_lommelNumerator_path (ν : ℂ) {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ
      (fun q : ℂ × ℂ => lommelNumerator ((q.1 - ν + 1) / 2) ((q.1 + ν + 1) / 2) q.2) p := by
  have hν : ∀ μ : ℂ, (μ + ν + 1) / 2 - (μ - ν + 1) / 2 = ν := fun μ => by ring
  simp only [lommelNumerator, hν]
  have hfst : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
  have hL := (analyticAt_uncurry_lommelKernel (-1)
    (p := ((p.1 - ν + 1) / 2, (p.1 + ν + 1) / 2, p.2)) hp).comp
    (f := fun q : ℂ × ℂ => ((q.1 - ν + 1) / 2, (q.1 + ν + 1) / 2, q.2))
    ((((hfst.sub analyticAt_const).add analyticAt_const).div_const).prod
      ((((hfst.add analyticAt_const).add analyticAt_const).div_const).prod analyticAt_snd))
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => cos ((q.1 - ν + 1) / 2 * π)) p :=
    (Differentiable.analyticAt (f := fun μ => cos ((μ - ν + 1) / 2 * π)) (by fun_prop) p.1).comp
      analyticAt_fst
  have hs : AnalyticAt ℂ (fun q : ℂ × ℂ => sin ((q.1 - ν + 1) / 2 * π)) p :=
    (Differentiable.analyticAt (f := fun μ => sin ((μ - ν + 1) / 2 * π)) (by fun_prop) p.1).comp
      analyticAt_fst
  exact hL.sub ((hc.mul ((analyticAt_besselJ ν hp).comp analyticAt_snd)).add
    (hs.mul ((analyticOnNhd_besselY ν p.2 hp).comp analyticAt_snd)))

/-- For fixed `z` in the slit plane, the numerator is differentiable in `(a, b)`. -/
private theorem differentiableAt_lommelNumerator {z : ℂ} (hz : z ∈ slitPlane) (p : ℂ × ℂ) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => lommelNumerator q.1 q.2 z) p := by
  have hz0 := slitPlane_ne_zero hz
  have hL := (analyticAt_uncurry_lommelKernel (-1) (p := (p.1, p.2, z)) hz).comp
    (f := fun q : ℂ × ℂ => (q.1, q.2, z))
    (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hJ : Differentiable ℂ fun q : ℂ × ℂ => besselJ (q.2 - q.1) z :=
    (differentiable_besselJ_left hz0).comp (by fun_prop)
  have hY : Differentiable ℂ fun q : ℂ × ℂ => besselY (q.2 - q.1) z :=
    (differentiable_besselY_left hz0).comp (by fun_prop)
  exact hL.differentiableAt.sub ((DifferentiableAt.mul (by fun_prop) (hJ p)).add
    (DifferentiableAt.mul (by fun_prop) (hY p)))

/-- For `z ≠ 0`, the numerator vanishes when `a` or `b` is a pole of `Γ`. -/
private theorem lommelNumerator_eq_zero {a b z : ℂ} (hz : z ≠ 0)
    (h : (∃ n : ℕ, a = -n) ∨ ∃ n : ℕ, b = -n) : lommelNumerator a b z = 0 := by
  rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact lommelNumerator_neg_natCast n b hz
  · rw [lommelNumerator_comm]
    exact lommelNumerator_neg_natCast n a hz

/-- A function of `(a, b)` differentiable at `(a₀, b₀)` and vanishing on the lines `a = a₀` and
`b = b₀` has zero derivative along `μ ↦ (½(μ − ν + 1), ½(μ + ν + 1))` where this passes through
`(a₀, b₀)`: its gradient vanishes there. -/
private theorem deriv_comp_path_eq_zero {g : ℂ × ℂ → ℂ} {a₀ b₀ : ℂ}
    (hg : DifferentiableAt ℂ g (a₀, b₀)) (ha : ∀ b, g (a₀, b) = 0) (hb : ∀ a, g (a, b₀) = 0)
    {ν μ₀ : ℂ} (hA : (μ₀ - ν + 1) / 2 = a₀) (hB : (μ₀ + ν + 1) / 2 = b₀) :
    deriv (fun μ => g ((μ - ν + 1) / 2, (μ + ν + 1) / 2)) μ₀ = 0 := by
  have hg' := hg.hasFDerivAt
  have h₁ : fderiv ℂ g (a₀, b₀) (1, 0) = 0 := by
    have h := hg'.comp_hasDerivAt a₀ ((hasDerivAt_id' a₀).prodMk (hasDerivAt_const a₀ b₀))
    rw [show g ∘ (fun a => (a, b₀)) = fun _ => 0 from funext hb] at h
    exact h.unique (hasDerivAt_const _ _)
  have h₂ : fderiv ℂ g (a₀, b₀) (0, 1) = 0 := by
    have h := hg'.comp_hasDerivAt b₀ ((hasDerivAt_const b₀ a₀).prodMk (hasDerivAt_id' b₀))
    rw [show g ∘ (fun b => (a₀, b)) = fun _ => 0 from funext ha] at h
    exact h.unique (hasDerivAt_const _ _)
  have hpath : HasDerivAt (fun μ => ((μ - ν + 1) / 2, (μ + ν + 1) / 2))
      ((1 / 2 : ℂ) • ((1 : ℂ), (0 : ℂ)) + (1 / 2 : ℂ) • ((0 : ℂ), (1 : ℂ))) μ₀ := by
    convert ((((hasDerivAt_id' μ₀).sub_const ν).add_const 1).div_const 2).prodMk
      ((((hasDerivAt_id' μ₀).add_const ν).add_const 1).div_const 2) using 1
    simp
  subst hA hB
  have h := hg'.comp_hasDerivAt μ₀ hpath
  rw [map_add, map_smul, map_smul, h₁, h₂, smul_zero, add_zero] at h
  exact h.deriv

open scoped Classical in
/-- Near `μ₀`, the numerator along `a = ½(μ − ν + 1)`, `b = ½(μ + ν + 1)` is `(μ − μ₀)^m D(μ, z)`
with `D` jointly analytic, where `m` counts the parameters `a`, `b` that are poles of `Γ` at
`μ₀`: an iterated divided difference in `μ`. -/
private theorem exists_lommelNumerator_eq_pow_mul (ν μ₀ : ℂ) : ∃ D : ℂ × ℂ → ℂ,
    (∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D q) ∧ ∀ μ, ∀ z ∈ slitPlane,
      lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z =
        (μ - μ₀) ^ ((if ∃ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n then 1 else 0) +
          (if ∃ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n then 1 else 0)) * D (μ, z) := by
  set F := fun q : ℂ × ℂ => lommelNumerator ((q.1 - ν + 1) / 2) ((q.1 + ν + 1) / 2) q.2
  have hF : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ F q :=
    fun q hq => analyticAt_lommelNumerator_path ν hq
  set D₁ := fun q : ℂ × ℂ => dslope (fun w => F (w, q.2)) μ₀ q.1
  have hD₁ : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D₁ q :=
    fun q hq => analyticAt_dslope_fst (hF q hq) (hF _ hq)
  have hsl : ∀ (G : ℂ × ℂ → ℂ) (z μ : ℂ), G (μ₀, z) = 0 →
      G (μ, z) = (μ - μ₀) * dslope (fun w => G (w, z)) μ₀ μ := by
    intro G z μ h
    have h' := sub_smul_dslope (fun w => G (w, z)) μ₀ μ
    rw [smul_eq_mul, h, sub_zero] at h'
    exact h'.symm
  have hA : ∀ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n → (μ₀ - ν + 1) / 2 = -n :=
    fun n h => by rw [← h]; ring
  have hB : ∀ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n → (μ₀ + ν + 1) / 2 = -n :=
    fun n h => by rw [← h]; ring
  have hF₀ : ((∃ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n) ∨ ∃ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n) →
      ∀ z ∈ slitPlane, F (μ₀, z) = 0 := fun h z hz =>
    lommelNumerator_eq_zero (slitPlane_ne_zero hz)
      (h.imp (fun ⟨n, hn⟩ => ⟨n, hA n hn⟩) fun ⟨n, hn⟩ => ⟨n, hB n hn⟩)
  split_ifs with ha hb hb
  · refine ⟨fun q => dslope (fun w => D₁ (w, q.2)) μ₀ q.1,
      fun q hq => analyticAt_dslope_fst (hD₁ q hq) (hD₁ _ hq), fun μ z hz => ?_⟩
    obtain ⟨n, hn⟩ := ha
    obtain ⟨k, hk⟩ := hb
    have h₁ : D₁ (μ₀, z) = 0 := by
      change dslope (fun w => F (w, z)) μ₀ μ₀ = 0
      rw [dslope_same]
      exact deriv_comp_path_eq_zero (g := fun q : ℂ × ℂ => lommelNumerator q.1 q.2 z)
        (differentiableAt_lommelNumerator hz _)
        (fun b => lommelNumerator_eq_zero (slitPlane_ne_zero hz) (Or.inl ⟨n, rfl⟩))
        (fun a => lommelNumerator_eq_zero (slitPlane_ne_zero hz) (Or.inr ⟨k, rfl⟩))
        (hA n hn) (hB k hk)
    change F (μ, z) = _
    rw [hsl F z μ (hF₀ (Or.inl ⟨n, hn⟩) z hz)]
    change (μ - μ₀) * D₁ (μ, z) = (μ - μ₀) ^ (1 + 1) * dslope (fun w => D₁ (w, z)) μ₀ μ
    rw [hsl D₁ z μ h₁]
    ring
  · refine ⟨D₁, hD₁, fun μ z hz => ?_⟩
    change F (μ, z) = _
    rw [hsl F z μ (hF₀ (Or.inl ha) z hz)]
    ring
  · refine ⟨D₁, hD₁, fun μ z hz => ?_⟩
    change F (μ, z) = _
    rw [hsl F z μ (hF₀ (Or.inr hb) z hz)]
    ring
  · exact ⟨F, hF, fun μ z _ => by simp [F]⟩

open scoped Classical in
/-- Near `μ₀`, the formula is `H(μ) D(μ, z)` with `H` analytic at `μ₀` and `D` jointly analytic,
at every `μ ≠ μ₀`, and also at `μ₀` itself when `μ₀` is regular. -/
private theorem exists_lommelCapitalSFormula_eq_mul (ν μ₀ : ℂ) :
    ∃ H : ℂ → ℂ, ∃ D : ℂ × ℂ → ℂ, AnalyticAt ℂ H μ₀ ∧
      (∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D q) ∧
      ∀ μ, (μ ≠ μ₀ ∨ (∀ n : ℕ, μ₀ - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, μ₀ + ν ≠ -(2 * n + 1)) →
        ∀ z ∈ slitPlane, lommelCapitalSFormula μ ν z = H μ * D (μ, z) := by
  obtain ⟨qA, hqA, hqA0, hA⟩ := exists_inv_Gamma_eq_pow_mul (1 - ν) μ₀
  obtain ⟨qB, hqB, hqB0, hB⟩ := exists_inv_Gamma_eq_pow_mul (1 + ν) μ₀
  obtain ⟨D, hD, hND⟩ := exists_lommelNumerator_eq_pow_mul ν μ₀
  refine ⟨fun μ => 2 ^ (μ - 1) * (qA μ * qB μ)⁻¹, D, ?_, hD, fun μ hμ z hz => ?_⟩
  · exact (analyticAt_const.cpow (analyticAt_id.sub analyticAt_const) (by simp)).mul
      ((hqA.mul hqB).inv (mul_ne_zero hqA0 hqB0))
  set mA := if ∃ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n then 1 else 0
  set mB := if ∃ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n then 1 else 0
  have hx : (μ - μ₀) ^ mA * (μ - μ₀) ^ mB ≠ 0 := by
    rw [← pow_add]
    rcases hμ with hμ | ⟨h₁, h₂⟩
    · exact pow_ne_zero _ (sub_ne_zero.2 hμ)
    · have hnA : ¬∃ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n :=
        fun ⟨n, hn⟩ => h₁ n (by linear_combination 2 * hn)
      have hnB : ¬∃ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n :=
        fun ⟨n, hn⟩ => h₂ n (by linear_combination 2 * hn)
      simp [mA, mB, hnA, hnB]
  have hGA : Gamma ((μ - ν + 1) / 2) = ((μ - μ₀) ^ mA * qA μ)⁻¹ := by
    rw [← hA μ, inv_inv, show (μ + (1 - ν)) / 2 = (μ - ν + 1) / 2 by ring]
  have hGB : Gamma ((μ + ν + 1) / 2) = ((μ - μ₀) ^ mB * qB μ)⁻¹ := by
    rw [← hB μ, inv_inv, show (μ + (1 + ν)) / 2 = (μ + ν + 1) / 2 by ring]
  rw [lommelCapitalSFormula_eq, hGA, hGB, hND μ z hz, pow_add]
  calc _ = 2 ^ (μ - 1) * (qA μ * qB μ)⁻¹ * D (μ, z) *
        (((μ - μ₀) ^ mA * (μ - μ₀) ^ mB)⁻¹ * ((μ - μ₀) ^ mA * (μ - μ₀) ^ mB)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hx, mul_one]

/-! ### Holomorphy -/

/-- The Lommel function `S_{μ,ν}(z)` is jointly analytic in `μ` and in `z` in the slit plane. -/
theorem analyticAt_uncurry_lommelCapitalS (ν : ℂ) {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => lommelCapitalS q.1 ν q.2) p := by
  obtain ⟨H, D, hH, hD, hHD⟩ := exists_lommelCapitalSFormula_eq_mul ν p.1
  have h₀ : ∀ z ∈ slitPlane, lommelCapitalS p.1 ν z = H p.1 * D (p.1, z) := by
    intro z hz
    by_cases hr : (∀ n : ℕ, p.1 - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, p.1 + ν ≠ -(2 * n + 1)
    · rw [lommelCapitalS_eq_lommelCapitalSFormula hr.1 hr.2, hHD _ (Or.inr hr) z hz]
    have hex : ∃ n : ℕ, p.1 - ν = -(2 * n + 1) ∨ p.1 + ν = -(2 * n + 1) := by
      by_contra h
      exact hr ⟨fun n hn => h ⟨n, Or.inl hn⟩, fun n hn => h ⟨n, Or.inr hn⟩⟩
    have hc : ContinuousAt (fun μ => H μ * D (μ, z)) p.1 :=
      (hH.mul (AnalyticAt.comp (f := fun μ => (μ, z)) (hD (p.1, z) hz)
        (analyticAt_id.prod analyticAt_const))).continuousAt
    rw [lommelCapitalS, ite_eq_left hex]
    refine Tendsto.limUnder_eq ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    exact eventually_nhdsWithin_of_forall fun μ hμ => (hHD μ (Or.inl hμ) z hz).symm
  have hslit : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.2 ∈ slitPlane :=
    (continuous_snd.tendsto p).eventually (isOpen_slitPlane.mem_nhds hp)
  have hreg := (continuous_fst.tendsto p).eventually
    (eventually_nhdsWithin_iff.mp (eventually_regular ν p.1))
  refine ((hH.comp analyticAt_fst).mul (hD p hp)).congr ?_
  filter_upwards [hslit, hreg] with q hq hq'
  obtain ⟨μ, z⟩ := q
  by_cases hμ : μ = p.1
  · subst hμ
    exact (h₀ z hq).symm
  · obtain ⟨h₁, h₂⟩ := hq' hμ
    exact (lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂ z ▸ hHD μ (Or.inl hμ) z hq).symm

/-- `μ ↦ S_{μ,ν}(z)` is entire, for `z` in the slit plane: the singularities of the formula at
the exceptional parameters are removable. -/
theorem differentiable_lommelCapitalS (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ fun μ => lommelCapitalS μ ν z := fun μ =>
  (AnalyticAt.comp (f := fun w => (w, z)) (analyticAt_uncurry_lommelCapitalS ν (p := (μ, z)) hz)
    (analyticAt_id.prod analyticAt_const)).differentiableAt

/-- The Lommel function `S_{μ,ν}` is analytic on the slit plane. -/
theorem analyticAt_lommelCapitalS (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (lommelCapitalS μ ν) z :=
  AnalyticAt.comp (f := fun w => (μ, w)) (analyticAt_uncurry_lommelCapitalS ν (p := (μ, z)) hz)
    (analyticAt_const.prod analyticAt_id)

/-- For `z` in the slit plane and every `μ`, regular or exceptional, `S_{μ,ν}(z)` is the limit
of the formula DLMF 11.9.5 at the nearby parameters. -/
theorem tendsto_lommelCapitalSFormula (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun μ' => lommelCapitalSFormula μ' ν z) (𝓝[≠] μ) (𝓝 (lommelCapitalS μ ν z)) :=
  (((differentiable_lommelCapitalS ν hz).continuous.tendsto μ).mono_left
    nhdsWithin_le_nhds).congr' ((eventually_regular ν μ).mono fun _ h =>
      lommelCapitalS_eq_lommelCapitalSFormula h.1 h.2 z)

/-! ### Lommel's equation and the recurrence -/

/-- A function continuous at `μ₀` that vanishes at the regular parameters vanishes at `μ₀`. -/
private theorem eq_zero_of_regular {ν μ₀ : ℂ} {g : ℂ → ℂ} (hg : ContinuousAt g μ₀)
    (h : ∀ μ, (∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) → (∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) → g μ = 0) :
    g μ₀ = 0 :=
  tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((eventually_regular ν μ₀).mono fun μ hμ => (h μ hμ.1 hμ.2).symm))

/-- Lommel's operator `w ↦ w′′ + w′/z + (1 − ν²/z²) w` at `z` is linear on functions analytic
at `z`. -/
private theorem lommelOperator_add {ν z c d : ℂ} {f g h : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (hh : AnalyticAt ℂ h z) :
    deriv^[2] (fun w => f w + c * g w + d * h w) z +
        deriv (fun w => f w + c * g w + d * h w) z / z +
        (1 - ν ^ 2 / z ^ 2) * (f z + c * g z + d * h z) =
      (deriv^[2] f z + deriv f z / z + (1 - ν ^ 2 / z ^ 2) * f z) +
        c * (deriv^[2] g z + deriv g z / z + (1 - ν ^ 2 / z ^ 2) * g z) +
        d * (deriv^[2] h z + deriv h z / z + (1 - ν ^ 2 / z ^ 2) * h z) := by
  have hd : deriv (fun w => f w + c * g w + d * h w) =ᶠ[𝓝 z]
      fun w => deriv f w + c * deriv g w + d * deriv h w := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
      hh.eventually_analyticAt] with w hfw hgw hhw
    exact ((hfw.differentiableAt.hasDerivAt.add
      (hgw.differentiableAt.hasDerivAt.const_mul c)).add
        (hhw.differentiableAt.hasDerivAt.const_mul d)).deriv
  have hd₂ : deriv (fun w => deriv f w + c * deriv g w + d * deriv h w) z =
      deriv (deriv f) z + c * deriv (deriv g) z + d * deriv (deriv h) z :=
    ((hf.deriv.differentiableAt.hasDerivAt.add
      (hg.deriv.differentiableAt.hasDerivAt.const_mul c)).add
        (hh.deriv.differentiableAt.hasDerivAt.const_mul d)).deriv
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hd.deriv_eq, hd.self_of_nhds, hd₂]
  ring

/-- Lommel's equation for the formula DLMF 11.9.5, at the regular parameters. -/
private theorem lommelCapitalSFormula_ode {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelCapitalSFormula μ ν) z + deriv (lommelCapitalSFormula μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelCapitalSFormula μ ν z = z ^ (μ - 1) := by
  have hz0 := slitPlane_ne_zero hz
  have hF : lommelCapitalSFormula μ ν = fun w => lommelSmallS μ ν w +
      2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) * sin ((μ - ν) * π / 2) *
        besselJ ν w +
      -(2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
        cos ((μ - ν) * π / 2)) * besselY ν w := by
    funext w
    rw [lommelCapitalSFormula]
    ring
  have hJ : deriv^[2] (besselJ ν) z + deriv (besselJ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * besselJ ν z = 0 := by
    have h := besselJ_ode ν hz
    field_simp
    linear_combination h
  have hY : deriv^[2] (besselY ν) z + deriv (besselY ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * besselY ν z = 0 := by
    have h := besselY_ode ν hz
    field_simp
    linear_combination h
  rw [hF, lommelOperator_add (analyticAt_lommelSmallS μ ν hz) (analyticAt_besselJ ν hz)
    (analyticOnNhd_besselY ν z hz), lommelSmallS_ode h₁ h₂ hz, hJ, hY]
  ring

/-- The `z`-derivative of a section of a function on `ℂ × ℂ` differentiable at `(μ, z)`. -/
private theorem deriv_section_eq {G : ℂ × ℂ → ℂ} {μ z : ℂ} (hG : DifferentiableAt ℂ G (μ, z)) :
    deriv (fun w => G (μ, w)) z = fderiv ℂ G (μ, z) (0, 1) :=
  (hG.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z μ).prodMk (hasDerivAt_id' z))).deriv

/-- Lommel's equation (DLMF 11.9.1) for `S_{μ,ν}`, at all parameters: on the slit plane,
`S_{μ,ν}′′ + S_{μ,ν}′/z + (1 − ν²/z²) S_{μ,ν} = z^{μ−1}`. -/
theorem lommelCapitalS_ode (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelCapitalS μ ν) z + deriv (lommelCapitalS μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelCapitalS μ ν z = z ^ (μ - 1) := by
  set Φ := fun q : ℂ × ℂ => lommelCapitalS q.1 ν q.2
  set Φ₁ := fun q : ℂ × ℂ => fderiv ℂ Φ q (0, 1)
  set Φ₂ := fun q : ℂ × ℂ => fderiv ℂ Φ₁ q (0, 1)
  have hΦ : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ Φ q :=
    fun q hq => analyticAt_uncurry_lommelCapitalS ν hq
  have hΦ₁ : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ Φ₁ q := fun q hq =>
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp (hΦ q hq).fderiv
  have hΦ₂ : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ Φ₂ q := fun q hq =>
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp (hΦ₁ q hq).fderiv
  have hd : ∀ μ, deriv (lommelCapitalS μ ν) =ᶠ[𝓝 z] fun w => Φ₁ (μ, w) := fun μ => by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact deriv_section_eq (G := Φ) (hΦ (μ, w) hw).differentiableAt
  have hE : ∀ μ, deriv^[2] (lommelCapitalS μ ν) z + deriv (lommelCapitalS μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelCapitalS μ ν z =
        Φ₂ (μ, z) + Φ₁ (μ, z) / z + (1 - ν ^ 2 / z ^ 2) * Φ (μ, z) := fun μ => by
    rw [Function.iterate_succ_apply', Function.iterate_one, (hd μ).deriv_eq,
      (hd μ).self_of_nhds]
    rw [deriv_section_eq (G := Φ₁) (hΦ₁ (μ, z) hz).differentiableAt]
  have hsec : ∀ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (μ, z) → ContinuousAt (fun μ => G (μ, z)) μ :=
    fun G hG => (AnalyticAt.comp (f := fun μ => (μ, z)) hG
      (analyticAt_id.prod analyticAt_const)).continuousAt
  rw [hE μ]
  refine sub_eq_zero.mp (eq_zero_of_regular (ν := ν)
    (g := fun μ => Φ₂ (μ, z) + Φ₁ (μ, z) / z + (1 - ν ^ 2 / z ^ 2) * Φ (μ, z) - z ^ (μ - 1))
    ?_ fun μ' h₁ h₂ => ?_)
  · exact (((hsec _ (hΦ₂ _ hz)).add ((hsec _ (hΦ₁ _ hz)).div_const z)).add
      (continuousAt_const.mul (hsec _ (hΦ _ hz)))).sub
        ((continuous_id.sub continuous_const).const_cpow
          (Or.inl (slitPlane_ne_zero hz))).continuousAt
  · have hS : lommelCapitalS μ' ν = lommelCapitalSFormula μ' ν :=
      funext (lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂)
    change Φ₂ (μ', z) + Φ₁ (μ', z) / z + (1 - ν ^ 2 / z ^ 2) * Φ (μ', z) - z ^ (μ' - 1) = 0
    rw [← hE μ', hS, lommelCapitalSFormula_ode h₁ h₂ hz, sub_self]

/-- Lommel's recurrence for the formula DLMF 11.9.5, at the regular parameters. -/
private theorem lommelCapitalSFormula_add_two {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) {z : ℂ} (hz : z ≠ 0) :
    lommelCapitalSFormula (μ + 2) ν z =
      z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapitalSFormula μ ν z := by
  have ha : (μ - ν + 1) / 2 ≠ 0 := fun h => h₁ 0 (by push_cast; linear_combination 2 * h)
  have hb : (μ + ν + 1) / 2 ≠ 0 := fun h => h₂ 0 (by push_cast; linear_combination 2 * h)
  have hA : (μ + 2 - ν + 1) / 2 = (μ - ν + 1) / 2 + 1 := by ring
  have hB : (μ + 2 + ν + 1) / 2 = (μ + ν + 1) / 2 + 1 := by ring
  have he : (μ + 2 - ν) * π / 2 = (μ - ν) * π / 2 + π := by ring
  have h2 : (2 : ℂ) ^ (μ + 2 - 1) = 2 ^ (μ - 1) * 4 := by
    rw [show μ + 2 - 1 = μ - 1 + 2 by ring, cpow_add _ _ two_ne_zero, cpow_two]
    norm_num
  rw [lommelCapitalSFormula, lommelCapitalSFormula, lommelSmallS_add_two h₁ h₂ hz, hA, hB,
    Gamma_add_one _ ha, Gamma_add_one _ hb, he, sin_add_pi, cos_add_pi, h2]
  ring

/-- Lommel's recurrence in the first order (Gradshteyn–Ryzhik 8.575) for `S_{μ,ν}`, at all
parameters: `S_{μ+2,ν}(z) = z^{μ+1} − ((μ + 1)² − ν²) S_{μ,ν}(z)` on the slit plane. -/
theorem lommelCapitalS_add_two (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    lommelCapitalS (μ + 2) ν z =
      z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapitalS μ ν z := by
  have hz0 := slitPlane_ne_zero hz
  have hS := (differentiable_lommelCapitalS ν hz).continuous
  refine sub_eq_zero.mp (eq_zero_of_regular (ν := ν) (g := fun μ => lommelCapitalS (μ + 2) ν z -
    (z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapitalS μ ν z)) ?_ fun μ' h₁ h₂ => ?_)
  · have h1 : Continuous fun μ : ℂ => μ + 1 := by fun_prop
    exact ((hS.comp (by fun_prop : Continuous fun μ : ℂ => μ + 2)).sub
      ((h1.const_cpow (Or.inl hz0)).sub (((h1.pow 2).sub continuous_const).mul hS))).continuousAt
  · have h₁' : ∀ n : ℕ, μ' + 2 - ν ≠ -(2 * n + 1) :=
      fun n h => h₁ (n + 1) (by push_cast; linear_combination h)
    have h₂' : ∀ n : ℕ, μ' + 2 + ν ≠ -(2 * n + 1) :=
      fun n h => h₂ (n + 1) (by push_cast; linear_combination h)
    change lommelCapitalS (μ' + 2) ν z -
      (z ^ (μ' + 1) - ((μ' + 1) ^ 2 - ν ^ 2) * lommelCapitalS μ' ν z) = 0
    rw [lommelCapitalS_eq_lommelCapitalSFormula h₁' h₂',
      lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂, lommelCapitalSFormula_add_two h₁ h₂ hz0,
      sub_self]

end Complex
