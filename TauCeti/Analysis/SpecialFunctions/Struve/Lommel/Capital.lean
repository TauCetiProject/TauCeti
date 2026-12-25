/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Struve.Lommel.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.DSlope.Analytic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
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
Lommel function `Complex.lommelCapitalS` is defined as the limit of the formula in `μ`. For
`z ≠ 0` these singularities are removable; at `z = 0`, where the formula may diverge, the value at
the exceptional parameters is unspecified.

## Main results

* `Complex.analyticAt_uncurry_lommelCapitalS`: `S_{μ,ν}(z)` is jointly analytic in `μ` and in `z`
  in the slit plane.
* `Complex.differentiable_lommelCapitalS`, `Complex.tendsto_lommelCapitalSFormula`: for `z ≠ 0`,
  `μ ↦ S_{μ,ν}(z)` is entire, and it is the limit of the formula at every `μ`.
* `Complex.analyticAt_lommelCapitalS_orders`: for `z ≠ 0`, `S_{μ,ν}(z)` is jointly analytic in both
  orders `(μ, ν)` on all of `ℂ × ℂ`.
* `Complex.differentiable_lommelCapitalS_order`, `Complex.tendsto_lommelCapitalSFormula_order`: for
  `z ≠ 0`, `ν ↦ S_{μ,ν}(z)` is entire, and it is the limit of the formula at every `ν`.
* `Complex.lommelCapitalS_neg`: the symmetry `S_{μ,−ν} = S_{μ,ν}` (DLMF 11.9.6).
* `Complex.lommelCapitalS_ode`: Lommel's equation (DLMF 11.9.1), at all parameters, on the slit
  plane.
* `Complex.lommelCapitalS_add_two`: `S_{μ+2,ν}(z) = z^{μ+1} − ((μ + 1)² − ν²) S_{μ,ν}(z)`, at all
  parameters, for `z ≠ 0` (Gradshteyn–Ryzhik 8.575).

## Proof outline

With the Lommel kernel `L_{a,b}` (`Complex.lommelKernel` at `σ = −1`), the formula is
`2^{μ−1} Γ(a) Γ(b) N(a, b, z)` with the numerator
`N(a, b, z) = L_{a,b}(z) − cos(aπ) J_{b−a}(z) − sin(aπ) Y_{b−a}(z)`. Throughout, `z ≠ 0`. The
numerator vanishes at `a = −n`, where the series of `L_{−n,b}` reduces to that of
`(−1)ⁿ J_{b+n}`, and it is symmetric in `a` and `b`, by the connection formulas
`Complex.besselJ_neg_left` and `Complex.besselY_neg_left`. So at every `μ₀` the numerator
vanishes to at least the order of the pole of `Γ(a) Γ(b)`, and the formula is, near `μ₀`, an
analytic function times an iterated divided difference in `μ` of the numerator, which is entire in
`μ` and, for `z` in the slit plane, jointly analytic in `(μ, z)` by `AnalyticAt.dslope_fst`.
For fixed `z ≠ 0` the numerator is jointly analytic in `(a, b)`, so near any `(a₀, b₀)` it is
`(a − a₀)^{m_a} (b − b₀)^{m_b}` times a divided difference in each parameter that is a pole of `Γ`,
which is jointly analytic in `(a, b)`; this makes the formula jointly analytic in `(μ, ν)` across
the exceptional parameters.
Lommel's equation (on the slit plane) and the recurrence hold at the regular parameters by those of
`s_{μ,ν}`, `J_ν` and `Y_ν`, and extend to the exceptional ones by continuity in `μ`.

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
at the exceptional parameters `μ ± ν ∈ {−1, −3, −5, …}`. For `z ≠ 0` this limit exists
(`Complex.tendsto_lommelCapitalSFormula`); for `z = 0` it may not, and then the value, e.g. of
`lommelCapitalS (-1) 0 0`, is unspecified. -/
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
    congr 1
    push_cast
    ring
  have hc : cos (-(n : ℂ) * π) = (-1) ^ n := by
    have h := cos_int_mul_pi n
    push_cast at h
    rw [neg_mul, cos_neg, h, zpow_natCast]
  have hs : sin (-(n : ℂ) * π) = 0 := by rw [neg_mul, sin_neg, sin_nat_mul_pi, neg_zero]
  simp only [lommelNumerator, lommelKernel_def, h1, regularizedHGFun_one_pair_one_sub_natCast,
    h2, hc, hs, besselJ_def]
  rw [hp, neg_one_mul, neg_pow, pow_mul]
  ring

/-- The numerator is symmetric in its parameters, by the connection formulas for `J_{−ν}` and
`Y_{−ν}`. -/
private theorem lommelNumerator_comm (a b z : ℂ) :
    lommelNumerator a b z = lommelNumerator b a z := by
  have hs : sin (b * π) = sin (a * π + (b - a) * π) := by congr 1; ring
  have hc : cos (b * π) = cos (a * π + (b - a) * π) := by congr 1; ring
  rw [lommelNumerator, lommelNumerator, lommelKernel_comm, show a - b = -(b - a) by ring,
    besselJ_neg_left, besselY_neg_left, hs, hc, sin_add, cos_add]
  linear_combination (cos (a * π) * besselJ (b - a) z + sin (a * π) * besselY (b - a) z) *
    sin_sq_add_cos_sq ((b - a) * π)

/-- The symmetry `S_{μ,−ν} = S_{μ,ν}` of the formula DLMF 11.9.5. -/
@[simp]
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
/-- Near any `s₀`, `1/Γ(s)` is `(s − s₀)^m q(s)` with `q` analytic and nonzero at `s₀`, where
`m = 1` if `s₀` is a pole of `Γ` and `m = 0` otherwise: the simple zeros of `1/Γ`
(`Complex.analyticOrderAt_inv_Gamma_neg_nat`). -/
private theorem exists_inv_Gamma_eq_sub_pow_mul (s₀ : ℂ) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q s₀ ∧
    q s₀ ≠ 0 ∧ ∀ᶠ s in 𝓝 s₀,
      (Gamma s)⁻¹ = (s - s₀) ^ (if ∃ n : ℕ, s₀ = -n then 1 else 0) * q s := by
  have hi := differentiable_one_div_Gamma.analyticAt s₀
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    have hord : analyticOrderAt (fun s : ℂ => (Gamma s)⁻¹) s₀ = ↑(1 : ℕ) := by
      rw [hn, Nat.cast_one, analyticOrderAt_inv_Gamma_neg_nat]
    obtain ⟨q, hq, hq0, he⟩ := hi.analyticOrderAt_eq_natCast.mp hord
    exact ⟨q, hq, hq0, he.mono fun s hs => by simpa only [pow_one, smul_eq_mul] using hs⟩
  · simp only [not_exists] at h
    exact ⟨fun s => (Gamma s)⁻¹, hi, inv_ne_zero (Gamma_ne_zero h),
      Eventually.of_forall fun s => by rw [pow_zero, one_mul]⟩

open scoped Classical in
/-- Near any `μ₀`, `1/Γ(½(μ + c))` is `(μ − μ₀)^m q(μ)` with `q` analytic and nonzero at `μ₀`,
where `m = 1` if `½(μ₀ + c)` is a pole of `Γ` and `m = 0` otherwise. -/
private theorem exists_inv_Gamma_eq_pow_mul (c μ₀ : ℂ) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q μ₀ ∧
    q μ₀ ≠ 0 ∧ ∀ᶠ μ in 𝓝 μ₀, (Gamma ((μ + c) / 2))⁻¹ =
      (μ - μ₀) ^ (if ∃ n : ℕ, (μ₀ + c) / 2 = -n then 1 else 0) * q μ := by
  obtain ⟨q, hq, hq0, he⟩ := exists_inv_Gamma_eq_sub_pow_mul ((μ₀ + c) / 2)
  have ha : AnalyticAt ℂ (fun μ : ℂ => (μ + c) / 2) μ₀ :=
    (analyticAt_id.add analyticAt_const).div_const
  refine ⟨fun μ => 2⁻¹ ^ (if ∃ n : ℕ, (μ₀ + c) / 2 = -n then 1 else 0) * q ((μ + c) / 2),
    analyticAt_const.mul (hq.comp (f := fun μ : ℂ => (μ + c) / 2) ha),
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hq0, ?_⟩
  filter_upwards [ha.continuousAt.eventually he] with μ hμ
  rw [hμ, show (μ + c) / 2 - (μ₀ + c) / 2 = 2⁻¹ * (μ - μ₀) by ring, mul_pow]
  ring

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
    nhdsWithin_le_nhds (hqB.continuousAt.eventually_ne hqB0), self_mem_nhdsWithin,
    nhdsWithin_le_nhds hA, nhdsWithin_le_nhds hB] with μ hμA hμB hμ ha hb
  have hx : ∀ m : ℕ, (μ - μ₀) ^ m ≠ 0 := fun m => pow_ne_zero _ (sub_ne_zero.2 hμ)
  refine ⟨fun n h => ?_, fun n h => ?_⟩
  · exact mul_ne_zero (hx _) hμA (ha.symm.trans (inv_Gamma_eq_zero_of_sub h))
  · exact mul_ne_zero (hx _) hμB (hb.symm.trans (inv_Gamma_eq_zero_of_add h))

/-! ### Joint analyticity of the divided differences of the numerator -/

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

/-- For fixed `z ≠ 0`, the numerator is jointly analytic in `(a, b)`. -/
private theorem analyticAt_lommelNumerator {z : ℂ} (hz : z ≠ 0) (q : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => lommelNumerator q.1 q.2 z) q := by
  have hP : AnalyticAt ℂ (fun q : ℂ × ℂ => (z / 2) ^ (q.1 + q.2)) q :=
    (Differentiable.analyticAt (f := fun s => (z / 2) ^ s)
      (differentiable_id.const_cpow (Or.inl (div_ne_zero hz two_ne_zero))) _).comp
      (analyticAt_fst.add analyticAt_snd)
  have hL : AnalyticAt ℂ (fun q : ℂ × ℂ => lommelKernel (-1) q.1 q.2 z) q := by
    simp only [lommelKernel_def]
    exact hP.mul ((analyticAt_fst.add analyticAt_const).regularizedHGFun_one_pair
      (analyticAt_snd.add analyticAt_const) analyticAt_const)
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => cos (q.1 * π)) q :=
    (Differentiable.analyticAt (f := fun a => cos (a * π)) (by fun_prop) _).comp analyticAt_fst
  have hs : AnalyticAt ℂ (fun q : ℂ × ℂ => sin (q.1 * π)) q :=
    (Differentiable.analyticAt (f := fun a => sin (a * π)) (by fun_prop) _).comp analyticAt_fst
  have hd : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 - q.1) q := analyticAt_snd.sub analyticAt_fst
  exact hL.sub ((hc.mul (((differentiable_besselJ_left hz).analyticAt _).comp hd)).add
    (hs.mul (((differentiable_besselY_left hz).analyticAt _).comp hd)))

/-- For fixed `z ≠ 0`, the numerator is differentiable in `(a, b)`. -/
private theorem differentiable_lommelNumerator {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun q : ℂ × ℂ => lommelNumerator q.1 q.2 z :=
  fun q => (analyticAt_lommelNumerator hz q).differentiableAt

/-- For `z ≠ 0`, the numerator vanishes when `a` or `b` is a pole of `Γ`. -/
private theorem lommelNumerator_eq_zero {a b z : ℂ} (hz : z ≠ 0)
    (h : (∃ n : ℕ, a = -n) ∨ ∃ n : ℕ, b = -n) : lommelNumerator a b z = 0 := by
  rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact lommelNumerator_neg_natCast n b hz
  · rw [lommelNumerator_comm]
    exact lommelNumerator_neg_natCast n a hz

/-- If both `a = ½(μ₀ − ν + 1)` and `b = ½(μ₀ + ν + 1)` are poles of `Γ`, the numerator along the
path `μ ↦ (½(μ − ν + 1), ½(μ + ν + 1))` has zero derivative at `μ₀`: its gradient vanishes. -/
private theorem deriv_lommelNumerator_path_eq_zero {ν μ₀ z : ℂ} (hz : z ≠ 0)
    (ha : ∃ n : ℕ, (μ₀ - ν + 1) / 2 = -n) (hb : ∃ n : ℕ, (μ₀ + ν + 1) / 2 = -n) :
    deriv (fun μ => lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z) μ₀ = 0 := by
  have h := (differentiable_lommelNumerator hz
    ((μ₀ - ν + 1) / 2, (μ₀ + ν + 1) / 2)).hasFDerivAt_zero_of_const_slices
      (.of_forall fun _ => lommelNumerator_eq_zero hz (Or.inr hb))
      (.of_forall fun _ => lommelNumerator_eq_zero hz (Or.inl ha))
  exact (h.comp_hasDerivAt μ₀
    (((((hasDerivAt_id' μ₀).sub_const ν).add_const 1).div_const 2).prodMk
      ((((hasDerivAt_id' μ₀).add_const ν).add_const 1).div_const 2))).deriv

open scoped Classical in
/-- Near `μ₀`, the numerator along `a = ½(μ − ν + 1)`, `b = ½(μ + ν + 1)` is `(μ − μ₀)^m D(μ, z)`
for `z ≠ 0`, with `D` entire in `μ` and jointly analytic for `z` in the slit plane, where `m` counts
the parameters `a`, `b` that are poles of `Γ` at `μ₀`: an iterated divided difference in `μ`. -/
private theorem exists_lommelNumerator_eq_pow_mul (ν μ₀ : ℂ) : ∃ D : ℂ × ℂ → ℂ,
    (∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D q) ∧
    (∀ z ≠ 0, Differentiable ℂ fun μ => D (μ, z)) ∧ ∀ μ, ∀ z ≠ 0,
      lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z =
        (μ - μ₀) ^ ((if ∃ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n then 1 else 0) +
          (if ∃ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n then 1 else 0)) * D (μ, z) := by
  rw [show μ₀ + (1 - ν) = μ₀ - ν + 1 by ring, show μ₀ + (1 + ν) = μ₀ + ν + 1 by ring]
  let F := fun q : ℂ × ℂ => lommelNumerator ((q.1 - ν + 1) / 2) ((q.1 + ν + 1) / 2) q.2
  have hFz (μ z : ℂ) : F (μ, z) = lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z := rfl
  have hF (q : ℂ × ℂ) (hq : q.2 ∈ slitPlane) : AnalyticAt ℂ F q :=
    analyticAt_lommelNumerator_path ν hq
  have hFd (z : ℂ) (hz : z ≠ 0) : Differentiable ℂ fun μ => F (μ, z) :=
    (differentiable_lommelNumerator hz).comp (f := fun μ => ((μ - ν + 1) / 2, (μ + ν + 1) / 2))
      (by fun_prop)
  -- The divided difference in `μ` at `μ₀` preserves both properties, and divides out a zero.
  let Δ := fun (G : ℂ × ℂ → ℂ) (q : ℂ × ℂ) => dslope (fun w => G (w, q.2)) μ₀ q.1
  have hΔz (G : ℂ × ℂ → ℂ) (μ z : ℂ) : Δ G (μ, z) = dslope (fun w => G (w, z)) μ₀ μ := rfl
  have hΔ (G : ℂ × ℂ → ℂ) (hG : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ G q)
      (q : ℂ × ℂ) (hq : q.2 ∈ slitPlane) : AnalyticAt ℂ (Δ G) q := (hG q hq).dslope_fst (hG _ hq)
  have hΔd (G : ℂ × ℂ → ℂ) (hG : ∀ z ≠ 0, Differentiable ℂ fun μ => G (μ, z)) (z : ℂ)
      (hz : z ≠ 0) : Differentiable ℂ fun μ => Δ G (μ, z) :=
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 (hG z hz).differentiableOn)
  have hsl (G : ℂ × ℂ → ℂ) (z μ : ℂ) (h : G (μ₀, z) = 0) : G (μ, z) = (μ - μ₀) * Δ G (μ, z) := by
    simpa only [smul_eq_mul, h, sub_zero] using (sub_smul_dslope (fun w => G (w, z)) μ₀ μ).symm
  split_ifs with ha hb hb
  · refine ⟨Δ (Δ F), hΔ _ (hΔ F hF), hΔd _ (hΔd F hFd), fun μ z hz => ?_⟩
    have h₁ : Δ F (μ₀, z) = 0 := by
      rw [hΔz, dslope_same]
      exact deriv_lommelNumerator_path_eq_zero hz ha hb
    rw [← hFz μ z, hsl F z μ (lommelNumerator_eq_zero hz (Or.inl ha)), hsl _ z μ h₁]
    ring
  · refine ⟨Δ F, hΔ F hF, hΔd F hFd, fun μ z hz => ?_⟩
    rw [← hFz μ z, hsl F z μ (lommelNumerator_eq_zero hz (Or.inl ha)), add_zero, pow_one]
  · refine ⟨Δ F, hΔ F hF, hΔd F hFd, fun μ z hz => ?_⟩
    rw [← hFz μ z, hsl F z μ (lommelNumerator_eq_zero hz (Or.inr hb)), zero_add, pow_one]
  · exact ⟨F, hF, hFd, fun μ z _ => by rw [hFz, add_zero, pow_zero, one_mul]⟩

open scoped Classical in
/-- Near `μ₀`, the formula is `H(μ) D(μ, z)` for `z ≠ 0`, with `H` analytic at `μ₀` and `D` entire
in `μ` and jointly analytic for `z` in the slit plane, at every `μ ≠ μ₀`, and also at `μ₀` itself
when `μ₀` is regular. -/
private theorem exists_lommelCapitalSFormula_eq_mul (ν μ₀ : ℂ) :
    ∃ H : ℂ → ℂ, ∃ D : ℂ × ℂ → ℂ, AnalyticAt ℂ H μ₀ ∧
      (∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D q) ∧
      (∀ z ≠ 0, Differentiable ℂ fun μ => D (μ, z)) ∧
      ∀ᶠ μ in 𝓝 μ₀, (μ ≠ μ₀ ∨ (∀ n : ℕ, μ₀ - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, μ₀ + ν ≠ -(2 * n + 1)) →
        ∀ z ≠ 0, lommelCapitalSFormula μ ν z = H μ * D (μ, z) := by
  obtain ⟨qA, hqA, hqA0, hA⟩ := exists_inv_Gamma_eq_pow_mul (1 - ν) μ₀
  obtain ⟨qB, hqB, hqB0, hB⟩ := exists_inv_Gamma_eq_pow_mul (1 + ν) μ₀
  obtain ⟨D, hD, hDd, hND⟩ := exists_lommelNumerator_eq_pow_mul ν μ₀
  refine ⟨fun μ => 2 ^ (μ - 1) * (qA μ * qB μ)⁻¹, D, ?_, hD, hDd, ?_⟩
  · exact (analyticAt_const.cpow (analyticAt_id.sub analyticAt_const) (by simp)).mul
      ((hqA.mul hqB).inv (mul_ne_zero hqA0 hqB0))
  filter_upwards [hA, hB] with μ ha hb hμ z hz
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
    rw [← ha, inv_inv, show (μ + (1 - ν)) / 2 = (μ - ν + 1) / 2 by ring]
  have hGB : Gamma ((μ + ν + 1) / 2) = ((μ - μ₀) ^ mB * qB μ)⁻¹ := by
    rw [← hb, inv_inv, show (μ + (1 + ν)) / 2 = (μ + ν + 1) / 2 by ring]
  rw [lommelCapitalSFormula_eq, hGA, hGB, hND μ z hz, pow_add]
  calc _ = 2 ^ (μ - 1) * (qA μ * qB μ)⁻¹ * D (μ, z) *
        (((μ - μ₀) ^ mA * (μ - μ₀) ^ mB)⁻¹ * ((μ - μ₀) ^ mA * (μ - μ₀) ^ mB)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hx, mul_one]

/-! ### Holomorphy -/

/-- At every `μ` near `μ₀`, regular or exceptional, `S_{μ,ν}(z)` is `H(μ) D(μ, z)` for `z ≠ 0`,
with `H` analytic at `μ₀` and `D` entire in `μ` and jointly analytic for `z` in the slit plane. -/
private theorem exists_lommelCapitalS_eq_mul (ν μ₀ : ℂ) :
    ∃ H : ℂ → ℂ, ∃ D : ℂ × ℂ → ℂ, AnalyticAt ℂ H μ₀ ∧
      (∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D q) ∧
      (∀ z ≠ 0, Differentiable ℂ fun μ => D (μ, z)) ∧
      ∀ᶠ μ in 𝓝 μ₀, ∀ z ≠ 0, lommelCapitalS μ ν z = H μ * D (μ, z) := by
  obtain ⟨H, D, hH, hD, hDd, hHD⟩ := exists_lommelCapitalSFormula_eq_mul ν μ₀
  refine ⟨H, D, hH, hD, hDd, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (eventually_regular ν μ₀), hHD] with μ hμ he z hz
  by_cases hμ₀ : μ ≠ μ₀
  · obtain ⟨h₁, h₂⟩ := hμ hμ₀
    rw [lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂, he (Or.inl hμ₀) z hz]
  obtain rfl : μ = μ₀ := not_not.1 hμ₀
  by_cases hr : (∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)
  · rw [lommelCapitalS_eq_lommelCapitalSFormula hr.1 hr.2, he (Or.inr hr) z hz]
  have hex : ∃ n : ℕ, μ - ν = -(2 * n + 1) ∨ μ + ν = -(2 * n + 1) := by
    by_contra h
    exact hr ⟨fun n hn => h ⟨n, Or.inl hn⟩, fun n hn => h ⟨n, Or.inr hn⟩⟩
  have hc : ContinuousAt (fun μ => H μ * D (μ, z)) μ :=
    hH.continuousAt.mul (hDd z hz).continuous.continuousAt
  rw [lommelCapitalS, ite_eq_left hex]
  refine Tendsto.limUnder_eq ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds hHD, self_mem_nhdsWithin] with μ' he' hμ'
  exact (he' (Or.inl hμ') z hz).symm

/-- The Lommel function `S_{μ,ν}(z)` is jointly analytic in `μ` and in `z` in the slit plane. -/
theorem analyticAt_uncurry_lommelCapitalS (ν : ℂ) {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => lommelCapitalS q.1 ν q.2) p := by
  obtain ⟨H, D, hH, hD, -, hS⟩ := exists_lommelCapitalS_eq_mul ν p.1
  refine ((hH.comp analyticAt_fst).mul (hD p hp)).congr ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (isOpen_slitPlane.mem_nhds hp),
    (continuous_fst.tendsto p).eventually hS] with q hq hq'
  exact (hq' q.2 (slitPlane_ne_zero hq)).symm

/-- `μ ↦ S_{μ,ν}(z)` is entire, for `z ≠ 0`: the singularities of the formula at the exceptional
parameters are removable. -/
theorem differentiable_lommelCapitalS (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun μ => lommelCapitalS μ ν z := fun μ => by
  obtain ⟨H, D, hH, -, hDd, hS⟩ := exists_lommelCapitalS_eq_mul ν μ
  exact (hH.differentiableAt.mul (hDd z hz μ)).congr_of_eventuallyEq (hS.mono fun _ h => h z hz)

/-- The Lommel function `S_{μ,ν}` is analytic on the slit plane. -/
theorem analyticAt_lommelCapitalS (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (lommelCapitalS μ ν) z :=
  (analyticAt_uncurry_lommelCapitalS ν (p := (μ, z)) hz).curry_right

/-- For `z ≠ 0` and every `μ`, regular or exceptional, `S_{μ,ν}(z)` is the limit of the formula
DLMF 11.9.5 at the nearby parameters. -/
theorem tendsto_lommelCapitalSFormula (μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun μ' => lommelCapitalSFormula μ' ν z) (𝓝[≠] μ) (𝓝 (lommelCapitalS μ ν z)) :=
  (((differentiable_lommelCapitalS ν hz).continuous.tendsto μ).mono_left
    nhdsWithin_le_nhds).congr' ((eventually_regular ν μ).mono fun _ h =>
      lommelCapitalS_eq_lommelCapitalSFormula h.1 h.2 z)

/-! ### Holomorphy in both orders -/

open scoped Classical in
/-- For `z ≠ 0` and any `(a₀, b₀)`, the numerator is `(a − a₀)^{m_a} (b − b₀)^{m_b} D(a, b)` with
`D` jointly analytic at `(a₀, b₀)`, where `m_a` (resp. `m_b`) is `1` if `a₀` (resp. `b₀`) is a
pole of `Γ` and `0` otherwise: a divided difference in each parameter that is a pole. -/
private theorem exists_lommelNumerator_eq_sub_pow_mul {z : ℂ} (hz : z ≠ 0) (a₀ b₀ : ℂ) :
    ∃ D : ℂ × ℂ → ℂ, AnalyticAt ℂ D (a₀, b₀) ∧ ∀ a b,
      lommelNumerator a b z = (a - a₀) ^ (if ∃ n : ℕ, a₀ = -n then 1 else 0) *
        (b - b₀) ^ (if ∃ n : ℕ, b₀ = -n then 1 else 0) * D (a, b) := by
  let N := fun q : ℂ × ℂ => lommelNumerator q.1 q.2 z
  have hN : ∀ q, AnalyticAt ℂ N q := analyticAt_lommelNumerator hz
  -- The divided differences in the first parameter at `a₀` and in the second at `b₀`.
  let Δ₁ := fun (G : ℂ × ℂ → ℂ) (q : ℂ × ℂ) => dslope (fun w => G (w, q.2)) a₀ q.1
  let Δ₂ := fun (G : ℂ × ℂ → ℂ) (q : ℂ × ℂ) => dslope (fun w => G (q.1, w)) b₀ q.2
  have hΔ₁z (G : ℂ × ℂ → ℂ) (a b : ℂ) : Δ₁ G (a, b) = dslope (fun w => G (w, b)) a₀ a := rfl
  have hΔ₁ (G : ℂ × ℂ → ℂ) (hG : ∀ q, AnalyticAt ℂ G q) (q : ℂ × ℂ) : AnalyticAt ℂ (Δ₁ G) q :=
    (hG q).dslope_fst (hG _)
  have hΔ₂ (G : ℂ × ℂ → ℂ) (hG : ∀ q, AnalyticAt ℂ G q) (q : ℂ × ℂ) : AnalyticAt ℂ (Δ₂ G) q := by
    have hsw : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.2, q.1)) q := analyticAt_snd.prod analyticAt_fst
    have hG' (r : ℂ × ℂ) : AnalyticAt ℂ (fun r : ℂ × ℂ => G (r.2, r.1)) r :=
      (hG (r.2, r.1)).comp (f := fun r : ℂ × ℂ => (r.2, r.1)) (analyticAt_snd.prod analyticAt_fst)
    exact ((hG' (q.2, q.1)).dslope_fst (hG' _)).comp (f := fun q : ℂ × ℂ => (q.2, q.1)) hsw
  have hsl₁ (G : ℂ × ℂ → ℂ) (a b : ℂ) (h : G (a₀, b) = 0) : G (a, b) = (a - a₀) * Δ₁ G (a, b) := by
    simpa only [smul_eq_mul, h, sub_zero] using (sub_smul_dslope (fun w => G (w, b)) a₀ a).symm
  have hsl₂ (G : ℂ × ℂ → ℂ) (a b : ℂ) (h : G (a, b₀) = 0) : G (a, b) = (b - b₀) * Δ₂ G (a, b) := by
    simpa only [smul_eq_mul, h, sub_zero] using (sub_smul_dslope (fun w => G (a, w)) b₀ b).symm
  have hNz (a b : ℂ) : N (a, b) = lommelNumerator a b z := rfl
  split_ifs with ha hb hb
  · -- Both parameters are poles: `N` vanishes on both lines, and so does its first slope on the
    -- second line.
    refine ⟨Δ₂ (Δ₁ N), hΔ₂ _ (hΔ₁ N hN) _, fun a b => ?_⟩
    have h0 : (fun w => N (w, b₀)) = fun _ => 0 :=
      funext fun w => lommelNumerator_eq_zero hz (Or.inr hb)
    have h₁ : Δ₁ N (a, b₀) = 0 := by
      rw [hΔ₁z, h0]
      rcases eq_or_ne a a₀ with rfl | h
      · rw [dslope_same, deriv_const]
      · rw [dslope_of_ne _ h, slope_def_module, sub_self, smul_zero]
    rw [← hNz, hsl₁ N a b (lommelNumerator_eq_zero hz (Or.inl ha)), hsl₂ _ a b h₁]
    ring
  · refine ⟨Δ₁ N, hΔ₁ N hN _, fun a b => ?_⟩
    rw [← hNz, hsl₁ N a b (lommelNumerator_eq_zero hz (Or.inl ha)), pow_zero, pow_one, mul_one]
  · refine ⟨Δ₂ N, hΔ₂ N hN _, fun a b => ?_⟩
    rw [← hNz, hsl₂ N a b (lommelNumerator_eq_zero hz (Or.inr hb)), pow_zero, pow_one, one_mul]
  · exact ⟨N, hN _, fun a b => by rw [hNz, pow_zero, pow_zero, one_mul, one_mul]⟩

open scoped Classical in
/-- The factor `(s − s₀)^m`, with `m = 1` if `s₀` is a pole of `Γ` and `m = 0` otherwise, is
nonzero when `s` is not a pole of `Γ`. -/
private theorem sub_pow_ite_ne_zero {s : ℂ} (s₀ : ℂ) (hs : ∀ n : ℕ, s ≠ -n) :
    (s - s₀) ^ (if ∃ n : ℕ, s₀ = -n then 1 else 0) ≠ 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    exact pow_ne_zero _ (sub_ne_zero.2 (hs n))
  · exact (pow_zero _).trans_ne one_ne_zero

open scoped Classical in
/-- For `z ≠ 0`, near any `(μ₀, ν₀)` the formula agrees at the regular parameters with a function
jointly analytic in `(μ, ν)` at `(μ₀, ν₀)`. -/
private theorem exists_analyticAt_eq_lommelCapitalSFormula {z : ℂ} (hz : z ≠ 0) (p₀ : ℂ × ℂ) :
    ∃ Φ : ℂ × ℂ → ℂ, AnalyticAt ℂ Φ p₀ ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 p₀,
      (∀ n : ℕ, p.1 - p.2 ≠ -(2 * n + 1)) → (∀ n : ℕ, p.1 + p.2 ≠ -(2 * n + 1)) →
        lommelCapitalSFormula p.1 p.2 z = Φ p := by
  let α := fun p : ℂ × ℂ => (p.1 - p.2 + 1) / 2
  let β := fun p : ℂ × ℂ => (p.1 + p.2 + 1) / 2
  obtain ⟨qA, hqA, hqA0, hA⟩ := exists_inv_Gamma_eq_sub_pow_mul (α p₀)
  obtain ⟨qB, hqB, hqB0, hB⟩ := exists_inv_Gamma_eq_sub_pow_mul (β p₀)
  obtain ⟨D, hD, hND⟩ := exists_lommelNumerator_eq_sub_pow_mul hz (α p₀) (β p₀)
  have hα : AnalyticAt ℂ α p₀ :=
    ((analyticAt_fst.sub analyticAt_snd).add analyticAt_const).div_const
  have hβ : AnalyticAt ℂ β p₀ :=
    ((analyticAt_fst.add analyticAt_snd).add analyticAt_const).div_const
  refine ⟨fun p => 2 ^ (p.1 - 1) * (qA (α p) * qB (β p))⁻¹ * D (α p, β p), ?_, ?_⟩
  · exact ((analyticAt_const.cpow (analyticAt_fst.sub analyticAt_const) (by simp)).mul
      (((hqA.comp hα).mul (hqB.comp hβ)).inv (mul_ne_zero hqA0 hqB0))).mul
      (hD.comp (f := fun p => (α p, β p)) (hα.prod hβ))
  filter_upwards [hα.continuousAt.eventually hA, hβ.continuousAt.eventually hB] with p ha hb h₁ h₂
  -- At a regular `p`, neither `α p` nor `β p` is a pole, so the factors are nonzero.
  have hxA := sub_pow_ite_ne_zero (α p₀)
    fun n (h : (p.1 - p.2 + 1) / 2 = -n) => h₁ n (by linear_combination 2 * h)
  have hxB := sub_pow_ite_ne_zero (β p₀)
    fun n (h : (p.1 + p.2 + 1) / 2 = -n) => h₂ n (by linear_combination 2 * h)
  have hGA : Gamma (α p) = ((α p - α p₀) ^ (if ∃ n : ℕ, α p₀ = -n then 1 else 0) * qA (α p))⁻¹ :=
    by rw [← ha, inv_inv]
  have hGB : Gamma (β p) = ((β p - β p₀) ^ (if ∃ n : ℕ, β p₀ = -n then 1 else 0) * qB (β p))⁻¹ :=
    by rw [← hb, inv_inv]
  rw [lommelCapitalSFormula_eq, show (p.1 - p.2 + 1) / 2 = α p from rfl,
    show (p.1 + p.2 + 1) / 2 = β p from rfl, hGA, hGB, hND]
  set xA := (α p - α p₀) ^ (if ∃ n : ℕ, α p₀ = -n then 1 else 0)
  set xB := (β p - β p₀) ^ (if ∃ n : ℕ, β p₀ = -n then 1 else 0)
  calc _ = 2 ^ (p.1 - 1) * (qA (α p) * qB (β p))⁻¹ * D (α p, β p) * ((xA⁻¹ * xA) * (xB⁻¹ * xB)) :=
        by ring
    _ = _ := by rw [inv_mul_cancel₀ hxA, inv_mul_cancel₀ hxB, mul_one, mul_one]

/-- For `z ≠ 0`, the Lommel function `S_{μ,ν}(z)` is jointly analytic in its two orders `(μ, ν)`
on all of `ℂ × ℂ`: the singularities of the formula DLMF 11.9.5 at the exceptional parameters are
removable jointly in both orders. -/
theorem analyticAt_lommelCapitalS_orders {z : ℂ} (hz : z ≠ 0) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => lommelCapitalS p.1 p.2 z) p := by
  obtain ⟨Φ, hΦ, hS⟩ := exists_analyticAt_eq_lommelCapitalSFormula hz p
  refine hΦ.congr ?_
  filter_upwards [hΦ.eventually_analyticAt, hS.eventually_nhds] with ⟨μ, ν⟩ hΦ' hS'
  -- Along the first order, the formula tends both to `S_{μ,ν}(z)` and to `Φ (μ, ν)`.
  have hc : Continuous fun μ' : ℂ => (μ', ν) := continuous_id.prodMk continuous_const
  refine tendsto_nhds_unique ((hΦ'.continuousAt.tendsto.comp (hc.tendsto μ)).mono_left
    nhdsWithin_le_nhds |>.congr' ?_) (tendsto_lommelCapitalSFormula μ ν hz)
  filter_upwards [eventually_regular ν μ, nhdsWithin_le_nhds ((hc.tendsto μ).eventually hS')]
    with μ' hμ' hS''
  exact (hS'' hμ'.1 hμ'.2).symm

/-- For `z ≠ 0`, `ν ↦ S_{μ,ν}(z)` is entire: the singularities of the formula DLMF 11.9.5 in the
order `ν` are removable. -/
theorem differentiable_lommelCapitalS_order (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => lommelCapitalS μ ν z := fun ν =>
  ((analyticAt_lommelCapitalS_orders hz (μ, ν)).comp
    (analyticAt_const.prod analyticAt_id)).differentiableAt

/-- The exceptional values of the order `ν` are isolated: near any `ν₀`, every `ν ≠ ν₀` is
regular. -/
private theorem eventually_regular_order (μ ν₀ : ℂ) : ∀ᶠ ν in 𝓝[≠] ν₀,
    (∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, μ + ν ≠ -(2 * n + 1) := by
  -- `μ + ν` is regular by `eventually_regular` near `ν₀`, and `μ − ν` by it near `−ν₀`.
  have hneg : Tendsto (fun ν : ℂ => -ν) (𝓝[≠] ν₀) (𝓝[≠] (-ν₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto ν₀).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun ν hν he =>
        hν (Set.mem_singleton_iff.2 (neg_injective (Set.mem_singleton_iff.1 he))))
  filter_upwards [eventually_regular μ ν₀, hneg.eventually (eventually_regular μ (-ν₀))]
    with ν h₁ h₂
  exact ⟨fun n h => h₂.2 n (by linear_combination h), fun n h => h₁.2 n (by linear_combination h)⟩

/-- For `z ≠ 0` and every `ν`, regular or exceptional, `S_{μ,ν}(z)` is the limit of the formula
DLMF 11.9.5 at the nearby orders `ν′`. -/
theorem tendsto_lommelCapitalSFormula_order (μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν' => lommelCapitalSFormula μ ν' z) (𝓝[≠] ν) (𝓝 (lommelCapitalS μ ν z)) :=
  (((differentiable_lommelCapitalS_order μ hz).continuous.tendsto ν).mono_left
    nhdsWithin_le_nhds).congr' ((eventually_regular_order μ ν).mono fun _ h =>
      lommelCapitalS_eq_lommelCapitalSFormula h.1 h.2 z)

/-! ### Lommel's equation and the recurrence -/

/-- A function continuous at `μ₀` that vanishes at the regular parameters vanishes at `μ₀`. -/
private theorem eq_zero_of_regular {ν μ₀ : ℂ} {g : ℂ → ℂ} (hg : ContinuousAt g μ₀)
    (h : ∀ μ, (∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) → (∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) → g μ = 0) :
    g μ₀ = 0 :=
  tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((eventually_regular ν μ₀).mono fun μ hμ => (h μ hμ.1 hμ.2).symm))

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
  rw [hF, bessel_ode_lhs_add_const_mul
    (f := fun w => lommelSmallS μ ν w +
      2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
        sin ((μ - ν) * π / 2) * besselJ ν w)
    ((analyticAt_lommelSmallS μ ν hz).add (analyticAt_const.mul (analyticAt_besselJ ν hz)))
    (analyticOnNhd_besselY ν z hz),
    bessel_ode_lhs_add_const_mul (analyticAt_lommelSmallS μ ν hz) (analyticAt_besselJ ν hz),
    lommelSmallS_ode h₁ h₂ hz, bessel_ode_div_sq hz0 (besselJ_ode ν hz),
    bessel_ode_div_sq hz0 (besselY_ode ν hz)]
  ring

/-- Lommel's equation (DLMF 11.9.1) for `S_{μ,ν}`, at all parameters: on the slit plane,
`S_{μ,ν}′′ + S_{μ,ν}′/z + (1 − ν²/z²) S_{μ,ν} = z^{μ−1}`. -/
theorem lommelCapitalS_ode (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelCapitalS μ ν) z + deriv (lommelCapitalS μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelCapitalS μ ν z = z ^ (μ - 1) := by
  refine sub_eq_zero.mp (eq_zero_of_regular (ν := ν)
    (g := fun μ => deriv^[2] (lommelCapitalS μ ν) z + deriv (lommelCapitalS μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelCapitalS μ ν z - z ^ (μ - 1)) ?_ fun μ' h₁ h₂ => ?_)
  · exact ((continuous_bessel_ode_lhs (F := fun μ => lommelCapitalS μ ν)
      (fun _ => analyticAt_uncurry_lommelCapitalS ν hz) continuous_const).sub
        ((continuous_id.sub continuous_const).const_cpow
          (Or.inl (slitPlane_ne_zero hz)))).continuousAt
  · rw [funext (lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂), lommelCapitalSFormula_ode h₁ h₂ hz,
      sub_self]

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
parameters: `S_{μ+2,ν}(z) = z^{μ+1} − ((μ + 1)² − ν²) S_{μ,ν}(z)` for `z ≠ 0`. -/
theorem lommelCapitalS_add_two (μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    lommelCapitalS (μ + 2) ν z =
      z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapitalS μ ν z := by
  have hS := (differentiable_lommelCapitalS ν hz).continuous
  refine sub_eq_zero.mp (eq_zero_of_regular (ν := ν) (g := fun μ => lommelCapitalS (μ + 2) ν z -
    (z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapitalS μ ν z)) ?_ fun μ' h₁ h₂ => ?_)
  · have h1 : Continuous fun μ : ℂ => μ + 1 := by fun_prop
    exact ((hS.comp (by fun_prop : Continuous fun μ : ℂ => μ + 2)).sub
      ((h1.const_cpow (Or.inl hz)).sub (((h1.pow 2).sub continuous_const).mul hS))).continuousAt
  · have h₁' : ∀ n : ℕ, μ' + 2 - ν ≠ -(2 * n + 1) :=
      fun n h => h₁ (n + 1) (by push_cast; linear_combination h)
    have h₂' : ∀ n : ℕ, μ' + 2 + ν ≠ -(2 * n + 1) :=
      fun n h => h₂ (n + 1) (by push_cast; linear_combination h)
    rw [lommelCapitalS_eq_lommelCapitalSFormula h₁' h₂',
      lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂, lommelCapitalSFormula_add_two h₁ h₂ hz,
      sub_self]

end Complex
