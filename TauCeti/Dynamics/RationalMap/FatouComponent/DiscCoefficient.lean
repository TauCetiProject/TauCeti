/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Weak
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Wirtinger.Weak.ClosedBall
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Polynomial.Order

/-!
# Beltrami coefficients on a disc that are not infinitesimally trivial

Fix a closed disc `B = {|z - a| ≤ ρ}`, `ρ > 0`. For `k ≥ 0` the coefficient
`ν_k = (k + 1) \bar{(z - a)}^k` on `B`, extended by zero, has the explicit solution

```text
u_k(z) = \bar{(z - a)}^(k+1)           on B,
u_k(z) = ρ^(2k+2) (z - a)^(-(k+1))     off B
```

of `\bar∂u_k = ν_k` (`TauCeti.conjPowSolution`). It is continuous because
`\bar{(z - a)} = ρ² / (z - a)` on the boundary circle, holomorphic off `B`, and tends to `0` at
infinity; the weak equation holds on the whole plane
(`TauCeti.hasWeakConjWirtingerDerivOn_conjPowSolution`), by the gluing theorem
`TauCeti.hasWeakConjWirtingerDerivOn_piecewise_closedBall`.

The main result is the **recognition of triviality**
(`TauCeti.eq_zero_of_hasWeakConjWirtingerDerivOn`): let `U` be a bounded open set containing `B`
and `v` a function continuous on the closure of `U`, vanishing on its boundary, with
`\bar∂v = ∑_{k ≤ n} c_k ν_k` weakly on `U`. Then every `c_k` is `0`. So no nonzero combination of
the `ν_k` is the `\bar∂`-derivative of a vector field that vanishes on the boundary of `U`. In
Sullivan's no-wandering-domains theorem `U` is a wandering Fatou component, the `ν_k` are spread
to invariant Beltrami coefficients of a rational map, and a vector field `v` as above is produced
from too many of them by a dimension count; this result is the contradiction.

The proof subtracts `u = ∑ c_k u_k`: by Weyl's lemma `w = v - u` is holomorphic on `U`. Off `B`,
`(z - a)^(n+1) u(z)` is the polynomial `q(z) = ∑ c_k ρ^(2k+2) (z - a)^(n-k)` of degree at most
`n`, so `(z - a)^(n+1) w + q` is holomorphic on `U`, continuous on its closure and zero on its
boundary, where `v = 0`. By the maximum principle it vanishes on `U`, so `q` vanishes to order
`n + 1` at `a`, hence `q = 0` and `c = 0`. No Riemann map, reflection, connectedness of `U` or
regularity of its boundary is used.

The coefficients `ν_k` are linearly independent almost everywhere
(`TauCeti.eq_zero_of_indicator_closedBall_ae_eq_zero`), the case `v = 0` of the recognition.

## Main definitions

* `TauCeti.conjPowSolution a ρ k`: the explicit solution `u_k` of `\bar∂u = ν_k`.

## Main results

* `TauCeti.continuous_conjPowSolution`, `TauCeti.differentiableOn_conjPowSolution`,
  `TauCeti.tendsto_conjPowSolution_cocompact`: `u_k` is continuous, holomorphic off `B` and tends
  to `0` at infinity.
* `TauCeti.hasWeakConjWirtingerDerivOn_conjPowSolution`: `\bar∂u_k = ν_k` weakly.
* `TauCeti.eq_zero_of_hasWeakConjWirtingerDerivOn`: the recognition of triviality.
* `TauCeti.eq_zero_of_indicator_closedBall_ae_eq_zero`: the `ν_k` are linearly independent in
  `L^∞`.

## References

* C. T. McMullen, *Riemann Surfaces, Dynamics and Geometry*, course notes, Harvard University:
  the Examples after Theorem 5.28 (the explicit solutions for the unit disc), Proposition 5.29 and
  Theorem 5.30.
* S. Zakeri, *Sullivan's proof of Fatou's no wandering domain conjecture*, notes, 2002, §4,
  Lemma.
-/

public section

open Complex Filter Metric MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate Topology

namespace TauCeti

variable {a : ℂ} {ρ : ℝ} {k : ℕ} {z : ℂ}

open scoped Classical in
/-- The explicit solution `u_k` of `\bar∂u = (k + 1) \bar{(z - a)}^k` on the closed disc
`|z - a| ≤ ρ`, `\bar∂u = 0` off it: `u_k(z) = \bar{(z - a)}^(k+1)` on the closed disc and
`u_k(z) = ρ^(2k+2) / (z - a)^(k+1)` off it. -/
noncomputable def conjPowSolution (a : ℂ) (ρ : ℝ) (k : ℕ) : ℂ → ℂ :=
  (closedBall a ρ).piecewise (fun z ↦ conj (z - a) ^ (k + 1))
    fun z ↦ (ρ : ℂ) ^ (2 * k + 2) / (z - a) ^ (k + 1)

theorem conjPowSolution_of_mem (hz : z ∈ closedBall a ρ) :
    conjPowSolution a ρ k z = conj (z - a) ^ (k + 1) := by
  classical
  exact piecewise_eq_of_mem _ _ _ hz

theorem conjPowSolution_of_notMem (hz : z ∉ closedBall a ρ) :
    conjPowSolution a ρ k z = (ρ : ℂ) ^ (2 * k + 2) / (z - a) ^ (k + 1) := by
  classical
  exact piecewise_eq_of_notMem _ _ _ hz

/-- On the circle `|z - a| = ρ`, `\bar{(z - a)}^(k+1) = ρ^(2k+2) / (z - a)^(k+1)`: the two pieces
of `TauCeti.conjPowSolution` agree there. -/
private theorem conj_sub_pow_eq_of_mem_sphere (hz : z ∈ sphere a ρ) :
    conj (z - a) ^ (k + 1) = (ρ : ℂ) ^ (2 * k + 2) / (z - a) ^ (k + 1) := by
  rcases eq_or_ne z a with rfl | hza
  · have hρ : ρ = 0 := by simpa [eq_comm] using hz
    simp [hρ]
  have hnorm : ‖z - a‖ = ρ := by simpa [dist_eq_norm] using hz
  have hconj : conj (z - a) = (ρ : ℂ) ^ 2 / (z - a) := by
    rw [eq_div_iff (sub_ne_zero.2 hza), ← hnorm, mul_comm, mul_conj, normSq_eq_norm_sq]
    push_cast
    ring
  rw [hconj, div_pow, ← pow_mul]
  ring_nf

/-- The conjugate Wirtinger derivative of `\bar{(z - a)}^(k+1)` is `(k + 1) \bar{(z - a)}^k`. -/
private theorem conjWirtingerDeriv_conj_sub_pow (z : ℂ) :
    conjWirtingerDeriv (fun z ↦ conj (z - a) ^ (k + 1)) z 1 =
      ((k : ℂ) + 1) * conj (z - a) ^ k := by
  have hd : DifferentiableAt ℝ (fun z : ℂ ↦ conj (z - a)) z :=
    (conjCLE.differentiable.comp (differentiable_id.sub_const a)).differentiableAt
  have hda : DifferentiableAt ℂ (fun z : ℂ ↦ z - a) z := differentiableAt_id.sub_const a
  have hw : wirtingerDeriv (fun z : ℂ ↦ z - a) z 1 = 1 := by
    rw [hda.wirtingerDeriv_eq_fderiv]
    simp
  rw [conjWirtingerDeriv_fun_pow hd]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [conjWirtingerDeriv_conj_comp_apply, hw]
  simp

private theorem contDiff_conj_sub_pow : ContDiff ℝ 1 fun z : ℂ ↦ conj (z - a) ^ (k + 1) :=
  (conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)).pow _

private theorem differentiableAt_div_sub_pow (hz : z ≠ a) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * k + 2) / (z - a) ^ (k + 1)) z :=
  DifferentiableAt.div (differentiableAt_const _)
    (DifferentiableAt.pow (differentiableAt_id.sub_const a) _) (pow_ne_zero _ (sub_ne_zero.2 hz))

private theorem contDiffAt_div_sub_pow (hz : z ≠ a) :
    ContDiffAt ℝ 1 (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * k + 2) / (z - a) ^ (k + 1)) z := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * k + 2) / (z - a) ^ (k + 1)) {a}ᶜ :=
    fun y hy ↦ (differentiableAt_div_sub_pow hy).differentiableWithinAt
  exact ((hd.contDiffOn isClosed_singleton.isOpen_compl).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hz)).restrict_scalars ℝ

/-- `u_k` is continuous, for `ρ ≥ 0`. -/
theorem continuous_conjPowSolution (hρ : 0 ≤ ρ) : Continuous (conjPowSolution a ρ k) := by
  classical
  rcases hρ.eq_or_lt with rfl | hρ
  · -- the degenerate disc: both pieces vanish wherever they are used
    convert continuous_const (y := (0 : ℂ)) using 1
    funext z
    by_cases hz : z ∈ closedBall a 0
    · rw [conjPowSolution_of_mem hz, show z = a by simpa using hz]
      simp
    · rw [conjPowSolution_of_notMem hz]
      simp
  refine continuous_piecewise (fun z hz ↦ conj_sub_pow_eq_of_mem_sphere
    (frontier_closedBall_subset_sphere hz)) contDiff_conj_sub_pow.continuous.continuousOn ?_
  refine fun z hz ↦ (differentiableAt_div_sub_pow (a := a) (ρ := ρ) (k := k)
    fun hza ↦ ?_).continuousAt.continuousWithinAt
  rw [closure_compl, interior_closedBall _ hρ.ne'] at hz
  exact hz (hza ▸ mem_ball_self hρ)

/-- `u_k` is holomorphic off the closed disc, for `ρ ≥ 0`. -/
theorem differentiableOn_conjPowSolution (hρ : 0 ≤ ρ) :
    DifferentiableOn ℂ (conjPowSolution a ρ k) (closedBall a ρ)ᶜ := by
  intro z hz
  have hza : z ≠ a := fun h ↦ hz (h ▸ mem_closedBall_self hρ)
  refine ((differentiableAt_div_sub_pow (a := a) (ρ := ρ) (k := k) hza).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
  exact conjPowSolution_of_notMem hy

/-- `u_k` tends to `0` at infinity. -/
theorem tendsto_conjPowSolution_cocompact :
    Tendsto (conjPowSolution a ρ k) (cocompact ℂ) (𝓝 0) := by
  have hinv : Tendsto (fun z : ℂ ↦ (z - a)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded a)
  have hlim := (hinv.pow (k + 1)).const_mul ((ρ : ℂ) ^ (2 * k + 2))
  rw [zero_pow (Nat.succ_ne_zero k), mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [(isCompact_closedBall a ρ).compl_mem_cocompact] with z hz
  rw [conjPowSolution_of_notMem hz, inv_pow, div_eq_mul_inv]

/-- **The explicit solution of `\bar∂u = ν_k`.** For `ρ ≥ 0`, `u_k` solves
`\bar∂u_k = (k + 1) \bar{(z - a)}^k` on the closed disc `|z - a| ≤ ρ` and `\bar∂u_k = 0` off it,
weakly on every open subset of the plane. -/
theorem hasWeakConjWirtingerDerivOn_conjPowSolution (hρ : 0 ≤ ρ) (k : ℕ) (Ω : Opens ℂ) :
    HasWeakConjWirtingerDerivOn volume Ω (conjPowSolution a ρ k)
      ((closedBall a ρ).indicator fun z ↦ ((k : ℂ) + 1) * conj (z - a) ^ k) := by
  classical
  rcases hρ.eq_or_lt with rfl | hρ
  · -- the degenerate disc is a null set, on which the coefficient is concentrated
    have hu : conjPowSolution a 0 k = 0 := by
      funext z
      by_cases hz : z ∈ closedBall a 0
      · rw [conjPowSolution_of_mem hz, show z = a by simpa using hz]
        simp
      · rw [conjPowSolution_of_notMem hz]
        simp
    rw [hu]
    refine hasWeakConjWirtingerDerivOn_zero.congr_ae_deriv (ae_restrict_of_ae ?_)
    have hnull : volume (closedBall a 0) = 0 := by simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
    rw [indicator_of_notMem hz, Pi.zero_apply]
  have h := hasWeakConjWirtingerDerivOn_piecewise_closedBall
    (fun z _ ↦ (contDiff_conj_sub_pow (a := a) (k := k)).contDiffAt)
    (fun z hz ↦ contDiffAt_div_sub_pow fun hza ↦ hz (by simpa [hza] using hρ))
    (fun z hz ↦ conj_sub_pow_eq_of_mem_sphere hz) Ω
  refine h.congr_ae_deriv (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ closedBall a ρ
  · rw [piecewise_eq_of_mem _ _ _ hz, indicator_of_mem hz, conjWirtingerDeriv_conj_sub_pow]
  · rw [piecewise_eq_of_notMem _ _ _ hz, indicator_of_notMem hz,
      (differentiableAt_div_sub_pow (a := a) (ρ := ρ) (k := k) fun hza ↦
        hz (hza ▸ mem_closedBall_self hρ.le)).conjWirtingerDeriv_eq_zero]
    simp

/-- **Linear combinations of the explicit solutions.** For `ρ ≥ 0` and coefficients `c_k`,
`∑ c_k u_k` solves `\bar∂u = ∑ c_k (k + 1) \bar{(z - a)}^k` on the closed disc and `\bar∂u = 0`
off it, weakly on every open subset of the plane. -/
theorem hasWeakConjWirtingerDerivOn_sum_conjPowSolution (hρ : 0 ≤ ρ) {n : ℕ}
    (c : Fin (n + 1) → ℂ) (Ω : Opens ℂ) :
    HasWeakConjWirtingerDerivOn volume Ω (fun z ↦ ∑ k : Fin (n + 1), c k * conjPowSolution a ρ k z)
      ((closedBall a ρ).indicator fun z ↦
        ∑ k : Fin (n + 1), c k * ((k : ℂ) + 1) * conj (z - a) ^ (k : ℕ)) := by
  have hsum (s : Finset (Fin (n + 1))) : HasWeakConjWirtingerDerivOn volume Ω
      (∑ k ∈ s, c k • conjPowSolution a ρ k)
      (∑ k ∈ s, c k • (closedBall a ρ).indicator fun z ↦ (((k : ℕ) : ℂ) + 1) *
        conj (z - a) ^ (k : ℕ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact ((hasWeakConjWirtingerDerivOn_conjPowSolution hρ k Ω).const_smul (c k)).add ih
  refine ((hsum Finset.univ).congr_ae (Eventually.of_forall fun z ↦ ?_)).congr_ae_deriv
    (Eventually.of_forall fun z ↦ ?_)
  · simp [Finset.sum_apply]
  · by_cases hz : z ∈ closedBall a ρ
    · simp [Finset.sum_apply, indicator_of_mem hz, mul_assoc]
    · simp [Finset.sum_apply, indicator_of_notMem hz]

/-- Off the closed disc, `(z - a)^(n+1) ∑ c_k u_k(z)` is the polynomial
`∑ c_k ρ^(2k+2) (z - a)^(n-k)`. -/
private theorem pow_mul_sum_conjPowSolution_of_notMem (hρ : 0 ≤ ρ) {n : ℕ}
    (c : Fin (n + 1) → ℂ) (hz : z ∉ closedBall a ρ) :
    (z - a) ^ (n + 1) * ∑ k : Fin (n + 1), c k * conjPowSolution a ρ k z =
      ∑ k : Fin (n + 1), c k * (ρ : ℂ) ^ (2 * (k : ℕ) + 2) * (z - a) ^ (n - k) := by
  have hza : z - a ≠ 0 := sub_ne_zero.2 fun h ↦ hz (h ▸ mem_closedBall_self hρ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (z - a) ^ (n + 1) = (z - a) ^ (n - k) * (z - a) ^ ((k : ℕ) + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [conjPowSolution_of_notMem hz, hpow]
  field_simp

/-- A polynomial `∑ b_k y^(n-k)` of degree at most `n` that agrees near `0` with `y^(n+1)` times
an analytic function is zero. -/
private theorem eq_zero_of_eventually_sum_eq_pow_mul {n : ℕ} {b : Fin (n + 1) → ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0)
    (h : ∀ᶠ y in 𝓝 (0 : ℂ), ∑ k : Fin (n + 1), b k * y ^ (n - k) = y ^ (n + 1) * g y) :
    b = 0 := by
  set P : Polynomial ℂ := ∑ k : Fin (n + 1), Polynomial.C (b k) * Polynomial.X ^ (n - k)
  have hP (y : ℂ) : P.eval y = ∑ k : Fin (n + 1), b k * y ^ (n - k) := by
    simp [P, Polynomial.eval_finsetSum]
  -- `P` vanishes to order `n + 1` at `0` but has degree at most `n`
  have hdeg : P.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have horder : ((n + 1 : ℕ) : ℕ∞) ≤ P.trailingDegree := by
    rw [← Polynomial.analyticOrderAt_eval_zero]
    refine (natCast_le_analyticOrderAt ((AnalyticOnNhd.eval_polynomial P) 0 (mem_univ _))).2
      ⟨g, hg, ?_⟩
    filter_upwards [h] with y hy
    rw [hP, hy, sub_zero, smul_eq_mul]
  have hP0 : P = 0 := by
    by_contra hP0
    rw [Polynomial.trailingDegree_eq_natTrailingDegree hP0, Nat.cast_le] at horder
    have := P.natTrailingDegree_le_natDegree
    omega
  -- the coefficient of `X^(n-j)` in `P` is `b_j`
  funext j
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (n - j)) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rwa [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right_iff.2 fun h ↦
    absurd (Fin.ext (by omega)) hkj) (by simp), ite_eq_left_iff.2 fun h ↦ absurd rfl h] at hc

/-- **Recognition of triviality.** Let `U` be a bounded open set containing the closed disc
`|z - a| ≤ ρ`, `ρ > 0`, and let `v` be continuous on the closure of `U`, zero on its boundary,
with `\bar∂v = ∑_{k ≤ n} c_k (k + 1) \bar{(z - a)}^k` on the closed disc and `\bar∂v = 0` off it,
weakly on `U`. Then every `c_k` is `0`. -/
theorem eq_zero_of_hasWeakConjWirtingerDerivOn {U : Opens ℂ}
    (hU : Bornology.IsBounded (U : Set ℂ)) (hρ : 0 < ρ)
    (hB : closedBall a ρ ⊆ U) {n : ℕ} (c : Fin (n + 1) → ℂ) {v : ℂ → ℂ}
    (hv : ContinuousOn v (closure U)) (hv0 : ∀ z ∈ frontier (U : Set ℂ), v z = 0)
    (hweak : HasWeakConjWirtingerDerivOn volume U v
      ((closedBall a ρ).indicator fun z ↦
        ∑ k : Fin (n + 1), c k * ((k : ℂ) + 1) * conj (z - a) ^ (k : ℕ))) :
    c = 0 := by
  set u : ℂ → ℂ := fun z ↦ ∑ k : Fin (n + 1), c k * conjPowSolution a ρ k z
  have huc : Continuous u :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_conjPowSolution hρ.le)
  -- by Weyl's lemma `w = v - u` is holomorphic on `U`
  have hw : DifferentiableOn ℂ (v - u) U := by
    have h := hweak.sub (hasWeakConjWirtingerDerivOn_sum_conjPowSolution (a := a) hρ.le c U)
    rw [sub_self] at h
    exact h.differentiableOn ((hv.mono subset_closure).sub huc.continuousOn)
  -- `G = (z - a)^(n+1) w + q` vanishes on the boundary of `U`, so on `U` by the maximum principle
  set q : ℂ → ℂ := fun z ↦
    ∑ k : Fin (n + 1), c k * (ρ : ℂ) ^ (2 * (k : ℕ) + 2) * (z - a) ^ (n - k)
  set G : ℂ → ℂ := fun z ↦ (z - a) ^ (n + 1) * (v - u) z + q z
  have hqd : Differentiable ℂ q := by fun_prop
  have hG : DiffContOnCl ℂ G U :=
    ⟨(((differentiable_id.sub_const a).pow _).differentiableOn.mul hw).add hqd.differentiableOn,
      ((((continuous_id.sub continuous_const).pow _).continuousOn.mul
        (hv.sub huc.continuousOn))).add hqd.continuous.continuousOn⟩
  have hfr : EqOn G (fun _ ↦ 0) (frontier (U : Set ℂ)) := fun z hz ↦ by
    have hzB : z ∉ closedBall a ρ := fun h ↦ (U.isOpen.frontier_eq ▸ hz).2 (hB h)
    simp only [G, q, Pi.sub_apply, hv0 z hz, zero_sub, mul_neg, u,
      pow_mul_sum_conjPowSolution_of_notMem hρ.le c hzB, neg_add_cancel]
  have hGU := Complex.eqOn_of_eqOn_frontier hU hG (diffContOnCl_const (c := (0 : ℂ))) hfr
  -- near `a`, `q` is `-(z - a)^(n+1) w`, so the coefficients `c_k ρ^(2k+2)` of `q` vanish
  have haU : (U : Set ℂ) ∈ 𝓝 a := U.isOpen.mem_nhds (hB (mem_closedBall_self hρ.le))
  have hwa : AnalyticAt ℂ (fun y ↦ -(v - u) (a + y)) 0 :=
    ((hw.analyticAt haU).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)).neg
  have hev : ∀ᶠ y in 𝓝 (0 : ℂ), ∑ k : Fin (n + 1), c k * (ρ : ℂ) ^ (2 * (k : ℕ) + 2) *
      y ^ (n - k) = y ^ (n + 1) * -(v - u) (a + y) := by
    have ht : Tendsto (fun y : ℂ ↦ a + y) (𝓝 0) (𝓝 a) :=
      (continuous_const.add continuous_id).tendsto' 0 a (add_zero a)
    filter_upwards [ht.eventually_mem haU] with y hy
    have h := hGU hy
    simp only [G, q, add_sub_cancel_left] at h
    linear_combination h
  have hb := eq_zero_of_eventually_sum_eq_pow_mul hwa hev
  funext j
  have hj := congrFun hb j
  simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', ofReal_eq_zero, hρ.ne', false_and,
    or_false] at hj
  exact hj

/-- **Linear independence of the coefficients in `L^∞`.** For `ρ > 0`, if
`∑_{k ≤ n} c_k (k + 1) \bar{(z - a)}^k`, extended by zero off the closed disc `|z - a| ≤ ρ`,
vanishes almost everywhere, then every `c_k` is `0`. -/
theorem eq_zero_of_indicator_closedBall_ae_eq_zero (hρ : 0 < ρ) {n : ℕ} (c : Fin (n + 1) → ℂ)
    (h : (closedBall a ρ).indicator (fun z ↦
      ∑ k : Fin (n + 1), c k * ((k : ℂ) + 1) * conj (z - a) ^ (k : ℕ)) =ᵐ[volume] 0) :
    c = 0 :=
  eq_zero_of_hasWeakConjWirtingerDerivOn (U := ⟨ball a (ρ + 1), isOpen_ball⟩) isBounded_ball hρ
    (closedBall_subset_ball (by linarith)) c (v := 0) continuousOn_const (fun _ _ ↦ rfl)
    (hasWeakConjWirtingerDerivOn_zero.congr_ae_deriv (ae_restrict_of_ae h.symm))

end TauCeti
