/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.MarketImpact.FeedbackVolatility
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# First variation of feedback prices

Program traders hedging finitely many claims `i` at feedback scale `ρ`, with deterministic weights
`w_j(t)`, demand `H = ρ ∑ⱼ wⱼ(t) ∂ₓCⱼ` units of the asset. The prices `C_i^ρ(x, t)` then solve the
coupled feedback pricing equations

`∂ₜCᵢ + σ_fb² ∂ₓₓCᵢ / 2 + r (x ∂ₓCᵢ - Cᵢ) = 0`,  `σ_fb = σ x (1 - H) / (1 - H - x ∂ₓH)`,

whose residuals are `TauCeti.Finance.linearFeedbackResidual`. At `ρ = 0` there is no feedback and
each equation is the Black–Scholes equation. This file differentiates a smooth family of solutions
in `ρ` at `ρ = 0`: the first variation `C_i¹ = ∂_ρ C_i^ρ |_{ρ=0}` solves the Black–Scholes equation
with the source

`L_BS C_i¹ = -σ² x³ Γᵢ ∑ⱼ wⱼ(t) Γⱼ`,  `Γⱼ = ∂ₓₓCⱼ⁰`,

which contains every cross-claim gamma term
(`TauCeti.Finance.residual_deriv_eq_neg_mul_sum_of_linearFeedbackResidual`). For a single claim
hedged with unit weight the source is the gamma square `-σ² x³ (∂ₓₓC⁰)²`
(`TauCeti.Finance.residual_deriv_eq_neg_sq_of_linearFeedbackResidual`).

The family is assumed jointly `C³` in `(ρ, x, t)` near `(0, x, t)`; this is what makes the
derivative in `ρ` commute with the derivatives in `x` and `t`. No positive-margin hypothesis is
needed: at `ρ = 0` the clearing denominator is `1`.

## References

* R. Sircar, G. Papanicolaou, *General Black–Scholes models accounting for increased market
  volatility from hedging strategies*, Applied Mathematical Finance 5 (1998), 45–82, §3,
  equations (3.1)–(3.3) and (3.15).
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.Finance

/-! ### Derivatives of slices of a map of three real variables -/

section Slices

variable {G : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ}

/-- The derivative of `G` along the first axis is its Fréchet derivative applied to `(1, 0, 0)`. -/
private theorem hasDerivAt_slice₀ (hG : DifferentiableAt ℝ G (a, b, c)) :
    HasDerivAt (fun s ↦ G (s, b, c)) (fderiv ℝ G (a, b, c) (1, 0, 0)) a :=
  hG.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a (b, c)))

/-- The derivative of `G` along the second axis is its Fréchet derivative applied to `(0, 1, 0)`. -/
private theorem hasDerivAt_slice₁ (hG : DifferentiableAt ℝ G (a, b, c)) :
    HasDerivAt (fun s ↦ G (a, s, c)) (fderiv ℝ G (a, b, c) (0, 1, 0)) b :=
  hG.hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b c)))

/-- The derivative of `G` along the third axis is its Fréchet derivative applied to `(0, 0, 1)`. -/
private theorem hasDerivAt_slice₂ (hG : DifferentiableAt ℝ G (a, b, c)) :
    HasDerivAt (fun s ↦ G (a, b, s)) (fderiv ℝ G (a, b, c) (0, 0, 1)) c :=
  hG.hasFDerivAt.comp_hasDerivAt c
    ((hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id c)))

/-- A property holding near `(a, b, c)` holds near `a` on the slice through `(a, b, c)` parallel to
the first axis. -/
private theorem eventually_slice₀ {P : ℝ × ℝ × ℝ → Prop} (h : ∀ᶠ q in 𝓝 (a, b, c), P q) :
    ∀ᶠ s in 𝓝 a, P (s, b, c) :=
  ((by fun_prop : Continuous fun s : ℝ ↦ (s, b, c)).tendsto a).eventually h

/-- A property holding near `(a, b, c)` holds near `b` on the slice through `(a, b, c)` parallel to
the second axis. -/
private theorem eventually_slice₁ {P : ℝ × ℝ × ℝ → Prop} (h : ∀ᶠ q in 𝓝 (a, b, c), P q) :
    ∀ᶠ s in 𝓝 b, P (a, s, c) :=
  ((by fun_prop : Continuous fun s : ℝ ↦ (a, s, c)).tendsto b).eventually h

/-- A property holding near `(a, b, c)` holds near `c` on the slice through `(a, b, c)` parallel to
the third axis. -/
private theorem eventually_slice₂ {P : ℝ × ℝ × ℝ → Prop} (h : ∀ᶠ q in 𝓝 (a, b, c), P q) :
    ∀ᶠ s in 𝓝 c, P (a, b, s) :=
  ((by fun_prop : Continuous fun s : ℝ ↦ (a, b, s)).tendsto c).eventually h

end Slices

/-- Near a point where the uncurried map `(s, y, u) ↦ C s y u` is `C²`, its partial derivatives in
each variable, and the second partial derivative in the middle variable, are its iterated
directional derivatives along the coordinate axes. -/
private theorem eventually_deriv_eq_iteratedFDerivAlong {C : ℝ → ℝ → ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hC : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1 q.2.2) p) :
    ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun s ↦ C s q.2.1 q.2.2)
        (iteratedFDerivAlong ℝ [(1, 0, 0)] (fun q ↦ C q.1 q.2.1 q.2.2) q) q.1 ∧
      HasDerivAt (fun s ↦ C q.1 s q.2.2)
        (iteratedFDerivAlong ℝ [(0, 1, 0)] (fun q ↦ C q.1 q.2.1 q.2.2) q) q.2.1 ∧
      HasDerivAt (deriv fun s ↦ C q.1 s q.2.2)
        (iteratedFDerivAlong ℝ [(0, 1, 0), (0, 1, 0)] (fun q ↦ C q.1 q.2.1 q.2.2) q) q.2.1 ∧
      HasDerivAt (fun s ↦ C q.1 q.2.1 s)
        (iteratedFDerivAlong ℝ [(0, 0, 1)] (fun q ↦ C q.1 q.2.1 q.2.2) q) q.2.2 := by
  set g : ℝ × ℝ × ℝ → ℝ := fun q ↦ C q.1 q.2.1 q.2.2
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g q ∧
      DifferentiableAt ℝ (iteratedFDerivAlong ℝ [(0, 1, 0)] g) q := by
    filter_upwards [hC.eventually (by simp)] with q hq
    exact ⟨hq.differentiableAt (by simp),
      (hq.iteratedFDerivAlong (m := 1) _ (by norm_num)).differentiableAt one_ne_zero⟩
  filter_upwards [hd, hd.eventually_nhds] with ⟨s, y, u⟩ ⟨hq₀, hq₁⟩ hnear
  simp only [iteratedFDerivAlong_cons_apply (vs := []), iteratedFDerivAlong_nil]
  refine ⟨hasDerivAt_slice₀ hq₀, hasDerivAt_slice₁ hq₀, ?_, hasDerivAt_slice₂ hq₀⟩
  rw [iteratedFDerivAlong_cons_apply]
  refine (hasDerivAt_slice₁ hq₁).congr_of_eventuallyEq ?_
  filter_upwards [eventually_slice₁ hnear] with y' hy'
  simpa using (hasDerivAt_slice₁ hy'.1).deriv

/-- For a map which is `C³` at `p`, differentiating along a list `l` of at most two directions and
then along `v` is the same at `p` as differentiating along `v` first. -/
private theorem iteratedFDerivAlong_append_singleton_apply {g : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hg : ContDiffAt ℝ 3 g p) {l : List (ℝ × ℝ × ℝ)} (hl : l.length ≤ 2) (v : ℝ × ℝ × ℝ) :
    iteratedFDerivAlong ℝ (l ++ [v]) g p = iteratedFDerivAlong ℝ (v :: l) g p := by
  refine (List.perm_middle.trans (by simp)).iteratedFDerivAlong_eq_of_contDiffAt hg ?_
  rw [minSmoothness_of_isRCLikeNormedField]
  simp only [List.length_append, List.length_singleton]
  exact_mod_cast (by omega : l.length + 1 ≤ 3)

/-- The Black–Scholes residual of the first variation `(y, u) ↦ ∂_ρ C(0, y, u)` of a family
`C(ρ, y, u)` which is `C³` at `(0, x, t)`, written with iterated directional derivatives in which
the derivative in `ρ` is taken first. -/
private theorem residual_deriv_eq_iteratedFDerivAlong {C : ℝ → ℝ → ℝ → ℝ} {r σ x t : ℝ}
    (hC : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2.1 q.2.2) (0, x, t)) :
    BlackScholes.residual r σ (fun y u ↦ deriv (fun ρ ↦ C ρ y u) 0) x t =
      iteratedFDerivAlong ℝ [(1, 0, 0), (0, 0, 1)] (fun q ↦ C q.1 q.2.1 q.2.2) (0, x, t) +
        σ ^ 2 * x ^ 2 / 2 * iteratedFDerivAlong ℝ [(1, 0, 0), (0, 1, 0), (0, 1, 0)]
          (fun q ↦ C q.1 q.2.1 q.2.2) (0, x, t) +
        r * (x * iteratedFDerivAlong ℝ [(1, 0, 0), (0, 1, 0)]
            (fun q ↦ C q.1 q.2.1 q.2.2) (0, x, t) -
          iteratedFDerivAlong ℝ [(1, 0, 0)] (fun q ↦ C q.1 q.2.1 q.2.2) (0, x, t)) := by
  set g : ℝ × ℝ × ℝ → ℝ := fun q ↦ C q.1 q.2.1 q.2.2
  -- The parameter derivative `C' s y u = ∂_ρ C(s, y, u)` agrees near `(0, x, t)` with the
  -- directional derivative of `g` along the first axis, which is `C²` there.
  set C' : ℝ → ℝ → ℝ → ℝ := fun s y u ↦ deriv (fun ρ ↦ C ρ y u) s
  have hC' : (fun q : ℝ × ℝ × ℝ ↦ C' q.1 q.2.1 q.2.2) =ᶠ[𝓝 (0, x, t)]
      iteratedFDerivAlong ℝ [(1, 0, 0)] g := by
    filter_upwards [eventually_deriv_eq_iteratedFDerivAlong (hC.of_le (by norm_num))] with q hq
    exact hq.1.deriv
  have hC'2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ C' q.1 q.2.1 q.2.2) (0, x, t) :=
    (hC.iteratedFDerivAlong [(1, 0, 0)] (by norm_num)).congr_of_eventuallyEq hC'
  have hA (l : List (ℝ × ℝ × ℝ)) (hl : l.length ≤ 2) :
      iteratedFDerivAlong ℝ l (fun q : ℝ × ℝ × ℝ ↦ C' q.1 q.2.1 q.2.2) (0, x, t) =
        iteratedFDerivAlong ℝ ((1, 0, 0) :: l) g (0, x, t) := by
    rw [(hC'.iteratedFDerivAlong l).eq_of_nhds, ← iteratedFDerivAlong_append,
      iteratedFDerivAlong_append_singleton_apply hC hl]
  obtain ⟨h₀, -⟩ := (eventually_deriv_eq_iteratedFDerivAlong (hC.of_le (by norm_num))).self_of_nhds
  obtain ⟨-, h₁, h₁₁, h₂⟩ := (eventually_deriv_eq_iteratedFDerivAlong hC'2).self_of_nhds
  simp only [C'] at h₁ h₁₁ h₂
  rw [BlackScholes.residual_def, h₂.deriv, h₁₁.deriv, h₁.deriv, h₀.deriv, hA _ (by simp),
    hA _ (by simp), hA _ (by simp)]

/-! ### The first-variation equation -/

section FiniteFamily

variable {ι : Type*} [Fintype ι] {r σ x t : ℝ} {w : ι → ℝ → ℝ} {F : ℝ → ι → ℝ → ℝ → ℝ} {i : ι}

/-- Differentiating the feedback residual of claim `i` in the feedback scale `ρ` at `ρ = 0`, for a
family of prices which is `C³` at `(0, x, t)` and solves the coupled feedback equation of claim `i`
for `ρ` near `0`, with all derivatives written as iterated directional derivatives. -/
private theorem iteratedFDerivAlong_feedback_eq_zero
    (hF : ∀ j, ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ F p.1 j p.2.1 p.2.2) (0, x, t))
    (hres : ∀ᶠ ρ in 𝓝 0, linearFeedbackResidual r σ
      (fun z u ↦ ρ * ∑ j, w j u * deriv (fun y ↦ F ρ j y u) z) (F ρ i) x t = 0) :
    iteratedFDerivAlong ℝ [(1, 0, 0), (0, 0, 1)] (fun p ↦ F p.1 i p.2.1 p.2.2) (0, x, t) +
      σ ^ 2 * x ^ 3 *
        iteratedFDerivAlong ℝ [(0, 1, 0), (0, 1, 0)] (fun p ↦ F p.1 i p.2.1 p.2.2) (0, x, t) *
        ∑ j, w j t *
          iteratedFDerivAlong ℝ [(0, 1, 0), (0, 1, 0)] (fun p ↦ F p.1 j p.2.1 p.2.2) (0, x, t) +
      σ ^ 2 * x ^ 2 / 2 * iteratedFDerivAlong ℝ [(1, 0, 0), (0, 1, 0), (0, 1, 0)]
        (fun p ↦ F p.1 i p.2.1 p.2.2) (0, x, t) +
      r * (x * iteratedFDerivAlong ℝ [(1, 0, 0), (0, 1, 0)]
          (fun p ↦ F p.1 i p.2.1 p.2.2) (0, x, t) -
        iteratedFDerivAlong ℝ [(1, 0, 0)] (fun p ↦ F p.1 i p.2.1 p.2.2) (0, x, t)) = 0 := by
  set g : ι → ℝ × ℝ × ℝ → ℝ := fun j p ↦ F p.1 j p.2.1 p.2.2
  set A : ι → List (ℝ × ℝ × ℝ) → ℝ → ℝ := fun j l ρ ↦ iteratedFDerivAlong ℝ l (g j) (ρ, x, t)
  -- Along `ρ ↦ (ρ, x, t)` each iterated derivative of order at most two is differentiable.
  have hA (j : ι) (l : List (ℝ × ℝ × ℝ)) (hl : l.length ≤ 2) :
      HasDerivAt (A j l) (iteratedFDerivAlong ℝ ((1, 0, 0) :: l) (g j) (0, x, t)) 0 := by
    rw [iteratedFDerivAlong_cons_apply]
    refine hasDerivAt_slice₀
      (((hF j).iteratedFDerivAlong (m := 1) l ?_).differentiableAt one_ne_zero)
    have hl' : l.length + 1 ≤ 3 := by omega
    rw [add_comm]
    exact_mod_cast hl'
  -- The residual of claim `i` at `(x, t)`, as a function of `ρ` near `0`.
  set Φ : ℝ → ℝ := fun ρ ↦ A i [(0, 0, 1)] ρ +
    linearFeedbackVolatility σ x (ρ * ∑ j, w j t * A j [(0, 1, 0)] ρ)
      (ρ * ∑ j, w j t * A j [(0, 1, 0), (0, 1, 0)] ρ) ^ 2 / 2 * A i [(0, 1, 0), (0, 1, 0)] ρ +
    r * (x * A i [(0, 1, 0)] ρ - A i [] ρ)
  have hΦ : Φ =ᶠ[𝓝 0] 0 := by
    filter_upwards [hres, eventually_slice₀ (eventually_all.2 fun j ↦
      eventually_deriv_eq_iteratedFDerivAlong (C := fun s y u ↦ F s j y u)
        ((hF j).of_le (by norm_num)))] with ρ hρ hq
    have hH : HasDerivAt (fun z ↦ ρ * ∑ j, w j t * deriv (fun y ↦ F ρ j y t) z)
        (ρ * ∑ j, w j t * A j [(0, 1, 0), (0, 1, 0)] ρ) x :=
      (HasDerivAt.fun_sum fun j _ ↦ (hq j).2.2.1.const_mul (w j t)).const_mul ρ
    rw [Pi.zero_apply, ← hρ, linearFeedbackResidual_def, hH.deriv, (hq i).2.2.2.deriv,
      (hq i).2.2.1.deriv]
    simp only [(hq _).2.1.deriv, Φ, A, iteratedFDerivAlong_nil, g]
  have hsum (l : List (ℝ × ℝ × ℝ)) (hl : l.length ≤ 2) :
      HasDerivAt (fun ρ ↦ ρ * ∑ j, w j t * A j l ρ) (∑ j, w j t * A j l 0) 0 := by
    convert (hasDerivAt_id' (0 : ℝ)).mul
      (HasDerivAt.fun_sum fun j _ ↦ (hA j l hl).const_mul (w j t)) using 1
    simp
  have hV := hasDerivAt_linearFeedbackVolatility_of_eq_zero (σ := σ) (x := x)
    (hsum [(0, 1, 0)] (by simp)) (hsum [(0, 1, 0), (0, 1, 0)] (by simp)) (by simp) (by simp)
  have hdiff := (hA i [(0, 0, 1)] (by simp)).add
    ((((hV.pow 2).div_const 2).mul (hA i [(0, 1, 0), (0, 1, 0)] (by simp))).add
      ((((hA i [(0, 1, 0)] (by simp)).const_mul x).sub (hA i [] (by simp))).const_mul r))
  have hΦ' := (hdiff.congr_of_eventuallyEq (f₁ := Φ) (Eventually.of_forall fun _ ↦ by
    simp only [Φ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, add_assoc])).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hΦ)
  simp only [A, zero_mul, Pi.pow_apply, linearFeedbackVolatility_zero_zero, Nat.add_one_sub_one,
    pow_one, Nat.cast_ofNat] at hΦ'
  linear_combination hΦ'

/-- **First variation of coupled feedback prices.** Let `C_j^ρ(x, t) = F ρ j x t` be a finite family
of prices, jointly `C³` in `(ρ, x, t)` at `(0, x, t)`, such that for `ρ` near `0` claim `i` solves
the feedback pricing equation at `(x, t)` with program-trader demand `ρ ∑ⱼ wⱼ(t) ∂ₓC_j^ρ`. Then the
first variation `C_i¹ = ∂_ρ C_i^ρ |_{ρ=0}` satisfies the Black–Scholes equation at `(x, t)` with
source `-σ² x³ Γᵢ ∑ⱼ wⱼ(t) Γⱼ`, where `Γⱼ = ∂ₓₓC_j⁰` are the gammas without feedback. -/
theorem residual_deriv_eq_neg_mul_sum_of_linearFeedbackResidual
    (hF : ∀ j, ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ F p.1 j p.2.1 p.2.2) (0, x, t))
    (hres : ∀ᶠ ρ in 𝓝 0, linearFeedbackResidual r σ
      (fun z u ↦ ρ * ∑ j, w j u * deriv (fun y ↦ F ρ j y u) z) (F ρ i) x t = 0) :
    BlackScholes.residual r σ (fun y u ↦ deriv (fun ρ ↦ F ρ i y u) 0) x t =
      -(σ ^ 2 * x ^ 3 * deriv (deriv fun y ↦ F 0 i y t) x *
        ∑ j, w j t * deriv (deriv fun y ↦ F 0 j y t) x) := by
  have hΓ (j : ι) : deriv (deriv fun y ↦ F 0 j y t) x =
      iteratedFDerivAlong ℝ [(0, 1, 0), (0, 1, 0)] (fun p ↦ F p.1 j p.2.1 p.2.2) (0, x, t) :=
    (eventually_deriv_eq_iteratedFDerivAlong (C := fun s y u ↦ F s j y u)
      ((hF j).of_le (by norm_num))).self_of_nhds.2.2.1.deriv
  rw [residual_deriv_eq_iteratedFDerivAlong (C := fun s y u ↦ F s i y u) (hF i)]
  simp only [hΓ]
  linear_combination iteratedFDerivAlong_feedback_eq_zero hF hres

end FiniteFamily

/-- **First variation of a single feedback price.** Let `C^ρ(x, t) = F ρ x t` be jointly `C³` in
`(ρ, x, t)` at `(0, x, t)` and, for `ρ` near `0`, solve at `(x, t)` the feedback pricing equation
of a single claim hedged with demand `ρ ∂ₓC^ρ`. Then the first variation `C¹ = ∂_ρ C^ρ |_{ρ=0}`
satisfies the Black–Scholes equation at `(x, t)` with the gamma-square source `-σ² x³ (∂ₓₓC⁰)²`. -/
theorem residual_deriv_eq_neg_sq_of_linearFeedbackResidual {r σ x t : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (0, x, t))
    (hres : ∀ᶠ ρ in 𝓝 0, linearFeedbackResidual r σ
      (fun z u ↦ ρ * deriv (fun y ↦ F ρ y u) z) (F ρ) x t = 0) :
    BlackScholes.residual r σ (fun y u ↦ deriv (fun ρ ↦ F ρ y u) 0) x t =
      -(σ ^ 2 * x ^ 3 * deriv (deriv fun y ↦ F 0 y t) x ^ 2) := by
  have := residual_deriv_eq_neg_mul_sum_of_linearFeedbackResidual (ι := Unit) (w := fun _ _ ↦ 1)
    (F := fun ρ _ ↦ F ρ) (i := ()) (fun _ ↦ hF) (by simpa using hres)
  simpa [sq, mul_assoc] using this

end TauCeti.Finance
