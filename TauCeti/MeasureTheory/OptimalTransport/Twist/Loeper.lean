/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Twist.MaTrudingerWang
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Loeper's maximum principle

Let `c : E × Y → ℝ` be a cost, `U` a set of source points and `V` a set of target points. Seen from
a base point `x₀ ∈ U`, the `c`-segment `y_t = cSegment c V x₀ y₀ y₁ t` interpolates linearly between
the momenta `-Dₓ c (x₀, y₀)` and `-Dₓ c (x₀, y₁)`. **Loeper's maximum principle**
(`TauCeti.SatisfiesLoeperMaximumPrinciple`) asks that, along every `c`-segment contained in `V`
(whose momenta are momenta of points of `V`) and for every `x ∈ U`,

`c (x, y_t) - c (x₀, y_t) ≥ min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁))` for `t ∈ [0, 1]`.

This is condition (4.12) of the De Philippis–Figalli survey, item (iii) of their Theorem 4.6. It
says that the functions `c (x₀, y_t) - c (·, y_t)` stay below the maximum of
`c (x₀, y₀) - c (·, y₀)` and `c (x₀, y₁) - c (·, y₁)`, with equality at `x₀`, so that the
`c`-subdifferential of that maximum at `x₀` contains the whole `c`-segment. For the cost
`-⟪x, y⟫`, `c`-segments are segments and the principle holds because `c (x, ·) - c (x₀, ·)` is
affine.

This file proves that the principle forces the weak Ma–Trudinger–Wang condition: for a cost of
class `C⁴` on `U × interior V`, with `U` open in a Banach space and `V` a subset of a Banach space,
twisted on `V` and nondegenerate on `U × interior V`, Loeper's maximum principle implies (A3w) at
the interior points of `V`, where (A3w) is defined
(`TauCeti.SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW`).
At `x ∈ U` and `y ∈ V` with momentum `p`, take a source direction `ξ` and a momentum direction `η`
with `η ξ = 0`, and let `g s` be the second derivative of the cost in the direction `ξ` at the
target point of momentum `p + s • η`, so that the tensor is `-g'' 0`. The principle along the
`c`-segments through `y` with momenta `p ± τ • η`, at the source points `x + σ • ξ + σ ^ 2 • ν`,
gives to second order in `σ` that `G s = g s - 2 (p + s • η) ν` never has a strict local minimum
`G 0 < min (G (-τ)) (G τ)`; for `ν` with `2 η ν = g' 0` this forces `g'' 0 ≤ 0`.

The converse and Loeper's theorem, the equivalence of the principle with (A3w), are in
`TauCeti.MeasureTheory.OptimalTransport.Twist.LoeperSufficiency`.

## Main definitions

* `TauCeti.SatisfiesLoeperMaximumPrinciple c U V` — Loeper's maximum principle on `U × V`.

## Main statements

* `TauCeti.SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW` — Loeper's maximum principle implies
  the weak Ma–Trudinger–Wang condition.

## References

* G. Loeper, *On the regularity of solutions of optimal transportation problems*, Acta Math. 202
  (2009), 241--283.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527--580, Theorem 4.6 and (4.12)--(4.13),
  pp. 38--40.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology

namespace TauCeti

section Definition

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty Y]

/-- **Loeper's maximum principle** for a cost `c` on `U × V`: for every base point `x₀ ∈ U` and
every `c`-segment `t ↦ cSegment c V x₀ y₀ y₁ t` contained in `V`, that is, whose momenta at `x₀`
are momenta of points of `V`, the function `t ↦ c (x, y_t) - c (x₀, y_t)` stays above the smaller
of its values at the endpoints, for every `x ∈ U` and `t ∈ [0, 1]`. -/
def SatisfiesLoeperMaximumPrinciple (c : E × Y → ℝ) (U : Set E) (V : Set Y) : Prop :=
  ∀ x₀ ∈ U, ∀ y₀ ∈ V, ∀ y₁ ∈ V,
    segment ℝ (-fderiv ℝ (fun x' ↦ c (x', y₀)) x₀) (-fderiv ℝ (fun x' ↦ c (x', y₁)) x₀) ⊆
      (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V →
    ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) ≤
        c (x, cSegment c V x₀ y₀ y₁ t) - c (x₀, cSegment c V x₀ y₀ y₁ t)

/-- Unfolding `TauCeti.SatisfiesLoeperMaximumPrinciple`. -/
theorem satisfiesLoeperMaximumPrinciple_iff {c : E × Y → ℝ} {U : Set E} {V : Set Y} :
    SatisfiesLoeperMaximumPrinciple c U V ↔ ∀ x₀ ∈ U, ∀ y₀ ∈ V, ∀ y₁ ∈ V,
      segment ℝ (-fderiv ℝ (fun x' ↦ c (x', y₀)) x₀) (-fderiv ℝ (fun x' ↦ c (x', y₁)) x₀) ⊆
        (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V →
      ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) ≤
          c (x, cSegment c V x₀ y₀ y₁ t) - c (x₀, cSegment c V x₀ y₀ y₁ t) :=
  Iff.rfl

end Definition

/-! ### Calculus along curves -/

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {c : E × F → ℝ}

/-- The second-order chain rule along the curve `σ ↦ (x + σ • ξ + σ ^ 2 • ν, y)`. -/
private theorem deriv_deriv_curve {f : E × F → ℝ} {x : E} {y : F} (hf : ContDiffAt ℝ 2 f (x, y))
    (ξ ν : E) :
    deriv (fun σ : ℝ ↦ f (x + σ • ξ + σ ^ 2 • ν, y)) 0 = fderiv ℝ f (x, y) (ξ, 0) ∧
    deriv (deriv fun σ : ℝ ↦ f (x + σ • ξ + σ ^ 2 • ν, y)) 0 =
      fderiv ℝ (fderiv ℝ f) (x, y) (ξ, 0) (ξ, 0) + fderiv ℝ f (x, y) ((2 : ℝ) • ν, 0) := by
  set γ : ℝ → E × F := fun σ ↦ (x + σ • ξ + σ ^ 2 • ν, y)
  have hγ (σ : ℝ) : HasDerivAt γ (ξ + (2 * σ) • ν, 0) σ := by
    simpa using HasDerivAt.prodMk ((((hasDerivAt_id σ).smul_const ξ).const_add x).add
      ((hasDerivAt_pow 2 σ).smul_const ν)) (hasDerivAt_const σ y)
  have hdγ : deriv γ = fun σ ↦ (ξ + (2 * σ) • ν, (0 : F)) := funext fun σ ↦ (hγ σ).deriv
  have h2γ : iteratedDeriv 2 γ 0 = ((2 : ℝ) • ν, 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdγ]
    simpa using HasDerivAt.deriv (HasDerivAt.prodMk
      ((((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const ν).const_add ξ)
      (hasDerivAt_const (0 : ℝ) (0 : F)))
  have hγ0 : γ 0 = (x, y) := by simp [γ]
  have hf' : ContDiffAt ℝ 2 f (γ 0) := hγ0 ▸ hf
  have hγc : ContDiffAt ℝ 2 γ 0 := by fun_prop
  constructor
  · rw [show (fun σ : ℝ ↦ f (x + σ • ξ + σ ^ 2 • ν, y)) = f ∘ γ from rfl,
      fderiv_comp_deriv _ (hf'.differentiableAt two_ne_zero) (hγc.differentiableAt two_ne_zero),
      hγ0, hdγ]
    simp
  · have h := iteratedDeriv_two_comp hf' hγc
    rw [iteratedDeriv_succ, iteratedDeriv_one, h2γ, hdγ, hγ0] at h
    simpa [γ, Function.comp_def] using h

/-- If `min (a σ - a 0) (b σ - b 0) ≤ v σ - v 0` near `0`, for functions that are `C²` at `0` with
the same derivative there, then `min (a'' 0) (b'' 0) ≤ v'' 0`. Otherwise `a - v` and `b - v` would
both have a strict local minimum at `0`. -/
private theorem min_deriv_deriv_le_of_eventually {a b v : ℝ → ℝ} (ha : ContDiffAt ℝ 2 a 0)
    (hb : ContDiffAt ℝ 2 b 0) (hv : ContDiffAt ℝ 2 v 0)
    (h : ∀ᶠ σ in 𝓝 0, min (a σ - a 0) (b σ - b 0) ≤ v σ - v 0)
    (ha₁ : deriv a 0 = deriv v 0) (hb₁ : deriv b 0 = deriv v 0) :
    min (deriv (deriv a) 0) (deriv (deriv b) 0) ≤ deriv (deriv v) 0 := by
  by_contra! hlt
  have key {u : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u 0) (hu₁ : deriv u 0 = deriv v 0)
      (hu₂ : deriv (deriv v) 0 < deriv (deriv u) 0) :
      ∀ᶠ σ in 𝓝[≠] 0, v σ - v 0 < u σ - u 0 := by
    have h1 : deriv (fun σ ↦ u σ - v σ) 0 = 0 := by
      rw [deriv_fun_sub (hu.differentiableAt two_ne_zero) (hv.differentiableAt two_ne_zero), hu₁,
        sub_self]
    have h2 : 0 < deriv (deriv fun σ ↦ u σ - v σ) 0 := by
      rw [deriv_deriv_fun_sub hu hv]
      linarith
    filter_upwards [eventually_lt_of_deriv_deriv_pos h2 h1
      (hu.continuousAt.sub hv.continuousAt)] with σ hσ
    linarith
  obtain ⟨σ, h1, h2, h3⟩ := ((key ha ha₁ (lt_min_iff.1 hlt).1).and ((key hb hb₁
    (lt_min_iff.1 hlt).2).and (h.filter_mono nhdsWithin_le_nhds))).exists
  exact (lt_min h1 h2).not_ge h3

/-- If `G = g - (α + s • g' 0)` satisfies `min (G (-τ)) (G τ) ≤ G 0` for all small `τ ≥ 0`, then
`g'' 0 ≤ 0`: `G` has a vanishing derivative at `0`, and the same second derivative as `g`. -/
private theorem deriv_deriv_nonpos_of_forall_min_le {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ τ, 0 ≤ τ → τ < δ →
      min (g (-τ) - (α + -τ * deriv g 0)) (g τ - (α + τ * deriv g 0)) ≤ g 0 - α) :
    deriv (deriv g) 0 ≤ 0 := by
  set G : ℝ → ℝ := fun s ↦ g s - (α + s * deriv g 0)
  have hGc : ContDiffAt ℝ 2 G 0 := hg.sub (by fun_prop)
  have hG1 : deriv G 0 = 0 := by
    rw [deriv_fun_sub (hg.differentiableAt two_ne_zero) (by fun_prop)]
    simp
  have hG2 : deriv (deriv G) 0 = deriv (deriv g) 0 := by
    rw [deriv_deriv_fun_sub hg (by fun_prop)]
    simp
  have hneg : (fun σ ↦ G (-σ)) = fun σ ↦ G (-1 * σ) := by simp
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), min (G σ - G 0) (G (-σ) - G (-0)) ≤ G 0 - G 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with σ hσ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hσ
    rcases le_total 0 σ with h0 | h0
    · have := h σ h0 (lt_of_abs_lt hσ)
      simp only [G, neg_zero, zero_mul, add_zero] at this ⊢
      rcases min_le_iff.1 this with h' | h' <;> simp only [min_le_iff] <;> [right; left] <;>
        linarith
    · have := h (-σ) (neg_nonneg.2 h0) (by rw [abs_lt] at hσ; linarith)
      simp only [G, neg_neg, neg_zero, zero_mul, add_zero] at this ⊢
      rcases min_le_iff.1 this with h' | h' <;> simp only [min_le_iff] <;> [left; right] <;>
        linarith
  have hGc' : ContDiffAt ℝ 2 G (-0) := by rwa [neg_zero]
  have key := min_deriv_deriv_le_of_eventually (b := fun σ ↦ G (-σ)) (v := fun _ ↦ G 0) hGc
    (hGc'.comp (f := fun σ : ℝ ↦ -σ) 0 contDiff_neg.contDiffAt) contDiffAt_const
    hev (by simp [hG1]) (by simp [deriv_comp_neg, hG1])
  rw [hneg, deriv_deriv_comp_mul_left, mul_zero, hG2] at key
  simpa using key

end Calculus

/-! ### Loeper's principle implies the weak Ma–Trudinger–Wang condition -/

section Necessity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {c : E × F → ℝ} {U : Set E}
  {V : Set F}

/-- Along the momentum line `s ↦ p + s • η` through the momentum `p` at `x ∈ U` of an interior point
`y` of `V`, the points `cExp c V x (p + s • η)` lie in the interior of `V` with momentum `p + s • η`
for small `s`, and the second derivative of the cost in the source direction `ξ` is a `C²` function
of `s`. -/
private theorem exists_pos_cExp_line (hU : IsOpen U) (hc : ContDiffOn ℝ 4 c (U ×ˢ interior V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ interior V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    {x : E} {y : F} (hx : x ∈ U) (hy : y ∈ interior V) (ξ : E) (η : StrongDual ℝ E) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ s : ℝ, |s| < δ →
      cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + s • η) ∈ interior V ∧
      -fderiv ℝ (fun x' ↦ c (x', cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + s • η))) x =
        -fderiv ℝ (fun x' ↦ c (x', y)) x + s • η) ∧
      ContDiffAt ℝ 2 (fun s : ℝ ↦ deriv (deriv fun t : ℝ ↦
        c (x + t • ξ, cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + s • η))) 0) 0 := by
  have hV := mem_interior_iff_mem_nhds.1 hy
  have hc' : ContDiffAt ℝ (3 + 1) c (x, y) :=
    (hc.contDiffAt (prod_mem_nhds (hU.mem_nhds hx) (isOpen_interior.mem_nhds hy))).of_le
      (by norm_num)
  have htw' := eventually_of_mem (hU.mem_nhds hx) htw
  have hnd' := hnd x hx y hy
  have hT := contDiffAt_cExp (by norm_num) hc' hnd' htw' hV
  set p := -fderiv ℝ (fun x' ↦ c (x', y)) x
  have hl : ContDiff ℝ 2 fun s : ℝ ↦ (x, p + s • η) := by fun_prop
  have hlt : Tendsto (fun s : ℝ ↦ (x, p + s • η)) (𝓝 0) (𝓝 (x, p)) := by
    simpa using hl.continuous.tendsto 0
  have hT0 : ContDiffAt ℝ 2 (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x, p + (0 : ℝ) • η) :=
    by rw [zero_smul, add_zero]; exact hT.of_le (by norm_num)
  have hint := (hT.continuousAt.tendsto.comp hlt).eventually (isOpen_interior.mem_nhds
    (show cExp c V x p ∈ interior V by rwa [cExp_neg_fderiv (htw x hx) (interior_subset hy)]))
  obtain ⟨δ, hδ, hZ⟩ := Metric.eventually_nhds_iff.1 (hint.and (hlt.eventually
    (eventually_cExp_mem_and_neg_fderiv_cExp (hc'.of_le (by norm_num)) hnd' htw' hV)))
  have hZ' (s : ℝ) (hs : |s| < δ) := hZ (by rwa [Real.dist_eq, sub_zero])
  refine ⟨δ, hδ, fun s hs ↦ ⟨(hZ' s hs).1, (hZ' s hs).2.2⟩, ?_⟩
  have hcz (s : ℝ) (hs : |s| < δ) : ContDiffAt ℝ 4 c (x, cExp c V x (p + s • η)) :=
    hc.contDiffAt (prod_mem_nhds (hU.mem_nhds hx) (isOpen_interior.mem_nhds (hZ' s hs).1))
  have hZc : ContDiffAt ℝ 2 (fun s : ℝ ↦ (x, cExp c V x (p + s • η))) 0 :=
    contDiffAt_const.prodMk
      (hT0.comp (g := fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) 0 hl.contDiffAt)
  have hd2 := (((hcz 0 (by simpa using hδ)).fderiv_right (m := 3) (by norm_num)).fderiv_right
    (m := 2) (by norm_num)).comp 0 hZc
  refine ((hd2.clm_apply (contDiffAt_const (c := ((ξ, 0) : E × F)))).clm_apply
    (contDiffAt_const (c := ((ξ, 0) : E × F)))).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  simpa [← Prod.zero_eq_mk] using (deriv_deriv_curve ((hcz s hs).of_le (by norm_num)) ξ 0).2

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Loeper's principle to second order.** Let `x ∈ U`, and let the momenta `p + s • η` at `x`,
`|s| ≤ τ`, be the momenta of the points `Z s = cExp c V x (p + s • η)` of `V`. The `c`-segment from
`Z (-τ)` to `Z τ` passes through `Z 0` at time `1 / 2`, so Loeper's principle at the source points
`x + σ • ξ + σ ^ 2 • ν` compares, to second order in `σ`, the costs to `Z (-τ)`, `Z τ` and `Z 0`. -/
private theorem SatisfiesLoeperMaximumPrinciple.min_deriv_deriv_le (hU : IsOpen U)
    (hc : ContDiffOn ℝ 2 c (U ×ˢ interior V)) (h : SatisfiesLoeperMaximumPrinciple c U V)
    {x : E} (hx : x ∈ U) {p η : StrongDual ℝ E} {ξ : E} (hηξ : η ξ = 0) (ν : E) {τ : ℝ}
    (hτ : 0 ≤ τ) (hZ : ∀ s ∈ Icc (-τ) τ, cExp c V x (p + s • η) ∈ interior V ∧
      -fderiv ℝ (fun x' ↦ c (x', cExp c V x (p + s • η))) x = p + s • η) :
    min (deriv (deriv fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + (-τ) • η))) 0)
      (deriv (deriv fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + τ • η))) 0) ≤
    deriv (deriv fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + (0 : ℝ) • η))) 0 := by
  have hm : -τ ∈ Icc (-τ) τ ∧ τ ∈ Icc (-τ) τ ∧ (0 : ℝ) ∈ Icc (-τ) τ :=
    ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, ⟨by linarith, hτ⟩⟩
  have hcz (s : ℝ) (hs : s ∈ Icc (-τ) τ) : ContDiffAt ℝ 2 c (x, cExp c V x (p + s • η)) :=
    hc.contDiffAt (prod_mem_nhds (hU.mem_nhds hx) (isOpen_interior.mem_nhds (hZ s hs).1))
  have hcurve (s : ℝ) (hs : s ∈ Icc (-τ) τ) :
      ContDiffAt ℝ 2 (fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + s • η))) 0 :=
    (show (x + (0 : ℝ) • ξ + (0 : ℝ) ^ 2 • ν, cExp c V x (p + s • η)) =
      (x, cExp c V x (p + s • η)) by simp) ▸ hcz s hs |>.comp (g := c) 0 (by fun_prop)
  have hd1 (s : ℝ) (hs : s ∈ Icc (-τ) τ) :
      deriv (fun σ : ℝ ↦ c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + s • η))) 0 = -p ξ := by
    rw [(deriv_deriv_curve (hcz s hs) ξ ν).1]
    simpa [hηξ] using congrArg (· ξ) ((fderiv_slice_left ((hcz s hs).differentiableAt
      two_ne_zero)).symm.trans (neg_eq_iff_eq_neg.1 (hZ s hs).2))
  have hseg : segment ℝ (-fderiv ℝ (fun x' ↦ c (x', cExp c V x (p + (-τ) • η))) x)
      (-fderiv ℝ (fun x' ↦ c (x', cExp c V x (p + τ • η))) x) ⊆
      (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x) '' V := by
    rw [(hZ _ hm.1).2, (hZ _ hm.2.1).2, segment_eq_image]
    rintro _ ⟨θ, hθ, rfl⟩
    have hs : (2 * θ - 1) * τ ∈ Icc (-τ) τ := ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
    exact ⟨_, interior_subset (hZ _ hs).1, (hZ _ hs).2.trans (by module)⟩
  have hmid : cSegment c V x (cExp c V x (p + (-τ) • η)) (cExp c V x (p + τ • η)) (1 / 2) =
      cExp c V x (p + (0 : ℝ) • η) := by
    rw [cSegment_def, (hZ _ hm.1).2, (hZ _ hm.2.1).2]
    congr 1
    module
  have hxσ : ∀ᶠ σ : ℝ in 𝓝 0, x + σ • ξ + σ ^ 2 • ν ∈ U :=
    (show Continuous fun σ : ℝ ↦ x + σ • ξ + σ ^ 2 • ν by fun_prop).continuousAt.eventually_mem
      (by simpa using hU.mem_nhds hx)
  refine min_deriv_deriv_le_of_eventually (hcurve _ hm.1) (hcurve _ hm.2.1) (hcurve _ hm.2.2) ?_
    ((hd1 _ hm.1).trans (hd1 _ hm.2.2).symm) ((hd1 _ hm.2.1).trans (hd1 _ hm.2.2).symm)
  filter_upwards [hxσ] with σ hσ
  have := h x hx _ (interior_subset (hZ _ hm.1).1) _ (interior_subset (hZ _ hm.2.1).1) hseg _ hσ
    (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hmid] at this
  simpa using this

/-- **Loeper's maximum principle implies the weak Ma–Trudinger–Wang condition** (Loeper; De
Philippis–Figalli survey, Theorem 4.6, (iii) ⇒ (iv)). Let `E` and `F` be Banach spaces, `U ⊆ E` an
open set, `V ⊆ F`, and `c` a cost of class `C⁴` on `U × interior V`, twisted on `V` at every point
of `U` and nondegenerate on `U × interior V`. If `c` satisfies Loeper's maximum principle on
`U × V`, then it satisfies the weak Ma–Trudinger–Wang condition (A3w) there, which only involves
the interior points of `V`.

At `x ∈ U` and `y` in the interior of `V`, with momentum `p`, let `ξ` be a source direction and
`η` a momentum direction with `η ξ = 0`, and let `g s` be the second derivative of
`c (x + t • ξ, cExp c V x (p + s • η))` in `t` at `0`, so that the tensor is `-g'' 0`. Loeper's
principle on the `c`-segments through `cExp c V x p`, at the source points
`x + σ • ξ + σ ^ 2 • ν`, gives `min (G (-τ)) (G τ) ≤ G 0` for `G s = g s - 2 (p + s • η) ν`.
Choosing `ν` with `2 η ν = g' 0` makes `G' 0 = 0`, so that `g'' 0 = G'' 0 ≤ 0`. -/
theorem SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW (hU : IsOpen U)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ interior V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ interior V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (h : SatisfiesLoeperMaximumPrinciple c U V) : SatisfiesWeakMTW c U V := by
  rw [satisfiesWeakMTW_iff]
  intro x hx y hy ξ η hηξ
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  obtain ⟨w, hw⟩ : ∃ w, η w ≠ 0 := by
    by_contra! h0
    exact hη (ContinuousLinearMap.ext h0)
  obtain ⟨δ, hδ, hZ, hgc⟩ := exists_pos_cExp_line hU hc htw hnd hx hy ξ η
  rw [mtwTensor_def, neg_nonneg]
  set p := -fderiv ℝ (fun x' ↦ c (x', y)) x
  set g : ℝ → ℝ := fun s ↦ deriv (deriv fun t : ℝ ↦ c (x + t • ξ, cExp c V x (p + s • η))) 0
  set ν : E := (deriv g 0 / (2 * η w)) • w
  have hην : 2 * η ν = deriv g 0 := by
    simp only [ν, map_smul, smul_eq_mul]
    field_simp
  have hG (s : ℝ) (hs : |s| < δ) : deriv (deriv fun σ : ℝ ↦
      c (x + σ • ξ + σ ^ 2 • ν, cExp c V x (p + s • η))) 0 = g s - (2 * p ν + s * deriv g 0) := by
    have hcz : ContDiffAt ℝ 2 c (x, cExp c V x (p + s • η)) :=
      (hc.contDiffAt (prod_mem_nhds (hU.mem_nhds hx)
        (isOpen_interior.mem_nhds (hZ s hs).1))).of_le (by norm_num)
    have e1 : g s = fderiv ℝ (fderiv ℝ c) (x, cExp c V x (p + s • η)) (ξ, 0) (ξ, 0) := by
      simpa [← Prod.zero_eq_mk] using (deriv_deriv_curve hcz ξ 0).2
    have e2 := congrArg (· ν) ((fderiv_slice_left (hcz.differentiableAt
      two_ne_zero)).symm.trans (neg_eq_iff_eq_neg.1 (hZ s hs).2))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, neg_apply,
      add_apply, smul_apply, smul_eq_mul] at e2
    rw [(deriv_deriv_curve hcz ξ ν).2, e1, show ((2 : ℝ) • ν, (0 : F)) = (2 : ℝ) • (ν, (0 : F)) by
      simp, map_smul, smul_eq_mul]
    linear_combination 2 * e2 - s * hην
  refine deriv_deriv_nonpos_of_forall_min_le hgc (2 * p ν) hδ fun τ hτ hτδ ↦ ?_
  have hZ' (s : ℝ) (hs : s ∈ Icc (-τ) τ) := hZ s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have := SatisfiesLoeperMaximumPrinciple.min_deriv_deriv_le hU (hc.of_le (by norm_num)) h hx
    hηξ ν hτ hZ'
  rw [hG _ (by rwa [abs_neg, abs_of_nonneg hτ]), hG _ (by rwa [abs_of_nonneg hτ]),
    hG _ (by simpa using hδ)] at this
  simpa using this

end Necessity

end TauCeti
