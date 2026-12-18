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
twisted on `V` and nondegenerate on `U × interior V`, Loeper's maximum principle implies (A3w),
which only involves the interior points of `V`
(`TauCeti.SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW`).
At `x ∈ U` and `y ∈ V` with momentum `p`, take a source direction `ξ` and a momentum direction `η`
with `η ξ = 0`, and let `g s` be the second derivative of the cost in the direction `ξ` at the
target point of momentum `p + s • η`, so that the tensor is `-g'' 0`. The principle along the
`c`-segments through `y` with momenta `p ± τ • η`, at the source points `x + σ • ξ + σ ^ 2 • ν`,
gives to second order in `σ` that `G s = g s - 2 (p + s • η) ν` never has a strict local minimum
`G 0 < min (G (-τ)) (G τ)`; for `ν` with `2 η ν = g' 0` this forces `g'' 0 ≤ 0`.

The converse and Loeper's theorem, the equivalence of the principle with (A3w), are in
`TauCeti.MeasureTheory.OptimalTransport.Twist.Loeper.Sufficiency`.

## Main definitions

* `TauCeti.SatisfiesLoeperMaximumPrinciple c U V` — Loeper's maximum principle on `U × V`.

## Main statements

* `TauCeti.SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW` — Loeper's maximum principle implies
  the weak Ma–Trudinger–Wang condition.

## References

* G. Loeper, *On the regularity of solutions of optimal transportation problems*, Acta Math. 202
  (2009), 241–283.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  Theorem 4.6 and (4.12)–(4.13) (arXiv pp. 38–40).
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
  obtain ⟨hT, hTev⟩ := contDiffAt_cExp_of_contDiffOn (n := 3) (by norm_num) hU isOpen_interior
    interior_subset (hc.of_le (by norm_num)) htw hnd hx hy
  set p := -fderiv ℝ (fun x' ↦ c (x', y)) x
  have hl : ContDiff ℝ 2 fun s : ℝ ↦ (x, p + s • η) := by fun_prop
  have hlt : Tendsto (fun s : ℝ ↦ (x, p + s • η)) (𝓝 0) (𝓝 (x, p)) := by
    simpa using hl.continuous.tendsto 0
  have hT0 : ContDiffAt ℝ 2 (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x, p + (0 : ℝ) • η) :=
    by rw [zero_smul, add_zero]; exact hT.of_le (by norm_num)
  obtain ⟨δ, hδ, hZ⟩ := Metric.eventually_nhds_iff.1 (hlt.eventually hTev)
  have hZ' (s : ℝ) (hs : |s| < δ) := hZ (by rwa [Real.dist_eq, sub_zero])
  refine ⟨δ, hδ, hZ', ?_⟩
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
  simpa [← Prod.zero_eq_mk] using
    (((hcz s hs).of_le (by norm_num)).deriv_and_deriv_deriv_comp_quadratic_prod ξ 0).2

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
    rw [((hcz s hs).deriv_and_deriv_deriv_comp_quadratic_prod ξ ν).1,
      ((hcz s hs).differentiableAt two_ne_zero).fderiv_apply_mk_zero ξ,
      neg_eq_iff_eq_neg.1 (hZ s hs).2]
    simp [hηξ]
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
the interior points of `V`. -/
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
      simpa [← Prod.zero_eq_mk] using (hcz.deriv_and_deriv_deriv_comp_quadratic_prod ξ 0).2
    have e2 : fderiv ℝ c (x, cExp c V x (p + s • η)) (ν, 0) = -(p ν + s * η ν) := by
      rw [(hcz.differentiableAt two_ne_zero).fderiv_apply_mk_zero ν,
        neg_eq_iff_eq_neg.1 (hZ s hs).2]
      simp
    rw [(hcz.deriv_and_deriv_deriv_comp_quadratic_prod ξ ν).2, e1,
      show ((2 : ℝ) • ν, (0 : F)) = (2 : ℝ) • (ν, (0 : F)) by simp, map_smul, smul_eq_mul]
    linear_combination 2 * e2 - s * hην
  refine deriv_deriv_nonpos_of_forall_min_le hgc hδ fun τ hτ hτδ ↦ ?_
  have hZ' (s : ℝ) (hs : s ∈ Icc (-τ) τ) := hZ s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have := SatisfiesLoeperMaximumPrinciple.min_deriv_deriv_le hU (hc.of_le (by norm_num)) h hx
    hηξ ν hτ hZ'
  rw [hG _ (by rwa [abs_neg, abs_of_nonneg hτ]), hG _ (by rwa [abs_of_nonneg hτ]),
    hG _ (by simpa using hδ)] at this
  simp only [zero_sub, zero_add, zero_mul, add_zero] at this ⊢
  rcases min_le_iff.1 this with h' | h' <;> simp only [min_le_iff] <;> [left; right] <;> linarith

end Necessity

end TauCeti
