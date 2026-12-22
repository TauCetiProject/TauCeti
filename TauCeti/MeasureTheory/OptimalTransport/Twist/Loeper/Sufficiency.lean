/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Twist.Loeper.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.ODE.Gronwall

/-!
# Loeper's theorem: the weak Ma–Trudinger–Wang condition and Loeper's maximum principle

Let `c` be a cost of class `C⁴` on open sets `U` and `V` of real Banach spaces, twisted and
nondegenerate in both variables, with `U` `c*`-convex with respect to `V`. This file proves that the
weak Ma–Trudinger–Wang condition (A3w) implies Loeper's maximum principle
(`TauCeti.SatisfiesWeakMTW.satisfiesLoeperMaximumPrinciple`). With the converse
`TauCeti.SatisfiesLoeperMaximumPrinciple.satisfiesWeakMTW` this is Loeper's theorem
(`TauCeti.satisfiesLoeperMaximumPrinciple_iff_satisfiesWeakMTW`), the equivalence (iii) ⇔ (iv) of
Theorem 4.6 of the De Philippis–Figalli survey. If `V` is moreover `c`-convex with respect to `U`,
every `c`-segment between points of `V` lies in `V` and the principle holds along all of them
(`TauCeti.SatisfiesWeakMTW.min_sub_le_sub_cSegment`).

The proof is the argument of Kim and McCann. Along a `c`-segment `y_t` from `x₀`, let
`f t = c (x, y_t) - c (x₀, y_t)`. At a time `t`, join `x₀` to `x` by the `c*`-segment `x_s` seen
from `y_t`, along which the momenta `-D_y c (x_s, y_t)` are affine, and let `F s` be the second
derivative of `c (x_s, ·)` along the `c`-segment at `y_t`, so that `f'' t = F 1 - F 0`. The
`c`-segment and `c*`-segment identities give `F' 0 = 0` and identify `F'' s` with minus the
Ma–Trudinger–Wang tensor at `(x_s, y_t)`, on the velocity of `x_s` and the momentum velocity of the
`c`-segment through `y_t` seen from `x_s`. These directions are not orthogonal, but their pairing is
`-f' t`; since (A3w) makes the tensor nonnegative on orthogonal pairs, `F'' s ≤ K |f' t|`, with a
constant `K` controlled by the third and fourth derivatives of the cost and the derivative of the
joint `c`-exponential, uniform by compactness. Hence `f'' ≤ K |f'|` on `[0, 1]`, and a Grönwall
argument shows that `f` has no interior minimum below its endpoint values. The fourth-order
calculus is done with iterated directional derivatives of real functions on `E × F`.

The hypotheses are the survey's (C0)–(C3) on `U × V`: `ContDiffOn ℝ 4 c (U ×ˢ V)`, injectivity of
`y ↦ Dₓ c (x, y)` and of `x ↦ D_y c (x, y)`, and invertibility of both mixed derivatives (two
independent conditions in infinite dimensions). The `c*`-convexity of `U` keeps the `c*`-segments
in `U`, where (A3w) is available, and cannot be dropped: in `ℝ²`, take two balls at positive
distance `U₁ = ball 0 1`, `U₂ = ball (10 • e₁) 1`, and `V = ball 0 2`, with cost `-⟪x, y⟫` on
`U₁ × V` and `-⟪x, y⟫ + y₂ ^ 2 / 10` on `U₂ × V`. Every other hypothesis and (A3w) hold, yet at
`x₀ = 0`, `x = 10 • e₁`, along the `c`-segment from `-e₂` to `e₂`, `c (x, y_t) - c (x₀, y_t)` dips
to `0` at `t = 1 / 2` below its endpoint value `1 / 10`.

## Main statements

* `TauCeti.SatisfiesWeakMTW.satisfiesLoeperMaximumPrinciple` — (A3w) implies Loeper's maximum
  principle.
* `TauCeti.satisfiesLoeperMaximumPrinciple_iff_satisfiesWeakMTW` — Loeper's theorem: the two are
  equivalent.
* `TauCeti.SatisfiesWeakMTW.min_sub_le_sub_cSegment` — Loeper's maximum principle along every
  `c`-segment of a `c`-convex target.

## References

* Y.-H. Kim and R. J. McCann, *Continuity, curvature, and the general covariance of optimal
  transportation*, J. Eur. Math. Soc. 12 (2010), 1009–1040.
* G. Loeper, *On the regularity of solutions of optimal transportation problems*, Acta Math. 202
  (2009), 241–283.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  Theorem 4.6 (arXiv pp. 38–40).
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Chapter 12.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology

namespace TauCeti

/-- Notation for evaluation of the Fréchet derivative in one fixed direction. -/
private abbrev dd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u : W) (h : W → ℝ) : W → ℝ := fun z ↦ fderiv ℝ h z u

/-! ### Sufficiency of the weak Ma–Trudinger–Wang condition -/

section Sufficiency

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {c : E × F → ℝ} {U : Set E}
  {V : Set F}

/-- The standing hypotheses of the sufficiency proof: open sets `U` and `V`, a cost of class `C⁴`
on `U × V`, twisted and nondegenerate in both variables, and `U` `c*`-convex with respect to
`V`. -/
private structure LoeperHyp (c : E × F → ℝ) (U : Set E) (V : Set F) : Prop where
  /-- The source set is open. -/
  isOpen_left : IsOpen U
  /-- The target set is open. -/
  isOpen_right : IsOpen V
  /-- The cost is `C⁴` on `U × V`. -/
  contDiffOn : ContDiffOn ℝ 4 c (U ×ˢ V)
  /-- Twist in the target variable. -/
  injOn : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V
  /-- Twist in the source variable. -/
  injOn_swap : ∀ y ∈ V, InjOn (fun x ↦ fderiv ℝ (fun y' ↦ c (x, y')) y) U
  /-- Nondegeneracy of `y ↦ Dₓ c (x, y)`. -/
  isInvertible : ∀ x ∈ U, ∀ y ∈ V,
    (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible
  /-- Nondegeneracy of `x ↦ D_y c (x, y)`. -/
  isInvertible_swap : ∀ x ∈ U, ∀ y ∈ V,
    (fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ c (x', y')) y) x).IsInvertible
  /-- `U` is `c*`-convex with respect to `V`. -/
  isCConvexSet_swap : IsCConvexSet (fun z ↦ c z.swap) V U

omit [CompleteSpace E] [CompleteSpace F] in
/-- The cost is `C⁴` at every point of `U × V`. -/
private theorem LoeperHyp.contDiffAt (H : LoeperHyp c U V) {x : E} {y : F} (hx : x ∈ U)
    (hy : y ∈ V) : ContDiffAt ℝ 4 c (x, y) :=
  H.contDiffOn.contDiffAt ((H.isOpen_left.prod H.isOpen_right).mem_nhds ⟨hx, hy⟩)

omit [CompleteSpace E] [CompleteSpace F] in
/-- The swapped cost `(y, x) ↦ c (x, y)` is `C⁴` on `V × U`. -/
private theorem LoeperHyp.contDiffOn_swap (H : LoeperHyp c U V) :
    ContDiffOn ℝ 4 (fun z : F × E ↦ c z.swap) (V ×ˢ U) :=
  H.contDiffOn.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hz ↦ ⟨hz.2, hz.1⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- Along a twice differentiable curve in `U × V` on which `-D c (·) d` is affine with slope `b`,
the first derivative of `D c (·) d` along the curve is `-b` and its second derivative vanishes. -/
private theorem LoeperHyp.fderiv_and_second_deriv_of_neg_fderiv_eq (H : LoeperHyp c U V)
    {g g' : ℝ → E × F} {g'' d : E × F} {τ a b : ℝ}
    (hg : ∀ᶠ τ' in 𝓝 τ, g τ' ∈ U ×ˢ V ∧ HasDerivAt g (g' τ') τ' ∧
      -fderiv ℝ c (g τ') d = a + τ' * b)
    (hg' : HasDerivAt g' g'' τ) :
    dd (g' τ) (dd d c) (g τ) = -b ∧
      dd (g' τ) (dd (g' τ) (dd d c)) (g τ) + dd g'' (dd d c) (g τ) = 0 := by
  have hS := H.isOpen_left.prod H.isOpen_right
  refine ((H.contDiffOn.fderiv_apply_of_isOpen hS (m := 2) (by norm_num) d).contDiffAt
    (hS.mem_nhds hg.self_of_nhds.1)).fderiv_and_second_deriv_comp_of_eventuallyEq_affine
    (α := -a) (β := -b) (hg.mono fun _ h ↦ h.2.1) hg' ?_
  filter_upwards [hg] with τ' h
  simp only [smul_eq_mul]
  linarith [h.2.2]

/-- **The `c`-exponential along a momentum line.** If `p₀ + τ • Δp` is a momentum at
`x₀ ∈ U` of a point of `V`, the curve through that point has velocity and acceleration
given by the joint `c`-exponential. The second derivative of `D c (x₀, ·) (u, 0)` along
the curve vanishes at `τ`. -/
private theorem LoeperHyp.cSeg_data (H : LoeperHyp c U V) {x₀ : E} (hx₀ : x₀ ∈ U)
    {p₀ Δp : StrongDual ℝ E}
    {τ : ℝ} (hτ : p₀ + τ • Δp ∈ (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V) :
    cExp c V x₀ (p₀ + τ • Δp) ∈ V ∧
    (∀ᶠ τ' in 𝓝 τ, (x₀, cExp c V x₀ (p₀ + τ' • Δp)) ∈ U ×ˢ V ∧
      HasDerivAt (fun τ ↦ cExp c V x₀ (p₀ + τ • Δp))
        (fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
          (x₀, p₀ + τ' • Δp) (0, Δp)) τ') ∧
    HasDerivAt (fun τ ↦ fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
        (x₀, p₀ + τ • Δp) (0, Δp))
      (fderiv ℝ (fderiv ℝ fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
        (x₀, p₀ + τ • Δp) (0, Δp) (0, Δp)) τ ∧
    ∀ u : E,
      dd (0, fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x₀, p₀ + τ • Δp) (0, Δp))
        (dd (0, fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
          (x₀, p₀ + τ • Δp) (0, Δp)) (dd (u, 0) c))
        (x₀, cExp c V x₀ (p₀ + τ • Δp)) +
      dd (0, fderiv ℝ (fderiv ℝ fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
        (x₀, p₀ + τ • Δp) (0, Δp) (0, Δp)) (dd (u, 0) c)
        (x₀, cExp c V x₀ (p₀ + τ • Δp)) = 0 := by
  obtain ⟨-, hev, hj2⟩ := contDiffAt_and_hasDerivAt_cExp_add_smul (n := 3) (by norm_num)
    H.isOpen_left H.isOpen_right Subset.rfl (H.contDiffOn.of_le (by norm_num)) H.injOn
    H.isInvertible hx₀ hτ
  refine ⟨hev.self_of_nhds.1.1, hev.mono fun _ h ↦ ⟨⟨hx₀, h.1.1⟩, h.2⟩, hj2, fun u ↦
    (H.fderiv_and_second_deriv_of_neg_fderiv_eq (d := (u, 0)) (a := p₀ u) (b := Δp u)
      (hev.mono fun τ' h ↦ ⟨⟨hx₀, h.1.1⟩, (hasDerivAt_const τ' x₀).prodMk h.2, by
        rw [((H.contDiffAt hx₀ h.1.1).differentiableAt (by norm_num)).fderiv_apply_mk_zero u,
          ← neg_apply, h.1.2]
        simp⟩)
      ((hasDerivAt_const τ (0 : E)).prodMk hj2)).2⟩

/-- **The Ma–Trudinger–Wang form at a point.** At `x ∈ U` and `y ∈ V`, let `vy` be a target
velocity, `η = -D²ₓᵧ c (x, y) vy` the corresponding momentum velocity, and `ay` the acceleration at
`y` of the `c`-segment from `x` with velocity `vy`, computed from the joint `c`-exponential. Then
`D c (·) (u, 0)` has vanishing second derivative along this `c`-segment, and under (A3w) its
fourth-order form in a source direction `ξ` with `η ξ = 0` is nonpositive. -/
private theorem LoeperHyp.mtw_point (H : LoeperHyp c U V) (hA3 : SatisfiesWeakMTW c U V) {x : E}
    {y : F} (hx : x ∈ U) (hy : y ∈ V) (vy : F) {η : StrongDual ℝ E}
    (hη : η = -(fderiv ℝ (fderiv ℝ c) (x, y) (0, vy)).comp (.inl ℝ E F)) {ay : F}
    (hay : ay = fderiv ℝ (fderiv ℝ fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
      (x, -fderiv ℝ (fun x' ↦ c (x', y)) x) (0, η) (0, η)) :
    (∀ u : E, dd (0, vy) (dd (0, vy) (dd (u, 0) c)) (x, y) + dd (0, ay) (dd (u, 0) c) (x, y) = 0) ∧
    ∀ ξ : E, η ξ = 0 → dd (0, vy) (dd (0, vy) (dd (ξ, 0) (dd (ξ, 0) c))) (x, y) +
      dd (0, ay) (dd (ξ, 0) (dd (ξ, 0) c)) (x, y) ≤ 0 := by
  have hcz := H.contDiffAt hx hy
  set p := -fderiv ℝ (fun x' ↦ c (x', y)) x
  have hp : p + (0 : ℝ) • η ∈ (fun y' ↦ -fderiv ℝ (fun x' ↦ c (x', y')) x) '' V := by
    simpa only [zero_smul, add_zero] using ⟨y, hy, rfl⟩
  obtain ⟨-, hZ, hj2, hjet⟩ := H.cSeg_data hx hp
  simp only [zero_smul, add_zero] at hj2 hjet
  have hZ0 : cExp c V x p = y := cExp_neg_fderiv (H.injOn x hx) hy
  have hvel : fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x, p) (0, η) = vy := by
    rw [hη]
    exact (hcz.of_le (by norm_num)).fderiv_cExp_neg_fderiv_fderiv (H.isInvertible x hx y hy)
      (eventually_of_mem (H.isOpen_left.mem_nhds hx) H.injOn) (H.isOpen_right.mem_nhds hy) vy
  rw [← hay] at hj2 hjet
  refine ⟨fun u ↦ ?_, fun ξ hξ ↦ ?_⟩
  · simpa only [hZ0, hvel] using hjet u
  · have h0 := hA3.mtwTensor_nonneg hx (by rwa [H.isOpen_right.interior_eq]) hξ
    rw [hcz.mtwTensor_eq_iteratedFDerivAlong (hZ.mono fun _ h ↦ h.2) hj2 hZ0] at h0
    simp only [iteratedFDerivAlong_cons, iteratedFDerivAlong_nil, zero_smul, add_zero, hvel] at h0
    linarith

omit [CompleteSpace E] [CompleteSpace F] in
/-- **The Kim–McCann estimate at a point.** At a point `z` where `c` is `C⁴`, let `(vx, ax)` be
the velocity and acceleration of a `c*`-segment, `(vy, ay)` those of a `c`-segment from `z.1`, and
`wy` any target acceleration. If the second derivatives of `D c (·) (0, v)` and `D c (·) (u, 0)`
along these segments vanish, and the Ma–Trudinger–Wang form is nonpositive on the kernel of the
momentum velocity `η`, then the fourth-order expression `F''` of the Kim–McCann computation is
bounded by `|η vx|` times a constant controlled by the third and fourth derivatives of the cost. -/
private theorem jet_bound {z : E × F} (hcAt : ContDiffAt ℝ 4 c z)
    {vx ax : E} {vy ay wy : F} {η : StrongDual ℝ E} {A B : ℝ}
    (hcs : ∀ v : F, dd (vx, 0) (dd (vx, 0) (dd (0, v) c)) z + dd (ax, 0) (dd (0, v) c) z = 0)
    (hsg : ∀ u : E, dd (0, vy) (dd (0, vy) (dd (u, 0) c)) z + dd (0, ay) (dd (u, 0) c) z = 0)
    (hA : ∀ ξ : E, η ξ = 0 → dd (0, vy) (dd (0, vy) (dd (ξ, 0) (dd (ξ, 0) c))) z +
      dd (0, ay) (dd (ξ, 0) (dd (ξ, 0) c)) z ≤ 0)
    (hvy : ‖vy‖ ≤ A * ‖η‖) (hay : ‖ay‖ ≤ B * ‖η‖ ^ 2) :
    dd (vx, 0) (dd (vx, 0) (dd (0, vy) (dd (0, vy) c))) z +
        dd (ax, 0) (dd (0, vy) (dd (0, vy) c)) z +
      (dd (vx, 0) (dd (vx, 0) (dd (0, wy) c)) z + dd (ax, 0) (dd (0, wy) c) z) ≤
    8 * (‖iteratedFDeriv ℝ 4 c z‖ * A ^ 2 + ‖iteratedFDeriv ℝ 3 c z‖ * B) * ‖η‖ * ‖vx‖ *
      |η vx| := by
  -- The acceleration term moves across the `c*`- and `c`-segment identities.
  have hb : dd (ax, 0) (dd (0, vy) (dd (0, vy) c)) z =
      dd (vx, 0) (dd (vx, 0) (dd (0, ay) c)) z := by
    have hswap := hcAt.iteratedFDerivAlong_append_comm [(ax, 0)] [(0, vy), (0, vy)] (by norm_num)
    have hcomm := hcAt.iteratedFDerivAlong_swap_apply (0, ay) (ax, 0) [] (by norm_num)
    simp only [List.cons_append, List.nil_append, iteratedFDerivAlong_cons,
      iteratedFDerivAlong_nil] at hswap hcomm
    linarith [hsg ax, hcs ay, hswap, hcomm]
  set Q : List (E × F) → E →L[ℝ] E →L[ℝ] ℝ := fun vs ↦
    (fderiv ℝ (fderiv ℝ (iteratedFDerivAlong ℝ vs c)) z).bilinearComp (.inl ℝ E F) (.inl ℝ E F)
  set Abil : E →L[ℝ] E →L[ℝ] ℝ := Q [(0, vy), (0, vy)] + Q [(0, ay)]
  have happ (ξ ξ' : E) : Abil ξ ξ' = dd (ξ, 0) (dd (ξ', 0) (dd (0, vy) (dd (0, vy) c))) z +
      dd (ξ, 0) (dd (ξ', 0) (dd (0, ay) c)) z := by
    simp only [Abil, Q, add_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.inl_apply]
    rw [← hcAt.iteratedFDerivAlong_cons_cons_apply (ξ, 0) (ξ', 0) [(0, vy), (0, vy)] (by norm_num),
      ← hcAt.iteratedFDerivAlong_cons_cons_apply (ξ, 0) (ξ', 0) [(0, ay)] (by norm_num)]
    simp only [iteratedFDerivAlong_cons, iteratedFDerivAlong_nil, dd]
  have hker (ξ : E) (hξ : η ξ = 0) : Abil ξ ξ ≤ 0 := by
    have h4 := hcAt.iteratedFDerivAlong_append_comm [(ξ, 0), (ξ, 0)] [(0, vy), (0, vy)]
      (by norm_num)
    have h3' := hcAt.iteratedFDerivAlong_append_comm [(ξ, 0), (ξ, 0)] [(0, ay)] (by norm_num)
    simp only [List.cons_append, List.nil_append, iteratedFDerivAlong_cons,
      iteratedFDerivAlong_nil] at h4 h3'
    simpa only [happ, dd, h4, h3'] using hA ξ hξ
  have hinl : ‖ContinuousLinearMap.inl ℝ E F‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [Prod.norm_mk]
  have hbound (vs : List (E × F)) (hvs : ((vs.length + 2 : ℕ) : WithTop ℕ∞) ≤ 4) :
      ‖Q vs‖ ≤ ‖iteratedFDeriv ℝ (vs.length + 2) c z‖ * (vs.map norm).prod :=
    (ContinuousLinearMap.norm_bilinearComp_le _ _ _).trans <|
      (mul_le_of_le_one_right (by positivity) hinl).trans <|
        (mul_le_of_le_one_right (by positivity) hinl).trans
          (hcAt.norm_fderiv_fderiv_iteratedFDerivAlong_le vs hvs)
  have hN : ‖Abil‖ ≤
      (‖iteratedFDeriv ℝ 4 c z‖ * A ^ 2 + ‖iteratedFDeriv ℝ 3 c z‖ * B) * ‖η‖ ^ 2 := by
    have hB₁ : ‖Q [(0, vy), (0, vy)]‖ ≤ ‖iteratedFDeriv ℝ 4 c z‖ * ‖vy‖ ^ 2 := by
      simpa [Prod.norm_mk, sq] using hbound [(0, vy), (0, vy)] (by norm_num)
    have hB₂ : ‖Q [(0, ay)]‖ ≤ ‖iteratedFDeriv ℝ 3 c z‖ * ‖ay‖ := by
      simpa [Prod.norm_mk] using hbound [(0, ay)] (by norm_num)
    have hvy2 : ‖vy‖ ^ 2 ≤ A ^ 2 * ‖η‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg vy) hvy 2
    refine (norm_add_le (Q [(0, vy), (0, vy)]) (Q [(0, ay)])).trans ((add_le_add hB₁ hB₂).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hvy2 (norm_nonneg (iteratedFDeriv ℝ 4 c z)),
      mul_le_mul_of_nonneg_left hay (norm_nonneg (iteratedFDeriv ℝ 3 c z))]
  linarith [hb, hcs wy, happ vx vx, Abil.apply_self_le_of_nonpos_on_ker η hker hN vx]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The constant of the Kim–McCann estimate at a point `x'` of a `c*`-segment through `y`, for the
target velocity `vy` and the source velocity `vx`: it involves the third and fourth derivatives of
the cost at `(x', y)`, the derivative of the joint `c`-exponential at the momentum of `y` at `x'`,
and the momentum velocity `D²ₓᵧ c (x', y) vy`. -/
private def kmBound (c : E × F → ℝ) (V : Set F) (x' : E) (y vy : F) (vx : E) : ℝ :=
  8 * (‖iteratedFDeriv ℝ 4 c (x', y)‖ * ‖fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
      (x', -fderiv ℝ (fun x'' ↦ c (x'', y)) x')‖ ^ 2 + ‖iteratedFDeriv ℝ 3 c (x', y)‖ *
      (‖fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
        (x', -fderiv ℝ (fun x'' ↦ c (x'', y)) x')‖ ^ 3 * ‖iteratedFDeriv ℝ 3 c (x', y)‖)) *
    ‖(fderiv ℝ (fderiv ℝ c) (x', y) (0, vy)).comp (.inl ℝ E F)‖ * ‖vx‖

/-- **The Kim–McCann estimate at a point of a `c*`-segment.** Let `x' ∈ U` be a point of a
`c*`-segment through `y ∈ V`, with velocity `vx`, acceleration `ax` and momentum increment `Δq`,
so that `D c (·) (0, w)` is affine along it. Under (A3w), the fourth-order expression of the
Kim–McCann computation is at most `kmBound c V x' y vy vx * |Δq vy|`. -/
private theorem LoeperHyp.le_kmBound (H : LoeperHyp c U V) (hA3 : SatisfiesWeakMTW c U V)
    {x' : E} {y : F} (hx' : x' ∈ U) (hy : y ∈ V) {vx ax : E} {vy wy : F} {Δq : StrongDual ℝ F}
    (hcs : ∀ w : F, dd (vx, 0) (dd (0, w) c) (x', y) = -Δq w ∧
      dd (vx, 0) (dd (vx, 0) (dd (0, w) c)) (x', y) + dd (ax, 0) (dd (0, w) c) (x', y) = 0) :
    dd (vx, 0) (dd (vx, 0) (dd (0, vy) (dd (0, vy) c))) (x', y) +
        dd (ax, 0) (dd (0, vy) (dd (0, vy) c)) (x', y) +
      (dd (vx, 0) (dd (vx, 0) (dd (0, wy) c)) (x', y) + dd (ax, 0) (dd (0, wy) c) (x', y)) ≤
    kmBound c V x' y vy vx * |Δq vy| := by
  have hcAt := H.contDiffAt hx' hy
  set η : StrongDual ℝ E := -(fderiv ℝ (fderiv ℝ c) (x', y) (0, vy)).comp (.inl ℝ E F) with hη
  set T := fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2
  set w := (x', -fderiv ℝ (fun x'' ↦ c (x'', y)) x')
  obtain ⟨hsg, hA⟩ := H.mtw_point hA3 hx' hy vy hη (ay := fderiv ℝ (fderiv ℝ T) w (0, η) (0, η)) rfl
  have hvel (v : F) := (hcAt.of_le (by norm_num)).fderiv_cExp_neg_fderiv_fderiv
    (H.isInvertible x' hx' y hy) (eventually_of_mem (H.isOpen_left.mem_nhds hx') H.injOn)
    (H.isOpen_right.mem_nhds hy) v
  have hvy : ‖vy‖ ≤ ‖fderiv ℝ T w‖ * ‖η‖ :=
    calc ‖vy‖ = ‖fderiv ℝ T w (0, η)‖ := by rw [hvel vy]
      _ ≤ ‖fderiv ℝ T w‖ * ‖η‖ := ((fderiv ℝ T w).le_opNorm _).trans_eq (by simp)
  -- The acceleration is the image under the `c`-exponential of a third derivative of the cost.
  set ay := fderiv ℝ (fderiv ℝ T) w (0, η) (0, η)
  set ζ : StrongDual ℝ E := -(fderiv ℝ (fderiv ℝ c) (x', y) (0, ay)).comp (.inl ℝ E F)
  have hζ : ‖ζ‖ ≤ ‖iteratedFDeriv ℝ 3 c (x', y)‖ * ‖vy‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have h1 := hcAt.norm_iteratedFDerivAlong_prod_le [.inr vy, .inr vy, .inl u] (by norm_num)
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, Sum.elim_inl, List.length_cons,
      List.length_nil, List.prod_cons, List.prod_nil, iteratedFDerivAlong_cons,
      iteratedFDerivAlong_nil] at h1
    have h2 : ζ u = dd (0, vy) (dd (0, vy) (dd (u, 0) c)) (x', y) := by
      have hdd : dd (0, ay) (dd (u, 0) c) (x', y) =
          fderiv ℝ (fderiv ℝ c) (x', y) (0, ay) (u, 0) := by
        simpa only [dd, iteratedFDerivAlong_cons, iteratedFDerivAlong_nil] using
          hcAt.iteratedFDerivAlong_cons_cons_apply (0, ay) (u, 0) [] (by norm_num)
      simp only [ζ, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      rw [← hdd]
      linarith [hsg u]
    rw [h2]
    exact h1.trans_eq (by ring)
  have hay : ‖ay‖ ≤ ‖fderiv ℝ T w‖ ^ 3 * ‖iteratedFDeriv ℝ 3 c (x', y)‖ * ‖η‖ ^ 2 :=
    calc ‖ay‖ = ‖fderiv ℝ T w (0, ζ)‖ := by rw [hvel ay]
      _ ≤ ‖fderiv ℝ T w‖ * ‖ζ‖ := ((fderiv ℝ T w).le_opNorm _).trans_eq (by simp)
      _ ≤ ‖fderiv ℝ T w‖ * (‖iteratedFDeriv ℝ 3 c (x', y)‖ * (‖fderiv ℝ T w‖ * ‖η‖) ^ 2) := by
        gcongr
        exact hζ.trans (by gcongr)
      _ = _ := by ring
  have key := jet_bound hcAt (fun v ↦ (hcs v).2) hsg hA hvy hay (wy := wy)
  have hηvx : η vx = Δq vy := by
    have h1 : iteratedFDerivAlong ℝ [(vx, 0), (0, vy)] c (x', y) = -Δq vy := by
      simpa only [dd, iteratedFDerivAlong_cons, iteratedFDerivAlong_nil] using (hcs vy).1
    rw [hcAt.iteratedFDerivAlong_swap_apply (vx, 0) (0, vy) [] (by norm_num),
      hcAt.iteratedFDerivAlong_cons_cons_apply (0, vy) (vx, 0) [] (by norm_num),
      iteratedFDerivAlong_nil] at h1
    simp [hη, h1]
  rw [hηvx, hη, norm_neg] at key
  simpa only [kmBound] using key

/-- **The `c*`-segment.** For `y ∈ V` and `x₀, x ∈ U`, let `q₀` and `q₀ + Δq` be the momenta
`-D_y c (x₀, y)` and `-D_y c (x, y)`. The `c*`-segment `X σ = cExp c* U y (q₀ + σ • Δq)` of the
swapped cost `c*` goes from `x₀` to `x` inside `U`, with velocity `vx σ` and acceleration `ax σ`
given by the joint `c*`-exponential, and `D c (·, y) (0, w)` is affine along it with slope
`-Δq w`. -/
private theorem LoeperHyp.cStar_data (H : LoeperHyp c U V) {x₀ x : E} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {y : F} (hy : y ∈ V) {q₀ Δq : StrongDual ℝ F} (hq₀ : q₀ = -fderiv ℝ (fun y' ↦ c (x₀, y')) y)
    (hΔq : Δq = -fderiv ℝ (fun y' ↦ c (x, y')) y - q₀) {X vx ax : ℝ → E}
    (hX : X = fun σ ↦ cExp (fun z ↦ c z.swap) U y (q₀ + σ • Δq))
    (hvx : vx = fun σ ↦ fderiv ℝ (fun w : F × StrongDual ℝ F ↦ cExp (fun z ↦ c z.swap) U w.1 w.2)
      (y, q₀ + σ • Δq) (0, Δq))
    (hax : ax = fun σ ↦
      fderiv ℝ (fderiv ℝ fun w : F × StrongDual ℝ F ↦ cExp (fun z ↦ c z.swap) U w.1 w.2)
        (y, q₀ + σ • Δq) (0, Δq) (0, Δq)) :
    X 0 = x₀ ∧ X 1 = x ∧
    (∀ σ ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 (fun w : F × StrongDual ℝ F ↦ cExp (fun z ↦ c z.swap) U w.1 w.2)
        (y, q₀ + σ • Δq)) ∧
    ∀ σ ∈ Icc (0 : ℝ) 1, X σ ∈ U ∧
      (∀ᶠ σ' in 𝓝 σ, (X σ', y) ∈ U ×ˢ V ∧ HasDerivAt X (vx σ') σ') ∧ HasDerivAt vx (ax σ) σ ∧
      ∀ w : F, dd (vx σ, 0) (dd (0, w) c) (X σ, y) = -Δq w ∧
        dd (vx σ, 0) (dd (vx σ, 0) (dd (0, w) c)) (X σ, y) + dd (ax σ, 0) (dd (0, w) c) (X σ, y) =
          0 := by
  subst hX hvx hax
  have hseg (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : q₀ + σ • Δq ∈
      (fun x' ↦ -fderiv ℝ (fun y' ↦ (fun z : F × E ↦ c z.swap) (y', x')) y) '' U := by
    rw [hΔq, hq₀]
    exact (H.isCConvexSet_swap.convex hy).add_smul_sub_mem ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ hσ
  have hend (x' : E) (hx' : x' ∈ U) : cExp (fun z ↦ c z.swap) U y
      (-fderiv ℝ (fun y' ↦ c (x', y')) y) = x' := cExp_neg_fderiv (H.injOn_swap y hy) hx'
  have hdata (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) :=
    contDiffAt_and_hasDerivAt_cExp_add_smul (n := 3) (by norm_num) H.isOpen_right H.isOpen_left
      Subset.rfl (H.contDiffOn_swap.of_le (by norm_num)) H.injOn_swap
      (fun y hy x hx ↦ H.isInvertible_swap x hx y hy) hy (hseg σ hσ)
  refine ⟨by simpa [hq₀] using hend x₀ hx₀, by simpa [hΔq] using hend x hx,
    fun σ hσ ↦ (hdata σ hσ).1, fun σ hσ ↦ ?_⟩
  obtain ⟨-, hev, hj2⟩ := hdata σ hσ
  refine ⟨hev.self_of_nhds.1.1, hev.mono fun σ' h ↦ ⟨⟨h.1.1, hy⟩, h.2⟩, hj2, fun w ↦
    H.fderiv_and_second_deriv_of_neg_fderiv_eq (d := (0, w)) (a := q₀ w) (b := Δq w)
      (hev.mono fun σ' h ↦ ⟨⟨h.1.1, hy⟩, h.2.prodMk (hasDerivAt_const σ' y), by
        rw [((H.contDiffAt h.1.1 hy).differentiableAt (by norm_num)).fderiv_apply_zero_mk w,
          ← neg_apply]
        simpa using congrArg (· w) h.1.2⟩)
      (hj2.prodMk (hasDerivAt_const σ (0 : F)))⟩

/-- **The differential inequality along a `c`-segment.** Let `x₀, x ∈ U` and `y ∈ V`, and let `vy`,
`wy` be the velocity and acceleration at `y` of a `c`-segment from `x₀`, along which
`D c (x₀, ·) (u, 0)` is affine. If the Kim–McCann constants along the `c*`-segment from `x₀` to `x`
seen from `y` are at most `K ≥ 0`, then the second derivative of `c (x, ·) - c (x₀, ·)` along the
`c`-segment is at most `K` times the absolute value of its first derivative. -/
private theorem LoeperHyp.sub_le_mul_abs (H : LoeperHyp c U V) (hA3 : SatisfiesWeakMTW c U V)
    {x₀ x : E} (hx₀ : x₀ ∈ U) (hx : x ∈ U) {y : F} (hy : y ∈ V) {vy wy : F}
    (hseg : ∀ u : E, dd (0, vy) (dd (0, vy) (dd (u, 0) c)) (x₀, y) +
      dd (0, wy) (dd (u, 0) c) (x₀, y) = 0)
    {q₀ Δq : StrongDual ℝ F} (hq₀ : q₀ = -fderiv ℝ (fun y' ↦ c (x₀, y')) y)
    (hΔq : Δq = -fderiv ℝ (fun y' ↦ c (x, y')) y - q₀) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ σ ∈ Icc (0 : ℝ) 1, kmBound c V (cExp (fun z ↦ c z.swap) U y (q₀ + σ • Δq)) y vy
      (fderiv ℝ (fun w : F × StrongDual ℝ F ↦ cExp (fun z ↦ c z.swap) U w.1 w.2)
        (y, q₀ + σ • Δq) (0, Δq)) ≤ K) :
    dd (0, vy) (dd (0, vy) c) (x, y) + dd (0, wy) c (x, y) -
        (dd (0, vy) (dd (0, vy) c) (x₀, y) + dd (0, wy) c (x₀, y)) ≤
      K * |dd (0, vy) c (x, y) - dd (0, vy) c (x₀, y)| := by
  have hS := H.isOpen_left.prod H.isOpen_right
  set T := fun w : F × StrongDual ℝ F ↦ cExp (fun z ↦ c z.swap) U w.1 w.2
  set X := fun σ : ℝ ↦ cExp (fun z ↦ c z.swap) U y (q₀ + σ • Δq)
  set vx := fun σ : ℝ ↦ fderiv ℝ T (y, q₀ + σ • Δq) (0, Δq)
  set ax := fun σ : ℝ ↦ fderiv ℝ (fderiv ℝ T) (y, q₀ + σ • Δq) (0, Δq) (0, Δq)
  obtain ⟨hX0, hX1, -, hXσ⟩ := H.cStar_data hx₀ hx hy hq₀ hΔq rfl rfl rfl (X := X) (vx := vx)
    (ax := ax)
  have hΨ : ContDiffOn ℝ 2 (dd (0, vy) (dd (0, vy) c)) (U ×ˢ V) :=
    (H.contDiffOn.fderiv_apply_of_isOpen hS (m := 3) (by norm_num) _).fderiv_apply_of_isOpen hS
      (by norm_num) _
  have hχ : ContDiffOn ℝ 2 (dd (0, wy) c) (U ×ˢ V) :=
    H.contDiffOn.fderiv_apply_of_isOpen hS (by norm_num) _
  have hjet (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := fun {h : E × F → ℝ}
      (hh : ContDiffOn ℝ 2 h (U ×ˢ V)) ↦
    (hh.contDiffAt (hS.mem_nhds (hXσ σ hσ).2.1.self_of_nhds.1)).hasDerivAt_comp_and_fderiv_apply
      (g := fun σ ↦ (X σ, y)) (g' := fun σ ↦ (vx σ, (0 : F))) (g'' := (ax σ, (0 : F)))
      ((hXσ σ hσ).2.1.mono fun σ' h ↦ h.2.prodMk (hasDerivAt_const σ' y))
      ((hXσ σ hσ).2.2.1.prodMk (hasDerivAt_const σ (0 : F)))
  have hΔqvy : Δq vy = -(dd (0, vy) c (x, y) - dd (0, vy) c (x₀, y)) := by
    have e (x' : E) (hx' : x' ∈ U) :
        dd (0, vy) c (x', y) = fderiv ℝ (fun y' ↦ c (x', y')) y vy :=
      ((H.contDiffAt hx' hy).differentiableAt (by norm_num)).fderiv_apply_zero_mk vy
    rw [e x hx, e x₀ hx₀, hΔq, hq₀]
    simp only [sub_apply, neg_apply]
    ring
  have hG'0 : dd (vx 0, 0) (dd (0, vy) (dd (0, vy) c)) (X 0, y) +
      dd (vx 0, 0) (dd (0, wy) c) (X 0, y) = 0 := by
    have hcAt := H.contDiffAt hx₀ hy
    have h3 := hcAt.iteratedFDerivAlong_append_comm [(vx 0, 0)] [(0, vy), (0, vy)] (by norm_num)
    have h2 := hcAt.iteratedFDerivAlong_swap_apply (vx 0, 0) (0, wy) [] (by norm_num)
    simp only [List.cons_append, List.nil_append, iteratedFDerivAlong_cons,
      iteratedFDerivAlong_nil] at h3 h2
    rw [hX0]
    simpa only [dd, h3, h2] using hseg (vx 0)
  have key := sub_le_of_hasDerivAt_deriv_le zero_le_one
    (G := fun σ ↦ dd (0, vy) (dd (0, vy) c) (X σ, y) + dd (0, wy) c (X σ, y))
    (fun σ hσ ↦ ((hjet σ hσ hΨ).1.self_of_nhds.add (hjet σ hσ hχ).1.self_of_nhds))
    (fun σ hσ ↦ ((hjet σ hσ hΨ).2.add (hjet σ hσ hχ).2)) hG'0 fun σ hσ ↦
    (H.le_kmBound hA3 (hXσ σ hσ).1 hy (hXσ σ hσ).2.2.2).trans
      (mul_le_mul_of_nonneg_right (hK σ hσ) (abs_nonneg _))
  simp only [hX0, hX1, hΔqvy, abs_neg] at key
  nlinarith [mul_nonneg hK0 (abs_nonneg (dd (0, vy) c (x, y) - dd (0, vy) c (x₀, y)))]

/-- The Kim–McCann constant depends continuously on its data near points of `U × V`. -/
private theorem LoeperHyp.continuousAt_kmBound (H : LoeperHyp c U V) {P : Type*}
    [TopologicalSpace P] {X vX : P → E} {Y vY : P → F} {p₀ : P} (hX : ContinuousAt X p₀)
    (hY : ContinuousAt Y p₀) (hvY : ContinuousAt vY p₀) (hvX : ContinuousAt vX p₀)
    (hX₀ : X p₀ ∈ U) (hY₀ : Y p₀ ∈ V) :
    ContinuousAt (fun p ↦ kmBound c V (X p) (Y p) (vY p) (vX p)) p₀ := by
  have hS := H.isOpen_left.prod H.isOpen_right
  have hz : ContinuousAt (fun p ↦ (X p, Y p)) p₀ := hX.prodMk hY
  have hcz := H.contDiffAt hX₀ hY₀
  have h4 := (hcz.continuousAt_iteratedFDeriv (k := 4) le_rfl).comp
    (f := fun p ↦ (X p, Y p)) hz
  have h3 := (hcz.continuousAt_iteratedFDeriv (k := 3) (by norm_num)).comp
    (f := fun p ↦ (X p, Y p)) hz
  have h2 : ContinuousAt (fun p ↦ (fderiv ℝ (fderiv ℝ c) (X p, Y p) (0, vY p)).comp
      (.inl ℝ E F)) p₀ :=
    (((hcz.continuousAt_fderiv_fderiv (by norm_num)).comp (f := fun p ↦ (X p, Y p)) hz).clm_apply
      (continuousAt_const.prodMk hvY)).clm_comp continuousAt_const
  have hleft := ContDiffOn.fderiv_left (n := 3) (f := fun x y ↦ c (x, y)) H.isOpen_left
    (H.contDiffOn.of_le (by norm_num))
  have hm : ContinuousAt (fun p ↦ (X p, -fderiv ℝ (fun x'' ↦ c (x'', Y p)) (X p))) p₀ :=
    hX.prodMk (((hleft.contDiffAt (hS.mem_nhds ⟨hX₀, hY₀⟩)).continuousAt.comp
      (f := fun p ↦ (X p, Y p)) hz).neg)
  have hT := (contDiffAt_cExp_of_contDiffOn (n := 3) (by norm_num) H.isOpen_left H.isOpen_right
    Subset.rfl (H.contDiffOn.of_le (by norm_num)) H.injOn H.isInvertible hX₀ hY₀).1
  have hT1 := (hT.continuousAt_fderiv (by norm_num)).comp
    (f := fun p ↦ (X p, -fderiv ℝ (fun x'' ↦ c (x'', Y p)) (X p))) hm
  exact ((continuousAt_const.mul ((h4.norm.mul (hT1.norm.pow 2)).add
    (h3.norm.mul ((hT1.norm.pow 3).mul h3.norm)))).mul h2.norm).mul hvX.norm

/-- **Uniform Kim–McCann constants.** Let `Y` be a curve in `V` continuous at every point of
`[0, 1]`, let `vY` be a target direction continuous at every point of `[0, 1]`, and let
`x₀, x ∈ U`. The Kim–McCann constants along the `c*`-segments from `x₀` to `x` seen from the
points `Y τ` are bounded on `[0, 1] × [0, 1]`. -/
private theorem LoeperHyp.exists_kmBound_le (H : LoeperHyp c U V) {x₀ x : E} (hx₀ : x₀ ∈ U)
    (hx : x ∈ U) {Y vY : ℝ → F}
    (hY : ∀ τ ∈ Icc (0 : ℝ) 1, Y τ ∈ V ∧ ContinuousAt Y τ ∧ ContinuousAt vY τ)
    {q₀ Δq : ℝ → StrongDual ℝ F} (hq₀ : ∀ τ, q₀ τ = -fderiv ℝ (fun y' ↦ c (x₀, y')) (Y τ))
    (hΔq : ∀ τ, Δq τ = -fderiv ℝ (fun y' ↦ c (x, y')) (Y τ) - q₀ τ) :
    ∃ K, 0 ≤ K ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1,
      kmBound c V (cExp (fun z ↦ c z.swap) U (Y τ) (q₀ τ + σ • Δq τ)) (Y τ) (vY τ)
        (fderiv ℝ (fun w : F × StrongDual ℝ F ↦ cExp (fun z ↦ c z.swap) U w.1 w.2)
          (Y τ, q₀ τ + σ • Δq τ) (0, Δq τ)) ≤ K := by
  have hS := H.isOpen_left.prod H.isOpen_right
  -- The momenta `q₀`, `q₀ + Δq` depend continuously on `τ`.
  have hright := ContDiffOn.fderiv_right (n := 3) (f := fun x y ↦ c (x, y)) H.isOpen_right
    (H.contDiffOn.of_le (by norm_num))
  have hmom (x' : E) (hx' : x' ∈ U) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun τ ↦ fderiv ℝ (fun y' ↦ c (x', y')) (Y τ)) τ :=
    ((hright.contDiffAt (hS.mem_nhds ⟨hx', (hY τ hτ).1⟩)).continuousAt).comp
      (f := fun s ↦ (x', Y s)) (continuousAt_const.prodMk (hY τ hτ).2.1)
  have hcont (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : ContinuousAt (fun p : ℝ × ℝ ↦
      kmBound c V (cExp (fun z ↦ c z.swap) U (Y p.1) (q₀ p.1 + p.2 • Δq p.1)) (Y p.1) (vY p.1)
        (fderiv ℝ (fun w : F × StrongDual ℝ F ↦ cExp (fun z ↦ c z.swap) U w.1 w.2)
          (Y p.1, q₀ p.1 + p.2 • Δq p.1) (0, Δq p.1))) p := by
    obtain ⟨hY₀, hYc, hvYc⟩ := hY p.1 hp.1
    obtain ⟨-, -, hC, hXσ⟩ := H.cStar_data hx₀ hx hY₀ (hq₀ p.1) (hΔq p.1) rfl rfl rfl
    have hq₀c : ContinuousAt (fun p : ℝ × ℝ ↦ q₀ p.1) p := by
      simp only [hq₀]
      exact (hmom x₀ hx₀ p.1 hp.1).neg.comp (f := Prod.fst) continuousAt_fst
    have hΔqc : ContinuousAt (fun p : ℝ × ℝ ↦ Δq p.1) p := by
      simp only [hΔq, hq₀]
      exact ((hmom x hx p.1 hp.1).neg.sub (hmom x₀ hx₀ p.1 hp.1).neg).comp (f := Prod.fst)
        continuousAt_fst
    have hw : ContinuousAt (fun p : ℝ × ℝ ↦ (Y p.1, q₀ p.1 + p.2 • Δq p.1)) p :=
      (hYc.comp (f := Prod.fst) continuousAt_fst).prodMk (hq₀c.add (continuousAt_snd.smul hΔqc))
    exact H.continuousAt_kmBound ((hC p.2 hp.2).continuousAt.comp (f := fun p : ℝ × ℝ ↦
      (Y p.1, q₀ p.1 + p.2 • Δq p.1)) hw) (hYc.comp (f := Prod.fst) continuousAt_fst)
      (hvYc.comp (f := Prod.fst) continuousAt_fst)
      (((hC p.2 hp.2).continuousAt_fderiv (by norm_num)).comp (f := fun p : ℝ × ℝ ↦
        (Y p.1, q₀ p.1 + p.2 • Δq p.1)) hw |>.clm_apply (continuousAt_const.prodMk hΔqc))
      (hXσ p.2 hp.2).1 hY₀
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    fun p hp ↦ (hcont p hp).continuousWithinAt
  exact ⟨max C 0, le_max_right _ _, fun τ hτ σ hσ ↦ (le_abs_self _).trans
    ((Real.norm_eq_abs _ ▸ hC (τ, σ) ⟨hτ, hσ⟩).trans (le_max_left _ _))⟩

/-- **The weak Ma–Trudinger–Wang condition implies Loeper's maximum principle** (Loeper,
Kim–McCann; De Philippis–Figalli survey, Theorem 4.6, (iv) ⇒ (iii)). Let `E` and `F` be Banach
spaces, `U ⊆ E` and `V ⊆ F` open sets, and `c` a cost of class `C⁴` on `U × V`, twisted and
nondegenerate in both variables, with `U` `c*`-convex with respect to `V`. If `c` satisfies (A3w)
on `U × V`, then it satisfies Loeper's maximum principle on `U × V`. -/
theorem SatisfiesWeakMTW.satisfiesLoeperMaximumPrinciple (hU : IsOpen U) (hV : IsOpen V)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (htw' : ∀ y ∈ V, InjOn (fun x ↦ fderiv ℝ (fun y' ↦ c (x, y')) y) U)
    (hnd : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (hnd' : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ c (x', y')) y) x).IsInvertible)
    (hUV : IsCConvexSet (fun z ↦ c z.swap) V U) (h : SatisfiesWeakMTW c U V) :
    SatisfiesLoeperMaximumPrinciple c U V := by
  have H : LoeperHyp c U V := ⟨hU, hV, hc, htw, htw', hnd, hnd', hUV⟩
  rw [satisfiesLoeperMaximumPrinciple_iff]
  intro x₀ hx₀ y₀ hy₀ y₁ hy₁ hseg x hx t ht
  set p₀ := -fderiv ℝ (fun x' ↦ c (x', y₀)) x₀
  set Δp := -fderiv ℝ (fun x' ↦ c (x', y₁)) x₀ - p₀
  have hseg' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      p₀ + τ • Δp ∈ (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V :=
    hseg (by rw [segment_eq_image']; exact ⟨τ, hτ, rfl⟩)
  have hY (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) := H.cSeg_data hx₀ (hseg' τ hτ)
  obtain ⟨K, hK0, hK⟩ := H.exists_kmBound_le hx₀ hx (Y := fun τ ↦ cExp c V x₀ (p₀ + τ • Δp))
    (fun τ hτ ↦ ⟨(hY τ hτ).1, (hY τ hτ).2.1.self_of_nhds.2.continuousAt,
      (hY τ hτ).2.2.1.continuousAt⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hjet (x' : E) (hx' : x' ∈ U) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :=
    ((H.contDiffAt hx' (hY τ hτ).1).of_le (by norm_num)).hasDerivAt_comp_and_fderiv_apply
      (g := fun τ ↦ (x', cExp c V x₀ (p₀ + τ • Δp)))
      (g' := fun τ ↦ ((0 : E),
        fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x₀, p₀ + τ • Δp) (0, Δp)))
      ((hY τ hτ).2.1.mono fun τ' h ↦ (hasDerivAt_const τ' x').prodMk h.2)
      ((hasDerivAt_const τ (0 : E)).prodMk (hY τ hτ).2.2.1)
  have key := min_le_of_hasDerivAt_le_mul_abs
    (f := fun τ ↦ c (x, cExp c V x₀ (p₀ + τ • Δp)) - c (x₀, cExp c V x₀ (p₀ + τ • Δp)))
    (fun τ hτ ↦ (hjet x hx τ hτ).1.self_of_nhds.sub (hjet x₀ hx₀ τ hτ).1.self_of_nhds)
    (fun τ hτ ↦ (hjet x hx τ hτ).2.sub (hjet x₀ hx₀ τ hτ).2)
    (fun τ hτ ↦ H.sub_le_mul_abs h hx₀ hx (hY τ hτ).1 (hY τ hτ).2.2.2 rfl rfl hK0 (hK τ hτ)) ht
  have hY0 : cExp c V x₀ (p₀ + (0 : ℝ) • Δp) = y₀ := by
    simpa using cExp_neg_fderiv (htw x₀ hx₀) hy₀
  have hY1 : cExp c V x₀ (p₀ + (1 : ℝ) • Δp) = y₁ := by
    simpa [Δp] using cExp_neg_fderiv (htw x₀ hx₀) hy₁
  have hYt : cExp c V x₀ (p₀ + t • Δp) = cSegment c V x₀ y₀ y₁ t := by
    rw [cSegment_def]
    congr 1
    simp only [Δp, p₀]
    module
  simpa only [hY0, hY1, hYt] using key

/-- **Loeper's theorem** (De Philippis–Figalli survey, Theorem 4.6, (iii) ⇔ (iv)). Let `E` and `F`
be Banach spaces, `U ⊆ E` and `V ⊆ F` open sets, and `c` a cost of class `C⁴` on `U × V`, twisted
and nondegenerate in both variables, with `U` `c*`-convex with respect to `V`. Then `c` satisfies
Loeper's maximum principle on `U × V` exactly when it satisfies the weak Ma–Trudinger–Wang condition
(A3w) there. -/
theorem satisfiesLoeperMaximumPrinciple_iff_satisfiesWeakMTW (hU : IsOpen U) (hV : IsOpen V)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (htw' : ∀ y ∈ V, InjOn (fun x ↦ fderiv ℝ (fun y' ↦ c (x, y')) y) U)
    (hnd : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (hnd' : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ c (x', y')) y) x).IsInvertible)
    (hUV : IsCConvexSet (fun z ↦ c z.swap) V U) :
    SatisfiesLoeperMaximumPrinciple c U V ↔ SatisfiesWeakMTW c U V :=
  ⟨fun h ↦ h.satisfiesWeakMTW hU (hV.interior_eq.symm ▸ hc) htw
      (fun x hx y hy ↦ hnd x hx y (interior_subset hy)),
    fun h ↦ h.satisfiesLoeperMaximumPrinciple hU hV hc htw htw' hnd hnd' hUV⟩

/-- **Loeper's maximum principle along every `c`-segment** (De Philippis–Figalli survey, (4.12)).
Under the hypotheses of `TauCeti.SatisfiesWeakMTW.satisfiesLoeperMaximumPrinciple`, if moreover `V`
is `c`-convex with respect to `U`, then every `c`-segment between points of `V` lies in `V`, and
`t ↦ c (x, y_t) - c (x₀, y_t)` stays above the smaller of its endpoint values. -/
theorem SatisfiesWeakMTW.min_sub_le_sub_cSegment (hU : IsOpen U) (hV : IsOpen V)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (htw' : ∀ y ∈ V, InjOn (fun x ↦ fderiv ℝ (fun y' ↦ c (x, y')) y) U)
    (hnd : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    (hnd' : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ c (x', y')) y) x).IsInvertible)
    (hVU : IsCConvexSet c U V) (hUV : IsCConvexSet (fun z ↦ c z.swap) V U)
    (h : SatisfiesWeakMTW c U V) {x₀ x : E} (hx₀ : x₀ ∈ U) (hx : x ∈ U) {y₀ y₁ : F}
    (hy₀ : y₀ ∈ V) (hy₁ : y₁ ∈ V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min (c (x, y₀) - c (x₀, y₀)) (c (x, y₁) - c (x₀, y₁)) ≤
      c (x, cSegment c V x₀ y₀ y₁ t) - c (x₀, cSegment c V x₀ y₀ y₁ t) :=
  satisfiesLoeperMaximumPrinciple_iff.1 (h.satisfiesLoeperMaximumPrinciple hU hV hc htw htw' hnd
    hnd' hUV) x₀ hx₀ y₀ hy₀ y₁ hy₁ ((hVU.convex hx₀).segment_subset (mem_image_of_mem _ hy₀)
    (mem_image_of_mem _ hy₁)) x hx t ht

end Sufficiency

end TauCeti
