/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Twist.Loeper
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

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
  transportation*, J. Eur. Math. Soc. 12 (2010), 1009--1040.
* G. Loeper, *On the regularity of solutions of optimal transportation problems*, Acta Math. 202
  (2009), 241--283.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527--580, Theorem 4.6, pp. 38--40.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Chapter 12.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology

namespace TauCeti

/-! ### One-variable lemmas for the sufficiency of the weak Ma–Trudinger–Wang condition -/

section RealAnalysis

/-- **A Grönwall barrier.** If `f'' ≤ K |f'|` on `[a, b]` and `f' a ≤ 0`, then `f' b ≤ 0`: the
derivative `f'` stays below every barrier `ε e^{L (τ - a)}` with `L > K`. -/
private theorem le_zero_of_hasDerivAt_le_mul_abs {f' f'' : ℝ → ℝ} {K a b : ℝ} (hab : a ≤ b)
    (hf' : ∀ τ ∈ Icc a b, HasDerivAt f' (f'' τ) τ) (hK : ∀ τ ∈ Icc a b, f'' τ ≤ K * |f' τ|)
    (ha : f' a ≤ 0) : f' b ≤ 0 := by
  obtain ⟨L, hKL⟩ := exists_gt K
  have key (ε : ℝ) (hε : 0 < ε) : f' b ≤ ε * Real.exp (L * (b - a)) :=
    image_le_of_deriv_right_lt_deriv_boundary (f := f') (f' := f'')
      (B := fun τ ↦ ε * Real.exp (L * (τ - a))) (B' := fun τ ↦ L * (ε * Real.exp (L * (τ - a))))
      (fun τ hτ ↦ (hf' τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hf' τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (by simpa using ha.trans hε.le)
      (fun τ ↦ by
        convert (HasDerivAt.exp (((hasDerivAt_id' τ).sub_const a).const_mul L)).const_mul ε
          using 1
        ring)
      (fun τ hτ heq ↦ by
        have hB : 0 < ε * Real.exp (L * (τ - a)) := by positivity
        have h1 := hK τ (Ico_subset_Icc_self hτ)
        rw [heq, abs_of_pos hB] at h1
        exact h1.trans_lt (mul_lt_mul_of_pos_right hKL hB)) ⟨hab, le_rfl⟩
  by_contra! hpos
  have := key (f' b / 2 / Real.exp (L * (b - a))) (by positivity)
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at this
  linarith

/-- **Quasi-concavity from a differential inequality.** A function with `f'' ≤ K |f'|` on `[0, 1]`
stays above the smaller of its values at the endpoints. Otherwise `f'` would be nonpositive at some
point of `(0, t)` and positive at a later point, which the Grönwall barrier forbids. -/
private theorem min_le_of_hasDerivAt_le_mul_abs {f f' f'' : ℝ → ℝ} {K : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, f'' t ≤ K * |f' t|) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min (f 0) (f 1) ≤ f t := by
  by_contra! h
  have h0 : f t < f 0 := h.trans_le (min_le_left _ _)
  have h1 : f t < f 1 := h.trans_le (min_le_right _ _)
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact h0.false)
  have ht1 : t < 1 := ht.2.lt_of_ne (by rintro rfl; exact h1.false)
  have hcont : ContinuousOn f (Icc 0 1) := fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
  obtain ⟨τ₁, hτ₁, e₁⟩ := exists_hasDerivAt_eq_slope f f' ht0
    (hcont.mono (Icc_subset_Icc le_rfl ht.2)) fun s hs ↦ hf s ⟨hs.1.le, hs.2.le.trans ht.2⟩
  obtain ⟨τ₂, hτ₂, e₂⟩ := exists_hasDerivAt_eq_slope f f' ht1
    (hcont.mono (Icc_subset_Icc ht.1 le_rfl)) fun s hs ↦ hf s ⟨ht.1.trans hs.1.le, hs.2.le⟩
  have hneg : f' τ₁ ≤ 0 := by
    rw [e₁]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hpos : 0 < f' τ₂ := by
    rw [e₂]
    exact div_pos (by linarith) (by linarith [hτ₂.2])
  have hsub : Icc τ₁ τ₂ ⊆ Icc 0 1 := Icc_subset_Icc hτ₁.1.le (hτ₂.2.le)
  linarith [le_zero_of_hasDerivAt_le_mul_abs (hτ₁.2.trans hτ₂.1).le (fun τ hτ ↦ hf' τ (hsub hτ))
    (fun τ hτ ↦ hK τ (hsub hτ)) hneg]

/-- If `G'' ≤ M` on `[0, 1]`, where `M ≥ 0` and `G' 0 = 0`, then `G 1 - G 0 ≤ M`. -/
private theorem sub_le_of_hasDerivAt_le {G G' G'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' s) s)
    (hG' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt G' (G'' s) s) (h0 : G' 0 = 0)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, G'' s ≤ M) : G 1 - G 0 ≤ M := by
  obtain ⟨ς, hς, e⟩ := exists_hasDerivAt_eq_slope G G' zero_lt_one
    (fun s hs ↦ (hG s hs).continuousAt.continuousWithinAt) fun s hs ↦ hG s (Ioo_subset_Icc_self hs)
  have hsub : Icc 0 ς ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hς.2.le
  obtain ⟨ς', hς', e'⟩ := exists_hasDerivAt_eq_slope G' G'' hς.1
    (fun s hs ↦ (hG' s (hsub hs)).continuousAt.continuousWithinAt)
    fun s hs ↦ hG' s (hsub (Ioo_subset_Icc_self hs))
  rw [sub_zero, div_one] at e
  rw [h0, sub_zero, sub_zero] at e'
  have := h ς' (hsub (Ioo_subset_Icc_self hς'))
  rw [e', div_le_iff₀ hς.1] at this
  nlinarith [hς.2]

/-- A continuous bilinear form `A` that is nonpositive on the diagonal of the kernel of `η`, with
`‖A‖ ≤ N ‖η‖ ^ 2`, satisfies `A ξ ξ ≤ 8 N ‖η‖ ‖ξ‖ |η ξ|`: decompose `ξ` along a vector `w` with
`η w = 1` and `‖w‖ ≤ 2 / ‖η‖`. -/
private theorem apply_self_le_of_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (η : StrongDual ℝ E) (hA : ∀ ξ, η ξ = 0 → A ξ ξ ≤ 0) {N : ℝ}
    (hN : ‖A‖ ≤ N * ‖η‖ ^ 2) (ξ : E) : A ξ ξ ≤ 8 * N * ‖η‖ * ‖ξ‖ * |η ξ| := by
  rcases eq_or_ne η 0 with rfl | hη
  · simpa using hA ξ (by simp)
  have hη0 : 0 < ‖η‖ := norm_pos_iff.2 hη
  obtain ⟨v, hv1, hv⟩ := η.exists_lt_apply_of_lt_opNorm (half_lt_self hη0)
  have hηv : η v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; linarith
  set w := (η v)⁻¹ • v
  have hw1 : η w = 1 := by simp [w, hηv]
  have hw : ‖w‖ ≤ 2 / ‖η‖ := by
    rw [norm_smul, norm_inv, le_div_iff₀ hη0, inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  set ξ' := ξ - η ξ • w
  have hξ' : η ξ' = 0 := by simp [ξ', hw1]
  have hd : ξ = ξ' + η ξ • w := by simp [ξ']
  have hexp : A ξ ξ = A ξ' ξ' + η ξ * (A ξ w + A w ξ') := by
    rw [show A ξ ξ = A (ξ' + η ξ • w) (ξ' + η ξ • w) by rw [← hd],
      show A ξ w = A (ξ' + η ξ • w) w by rw [← hd]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have hηξ : |η ξ| * ‖w‖ ≤ 2 * ‖ξ‖ :=
    calc |η ξ| * ‖w‖ ≤ ‖η‖ * ‖ξ‖ * (2 / ‖η‖) := by
          gcongr
          exact η.le_opNorm ξ
      _ = 2 * ‖ξ‖ := by field_simp
  have hξ'n : ‖ξ'‖ ≤ 3 * ‖ξ‖ :=
    calc ‖ξ'‖ ≤ ‖ξ‖ + ‖η ξ • w‖ := norm_sub_le _ _
      _ = ‖ξ‖ + |η ξ| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 3 * ‖ξ‖ := by linarith
  have hAw : ‖A‖ * ‖w‖ ≤ 2 * N * ‖η‖ :=
    calc ‖A‖ * ‖w‖ ≤ N * ‖η‖ ^ 2 * (2 / ‖η‖) := by gcongr; exact (norm_nonneg A).trans hN
      _ = 2 * N * ‖η‖ := by field_simp
  have h1 : |A ξ w + A w ξ'| ≤ ‖A‖ * ‖w‖ * (4 * ‖ξ‖) :=
    calc |A ξ w + A w ξ'| ≤ ‖A‖ * ‖ξ‖ * ‖w‖ + ‖A‖ * ‖w‖ * ‖ξ'‖ :=
          (abs_add_le _ _).trans (add_le_add (A.le_opNorm₂ ξ w) (A.le_opNorm₂ w ξ'))
      _ ≤ ‖A‖ * ‖w‖ * (4 * ‖ξ‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hξ'n (mul_nonneg (norm_nonneg A) (norm_nonneg w))]
  calc A ξ ξ ≤ |η ξ| * |A ξ w + A w ξ'| := by
        rw [hexp, ← abs_mul]
        linarith [hA ξ' hξ', le_abs_self (η ξ * (A ξ w + A w ξ'))]
    _ ≤ |η ξ| * (2 * N * ‖η‖ * (4 * ‖ξ‖)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 8 * N * ‖η‖ * ‖ξ‖ * |η ξ| := by ring

end RealAnalysis

/-! ### Directional derivatives on an open set -/

section Directional

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set W} {h : W → ℝ} {z : W}

/-- The directional derivative `z ↦ D h (z) u` of a real function `h` in the direction `u`. -/
private abbrev dd (u : W) (h : W → ℝ) : W → ℝ := fun z ↦ fderiv ℝ h z u

/-- Directional derivatives of a `C^n` function on an open set are `C^m` for `m + 1 ≤ n`. -/
private theorem contDiffOn_dd {m n : WithTop ℕ∞} (hS : IsOpen S) (hh : ContDiffOn ℝ n h S)
    (hmn : m + 1 ≤ n) (u : W) : ContDiffOn ℝ m (dd u h) S :=
  hh.fderiv_apply_of_isOpen hS hmn u

/-- Directional derivatives of a `C²` function commute. -/
private theorem dd_comm (hS : IsOpen S) (hh : ContDiffOn ℝ 2 h S) (hz : z ∈ S) (u v : W) :
    dd u (dd v h) z = dd v (dd u h) z :=
  fderiv_fderiv_apply_comm (hh.contDiffAt (hS.mem_nhds hz)) (by simp) v u

/-- Functions that agree on an open set have the same directional derivatives there. -/
private theorem dd_congr (hS : IsOpen S) {h₁ h₂ : W → ℝ} (h : EqOn h₁ h₂ S) (u : W) :
    EqOn (dd u h₁) (dd u h₂) S := fun _ hz ↦ by
  simp only [dd]
  rw [(eventuallyEq_of_mem (hS.mem_nhds hz) h).fderiv_eq]

/-- On a `C³` function, a direction can be moved across a repeated pair of directions. -/
private theorem dd_dd_dd_comm (hS : IsOpen S) (hh : ContDiffOn ℝ 3 h S) (hz : z ∈ S) (a b : W) :
    dd a (dd a (dd b h)) z = dd b (dd a (dd a h)) z := by
  rw [dd_congr hS (fun _ hz' ↦ dd_comm hS (hh.of_le (by norm_num)) hz' a b) a hz]
  exact dd_comm hS (contDiffOn_dd hS hh (by norm_num) a) hz a b

/-- On a `C⁴` function, two repeated pairs of directions can be exchanged. -/
private theorem dd_pair_comm (hS : IsOpen S) (hh : ContDiffOn ℝ 4 h S) (hz : z ∈ S) (a b : W) :
    dd a (dd a (dd b (dd b h))) z = dd b (dd b (dd a (dd a h))) z := by
  have h3 : ContDiffOn ℝ 3 h S := hh.of_le (by norm_num)
  rw [dd_congr hS (fun _ hz' ↦ dd_comm hS (contDiffOn_dd hS h3 (by norm_num) b) hz' a b) a hz,
    dd_comm hS (contDiffOn_dd hS (contDiffOn_dd hS hh (m := 3) (by norm_num) b) (by norm_num) a)
      hz a b,
    dd_congr hS (dd_congr hS (fun _ hz' ↦ dd_comm hS (hh.of_le (by norm_num)) hz' a b) a) b hz,
    dd_congr hS (fun _ hz' ↦ dd_comm hS (contDiffOn_dd hS h3 (by norm_num) a) hz' a b) b hz]

/-- A third directional derivative is bounded by the third derivative. -/
private theorem abs_dd_dd_dd_le (hS : IsOpen S) (hh : ContDiffOn ℝ 3 h S) (hz : z ∈ S)
    (a b e : W) : |dd a (dd b (dd e h)) z| ≤ ‖iteratedFDeriv ℝ 3 h z‖ * ‖a‖ * ‖b‖ * ‖e‖ := by
  have h1 := (contDiffOn_dd hS (contDiffOn_dd hS hh (m := 2) (by norm_num) e) (m := 1)
    (by norm_num) b).norm_iteratedFDeriv_fderiv_apply_le (k := 0) hS a le_rfl hz
  have h2 := (contDiffOn_dd hS hh (m := 2) (by norm_num) e).norm_iteratedFDeriv_fderiv_apply_le
    (k := 1) hS b le_rfl hz
  have h3 := (hh.of_le (by norm_num)).norm_iteratedFDeriv_fderiv_apply_le (k := 2) hS e le_rfl hz
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  calc _ ≤ ‖a‖ * (‖b‖ * (‖e‖ * ‖iteratedFDeriv ℝ 3 h z‖)) :=
        h1.trans (by gcongr; exact h2.trans (by gcongr))
    _ = _ := by ring

/-- A fourth directional derivative is bounded by the fourth derivative. -/
private theorem abs_dd_dd_dd_dd_le (hS : IsOpen S) (hh : ContDiffOn ℝ 4 h S) (hz : z ∈ S)
    (a b e f : W) :
    |dd a (dd b (dd e (dd f h))) z| ≤ ‖iteratedFDeriv ℝ 4 h z‖ * ‖a‖ * ‖b‖ * ‖e‖ * ‖f‖ := by
  have h1 := abs_dd_dd_dd_le hS (contDiffOn_dd hS hh (by norm_num) f) hz a b e
  have h4 := (hh.of_le (by norm_num)).norm_iteratedFDeriv_fderiv_apply_le (k := 3) hS f le_rfl hz
  calc _ ≤ ‖iteratedFDeriv ℝ 3 (dd f h) z‖ * ‖a‖ * ‖b‖ * ‖e‖ := h1
    _ ≤ ‖f‖ * ‖iteratedFDeriv ℝ 4 h z‖ * ‖a‖ * ‖b‖ * ‖e‖ := by gcongr
    _ = _ := by ring

/-- **The second-order chain rule along a curve**, in terms of directional derivatives. -/
private theorem hasDerivAt_comp_curve (hS : IsOpen S) (hh : ContDiffOn ℝ 2 h S)
    {g g' : ℝ → W} {g'' : W} {t : ℝ} (hg : ∀ᶠ τ in 𝓝 t, g τ ∈ S ∧ HasDerivAt g (g' τ) τ)
    (hg' : HasDerivAt g' g'' t) :
    (∀ᶠ τ in 𝓝 t, HasDerivAt (fun τ ↦ h (g τ)) (dd (g' τ) h (g τ)) τ) ∧
      HasDerivAt (fun τ ↦ dd (g' τ) h (g τ))
        (dd (g' t) (dd (g' t) h) (g t) + dd g'' h (g t)) t := by
  refine ⟨hg.mono fun τ hτ ↦ ((hh.contDiffAt (hS.mem_nhds hτ.1)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt τ hτ.2, ?_⟩
  have h2 := (hh.contDiffAt (hS.mem_nhds hg.self_of_nhds.1)).hasFDerivAt_fderiv le_rfl
  refine ((h2.comp_hasDerivAt t hg.self_of_nhds.2).clm_apply hg').congr_deriv ?_
  rw [dd, dd, fderiv_clm_apply_const_apply h2.differentiableAt]
  rfl

/-- If `h` is affine along a curve near `t`, then its first derivative along the curve is the
slope, and its second derivative along the curve vanishes. -/
private theorem affine_jet (hS : IsOpen S) (hh : ContDiffOn ℝ 2 h S) {g g' : ℝ → W} {g'' : W}
    {t : ℝ} (hg : ∀ᶠ τ in 𝓝 t, g τ ∈ S ∧ HasDerivAt g (g' τ) τ) (hg' : HasDerivAt g' g'' t)
    {α β : ℝ} (hL : ∀ᶠ τ in 𝓝 t, h (g τ) = α + τ * β) :
    dd (g' t) h (g t) = β ∧ dd (g' t) (dd (g' t) h) (g t) + dd g'' h (g t) = 0 := by
  obtain ⟨hφ, hφ'⟩ := hasDerivAt_comp_curve hS hh hg hg'
  have hβ : ∀ᶠ τ in 𝓝 t, dd (g' τ) h (g τ) = β := by
    filter_upwards [hφ, hL.eventually_nhds] with τ hτ hτL
    exact hτ.unique (by
      simpa using (((hasDerivAt_id τ).mul_const β).const_add α).congr_of_eventuallyEq hτL)
  exact ⟨hβ.self_of_nhds, hφ'.unique ((hasDerivAt_const t β).congr_of_eventuallyEq hβ)⟩

/-- The second derivative of `φ` at `t`, from its derivative near `t` and the derivative of that
at `t`. -/
private theorem deriv_deriv_eq_of_hasDerivAt {φ φ' : ℝ → ℝ} {t v : ℝ}
    (h : ∀ᶠ τ in 𝓝 t, HasDerivAt φ (φ' τ) τ) (h' : HasDerivAt φ' v t) : deriv (deriv φ) t = v := by
  have h2 : deriv φ =ᶠ[𝓝 t] φ' := h.mono fun τ hτ ↦ hτ.deriv
  rw [h2.deriv_eq]
  exact h'.deriv

/-- Along the line `τ ↦ w + τ • v` through a point where `Φ` is `C²`, the map `τ ↦ Φ (w + τ • v)`
has derivative `DΦ (w + τ • v) v` near `t`, and that derivative has derivative
`D²Φ (w + t • v) v v` at `t`. -/
private theorem hasDerivAt_line {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : W → G}
    {w v : W} {t : ℝ} (hΦ : ContDiffAt ℝ 2 Φ (w + t • v)) :
    (∀ᶠ τ in 𝓝 t, HasDerivAt (fun τ ↦ Φ (w + τ • v)) (fderiv ℝ Φ (w + τ • v) v) τ) ∧
      HasDerivAt (fun τ ↦ fderiv ℝ Φ (w + τ • v) v) (fderiv ℝ (fderiv ℝ Φ) (w + t • v) v v) t := by
  have hl (τ : ℝ) : HasDerivAt (fun τ : ℝ ↦ w + τ • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add w
  constructor
  · filter_upwards [(hl t).continuousAt.tendsto.eventually (hΦ.eventually (by simp))] with τ hτ
    exact HasFDerivAt.comp_hasDerivAt_of_eq τ (hτ.differentiableAt (by norm_num)).hasFDerivAt
      (hl τ) rfl
  · have h1 : HasDerivAt (fun τ ↦ fderiv ℝ Φ (w + τ • v)) (fderiv ℝ (fderiv ℝ Φ) (w + t • v) v)
        t := HasFDerivAt.comp_hasDerivAt_of_eq t (hΦ.hasFDerivAt_fderiv le_rfl) (hl t) rfl
    simpa using h1.clm_apply (hasDerivAt_const t v)

end Directional

/-! ### Sufficiency of the weak Ma–Trudinger–Wang condition -/

section Sufficiency

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {c : E × F → ℝ} {U : Set E}
  {V : Set F} {S : Set (E × F)}

omit [CompleteSpace E] [CompleteSpace F] in
/-- On an open set where the cost is `C^n`, its partial derivative in the source variable is
`C^m` for `m + 1 ≤ n`. -/
private theorem contDiffAt_fderiv_slice_left {S : Set (E × F)} (hS : IsOpen S)
    {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) (hc : ContDiffOn ℝ n c S) {z : E × F} (hz : z ∈ S) :
    ContDiffAt ℝ m (fun w : E × F ↦ fderiv ℝ (fun x' ↦ c (x', w.2)) w.1) z := by
  refine (((hc.contDiffAt (hS.mem_nhds hz)).fderiv_right hmn).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E F))).congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds hz] with w hw
  exact fderiv_slice_left ((hc.contDiffAt (hS.mem_nhds hw)).differentiableAt
    (ne_bot_of_le_ne_bot one_ne_zero (le_add_self.trans hmn)))

/-- The joint `c`-exponential of a `C⁴` twisted nondegenerate cost on an open product `U × V` is
`C³` near the momentum of a point of `V`, where it inverts the momentum map. -/
private theorem contDiffAt_cExp_of_contDiffOn (hU : IsOpen U) (hV : IsOpen V)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    {x : E} {y : F} (hx : x ∈ U) (hy : y ∈ V) :
    ContDiffAt ℝ 3 (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
      (x, -fderiv ℝ (fun x' ↦ c (x', y)) x) ∧
    ∀ᶠ w in 𝓝 (x, -fderiv ℝ (fun x' ↦ c (x', y)) x), cExp c V w.1 w.2 ∈ V ∧
      -fderiv ℝ (fun x' ↦ c (x', cExp c V w.1 w.2)) w.1 = w.2 := by
  have hc' : ContDiffAt ℝ (3 + 1) c (x, y) :=
    (hc.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, hy⟩)).of_le (by norm_num)
  have htw' : ∀ᶠ x' in 𝓝 x, InjOn (fun y ↦ fderiv ℝ (fun x'' ↦ c (x'', y)) x') V :=
    eventually_of_mem (hU.mem_nhds hx) htw
  exact ⟨contDiffAt_cExp (by norm_num) hc' (hnd x hx y hy) htw' (hV.mem_nhds hy),
    eventually_cExp_mem_and_neg_fderiv_cExp (hc'.of_le (by norm_num)) (hnd x hx y hy) htw'
      (hV.mem_nhds hy)⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- **The Ma–Trudinger–Wang tensor as a fourth directional derivative.** Let the curve
`Z r = cExp c V x (p + r • η)`, `p` the momentum of `y` at `x`, start at `y`, stay in the open set
`S` where the cost is `C⁴`, and have velocity `Z' 0` and acceleration `z₂` at `0`. Then the tensor
is minus the second derivative at `r = 0` of `D²ₓ c (x, Z r) (ξ, ξ)`. -/
private theorem mtwTensor_eq_dd (hS : IsOpen S) (hc : ContDiffOn ℝ 4 c S) {x : E} {y : F}
    {ξ : E} {η : StrongDual ℝ E} {Z' : ℝ → F} {z₂ : F}
    (hZ : ∀ᶠ r in 𝓝 0, (x, cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + r • η)) ∈ S ∧
      HasDerivAt (fun r ↦ cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + r • η)) (Z' r) r)
    (hZ' : HasDerivAt Z' z₂ 0) (hZ0 : cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x) = y) :
    mtwTensor c V x y ξ η = -(dd (0, Z' 0) (dd (0, Z' 0) (dd (ξ, 0) (dd (ξ, 0) c))) (x, y) +
      dd (0, z₂) (dd (ξ, 0) (dd (ξ, 0) c)) (x, y)) := by
  set Z : ℝ → F := fun r ↦ cExp c V x (-fderiv ℝ (fun x' ↦ c (x', y)) x + r • η)
  have hΦ : ContDiffOn ℝ 2 (dd (ξ, 0) (dd (ξ, 0) c)) S :=
    contDiffOn_dd hS (contDiffOn_dd hS hc (m := 3) (by norm_num) _) (by norm_num) _
  have hg : (fun r ↦ deriv (deriv fun t : ℝ ↦ c (x + t • ξ, Z r)) 0) =ᶠ[𝓝 0]
      fun r ↦ dd (ξ, 0) (dd (ξ, 0) c) (x, Z r) := by
    filter_upwards [hZ] with r hr
    have hcz := hc.contDiffAt (hS.mem_nhds hr.1)
    simp only [dd]
    rw [fderiv_clm_apply_const_apply (hcz.hasFDerivAt_fderiv (by norm_num)).differentiableAt]
    obtain ⟨hl1, hl2⟩ := hasDerivAt_line (Φ := c) (w := (x, Z r)) (v := ((ξ, 0) : E × F))
      (t := 0) (by simpa using hcz.of_le (by norm_num))
    simpa using deriv_deriv_eq_of_hasDerivAt hl1 hl2
  obtain ⟨h1, h2⟩ := hasDerivAt_comp_curve hS hΦ (g := fun r ↦ (x, Z r))
    (g' := fun r ↦ ((0 : E), Z' r)) (g'' := ((0 : E), z₂))
    (hZ.mono fun r hr ↦ ⟨hr.1, (hasDerivAt_const r x).prodMk hr.2⟩)
    ((hasDerivAt_const (0 : ℝ) (0 : E)).prodMk hZ')
  rw [mtwTensor_def, hg.deriv.deriv_eq, deriv_deriv_eq_of_hasDerivAt h1 h2]
  simp [Z, hZ0]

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
/-- The swapped cost `(y, x) ↦ c (x, y)` is `C⁴` on `V × U`. -/
private theorem LoeperHyp.contDiffOn_swap (H : LoeperHyp c U V) :
    ContDiffOn ℝ 4 (fun z : F × E ↦ c z.swap) (V ×ˢ U) :=
  H.contDiffOn.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hz ↦ ⟨hz.2, hz.1⟩

/-- **The velocity identity.** At `x ∈ U` and `y ∈ V`, the derivative of the joint
`c`-exponential at `(x, -Dₓ c (x, y))` in the momentum direction `-D²ₓᵧ c (x, y) vy` is `vy`: the
`c`-exponential inverts the momentum map. -/
private theorem LoeperHyp.fderiv_cExp_apply (H : LoeperHyp c U V) {x : E} {y : F} (hx : x ∈ U)
    (hy : y ∈ V) (vy : F) :
    fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
      (x, -fderiv ℝ (fun x' ↦ c (x', y)) x)
      (0, -(fderiv ℝ (fderiv ℝ c) (x, y) (0, vy)).comp (.inl ℝ E F)) = vy := by
  have hS := H.isOpen_left.prod H.isOpen_right
  have hcz := H.contDiffOn.contDiffAt (hS.mem_nhds (show (x, y) ∈ U ×ˢ V from ⟨hx, hy⟩))
  set k : F → E × StrongDual ℝ E := fun y' ↦ (x, -(fderiv ℝ c (x, y')).comp (.inl ℝ E F))
  have hk : HasFDerivAt k (((0 : F →L[ℝ] E)).prod
      (-((ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip (.inl ℝ E F)).comp
        ((fderiv ℝ (fderiv ℝ c) (x, y)).comp (.inr ℝ E F)))) y := by
    refine (hasFDerivAt_const x y).prodMk (HasFDerivAt.neg ?_)
    exact (((hcz.hasFDerivAt_fderiv (by norm_num)).comp y
      (hasFDerivAt_prodMk_right x y)).clm_comp (hasFDerivAt_const _ y)).congr_fderiv (by ext; simp)
  have hky : k y = (x, -fderiv ℝ (fun x' ↦ c (x', y)) x) := by
    simp [k, fderiv_slice_left (hcz.differentiableAt (by norm_num))]
  have hT := (contDiffAt_cExp_of_contDiffOn H.isOpen_left H.isOpen_right H.contDiffOn H.injOn
    H.isInvertible hx hy).1.differentiableAt (by norm_num)
  rw [← hky] at hT
  have hid : (fun y' ↦ cExp c V (k y').1 (k y').2) =ᶠ[𝓝 y] id := by
    filter_upwards [H.isOpen_right.mem_nhds hy] with y' hy'
    have := fderiv_slice_left ((H.contDiffOn.contDiffAt
      (hS.mem_nhds (show (x, y') ∈ U ×ˢ V from ⟨hx, hy'⟩))).differentiableAt (by norm_num))
    simp only [k, id]
    rw [← this]
    exact cExp_neg_fderiv (H.injOn x hx) hy'
  have h := ((hT.hasFDerivAt.comp y hk).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id y)
  have := congrArg (· vy) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at this
  rw [← hky]
  simpa using this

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
  have hS := H.isOpen_left.prod H.isOpen_right
  obtain ⟨hT, hTev⟩ := contDiffAt_cExp_of_contDiffOn H.isOpen_left H.isOpen_right H.contDiffOn
    H.injOn H.isInvertible hx hy
  set p := -fderiv ℝ (fun x' ↦ c (x', y)) x
  set T := fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2
  have hT0 : ContDiffAt ℝ 2 T ((x, p) + (0 : ℝ) • ((0 : E), η)) := by
    rw [zero_smul, add_zero]; exact hT.of_le (by norm_num)
  obtain ⟨hj1, hj2⟩ := hasDerivAt_line hT0
  set Z' : ℝ → F := fun r ↦ fderiv ℝ T ((x, p) + r • ((0 : E), η)) (0, η)
  have hZ'0 : Z' 0 = vy := by simpa [Z', ← hη] using H.fderiv_cExp_apply hx hy vy
  have hj2' : HasDerivAt Z' ay 0 := by simpa [hay] using hj2
  have hZ0 : cExp c V x p = y := cExp_neg_fderiv (H.injOn x hx) hy
  have hlt : Tendsto (fun r : ℝ ↦ (x, p + r • η)) (𝓝 0) (𝓝 (x, p)) := by
    simpa using ((continuous_const.prodMk (continuous_const.add
      (continuous_id.smul continuous_const))) : Continuous fun r : ℝ ↦ (x, p + r • η)).tendsto 0
  have hZ : ∀ᶠ r in 𝓝 (0 : ℝ), ((x, cExp c V x (p + r • η)) ∈ U ×ˢ V ∧
      HasDerivAt (fun r ↦ cExp c V x (p + r • η)) (Z' r) r) ∧
      -fderiv ℝ (fun x' ↦ c (x', cExp c V x (p + r • η))) x = p + r • η := by
    filter_upwards [hlt.eventually hTev, hj1] with r hr hr'
    exact ⟨⟨⟨hx, hr.1⟩, by simpa [T, Z'] using hr'⟩, hr.2⟩
  refine ⟨fun u ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have := (affine_jet hS (contDiffOn_dd hS H.contDiffOn (m := 2) (by norm_num) (u, 0))
      (g := fun r ↦ (x, cExp c V x (p + r • η))) (g' := fun r ↦ ((0 : E), Z' r))
      (g'' := ((0 : E), ay)) (α := -p u) (β := -η u)
      (hZ.mono fun r hr ↦ ⟨hr.1.1, (hasDerivAt_const r x).prodMk hr.1.2⟩)
      ((hasDerivAt_const (0 : ℝ) (0 : E)).prodMk hj2') ?_).2
    · simpa [hZ'0, hZ0] using this
    · filter_upwards [hZ] with r hr
      have e := congrArg (· u) ((fderiv_slice_left ((H.contDiffOn.contDiffAt
        (hS.mem_nhds hr.1.1)).differentiableAt (by norm_num))).symm.trans
        (neg_eq_iff_eq_neg.1 hr.2))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, neg_apply,
        add_apply, smul_apply, smul_eq_mul] at e
      simp only [dd, e]
      ring
  · have h0 := hA3.mtwTensor_nonneg hx (by rwa [H.isOpen_right.interior_eq]) hξ
    rw [mtwTensor_eq_dd hS H.contDiffOn (hZ.mono fun r hr ↦ hr.1) hj2' hZ0, hZ'0] at h0
    linarith

omit [CompleteSpace E] [CompleteSpace F] in
/-- **The Kim–McCann estimate at a point.** At `z ∈ S`, let `(vx, ax)` be the velocity and
acceleration of a `c*`-segment, `(vy, ay)` those of a `c`-segment from `z.1`, and `wy` any target
acceleration. If the second derivatives of `D c (·) (0, v)` and `D c (·) (u, 0)` along these
segments vanish, and the Ma–Trudinger–Wang form is nonpositive on the kernel of the momentum
velocity `η`, then the fourth-order expression `F''` of the Kim–McCann computation is bounded by
`|η vx|` times a constant controlled by the third and fourth derivatives of the cost. -/
private theorem jet_bound (hS : IsOpen S) (hc : ContDiffOn ℝ 4 c S) {z : E × F} (hz : z ∈ S)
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
  have h3 : ContDiffOn ℝ 3 c S := hc.of_le (by norm_num)
  -- The acceleration term moves across the `c*`- and `c`-segment identities.
  have hb : dd (ax, 0) (dd (0, vy) (dd (0, vy) c)) z =
      dd (vx, 0) (dd (vx, 0) (dd (0, ay) c)) z := by
    rw [← dd_dd_dd_comm hS h3 hz]
    linarith [hsg ax, hcs ay, dd_comm hS (hc.of_le (by norm_num)) hz (0, ay) (ax, 0)]
  -- The fourth-order form as a continuous bilinear form on source directions.
  have hΨ : ContDiffOn ℝ 2 (dd (0, vy) (dd (0, vy) c)) S :=
    contDiffOn_dd hS (contDiffOn_dd hS hc (m := 3) (by norm_num) _) (by norm_num) _
  set Abil : E →L[ℝ] E →L[ℝ] ℝ :=
    (fderiv ℝ (fderiv ℝ (dd (0, vy) (dd (0, vy) c))) z).bilinearComp (.inl ℝ E F) (.inl ℝ E F) +
      (fderiv ℝ (fderiv ℝ (dd (0, ay) c)) z).bilinearComp (.inl ℝ E F) (.inl ℝ E F)
  have happ (ξ ξ' : E) : Abil ξ ξ' = dd (ξ, 0) (dd (ξ', 0) (dd (0, vy) (dd (0, vy) c))) z +
      dd (ξ, 0) (dd (ξ', 0) (dd (0, ay) c)) z := by
    simp only [Abil, dd, add_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.inl_apply]
    rw [fderiv_clm_apply_const_apply ((hΨ.contDiffAt (hS.mem_nhds hz)).hasFDerivAt_fderiv
        le_rfl).differentiableAt,
      fderiv_clm_apply_const_apply (((contDiffOn_dd hS h3 (by norm_num) _).contDiffAt
        (hS.mem_nhds hz)).hasFDerivAt_fderiv le_rfl).differentiableAt]
  have hker (ξ : E) (hξ : η ξ = 0) : Abil ξ ξ ≤ 0 := by
    rw [happ, dd_pair_comm hS hc hz, dd_dd_dd_comm hS h3 hz]
    exact hA ξ hξ
  have hN : ‖Abil‖ ≤
      (‖iteratedFDeriv ℝ 4 c z‖ * A ^ 2 + ‖iteratedFDeriv ℝ 3 c z‖ * B) * ‖η‖ ^ 2 := by
    refine (ContinuousLinearMap.opNorm_le_bound₂ _ (C := ‖iteratedFDeriv ℝ 4 c z‖ * ‖vy‖ ^ 2 +
      ‖iteratedFDeriv ℝ 3 c z‖ * ‖ay‖) (by positivity) fun ξ ξ' ↦ ?_).trans ?_
    · rw [happ, Real.norm_eq_abs]
      have h4 := abs_dd_dd_dd_dd_le hS hc hz (ξ, 0) (ξ', 0) (0, vy) (0, vy)
      have h3' := abs_dd_dd_dd_le hS h3 hz (ξ, 0) (ξ', 0) (0, ay)
      simp only [Prod.norm_mk, norm_zero, norm_nonneg, max_eq_left, max_eq_right] at h4 h3'
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add h4 h3'
        _ = _ := by ring
    · have := pow_le_pow_left₀ (norm_nonneg vy) hvy 2
      rw [mul_pow] at this
      nlinarith [norm_nonneg (iteratedFDeriv ℝ 4 c z), norm_nonneg (iteratedFDeriv ℝ 3 c z),
        mul_le_mul_of_nonneg_left this (norm_nonneg (iteratedFDeriv ℝ 4 c z)),
        mul_le_mul_of_nonneg_left hay (norm_nonneg (iteratedFDeriv ℝ 3 c z))]
  have key := apply_self_le_of_ker Abil η hker hN vx
  rw [happ] at key
  linarith [hb, hcs wy]

/-- **Smoothness along a `c`-segment.** If the momenta `p₀ + τ • Δp`, `τ ∈ [0, 1]`, at `x ∈ U` are
momenta of points of `V`, then near each `τ ∈ [0, 1]` the points `cExp c V x (p₀ + τ' • Δp)` lie in
`V` with these momenta, the joint `c`-exponential is `C³` at `(x, p₀ + τ • Δp)`, and the
`c`-segment has the velocity and acceleration given by its first two derivatives. -/
private theorem cExp_segment_data (hU : IsOpen U) (hV : IsOpen V)
    (hc : ContDiffOn ℝ 4 c (U ×ˢ V))
    (htw : ∀ x ∈ U, InjOn (fun y ↦ fderiv ℝ (fun x' ↦ c (x', y)) x) V)
    (hnd : ∀ x ∈ U, ∀ y ∈ V,
      (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ c (x', y')) x) y).IsInvertible)
    {x : E} (hx : x ∈ U) {p₀ Δp : StrongDual ℝ E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p₀ + τ • Δp ∈ (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x) '' V)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 3 (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x, p₀ + τ • Δp) ∧
    (∀ᶠ τ' in 𝓝 τ, (cExp c V x (p₀ + τ' • Δp) ∈ V ∧
      -fderiv ℝ (fun x' ↦ c (x', cExp c V x (p₀ + τ' • Δp))) x = p₀ + τ' • Δp) ∧
      HasDerivAt (fun τ ↦ cExp c V x (p₀ + τ • Δp))
        (fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x, p₀ + τ' • Δp)
          (0, Δp)) τ') ∧
    HasDerivAt (fun τ ↦ fderiv ℝ (fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2)
        (x, p₀ + τ • Δp) (0, Δp))
      (fderiv ℝ (fderiv ℝ fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2) (x, p₀ + τ • Δp)
        (0, Δp) (0, Δp)) τ := by
  obtain ⟨y, hy, hmom⟩ := hseg τ hτ
  obtain ⟨hT, hTev⟩ := contDiffAt_cExp_of_contDiffOn hU hV hc htw hnd hx hy
  have hpt (τ' : ℝ) : (x, p₀) + τ' • ((0 : E), Δp) = (x, p₀ + τ' • Δp) := by simp
  have hmom' : -fderiv ℝ (fun x' ↦ c (x', y)) x = p₀ + τ • Δp := hmom
  rw [hmom'] at hT hTev
  obtain ⟨hj1, hj2⟩ := hasDerivAt_line (w := (x, p₀)) (v := ((0 : E), Δp)) (t := τ)
    (by rw [hpt]; exact hT.of_le (by norm_num))
  simp only [hpt] at hj1 hj2
  refine ⟨hT, ?_, hj2⟩
  have hl : Continuous fun τ' : ℝ ↦ (x, p₀ + τ' • Δp) := by fun_prop
  filter_upwards [hl.continuousAt.tendsto.eventually hTev, hj1] with τ' h1 h2
  exact ⟨h1, h2⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- The constant of the Kim–McCann estimate at a point `x'` of a `c*`-segment through `y`, for the
target velocity `vy` and the source velocity `vx`: it involves the third and fourth derivatives of
the cost at `(x', y)`, the first two derivatives of the joint `c`-exponential at the momentum of `y`
at `x'`, and the momentum velocity `D²ₓᵧ c (x', y) vy`. -/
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
  have hS := H.isOpen_left.prod H.isOpen_right
  have hz : (x', y) ∈ U ×ˢ V := ⟨hx', hy⟩
  set η : StrongDual ℝ E := -(fderiv ℝ (fderiv ℝ c) (x', y) (0, vy)).comp (.inl ℝ E F) with hη
  set T := fun w : E × StrongDual ℝ E ↦ cExp c V w.1 w.2
  set w := (x', -fderiv ℝ (fun x'' ↦ c (x'', y)) x')
  obtain ⟨hsg, hA⟩ := H.mtw_point hA3 hx' hy vy hη (ay := fderiv ℝ (fderiv ℝ T) w (0, η) (0, η)) rfl
  have hvy : ‖vy‖ ≤ ‖fderiv ℝ T w‖ * ‖η‖ :=
    calc ‖vy‖ = ‖fderiv ℝ T w (0, η)‖ := by rw [H.fderiv_cExp_apply hx' hy vy]
      _ ≤ ‖fderiv ℝ T w‖ * ‖((0 : E), η)‖ := (fderiv ℝ T w).le_opNorm _
      _ = _ := by simp
  -- The acceleration is the image under the `c`-exponential of a third derivative of the cost.
  set ay := fderiv ℝ (fderiv ℝ T) w (0, η) (0, η)
  set ζ : StrongDual ℝ E := -(fderiv ℝ (fderiv ℝ c) (x', y) (0, ay)).comp (.inl ℝ E F)
  have hζ : ‖ζ‖ ≤ ‖iteratedFDeriv ℝ 3 c (x', y)‖ * ‖vy‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have h1 := abs_dd_dd_dd_le hS (H.contDiffOn.of_le (by norm_num)) hz (0, vy) (0, vy) (u, 0)
    simp only [Prod.norm_mk, norm_zero, norm_nonneg, max_eq_left, max_eq_right] at h1
    have h2 : ζ u = dd (0, vy) (dd (0, vy) (dd (u, 0) c)) (x', y) := by
      have := hsg u
      simp only [ζ, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      simp only [dd] at this ⊢
      rw [← fderiv_clm_apply_const_apply ((H.contDiffOn.contDiffAt
        (hS.mem_nhds hz)).hasFDerivAt_fderiv (by norm_num)).differentiableAt]
      linarith
    rw [h2, Real.norm_eq_abs]
    exact h1.trans_eq (by ring)
  have hay : ‖ay‖ ≤ ‖fderiv ℝ T w‖ ^ 3 * ‖iteratedFDeriv ℝ 3 c (x', y)‖ * ‖η‖ ^ 2 :=
    calc ‖ay‖ = ‖fderiv ℝ T w (0, ζ)‖ := by rw [H.fderiv_cExp_apply hx' hy ay]
      _ ≤ ‖fderiv ℝ T w‖ * ‖ζ‖ := ((fderiv ℝ T w).le_opNorm _).trans_eq (by simp)
      _ ≤ ‖fderiv ℝ T w‖ * (‖iteratedFDeriv ℝ 3 c (x', y)‖ * (‖fderiv ℝ T w‖ * ‖η‖) ^ 2) := by
        gcongr
        exact hζ.trans (by gcongr)
      _ = _ := by ring
  have key := jet_bound hS H.contDiffOn hz (fun v ↦ (hcs v).2) hsg hA hvy hay (wy := wy)
  have hηvx : η vx = Δq vy := by
    have h1 := (hcs vy).1
    rw [dd_comm hS (H.contDiffOn.of_le (by norm_num)) hz] at h1
    simp only [dd] at h1
    rw [fderiv_clm_apply_const_apply ((H.contDiffOn.contDiffAt (hS.mem_nhds hz)).hasFDerivAt_fderiv
      (by norm_num)).differentiableAt] at h1
    simp [hη, h1]
  rw [hηvx, hη, norm_neg] at key
  simpa only [kmBound] using key

omit [CompleteSpace E] [CompleteSpace F] in
/-- The joint `c`-exponential `(x, p) ↦ cExp c V x p`. -/
private abbrev jexp (c : E × F → ℝ) (V : Set F) (w : E × StrongDual ℝ E) : F :=
  cExp c V w.1 w.2

/-- **The `c*`-segment.** For `y ∈ V` and `x₀, x ∈ U`, let `q₀` and `q₀ + Δq` be the momenta
`-D_y c (x₀, y)` and `-D_y c (x, y)`. The `c*`-segment `X σ = cExp c* U y (q₀ + σ • Δq)` of the
swapped cost `c*` goes from `x₀` to `x` inside `U`, with velocity `vx σ` and acceleration `ax σ`
given by the joint `c*`-exponential, and `D c (·, y) (0, w)` is affine along it with slope
`-Δq w`. -/
private theorem LoeperHyp.cStar_data (H : LoeperHyp c U V) {x₀ x : E} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {y : F} (hy : y ∈ V) {q₀ Δq : StrongDual ℝ F} (hq₀ : q₀ = -fderiv ℝ (fun y' ↦ c (x₀, y')) y)
    (hΔq : Δq = -fderiv ℝ (fun y' ↦ c (x, y')) y - q₀) {X vx ax : ℝ → E}
    (hX : X = fun σ ↦ cExp (fun z ↦ c z.swap) U y (q₀ + σ • Δq))
    (hvx : vx = fun σ ↦ fderiv ℝ (jexp (fun z ↦ c z.swap) U) (y, q₀ + σ • Δq) (0, Δq))
    (hax : ax = fun σ ↦ fderiv ℝ (fderiv ℝ (jexp (fun z ↦ c z.swap) U))
      (y, q₀ + σ • Δq) (0, Δq) (0, Δq)) :
    X 0 = x₀ ∧ X 1 = x ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 (jexp (fun z ↦ c z.swap) U) (y, q₀ + σ • Δq)) ∧
    ∀ σ ∈ Icc (0 : ℝ) 1, X σ ∈ U ∧
      (∀ᶠ σ' in 𝓝 σ, (X σ', y) ∈ U ×ˢ V ∧ HasDerivAt X (vx σ') σ') ∧ HasDerivAt vx (ax σ) σ ∧
      ∀ w : F, dd (vx σ, 0) (dd (0, w) c) (X σ, y) = -Δq w ∧
        dd (vx σ, 0) (dd (vx σ, 0) (dd (0, w) c)) (X σ, y) + dd (ax σ, 0) (dd (0, w) c) (X σ, y) =
          0 := by
  subst hX hvx hax
  have hS := H.isOpen_left.prod H.isOpen_right
  have hseg (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : q₀ + σ • Δq ∈
      (fun x' ↦ -fderiv ℝ (fun y' ↦ (fun z : F × E ↦ c z.swap) (y', x')) y) '' U := by
    rw [hΔq, hq₀]
    exact (H.isCConvexSet_swap.convex hy).add_smul_sub_mem ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ hσ
  have hend (x' : E) (hx' : x' ∈ U) : cExp (fun z ↦ c z.swap) U y
      (-fderiv ℝ (fun y' ↦ c (x', y')) y) = x' := cExp_neg_fderiv (H.injOn_swap y hy) hx'
  have hdata (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := cExp_segment_data H.isOpen_right H.isOpen_left
    H.contDiffOn_swap H.injOn_swap (fun y hy x hx ↦ H.isInvertible_swap x hx y hy) hy hseg hσ
  refine ⟨by simpa [hq₀] using hend x₀ hx₀, by simpa [hΔq] using hend x hx,
    fun σ hσ ↦ (hdata σ hσ).1, fun σ hσ ↦ ?_⟩
  obtain ⟨-, hev, hj2⟩ := hdata σ hσ
  refine ⟨hev.self_of_nhds.1.1, hev.mono fun σ' h ↦ ⟨⟨h.1.1, hy⟩, h.2⟩, hj2, fun w ↦
    affine_jet hS (contDiffOn_dd hS H.contDiffOn (m := 2) (by norm_num) (0, w)) (α := -q₀ w)
    (β := -Δq w) (hev.mono fun σ' h ↦ ⟨⟨h.1.1, hy⟩, h.2.prodMk (hasDerivAt_const σ' y)⟩)
    (hj2.prodMk (hasDerivAt_const σ (0 : F))) ?_⟩
  filter_upwards [hev] with σ' h
  have e := congrArg (· w) ((fderiv_slice_right ((H.contDiffOn.contDiffAt (hS.mem_nhds
    (show (_, y) ∈ U ×ˢ V from ⟨h.1.1, hy⟩))).differentiableAt (by norm_num))).symm.trans
    (neg_eq_iff_eq_neg.1 h.1.2))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, neg_apply,
    add_apply, smul_apply, smul_eq_mul] at e
  simp only [dd, e]
  ring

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
      (fderiv ℝ (jexp (fun z ↦ c z.swap) U) (y, q₀ + σ • Δq) (0, Δq)) ≤ K) :
    dd (0, vy) (dd (0, vy) c) (x, y) + dd (0, wy) c (x, y) -
        (dd (0, vy) (dd (0, vy) c) (x₀, y) + dd (0, wy) c (x₀, y)) ≤
      K * |dd (0, vy) c (x, y) - dd (0, vy) c (x₀, y)| := by
  have hS := H.isOpen_left.prod H.isOpen_right
  obtain ⟨hX0, hX1, -, hXσ⟩ := H.cStar_data hx₀ hx hy hq₀ hΔq rfl rfl rfl
  set X := fun σ : ℝ ↦ cExp (fun z ↦ c z.swap) U y (q₀ + σ • Δq)
  set vx := fun σ : ℝ ↦ fderiv ℝ (jexp (fun z ↦ c z.swap) U) (y, q₀ + σ • Δq) (0, Δq)
  set ax := fun σ : ℝ ↦ fderiv ℝ (fderiv ℝ (jexp (fun z ↦ c z.swap) U)) (y, q₀ + σ • Δq)
    (0, Δq) (0, Δq)
  have hΨ : ContDiffOn ℝ 2 (dd (0, vy) (dd (0, vy) c)) (U ×ˢ V) :=
    contDiffOn_dd hS (contDiffOn_dd hS H.contDiffOn (m := 3) (by norm_num) _) (by norm_num) _
  have hχ : ContDiffOn ℝ 2 (dd (0, wy) c) (U ×ˢ V) :=
    contDiffOn_dd hS H.contDiffOn (by norm_num) _
  have hjet (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := fun {h : E × F → ℝ}
      (hh : ContDiffOn ℝ 2 h (U ×ˢ V)) ↦ hasDerivAt_comp_curve hS hh (g := fun σ ↦ (X σ, y))
    (g' := fun σ ↦ (vx σ, (0 : F))) (g'' := (ax σ, (0 : F)))
    ((hXσ σ hσ).2.1.mono fun σ' h ↦ ⟨h.1, h.2.prodMk (hasDerivAt_const σ' y)⟩)
    ((hXσ σ hσ).2.2.1.prodMk (hasDerivAt_const σ (0 : F)))
  have hΔqvy : Δq vy = -(dd (0, vy) c (x, y) - dd (0, vy) c (x₀, y)) := by
    have e (x' : E) (hx' : x' ∈ U) :
        dd (0, vy) c (x', y) = fderiv ℝ (fun y' ↦ c (x', y')) y vy := by
      simp [dd, fderiv_slice_right ((H.contDiffOn.contDiffAt (hS.mem_nhds
        (show (x', y) ∈ U ×ˢ V from ⟨hx', hy⟩))).differentiableAt (by norm_num))]
    rw [e x hx, e x₀ hx₀, hΔq, hq₀]
    simp only [sub_apply, neg_apply]
    ring
  have hG'0 : dd (vx 0, 0) (dd (0, vy) (dd (0, vy) c)) (X 0, y) +
      dd (vx 0, 0) (dd (0, wy) c) (X 0, y) = 0 := by
    have h0 : X 0 = x₀ := hX0
    rw [h0, ← dd_dd_dd_comm hS (H.contDiffOn.of_le (by norm_num)) ⟨hx₀, hy⟩,
      dd_comm hS (H.contDiffOn.of_le (by norm_num)) ⟨hx₀, hy⟩ (vx 0, 0) (0, wy)]
    exact hseg (vx 0)
  have key := sub_le_of_hasDerivAt_le (mul_nonneg hK0 (abs_nonneg (Δq vy)))
    (G := fun σ ↦ dd (0, vy) (dd (0, vy) c) (X σ, y) + dd (0, wy) c (X σ, y))
    (fun σ hσ ↦ ((hjet σ hσ hΨ).1.self_of_nhds.add (hjet σ hσ hχ).1.self_of_nhds))
    (fun σ hσ ↦ ((hjet σ hσ hΨ).2.add (hjet σ hσ hχ).2)) hG'0 fun σ hσ ↦
    (H.le_kmBound hA3 (hXσ σ hσ).1 hy (hXσ σ hσ).2.2.2).trans
      (mul_le_mul_of_nonneg_right (hK σ hσ) (abs_nonneg _))
  have h0 : X 0 = x₀ := hX0
  have h1 : X 1 = x := hX1
  simp only [h0, h1, hΔqvy, abs_neg] at key
  linarith

/-- The Kim–McCann constant depends continuously on its data near points of `U × V`. -/
private theorem LoeperHyp.continuousAt_kmBound (H : LoeperHyp c U V) {P : Type*}
    [TopologicalSpace P] {X vX : P → E} {Y vY : P → F} {p₀ : P} (hX : ContinuousAt X p₀)
    (hY : ContinuousAt Y p₀) (hvY : ContinuousAt vY p₀) (hvX : ContinuousAt vX p₀)
    (hX₀ : X p₀ ∈ U) (hY₀ : Y p₀ ∈ V) :
    ContinuousAt (fun p ↦ kmBound c V (X p) (Y p) (vY p) (vX p)) p₀ := by
  have hS := H.isOpen_left.prod H.isOpen_right
  have hz : ContinuousAt (fun p ↦ (X p, Y p)) p₀ := hX.prodMk hY
  have hmem : (X p₀, Y p₀) ∈ U ×ˢ V := ⟨hX₀, hY₀⟩
  have hcz := H.contDiffOn.contDiffAt (hS.mem_nhds hmem)
  have h4 := (hcz.continuousAt_iteratedFDeriv (k := 4) le_rfl).comp
    (f := fun p ↦ (X p, Y p)) hz
  have h3 := (hcz.continuousAt_iteratedFDeriv (k := 3) (by norm_num)).comp
    (f := fun p ↦ (X p, Y p)) hz
  have h2 : ContinuousAt (fun p ↦ (fderiv ℝ (fderiv ℝ c) (X p, Y p) (0, vY p)).comp
      (.inl ℝ E F)) p₀ :=
    (((hcz.continuousAt_fderiv_fderiv (by norm_num)).comp (f := fun p ↦ (X p, Y p)) hz).clm_apply
      (continuousAt_const.prodMk hvY)).clm_comp continuousAt_const
  have hm : ContinuousAt (fun p ↦ (X p, -fderiv ℝ (fun x'' ↦ c (x'', Y p)) (X p))) p₀ :=
    hX.prodMk ((contDiffAt_fderiv_slice_left hS (m := 3) (by norm_num) H.contDiffOn
      hmem).continuousAt.comp (f := fun p ↦ (X p, Y p)) hz).neg
  have hT := (contDiffAt_cExp_of_contDiffOn H.isOpen_left H.isOpen_right H.contDiffOn H.injOn
    H.isInvertible hX₀ hY₀).1
  have hT1 := (hT.continuousAt_fderiv (by norm_num)).comp
    (f := fun p ↦ (X p, -fderiv ℝ (fun x'' ↦ c (x'', Y p)) (X p))) hm
  exact ((continuousAt_const.mul ((h4.norm.mul (hT1.norm.pow 2)).add
    (h3.norm.mul ((hT1.norm.pow 3).mul h3.norm)))).mul h2.norm).mul hvX.norm

/-- **Uniform Kim–McCann constants.** Let `Y` be a continuous curve in `V` on `[0, 1]`, with
continuous velocity `vY`, and let `x₀, x ∈ U`. The Kim–McCann constants along the `c*`-segments
from `x₀` to `x` seen from the points `Y τ` are bounded on `[0, 1] × [0, 1]`. -/
private theorem LoeperHyp.exists_kmBound_le (H : LoeperHyp c U V) {x₀ x : E} (hx₀ : x₀ ∈ U)
    (hx : x ∈ U) {Y vY : ℝ → F}
    (hY : ∀ τ ∈ Icc (0 : ℝ) 1, Y τ ∈ V ∧ ContinuousAt Y τ ∧ ContinuousAt vY τ)
    {q₀ Δq : ℝ → StrongDual ℝ F} (hq₀ : ∀ τ, q₀ τ = -fderiv ℝ (fun y' ↦ c (x₀, y')) (Y τ))
    (hΔq : ∀ τ, Δq τ = -fderiv ℝ (fun y' ↦ c (x, y')) (Y τ) - q₀ τ) :
    ∃ K, 0 ≤ K ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1,
      kmBound c V (cExp (fun z ↦ c z.swap) U (Y τ) (q₀ τ + σ • Δq τ)) (Y τ) (vY τ)
        (fderiv ℝ (jexp (fun z ↦ c z.swap) U) (Y τ, q₀ τ + σ • Δq τ) (0, Δq τ)) ≤ K := by
  have hS := H.isOpen_left.prod H.isOpen_right
  -- The momenta `q₀`, `q₀ + Δq` depend continuously on `τ`.
  have hmom (x' : E) (hx' : x' ∈ U) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun τ ↦ fderiv ℝ (fun y' ↦ c (x', y')) (Y τ)) τ :=
    ((((H.contDiffOn.contDiffAt (hS.mem_nhds
      (show (x', Y τ) ∈ U ×ˢ V from ⟨hx', (hY τ hτ).1⟩))).comp (Y τ)
      (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right (m := 3)
      (by norm_num)).continuousAt.comp (f := Y) (hY τ hτ).2.1)
  have hcont (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : ContinuousAt (fun p : ℝ × ℝ ↦
      kmBound c V (cExp (fun z ↦ c z.swap) U (Y p.1) (q₀ p.1 + p.2 • Δq p.1)) (Y p.1) (vY p.1)
        (fderiv ℝ (jexp (fun z ↦ c z.swap) U) (Y p.1, q₀ p.1 + p.2 • Δq p.1) (0, Δq p.1))) p := by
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

/-- **The `c`-segment from `x₀`.** If the momenta `p₀ + τ • Δp`, `τ ∈ [0, 1]`, at `x₀ ∈ U` are
momenta of points of `V`, the `c`-segment `Y τ = cExp c V x₀ (p₀ + τ • Δp)` lies in `V`, has the
velocity and acceleration given by the joint `c`-exponential, and `D c (x₀, ·) (u, 0)` has vanishing
second derivative along it. -/
private theorem LoeperHyp.cSeg_data (H : LoeperHyp c U V) {x₀ : E} (hx₀ : x₀ ∈ U)
    {p₀ Δp : StrongDual ℝ E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p₀ + τ • Δp ∈ (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    cExp c V x₀ (p₀ + τ • Δp) ∈ V ∧
    (∀ᶠ τ' in 𝓝 τ, (x₀, cExp c V x₀ (p₀ + τ' • Δp)) ∈ U ×ˢ V ∧
      HasDerivAt (fun τ ↦ cExp c V x₀ (p₀ + τ • Δp))
        (fderiv ℝ (jexp c V) (x₀, p₀ + τ' • Δp) (0, Δp)) τ') ∧
    HasDerivAt (fun τ ↦ fderiv ℝ (jexp c V) (x₀, p₀ + τ • Δp) (0, Δp))
      (fderiv ℝ (fderiv ℝ (jexp c V)) (x₀, p₀ + τ • Δp) (0, Δp) (0, Δp)) τ ∧
    ∀ u : E, dd (0, fderiv ℝ (jexp c V) (x₀, p₀ + τ • Δp) (0, Δp))
        (dd (0, fderiv ℝ (jexp c V) (x₀, p₀ + τ • Δp) (0, Δp)) (dd (u, 0) c))
        (x₀, cExp c V x₀ (p₀ + τ • Δp)) +
      dd (0, fderiv ℝ (fderiv ℝ (jexp c V)) (x₀, p₀ + τ • Δp) (0, Δp) (0, Δp)) (dd (u, 0) c)
        (x₀, cExp c V x₀ (p₀ + τ • Δp)) = 0 := by
  have hS := H.isOpen_left.prod H.isOpen_right
  obtain ⟨-, hev, hj2⟩ := cExp_segment_data H.isOpen_left H.isOpen_right H.contDiffOn H.injOn
    H.isInvertible hx₀ hseg hτ
  refine ⟨hev.self_of_nhds.1.1, hev.mono fun _ h ↦ ⟨⟨hx₀, h.1.1⟩, h.2⟩, hj2, fun u ↦
    (affine_jet hS (contDiffOn_dd hS H.contDiffOn (m := 2) (by norm_num) (u, 0)) (α := -p₀ u)
    (β := -Δp u) (hev.mono fun τ' h ↦ ⟨⟨hx₀, h.1.1⟩, (hasDerivAt_const τ' x₀).prodMk h.2⟩)
    ((hasDerivAt_const τ (0 : E)).prodMk hj2) ?_).2⟩
  filter_upwards [hev] with τ' h
  have e := congrArg (· u) ((fderiv_slice_left ((H.contDiffOn.contDiffAt (hS.mem_nhds
    (show (x₀, _) ∈ U ×ˢ V from ⟨hx₀, h.1.1⟩))).differentiableAt (by norm_num))).symm.trans
    (neg_eq_iff_eq_neg.1 h.1.2))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, neg_apply,
    add_apply, smul_apply, smul_eq_mul] at e
  simp only [dd, e]
  ring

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
  have hS := hU.prod hV
  rw [satisfiesLoeperMaximumPrinciple_iff]
  intro x₀ hx₀ y₀ hy₀ y₁ hy₁ hseg x hx t ht
  set p₀ := -fderiv ℝ (fun x' ↦ c (x', y₀)) x₀
  set Δp := -fderiv ℝ (fun x' ↦ c (x', y₁)) x₀ - p₀
  have hseg' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      p₀ + τ • Δp ∈ (fun y ↦ -fderiv ℝ (fun x' ↦ c (x', y)) x₀) '' V :=
    hseg (by rw [segment_eq_image']; exact ⟨τ, hτ, rfl⟩)
  have hY (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) := H.cSeg_data hx₀ hseg' hτ
  obtain ⟨K, hK0, hK⟩ := H.exists_kmBound_le hx₀ hx (Y := fun τ ↦ cExp c V x₀ (p₀ + τ • Δp))
    (fun τ hτ ↦ ⟨(hY τ hτ).1, (hY τ hτ).2.1.self_of_nhds.2.continuousAt,
      (hY τ hτ).2.2.1.continuousAt⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hjet (x' : E) (hx' : x' ∈ U) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :=
    hasDerivAt_comp_curve hS (H.contDiffOn.of_le (by norm_num)) (h := c)
      (g := fun τ ↦ (x', cExp c V x₀ (p₀ + τ • Δp)))
      (g' := fun τ ↦ ((0 : E), fderiv ℝ (jexp c V) (x₀, p₀ + τ • Δp) (0, Δp)))
      ((hY τ hτ).2.1.mono fun τ' h ↦ ⟨⟨hx', h.1.2⟩, (hasDerivAt_const τ' x').prodMk h.2⟩)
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
