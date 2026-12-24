/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Examples: the tilted double well, a branch of minimizers against the global minimizer

A nonconvex inner problem `v ↦ g (l, v)` has, through a critical point `v₀` of `g (l₀, ·)` with
positive definite Hessian, a differentiable local branch `ψ` of critical points with
`ψ l₀ = v₀` and `ψ' l₀ = -(∂²_vv g)⁻¹ ∂²_lv g` (Lorraine, Vicol and Duvenaud, Appendix C). These
examples test that statement on the tilted double well

`g (l, v) = (v ^ 2 - 1) ^ 2 + l * v` on `ℝ × ℝ`,

and show that the branch is not the global minimizer, which jumps across `l = 0`.

* `g` is `C²`. At `(0, 1)` the weight derivative vanishes and the weight Hessian is `8 > 0`.
* There is a branch `ψ` of critical points through `(0, 1)`, given by Mathlib's local inverse
  function theorem: `ψ 0 = 1`, `ψ` has strict derivative `-1 / 8 = -∂²_lv g / ∂²_vv g` at `0`,
  and near `(0, 1)` the critical points of `g (l, ·)` are exactly the points `(l, ψ l)`. Every
  branch through `(0, 1)` that is continuous at `0` has derivative `-1 / 8` there.
* The global minimizer jumps: `g (l, -v) - g (l, v) = -2 l v`, so for `l > 0` every global
  minimizer of `g (l, ·)` is below `-1`, and for `l < 0` above `1`. Hence no map of global
  minimizers is continuous at `0`, and for small `l > 0` the branch `ψ l` is not a global
  minimizer.
* At `l = 1 / 10`: `g` is `-1 / 10` at `-1`, `1 / 10` at `1` and `1` at `0`, and the weight
  derivative `4 v ^ 3 - 4 v + 1 / 10` has three real roots, one of them in `(-11 / 10, -1)`.

## References

* J. Lorraine, P. Vicol and D. Duvenaud, *Optimizing millions of hyperparameters by implicit
  differentiation*, arXiv:1911.02590, 2019, Appendix C.
-/

public section

open Filter Set Topology

namespace TauCeti.Examples.TiltedDoubleWell

/-- The tilted double well `g (l, v) = (v ^ 2 - 1) ^ 2 + l * v`, as a function of the
hyperparameter `l` and the weight `v`. -/
noncomputable def g (l v : ℝ) : ℝ := (v ^ 2 - 1) ^ 2 + l * v

/-- The weight derivative of the tilted double well is `4 v ^ 3 - 4 v + l`. -/
theorem hasDerivAt_g (l v : ℝ) : HasDerivAt (g l) (4 * v ^ 3 - 4 * v + l) v := by
  have h := (((hasDerivAt_pow 2 v).sub_const 1).pow 2).fun_add ((hasDerivAt_id' v).const_mul l)
  exact h.congr_deriv (by push_cast; ring)

/-- The weight derivative of the tilted double well. -/
theorem deriv_g (l : ℝ) : deriv (g l) = fun v ↦ 4 * v ^ 3 - 4 * v + l :=
  funext fun v ↦ (hasDerivAt_g l v).deriv

/-- The weight Hessian of the tilted double well is `12 v ^ 2 - 4`. -/
theorem deriv_deriv_g (l v : ℝ) : deriv (deriv (g l)) v = 12 * v ^ 2 - 4 := by
  have h := (((hasDerivAt_pow 3 v).const_mul 4).fun_sub
    ((hasDerivAt_id' v).const_mul 4)).add_const l
  rw [deriv_g, h.deriv]
  push_cast; ring

/-- Reflecting the weight reflects the tilt. -/
theorem g_neg_neg (l v : ℝ) : g (-l) (-v) = g l v := by
  simp only [g]; ring

/-- Reflecting the weight changes the tilted double well by `-2 l v`. -/
theorem g_neg_sub (l v : ℝ) : g l (-v) - g l v = -2 * l * v := by
  simp only [g]; ring

/-! ### The hypotheses of the branch theorem at `(0, 1)` -/

/-- The tilted double well is `C²` on `ℝ × ℝ`. -/
example : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ g p.1 p.2 := by
  simp only [g]; fun_prop

/-- `1` is a critical point of `g (0, ·)`. -/
example : deriv (g 0) 1 = 0 := by
  rw [deriv_g]; norm_num

/-- The weight Hessian of `g (0, ·)` at `1` is `8 > 0`. -/
example : deriv (deriv (g 0)) 1 = 8 := by
  rw [deriv_deriv_g]; norm_num

/-- The mixed second derivative of the tilted double well is `1`: the weight derivative
`4 v ^ 3 - 4 v + l` has derivative `1` in the hyperparameter. -/
example (v : ℝ) : HasDerivAt (fun l ↦ deriv (g l) v) 1 0 := by
  simp only [deriv_g]
  exact (hasDerivAt_id 0).const_add _

/-! ### The branch of critical points through `(0, 1)` -/

/-- Along the critical points the hyperparameter is `4 v - 4 v ^ 3`. -/
private theorem deriv_g_eq_zero_iff {l v : ℝ} : deriv (g l) v = 0 ↔ 4 * v - 4 * v ^ 3 = l := by
  rw [deriv_g]
  constructor <;> intro h <;> linarith

/-- The hyperparameter along the critical points, `v ↦ 4 v - 4 v ^ 3`, has strict derivative
`4 - 12 v ^ 2`. -/
private theorem hasStrictDerivAt_crit (v : ℝ) :
    HasStrictDerivAt (fun u : ℝ ↦ 4 * u - 4 * u ^ 3) (4 - 12 * v ^ 2) v := by
  have h := ((hasStrictDerivAt_id v).const_mul 4).fun_sub ((hasStrictDerivAt_pow 3 v).const_mul 4)
  exact h.congr_deriv (by push_cast; ring)

/-- Every branch `ψ` of critical points of the tilted double well through `(0, 1)` that is
continuous at `0` has derivative `-1 / 8 = -∂²_lv g / ∂²_vv g` at `0`. -/
theorem hasStrictDerivAt_of_deriv_g_eq_zero {ψ : ℝ → ℝ} (hψ : ContinuousAt ψ 0) (h0 : ψ 0 = 1)
    (hcrit : ∀ᶠ l in 𝓝 0, deriv (g l) (ψ l) = 0) : HasStrictDerivAt ψ (-1 / 8) 0 := by
  have h : HasStrictDerivAt (fun u : ℝ ↦ 4 * u - 4 * u ^ 3) (-8) (ψ 0) := by
    convert hasStrictDerivAt_crit (ψ 0) using 1; rw [h0]; norm_num
  convert h.of_local_left_inverse hψ (by norm_num)
    (hcrit.mono fun l hl ↦ deriv_g_eq_zero_iff.1 hl) using 1
  norm_num

/-- The tilted double well has a branch `ψ` of critical points through `(0, 1)`: `ψ 0 = 1`, `ψ`
has strict derivative `-1 / 8` at `0`, and near `(0, 1)` a weight `v` is a critical point of
`g (l, ·)` exactly when `v = ψ l`. -/
theorem exists_branch :
    ∃ ψ : ℝ → ℝ, ψ 0 = 1 ∧ HasStrictDerivAt ψ (-1 / 8) 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 1), (deriv (g p.1) p.2 = 0 ↔ p.2 = ψ p.1) := by
  set φ : ℝ → ℝ := fun u ↦ 4 * u - 4 * u ^ 3
  have hφ1 : φ 1 = 0 := by norm_num [φ]
  have hφ : HasStrictDerivAt φ (-8) 1 := by
    convert hasStrictDerivAt_crit 1 using 1; norm_num
  have hne : (-8 : ℝ) ≠ 0 := by norm_num
  set ψ := HasStrictDerivAt.localInverse φ (-8) 1 hφ hne
  have hleft : ∀ᶠ v in 𝓝 1, ψ (φ v) = v := HasStrictDerivAt.eventually_left_inverse hφ hne
  have hright : ∀ᶠ l in 𝓝 0, φ (ψ l) = l := by
    simpa only [hφ1] using HasStrictDerivAt.eventually_right_inverse hφ hne
  have hψ0 : ψ 0 = 1 := by
    simpa only [hφ1] using hleft.self_of_nhds
  have hψ : ContinuousAt ψ 0 := by
    simpa only [hφ1] using (HasStrictDerivAt.to_localInverse hφ hne).hasDerivAt.continuousAt
  refine ⟨ψ, hψ0, hasStrictDerivAt_of_deriv_g_eq_zero hψ hψ0
    (hright.mono fun l hl ↦ deriv_g_eq_zero_iff.2 hl), ?_⟩
  have hleft' : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 1), ψ (φ p.2) = p.2 := by
    rw [nhds_prod_eq]; exact hleft.prod_inr _
  have hright' : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 1), φ (ψ p.1) = p.1 := by
    rw [nhds_prod_eq]; exact hright.prod_inl _
  filter_upwards [hleft', hright'] with p hl hr
  rw [deriv_g_eq_zero_iff]
  constructor
  · rintro h; rw [← h, hl]
  · rintro h; rw [h]; exact hr

/-! ### The global minimizer jumps -/

/-- For `l > 0` every global minimizer of the tilted double well `g (l, ·)` is below `-1`. -/
theorem lt_neg_one_of_isMinOn {l v : ℝ} (hl : 0 < l) (h : IsMinOn (g l) univ v) : v < -1 := by
  have hcrit : 4 * v ^ 3 - 4 * v + l = 0 :=
    (h.isLocalMin univ_mem).hasDerivAt_eq_zero (hasDerivAt_g l v)
  -- the reflected weight is no better, so `v ≤ 0`, and `v ≠ 0` because `0` is not critical
  have hle : 0 ≤ -2 * l * v := by
    have := isMinOn_univ_iff.1 h (-v); linarith [g_neg_sub l v]
  have hv : v < 0 := by
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · exact hv
    · norm_num at hcrit; linarith
    · nlinarith
  nlinarith [sq_nonneg (v + 1), sq_nonneg v]

/-- For `l < 0` every global minimizer of the tilted double well `g (l, ·)` is above `1`. -/
theorem one_lt_of_isMinOn {l v : ℝ} (hl : l < 0) (h : IsMinOn (g l) univ v) : 1 < v := by
  have h' : IsMinOn (g (-l)) univ (-v) :=
    isMinOn_univ_iff.2 fun u ↦ by
      rw [g_neg_neg, ← neg_neg u, g_neg_neg]; exact isMinOn_univ_iff.1 h (-u)
  linarith [lt_neg_one_of_isMinOn (neg_pos.2 hl) h']

/-- No map of global minimizers of the tilted double well is continuous at `0`: it stays below
`-1` for `l > 0` and above `1` for `l < 0`. -/
theorem not_continuousAt_of_isMinOn {m : ℝ → ℝ} (hm : ∀ l ≠ 0, IsMinOn (g l) univ (m l)) :
    ¬ContinuousAt m 0 := by
  intro hc
  have hpos : m 0 ≤ -1 :=
    le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) <|
      eventually_nhdsWithin_of_forall fun l (hl : l ∈ Ioi 0) ↦
        (lt_neg_one_of_isMinOn hl (hm l hl.ne')).le
  have hneg : 1 ≤ m 0 :=
    ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) <|
      eventually_nhdsWithin_of_forall fun l (hl : l ∈ Iio 0) ↦
        (one_lt_of_isMinOn hl (hm l hl.ne)).le
  linarith

/-- A branch through `(0, 1)` that is continuous at `0` is not the global minimizer for small
`l > 0`: the branch theorem describes a local branch, never the global minimizer. -/
theorem eventually_not_isMinOn_of_continuousAt {ψ : ℝ → ℝ} (hψ : ContinuousAt ψ 0)
    (h0 : ψ 0 = 1) : ∀ᶠ l in 𝓝[>] 0, ¬IsMinOn (g l) univ (ψ l) := by
  have hnear : ∀ᶠ l in 𝓝 0, 0 < ψ l :=
    hψ.eventually (lt_mem_nhds (by rw [h0]; norm_num : (0 : ℝ) < ψ 0))
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with l hl (hl0 : 0 < l) hmin
  linarith [lt_neg_one_of_isMinOn hl0 hmin]

/-! ### The tilt `l = 1 / 10` -/

/-- At `l = 1 / 10` the tilted double well takes the value `-1 / 10` at `-1`, `1 / 10` at `1`
and `1` at `0`. -/
example : g (1 / 10) (-1) = -1 / 10 ∧ g (1 / 10) 1 = 1 / 10 ∧ g (1 / 10) 0 = 1 := by
  norm_num [g]

/-- At `l = 1 / 10` the weight derivative of the tilted double well has three distinct real
roots, one of them in `(-11 / 10, -1)`. -/
theorem exists_three_roots_deriv_g :
    ∃ a b c : ℝ, a ∈ Ioo (-11 / 10) (-1) ∧ a < b ∧ b < c ∧
      deriv (g (1 / 10)) a = 0 ∧ deriv (g (1 / 10)) b = 0 ∧ deriv (g (1 / 10)) c = 0 := by
  have hc : ∀ s, ContinuousOn (deriv (g (1 / 10))) s := fun s ↦ by
    rw [deriv_g]; fun_prop
  obtain ⟨a, ha, ha0⟩ := intermediate_value_Ioo (by norm_num : (-11 / 10 : ℝ) ≤ -1) (hc _)
    (show (0 : ℝ) ∈ Ioo _ _ by rw [deriv_g]; norm_num)
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2) (hc _)
    (show (0 : ℝ) ∈ Ioo _ _ by rw [deriv_g]; norm_num)
  obtain ⟨c, hc', hc0⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) (hc _)
    (show (0 : ℝ) ∈ Ioo _ _ by rw [deriv_g]; norm_num)
  exact ⟨a, b, c, ha, by linarith [ha.2, hb.1], by linarith [hb.2, hc'.1], ha0, hb0, hc0⟩

end TauCeti.Examples.TiltedDoubleWell
