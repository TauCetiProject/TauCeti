/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Shifting the argument of a real exponential

The decay profile `exp (-c (t - R))`, normalised to equal `1` at `t = R`, is the radial profile
`exp (-c t)` rescaled by the constant amplitude `exp (c R)`. This is how exponential decay
estimates past a radius `R` are converted into bounds of the form `K exp (-c t)`. Conversely, a
bound `K exp (-c ‖x‖)` outside a compact set extends to the whole space for a continuous
function, after enlarging the constant. The analogous statement on a closed forward ray absorbs
an initial compact time interval into the constant. Squaring the profile doubles its rate, which
turns decay bounds on two factors into a decay bound on a quadratic expression in them.

For a positive rate `c` the profile `exp (-c ‖x‖)` tends to zero at infinity, and a faster profile
is `O` of a slower one, so a decay estimate at one rate gives one at every slower rate, and with
a larger constant.

## Main declarations

* `TauCeti.exp_neg_mul_sub`: `exp (-c (t - R)) = exp (c R) exp (-c t)`.
* `Real.exp_mul_exp_neg_mul_sub`: `exp (c t) exp (-c (t - R)) = exp (c R)`.
* `TauCeti.exp_neg_half_mul_sq`: `exp (-(c / 2) t) ^ 2 = exp (-c t)`.
* `TauCeti.tendsto_exp_neg_mul_norm_cocompact`: for `c > 0`, `exp (-c ‖x‖) → 0` at infinity.
* `TauCeti.tendsto_cocompact_nhds_zero_of_norm_le_mul_exp`: for `c > 0`, a function at most
  `K exp (-c ‖x‖)` outside a ball tends to zero at infinity.
* `TauCeti.nonpos_of_forall_le_mul_exp`: a value at most `M exp (-b ρ)` for every `ρ`, with
  `b > 0`, is nonpositive.
* `TauCeti.mul_exp_neg_mul_le_mul_exp_neg_mul`: `C exp (-κ D) ≤ C' exp (-κ' D)` for a larger
  nonnegative constant `C'`, a slower rate `κ'` and `D ≥ 0`.
* `TauCeti.mul_exp_mul_le_mul_exp_mul`: the same, `C exp (κ D) ≤ C' exp (κ' D)`, for `D ≤ 0`.
* `TauCeti.eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs`: bounds `C' exp (-κ' |s|)` past `±R`
  become, for a larger nonnegative constant and a slower rate, eventual bounds `C exp (κ s)` at
  `-∞` and `C exp (-κ s)` at `+∞`.
* `TauCeti.exists_pos_eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs`: two pairs of bounds
  `Cᵢ exp (-κᵢ |s|)` for `s ≤ -Rᵢ` and for `Rᵢ ≤ s` hold near `±∞` with one rate and one constant.
* `TauCeti.mul_exp_neg_mul_le_max_mul_exp_neg_mul`: `C exp (-κ m) ≤ max C 0 · exp (-κ d)` for
  `κ ≥ 0` and `d ≤ m`.
* `TauCeti.mul_exp_neg_mul_sub_le`: `C exp (-κ' (d - T)) ≤ C' exp (-κ d)` for a slower rate
  `κ ≤ κ'`, `d ≥ 0` and `C' ≥ max C 0 · exp (κ' T)`, so a bound past a height `T` becomes a bound
  from `0` at the cost of the constant.
* `TauCeti.add_mul_exp_neg_mul_sub_le`: `(d + D) exp (-κ' (d - T)) ≤ C exp (-κ d)` for a strictly
  slower rate `κ < κ'` and `d, D ≥ 0`, with `C = ((κ' - κ)⁻¹ + D) exp (κ' T)`, so an affine
  prefactor is absorbed by any loss in the rate.
* `TauCeti.isBigO_exp_neg_mul_norm_of_le`: `exp (-c' ‖x‖) = O(exp (-c ‖x‖))` for `c ≤ c'`, so a
  decay estimate at a rate `c'` gives one at every slower rate `c`.
* `Asymptotics.IsBigO.cocompact_exp_neg_mul_norm_of_atBot_of_atTop`: a function on `ℝ` which is
  `O(exp (δ₁ s))` at `-∞` and `O(exp (-δ₂ s))` at `+∞` is `O(exp (-(min δ₁ δ₂) ‖s‖))` at infinity.
* `TauCeti.exists_forall_le_mul_exp_of_eventually_le`: an exponential bound outside a compact set
  extends to the whole space for a continuous function, with a larger constant.
* `TauCeti.abs_exp_mul_sub_le_exp`: a bound `|f x| ≤ M` bounds `|exp (t * (f x - I))|` by
  `exp (|t| * (M + |I|))`.
* `ContinuousOn.exists_forall_le_mul_exp_Ici_of_eventually_le`: an eventual exponential bound
  on a closed forward ray extends to the whole ray, with a larger constant.
-/

public section

namespace TauCeti

/-- Shifting the radius in an exponential: `exp (-c (t - R)) = exp (c R) exp (-c t)`. -/
theorem exp_neg_mul_sub (c t R : ℝ) :
    Real.exp (-(c * (t - R))) = Real.exp (c * R) * Real.exp (-(c * t)) := by
  rw [← Real.exp_add]
  ring_nf

/-- Multiplying a shifted decay profile by the opposite exponential leaves its amplitude. -/
theorem _root_.Real.exp_mul_exp_neg_mul_sub (c t R : ℝ) :
    Real.exp (c * t) * Real.exp (-(c * (t - R))) = Real.exp (c * R) := by
  rw [← Real.exp_add]
  ring_nf

/-- Squaring an exponential profile doubles its rate: `exp (-(c / 2) t) ^ 2 = exp (-c t)`. -/
theorem exp_neg_half_mul_sq (c t : ℝ) :
    Real.exp (-(c / 2 * t)) ^ 2 = Real.exp (-(c * t)) := by
  rw [← Real.exp_natCast_mul]
  ring_nf

open Filter Topology in
/-- For a positive rate `c`, the radial exponential `exp (-c ‖x‖)` tends to zero at infinity. -/
theorem tendsto_exp_neg_mul_norm_cocompact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {c : ℝ} (hc : 0 < c) : Tendsto (fun x : E ↦ Real.exp (-(c * ‖x‖))) (cocompact E) (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_norm_cocompact_atTop (E := E)).const_mul_atTop hc)

open Filter Topology in
/-- A function at most `K exp (-c ‖x‖)` outside a ball, with `c > 0`, tends to zero at
infinity. -/
theorem tendsto_cocompact_nhds_zero_of_norm_le_mul_exp {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [SeminormedAddGroup F] {f : E → F} {R K c : ℝ} (hc : 0 < c)
    (hf : ∀ x : E, R ≤ ‖x‖ → ‖f x‖ ≤ K * Real.exp (-(c * ‖x‖))) :
    Tendsto f (cocompact E) (𝓝 0) :=
  squeeze_zero_norm' ((tendsto_norm_cocompact_atTop (E := E)).eventually_ge_atTop R |>.mono hf)
    (by simpa using (tendsto_exp_neg_mul_norm_cocompact hc).const_mul K)

/-- A value bounded by `M exp (-(b ρ))` for every `ρ`, with `0 < b`, is nonpositive. -/
theorem nonpos_of_forall_le_mul_exp {y M b : ℝ} (hb : 0 < b)
    (h : ∀ ρ, y ≤ M * Real.exp (-(b * ρ))) : y ≤ 0 := by
  refine ge_of_tendsto (x := Filter.atTop) ?_ (Filter.Eventually.of_forall h)
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.tendsto_id.const_mul_atTop hb)).const_mul M

/-- A larger nonnegative constant and a slower rate weaken an exponential bound at a nonnegative
distance: `C exp (-κ D) ≤ C' exp (-κ' D)` for `C ≤ C'`, `0 ≤ C'`, `κ' ≤ κ` and `0 ≤ D`. This is
how finitely many exponential bounds are brought to one constant and one rate. -/
theorem mul_exp_neg_mul_le_mul_exp_neg_mul {C C' κ κ' D : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C')
    (hκ : κ' ≤ κ) (hD : 0 ≤ D) : C * Real.exp (-(κ * D)) ≤ C' * Real.exp (-(κ' * D)) :=
  mul_le_mul hC (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hκ hD)))
    (Real.exp_pos _).le hC'

/-- The form of `mul_exp_neg_mul_le_mul_exp_neg_mul` for bounds decaying as `D → -∞`:
`C exp (κ D) ≤ C' exp (κ' D)` for `C ≤ C'`, `0 ≤ C'`, `κ' ≤ κ` and `D ≤ 0`. -/
theorem mul_exp_mul_le_mul_exp_mul {C C' κ κ' D : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C')
    (hκ : κ' ≤ κ) (hD : D ≤ 0) : C * Real.exp (κ * D) ≤ C' * Real.exp (κ' * D) := by
  simpa only [mul_neg, neg_neg] using
    mul_exp_neg_mul_le_mul_exp_neg_mul (D := -D) hC hC' hκ (neg_nonneg.2 hD)

open Filter in
/-- **Weakening a two-sided decay estimate.** Bounds `f s t ≤ C' exp (-κ' |s|)` for `s ≤ -R` and
`g s t ≤ C' exp (-κ' |s|)` for `R ≤ s`, at every `t ∈ S`, give for a larger nonnegative constant
`C` and a slower rate `κ` the bounds `f s t ≤ C exp (κ s)` for `s` near `-∞` and
`g s t ≤ C exp (-κ s)` for `s` near `+∞`. -/
theorem eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs {α : Type*} {S : Set α}
    {f g : ℝ → α → ℝ} {C C' κ κ' R : ℝ}
    (h : ∀ s, ∀ t ∈ S, (s ≤ -R → f s t ≤ C' * Real.exp (-(κ' * |s|))) ∧
      (R ≤ s → g s t ≤ C' * Real.exp (-(κ' * |s|))))
    (hC : C' ≤ C) (hC0 : 0 ≤ C) (hκ : κ ≤ κ') :
    (∀ᶠ s in atBot, ∀ t ∈ S, f s t ≤ C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ S, g s t ≤ C * Real.exp (-(κ * s)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_le_atBot (-R), eventually_le_atBot 0] with s hs hs0 t ht
    calc f s t ≤ C' * Real.exp (-(κ' * |s|)) := (h s t ht).1 hs
      _ = C' * Real.exp (κ' * s) := by rw [abs_of_nonpos hs0, mul_neg, neg_neg]
      _ ≤ C * Real.exp (κ * s) := mul_exp_mul_le_mul_exp_mul hC hC0 hκ hs0
  · filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 0] with s hs hs0 t ht
    calc g s t ≤ C' * Real.exp (-(κ' * |s|)) := (h s t ht).2 hs
      _ = C' * Real.exp (-(κ' * s)) := by rw [abs_of_nonneg hs0]
      _ ≤ C * Real.exp (-(κ * s)) := mul_exp_neg_mul_le_mul_exp_neg_mul hC hC0 hκ hs0

open Filter in
/-- **One rate and one constant for two two-sided decay estimates.** For `i = 1, 2` let
`fᵢ s t ≤ Cᵢ exp (-κᵢ |s|)` for `s ≤ -Rᵢ` and `gᵢ s t ≤ Cᵢ exp (-κᵢ |s|)` for `Rᵢ ≤ s`, at every
`t ∈ S`, with `κᵢ > 0`. Then there are `κ > 0` and `C` such that, at every `t ∈ S`, both `fᵢ s t`
are at most `C exp (κ s)` for `s` near `-∞` and both `gᵢ s t` are at most `C exp (-κ s)` for `s`
near `+∞`. -/
theorem exists_pos_eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs {α : Type*} {S : Set α}
    {f₁ g₁ f₂ g₂ : ℝ → α → ℝ} {C₁ C₂ κ₁ κ₂ R₁ R₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h₁ : ∀ s, ∀ t ∈ S, (s ≤ -R₁ → f₁ s t ≤ C₁ * Real.exp (-(κ₁ * |s|))) ∧
      (R₁ ≤ s → g₁ s t ≤ C₁ * Real.exp (-(κ₁ * |s|))))
    (h₂ : ∀ s, ∀ t ∈ S, (s ≤ -R₂ → f₂ s t ≤ C₂ * Real.exp (-(κ₂ * |s|))) ∧
      (R₂ ≤ s → g₂ s t ≤ C₂ * Real.exp (-(κ₂ * |s|)))) :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atBot, ∀ t ∈ S, f₁ s t ≤ C * Real.exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ S, g₁ s t ≤ C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ S, f₂ s t ≤ C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ S, g₂ s t ≤ C * Real.exp (-(κ * s)) := by
  -- Weaken both estimates to the smaller rate and the larger constant.
  have hC0 : 0 ≤ max |C₁| |C₂| := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨hf₁, hg₁⟩ := eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs h₁
    ((le_abs_self _).trans (le_max_left _ _)) hC0 (min_le_left _ _)
  obtain ⟨hf₂, hg₂⟩ := eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs h₂
    ((le_abs_self _).trans (le_max_right _ _)) hC0 (min_le_right _ _)
  exact ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max |C₁| |C₂|, hf₁, hg₁, hf₂, hg₂⟩

/-- A bound `C exp (-κ m)` with `κ ≥ 0` is at most `max C 0 · exp (-κ d)` at every smaller
distance `d ≤ m`. -/
theorem mul_exp_neg_mul_le_max_mul_exp_neg_mul {C κ m d : ℝ} (hκ : 0 ≤ κ) (hd : d ≤ m) :
    C * Real.exp (-(κ * m)) ≤ max C 0 * Real.exp (-(κ * d)) :=
  mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd hκ)))
    (Real.exp_pos _).le (le_max_right _ _)

/-- A bound `C exp (-κ' (d - T))` with `d ≥ 0` is at most `C' exp (-κ d)` for every smaller rate
`κ ≤ κ'` and every constant `C' ≥ max C 0 · exp (κ' T)`. -/
theorem mul_exp_neg_mul_sub_le {C C' κ κ' d T : ℝ} (hC : max C 0 * Real.exp (κ' * T) ≤ C')
    (hκ : κ ≤ κ') (hd : 0 ≤ d) : C * Real.exp (-(κ' * (d - T))) ≤ C' * Real.exp (-(κ * d)) :=
  calc C * Real.exp (-(κ' * (d - T))) ≤ max C 0 * Real.exp (-(κ' * (d - T))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ = max C 0 * Real.exp (κ' * T) * Real.exp (-(κ' * d)) := by
        rw [exp_neg_mul_sub, mul_assoc]
    _ ≤ C' * Real.exp (-(κ * d)) := mul_exp_neg_mul_le_mul_exp_neg_mul hC
        ((mul_nonneg (le_max_right _ _) (Real.exp_pos _).le).trans hC) hκ hd

/-- An affine factor `d + D` with `d, D ≥ 0` in front of a shifted exponential of rate `κ'` is
absorbed by any strictly smaller rate `κ`, at the cost of the constant
`((κ' - κ)⁻¹ + D) exp (κ' T)`. -/
theorem add_mul_exp_neg_mul_sub_le {D κ κ' d : ℝ} (hD : 0 ≤ D) (hκ : κ < κ') (hd : 0 ≤ d) (T : ℝ) :
    (d + D) * Real.exp (-(κ' * (d - T))) ≤
      ((κ' - κ)⁻¹ + D) * Real.exp (κ' * T) * Real.exp (-(κ * d)) := by
  have hε : 0 < κ' - κ := sub_pos.2 hκ
  calc _ ≤ ((κ' - κ)⁻¹ + D) * Real.exp ((κ' - κ) * d) * Real.exp (-(κ' * (d - T))) := by
        gcongr
        rw [add_mul]
        exact add_le_add (Real.le_inv_mul_exp d hε)
          (le_mul_of_one_le_right hD (Real.one_le_exp (by positivity)))
    _ = _ := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf

open Asymptotics in
/-- A faster exponential decay is a stronger bound: `exp (-c' ‖x‖) = O(exp (-c ‖x‖))` along any
filter when `c ≤ c'`. -/
theorem isBigO_exp_neg_mul_norm_of_le {E : Type*} [SeminormedAddGroup E] {c c' : ℝ}
    (hcc' : c ≤ c') (l : Filter E) :
    (fun x : E ↦ Real.exp (-(c' * ‖x‖))) =O[l] fun x ↦ Real.exp (-(c * ‖x‖)) :=
  isBigO_of_le _ fun x ↦ by
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hcc' (norm_nonneg _)

open Asymptotics Filter in
/-- **Exponential decay at both ends of the line, with a common rate.** A function on `ℝ` which is
`O(exp (δ₁ s))` at `-∞` and `O(exp (-δ₂ s))` at `+∞` is `O(exp (-(min δ₁ δ₂) ‖s‖))` at infinity. -/
theorem _root_.Asymptotics.IsBigO.cocompact_exp_neg_mul_norm_of_atBot_of_atTop {F : Type*} [Norm F]
    {f : ℝ → F} {δ₁ δ₂ : ℝ} (h₁ : f =O[atBot] fun s ↦ Real.exp (δ₁ * s))
    (h₂ : f =O[atTop] fun s ↦ Real.exp (-(δ₂ * s))) :
    f =O[cocompact ℝ] fun s ↦ Real.exp (-(min δ₁ δ₂ * ‖s‖)) := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  refine ⟨(h₁.trans_eventuallyEq ?_).trans (isBigO_exp_neg_mul_norm_of_le (min_le_left _ _) _),
    (h₂.trans_eventuallyEq ?_).trans (isBigO_exp_neg_mul_norm_of_le (min_le_right _ _) _)⟩
  · filter_upwards [eventually_le_atBot 0] with s hs
    rw [Real.norm_of_nonpos hs, mul_neg, neg_neg]
  · filter_upwards [eventually_ge_atTop 0] with s hs
    rw [Real.norm_of_nonneg hs]

open Filter in
/-- A continuous function bounded by `K exp (-c ‖x‖)` outside a compact set is bounded by
`K' exp (-c ‖x‖)` everywhere, for some constant `K'`. -/
theorem exists_forall_le_mul_exp_of_eventually_le {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} (hf : Continuous f) {c K : ℝ}
    (h : ∀ᶠ x in cocompact E, f x ≤ K * Real.exp (-(c * ‖x‖))) :
    ∃ K', ∀ x, f x ≤ K' * Real.exp (-(c * ‖x‖)) := by
  obtain ⟨S, hS, hR⟩ := mem_cocompact.mp h
  -- On the compact set, bound `f x exp (c ‖x‖)` by compactness.
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (f := fun x ↦ f x * Real.exp (c * ‖x‖)) (by fun_prop)
  refine ⟨max K M, fun x ↦ ?_⟩
  have he : 0 < Real.exp (-(c * ‖x‖)) := Real.exp_pos _
  by_cases hx : x ∈ S
  · have hb := hM x hx
    rw [Real.norm_eq_abs] at hb
    calc f x = f x * Real.exp (c * ‖x‖) * Real.exp (-(c * ‖x‖)) := by
          rw [Real.exp_neg, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
      _ ≤ max K M * Real.exp (-(c * ‖x‖)) :=
          mul_le_mul_of_nonneg_right (((le_abs_self _).trans hb).trans (le_max_right _ _)) he.le
  · exact (hR hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)

/-- A bound on `f` bounds the shifted exponential `exp (t * (f x - I))` for any shift `I`. -/
theorem abs_exp_mul_sub_le_exp {α : Type*} {f : α → ℝ} {M : ℝ} (hMf : ∀ x, |f x| ≤ M)
    (I t : ℝ) (x : α) : |Real.exp (t * (f x - I))| ≤ Real.exp (|t| * (M + |I|)) := by
  rw [Real.abs_exp]
  apply Real.exp_le_exp.mpr
  calc
    t * (f x - I) ≤ |t * (f x - I)| := le_abs_self _
    _ = |t| * |f x - I| := abs_mul _ _
    _ ≤ |t| * (M + |I|) :=
      mul_le_mul_of_nonneg_left ((abs_sub (f x) I).trans (by linarith [hMf x]))
        (abs_nonneg t)

open Filter Set in
/-- An eventual exponential bound on a continuous real function on a closed forward ray extends
to the entire ray, after enlarging the constant. The exponential rate is unchanged. -/
theorem _root_.ContinuousOn.exists_forall_le_mul_exp_Ici_of_eventually_le
    {g : ℝ → ℝ} {a c K : ℝ}
    (hg : ContinuousOn g (Ici a)) (h : ∀ᶠ t in atTop, g t ≤ K * Real.exp (-(c * t))) :
    ∃ C > 0, ∀ t ≥ a, g t ≤ C * Real.exp (-(c * t)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  have hcont : ContinuousOn (fun t ↦ g t * Real.exp (c * t)) (Icc a T) :=
    (hg.mono Icc_subset_Ici_self).mul (by fun_prop)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max 1 (max K B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  by_cases htT : T ≤ t
  · exact (hT t htT).trans (by gcongr; exact (le_max_left K B).trans (le_max_right _ _))
  · have hb : g t * Real.exp (c * t) ≤ B := hB (mem_image_of_mem _ ⟨ht, le_of_not_ge htT⟩)
    calc g t = (g t * Real.exp (c * t)) * Real.exp (-(c * t)) := by
          rw [Real.exp_neg, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
      _ ≤ max 1 (max K B) * Real.exp (-(c * t)) := by
          gcongr
          exact hb.trans ((le_max_right K B).trans (le_max_right _ _))

end TauCeti
