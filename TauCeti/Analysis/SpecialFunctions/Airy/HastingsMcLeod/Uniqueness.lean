/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.HastingsMcLeod.Basic
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Sturm
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive

/-!
# Uniqueness of the Hastings–McLeod solution of Painlevé II

The boundary condition `q(s) ~ Ai(s)` as `s → ∞` singles out one solution of the Painlevé II
equation `q'' = s q + 2 q³`. More generally, two solutions on a half-line `(s₀, ∞)` which are
`O(Ai)` at `∞` and whose difference is `o(Ai)` agree on `(s₀, ∞)`; this includes the
Ablowitz–Segur boundary conditions `q(s) ~ κ Ai(s)`.

The difference `w` of two solutions solves the linear equation `w'' = (s + g(s)) w` with
`g = 2 (q₁² + q₁ q₂ + q₂²) = O(Ai²)`. The Wronskian `W = w' Ai - w Ai'` has derivative `g w Ai`, and
`(w / Ai)' = W / Ai²`. Since `Ai ≤ -Ai'` on `[1, ∞)`, integrating twice from `∞` turns a bound
`|w| ≤ B Ai` on `[X, ∞)` into `|w| ≤ (B / 2) Ai` there when `X` is large, so `w = 0` near `∞`.
Uniqueness for the linear equation then gives `w = 0` on `(s₀, ∞)`.

## Main results

* `TauCeti.eqOn_of_painleveII`: two solutions of Painlevé II on `(s₀, ∞)` which are `O(Ai)` and
  differ by `o(Ai)` at `∞` agree.
* `TauCeti.eqOn_hastingsMcLeod`: a solution on `(s₀, ∞)` with `q ~ Ai` is the Hastings–McLeod
  function.
* `TauCeti.existsUnique_painleveII_isEquivalent_airyAi`: there is exactly one solution of
  Painlevé II on the real line with `q ~ Ai` at `∞`.

## References

* S. P. Hastings and J. B. McLeod, *A boundary value problem associated with the second Painlevé
  transcendent and the Korteweg–de Vries equation*, Arch. Rational Mech. Anal. 73 (1980), 31–51.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

section Linear

variable {w w' g : ℝ → ℝ} {M X : ℝ}

/-- `Ai ≤ -Ai'` on `[1, ∞)`. -/
private theorem airyAi_le_neg_deriv {x : ℝ} (hx : 1 ≤ x) :
    Real.airyAi x ≤ -deriv Real.airyAi x :=
  (le_mul_of_one_le_left (Real.airyAi_pos (by linarith)).le (Real.one_le_sqrt.2 hx)).trans
    (Real.sqrt_mul_airyAi_lt_neg_deriv_airyAi (by linarith)).le

/-- The derivative of the Wronskian `w' Ai - w Ai'`. -/
private theorem hasDerivAt_wronskian {x : ℝ} (hw : HasDerivAt w (w' x) x)
    (hw' : HasDerivAt w' ((x + g x) * w x) x) :
    HasDerivAt (fun x ↦ w' x * Real.airyAi x - w x * deriv Real.airyAi x)
      (g x * w x * Real.airyAi x) x :=
  ((hw'.mul (Real.differentiable_airyAi x).hasDerivAt).sub
    (hw.mul (Real.hasDerivAt_deriv_airyAi x))).congr_deriv (by ring)

private theorem hasDerivAt_div_airyAi {x : ℝ} (hx : 0 ≤ x) (hw : HasDerivAt w (w' x) x) :
    HasDerivAt (fun x ↦ w x / Real.airyAi x)
      ((w' x * Real.airyAi x - w x * deriv Real.airyAi x) / Real.airyAi x ^ 2) x :=
  hw.div (Real.differentiable_airyAi x).hasDerivAt (Real.airyAi_pos hx).ne'

/-- The Wronskian `w' Ai - w Ai'` of a solution `w = O(Ai)` of `w'' = (x + g) w`, `g` bounded, tends
to `0`: `w''` is integrable near `∞`, so `w'` has a limit there, which is `0` since `w → 0`. -/
private theorem tendsto_wronskian (hw : ∀ x, X ≤ x → HasDerivAt w (w' x) x)
    (hw' : ∀ x, X ≤ x → HasDerivAt w' ((x + g x) * w x) x) (hX : 0 ≤ X)
    (hg : ∀ x, X ≤ x → |g x| ≤ M) (hwAi : ∀ x, X ≤ x → |w x| ≤ Real.airyAi x) :
    Tendsto (fun x ↦ w' x * Real.airyAi x - w x * deriv Real.airyAi x) atTop (𝓝 0) := by
  have hw0 : Tendsto w atTop (𝓝 0) := squeeze_zero_norm'
    ((eventually_ge_atTop X).mono fun x hx ↦ hwAi x hx) Real.tendsto_airyAi_atTop
  have hint : IntegrableOn (fun x ↦ (x + g x) * w x) (Ioi X) := by
    refine ((superexponentialDecay_airyAi.id_mul.add
      (superexponentialDecay_airyAi.const_mul M)).integrableOn_Ioi X).mono' ?_ ?_
    · exact (stronglyMeasurable_deriv w').aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hw' x (le_of_lt hx)).deriv)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : X ≤ x := le_of_lt hx
      rw [norm_mul, ← add_mul]
      refine mul_le_mul ((norm_add_le _ _).trans (add_le_add ?_ (hg x hx'))) (hwAi x hx')
        (norm_nonneg _) (add_nonneg (hX.trans hx') ((abs_nonneg _).trans (hg x hx')))
      exact (Real.norm_of_nonneg (hX.trans hx')).le
  have h1 := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun x hx ↦ hw' x (le_of_lt hx)) hint
  rw [eq_zero_of_tendsto_of_tendsto_deriv ((eventually_ge_atTop X).mono hw) h1 hw0] at h1
  simpa using (h1.mul Real.tendsto_airyAi_atTop).sub (hw0.mul Real.tendsto_deriv_airyAi_atTop)

/-- One step of the iteration: a bound `|w| ≤ B Ai` on `[X, ∞)` improves by a factor `2`. -/
private theorem abs_le_half_mul_airyAi (hX : 1 ≤ X) (hw : ∀ x, X ≤ x → HasDerivAt w (w' x) x)
    (hw' : ∀ x, X ≤ x → HasDerivAt w' ((x + g x) * w x) x)
    (hg : ∀ x, X ≤ x → |g x| ≤ M * Real.airyAi x ^ 2) (hM : 0 ≤ M)
    (hMX : ∀ x, X ≤ x → M * Real.airyAi x ^ 2 ≤ 4)
    (hv : Tendsto (fun x ↦ w x / Real.airyAi x) atTop (𝓝 0))
    (hW₀ : Tendsto (fun x ↦ w' x * Real.airyAi x - w x * deriv Real.airyAi x) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hwB : ∀ x, X ≤ x → |w x| ≤ B * Real.airyAi x) {x : ℝ} (hx : X ≤ x) :
    |w x| ≤ B / 2 * Real.airyAi x := by
  have hpos (x : ℝ) (hx : X ≤ x) : 0 < Real.airyAi x := Real.airyAi_pos (by linarith)
  have hle (x : ℝ) (hx : X ≤ x) := airyAi_le_neg_deriv (hX.trans hx)
  have hAi (x : ℝ) := (Real.differentiable_airyAi x).hasDerivAt
  -- Integrate `W' = g w Ai` from `∞`.
  have hW (x : ℝ) (hx : X ≤ x) : |w' x * Real.airyAi x - w x * deriv Real.airyAi x| ≤
      M * B / 4 * Real.airyAi x ^ 4 := by
    refine abs_le_of_abs_deriv_le_neg_deriv
      (fun x hx ↦ hasDerivAt_wronskian (hw x hx) (hw' x hx))
      (fun x _ ↦ ((hAi x).pow 4).const_mul _) (fun x hx ↦ ?_) hW₀
      (by simpa using (Real.tendsto_airyAi_atTop.pow 4).const_mul (M * B / 4)) x hx
    have h0 := hpos x hx
    calc |g x * w x * Real.airyAi x| = |g x| * |w x| * Real.airyAi x := by
          rw [abs_mul, abs_mul, abs_of_pos h0]
      _ ≤ M * Real.airyAi x ^ 2 * (B * Real.airyAi x) * Real.airyAi x := by
          gcongr
          exacts [hg x hx, hwB x hx]
      _ = M * B * Real.airyAi x ^ 3 * Real.airyAi x := by ring
      _ ≤ M * B * Real.airyAi x ^ 3 * -deriv Real.airyAi x := by
          gcongr
          exact hle x hx
      _ = _ := by
          norm_num
          ring
  -- Integrate `(w / Ai)' = W / Ai²` from `∞`.
  have hv' : |w x / Real.airyAi x| ≤ M * B / 8 * Real.airyAi x ^ 2 := by
    refine abs_le_of_abs_deriv_le_neg_deriv
      (fun x (hx : X ≤ x) ↦ hasDerivAt_div_airyAi (by linarith) (hw x hx))
      (fun x _ ↦ ((hAi x).pow 2).const_mul _) (fun x hx ↦ ?_) hv
      (by simpa using (Real.tendsto_airyAi_atTop.pow 2).const_mul (M * B / 8)) x hx
    have h0 := hpos x hx
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.airyAi x ^ 2), div_le_iff₀ (by positivity)]
    calc _ ≤ M * B / 4 * Real.airyAi x ^ 3 * Real.airyAi x := (hW x hx).trans_eq (by ring)
      _ ≤ M * B / 4 * Real.airyAi x ^ 3 * -deriv Real.airyAi x := by
          gcongr
          exact hle x hx
      _ = _ := by
          norm_num
          ring
  have h0 := hpos x hx
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0] at hv'
  refine hv'.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
  calc M * B / 8 * Real.airyAi x ^ 2 = M * Real.airyAi x ^ 2 * (B / 8) := by ring
    _ ≤ 4 * (B / 8) := by
        gcongr
        exact hMX x hx
    _ = B / 2 := by ring

/-- A solution of `w'' = (x + g) w` with `g = O(Ai²)` and `w = o(Ai)` vanishes near `∞`. -/
private theorem eq_zero_of_isLittleO_airyAi (hX : 1 ≤ X)
    (hw : ∀ x, X ≤ x → HasDerivAt w (w' x) x)
    (hw' : ∀ x, X ≤ x → HasDerivAt w' ((x + g x) * w x) x)
    (hg : ∀ x, X ≤ x → |g x| ≤ M * Real.airyAi x ^ 2) (hM : 0 ≤ M)
    (hMX : ∀ x, X ≤ x → M * Real.airyAi x ^ 2 ≤ 4)
    (hv : Tendsto (fun x ↦ w x / Real.airyAi x) atTop (𝓝 0))
    (hw1 : ∀ x, X ≤ x → |w x| ≤ Real.airyAi x) {x : ℝ} (hx : X ≤ x) : w x = 0 := by
  have hW₀ := tendsto_wronskian hw hw' (zero_le_one.trans hX)
    (fun x hx ↦ (hg x hx).trans (hMX x hx)) hw1
  have h (n : ℕ) : ∀ x, X ≤ x → |w x| ≤ (1 / 2) ^ n * Real.airyAi x := by
    induction n with
    | zero => simpa using hw1
    | succ n ih =>
      intro x hx
      refine (abs_le_half_mul_airyAi hX hw hw' hg hM hMX hv hW₀ (by positivity) ih hx).trans_eq ?_
      ring
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * Real.airyAi x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (Real.airyAi x)
  exact abs_nonpos_iff.1 (ge_of_tendsto' hlim fun n ↦ h n x hx)

/-- A solution of `w'' = (x + g) w` on `(s₀, ∞)` with `g = O(Ai²)` and `w = o(Ai)` vanishes
near `∞`. -/
private theorem eventually_eq_zero {s₀ : ℝ} (hw : ∀ x, s₀ < x → HasDerivAt w (w' x) x)
    (hw' : ∀ x, s₀ < x → HasDerivAt w' ((x + g x) * w x) x)
    (hg : g =O[atTop] fun x ↦ Real.airyAi x ^ 2) (ho : w =o[atTop] Real.airyAi) :
    ∀ᶠ x in atTop, w x = 0 := by
  obtain ⟨M, hM, hgM⟩ := hg.exists_nonneg
  have hM4 : ∀ᶠ x in atTop, M * Real.airyAi x ^ 2 < 4 := by
    have h : Tendsto (fun x ↦ M * Real.airyAi x ^ 2) atTop (𝓝 0) := by
      simpa using (Real.tendsto_airyAi_atTop.pow 2).const_mul M
    exact h.eventually (gt_mem_nhds four_pos)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hgM.bound.and (hM4.and (ho.bound one_pos)))
  let X := max X₀ (max 1 (s₀ + 1))
  have hX₀X : X₀ ≤ X := le_max_left _ _
  have hX1 : 1 ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have hXs : s₀ < X := (lt_add_one s₀).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  filter_upwards [eventually_ge_atTop X] with x hx
  refine eq_zero_of_isLittleO_airyAi hX1 (fun x hx ↦ hw x (hXs.trans_le hx))
    (fun x hx ↦ hw' x (hXs.trans_le hx)) (fun x hx ↦ ?_) hM
    (fun x hx ↦ (hX₀ x (hX₀X.trans hx)).right.left.le) ho.tendsto_div_nhds_zero (fun x hx ↦ ?_) hx
  · simpa using (hX₀ x (hX₀X.trans hx)).left
  · simpa [abs_of_pos (Real.airyAi_pos (x := x) (by linarith))] using
      (hX₀ x (hX₀X.trans hx)).right.right

/-- A solution of `w'' = (x + g) w` on `(s₀, ∞)` which vanishes near `∞` vanishes identically. -/
private theorem eqOn_zero_of_eventually_eq_zero {s₀ : ℝ}
    (hw : ∀ x, s₀ < x → HasDerivAt w (w' x) x)
    (hw' : ∀ x, s₀ < x → HasDerivAt w' ((x + g x) * w x) x) (hgc : ContinuousOn g (Ioi s₀))
    (h0 : ∀ᶠ x in atTop, w x = 0) : EqOn w 0 (Ioi s₀) := by
  have hderiv : EqOn (deriv w) w' (Ioi s₀) := fun x hx ↦ (hw x hx).deriv
  have hderiv' (x : ℝ) (hx : x ∈ Ioi s₀) : HasDerivAt (deriv w) ((x + g x) * w x) x :=
    (hw' x hx).congr_of_eventuallyEq (hderiv.eventuallyEq_of_mem (Ioi_mem_nhds hx))
  obtain ⟨X, hX⟩ := eventually_atTop.1 h0
  have hX1 : X < max X s₀ + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  have hloc : w =ᶠ[𝓝 (max X s₀ + 1)] fun _ ↦ 0 := by
    filter_upwards [Ici_mem_nhds hX1] with x hx using hX x hx
  refine eqOn_zero_of_sturmLiouville (p := fun _ ↦ 1) (p' := fun _ ↦ 0)
    (q := fun x ↦ -(x + g x)) (x₀ := max X s₀ + 1) ordConnected_Ioi
    (fun x _ ↦ hasDerivAt_const x 1) (fun _ _ ↦ one_ne_zero) (by fun_prop)
    (fun x hx ↦ (hw x hx).differentiableAt) (fun x hx ↦ (hderiv' x hx).differentiableAt)
    (fun x hx ↦ ?_) ((le_max_right _ _).trans_lt (lt_add_one _)) (hX _ hX1.le) ?_
  · rw [(hderiv' x hx).deriv]
    ring
  · rw [hloc.deriv_eq, deriv_const]

end Linear

/-- **Uniqueness for Painlevé II with decaying boundary values.** Two solutions of
`q'' = x q + 2 q³` on a half-line `(s₀, ∞)` which are `O(Ai)` at `∞` and whose difference is `o(Ai)`
agree on `(s₀, ∞)`. -/
theorem eqOn_of_painleveII {q₁ q₂ : ℝ → ℝ} {s₀ : ℝ}
    (h₁ : ∀ x ∈ Ioi s₀, DifferentiableAt ℝ q₁ x)
    (h₁' : ∀ x ∈ Ioi s₀, HasDerivAt (deriv q₁) (x * q₁ x + 2 * q₁ x ^ 3) x)
    (h₂ : ∀ x ∈ Ioi s₀, DifferentiableAt ℝ q₂ x)
    (h₂' : ∀ x ∈ Ioi s₀, HasDerivAt (deriv q₂) (x * q₂ x + 2 * q₂ x ^ 3) x)
    (hO : q₁ =O[atTop] Real.airyAi) (ho : (fun x ↦ q₁ x - q₂ x) =o[atTop] Real.airyAi) :
    EqOn q₁ q₂ (Ioi s₀) := by
  -- The difference solves `w'' = (x + g) w`.
  let g : ℝ → ℝ := fun x ↦ 2 * (q₁ x ^ 2 + q₁ x * q₂ x + q₂ x ^ 2)
  have hw (x : ℝ) (hx : s₀ < x) : HasDerivAt (fun x ↦ q₁ x - q₂ x) (deriv q₁ x - deriv q₂ x) x :=
    (h₁ x hx).hasDerivAt.sub (h₂ x hx).hasDerivAt
  have hw' (x : ℝ) (hx : s₀ < x) :
      HasDerivAt (fun x ↦ deriv q₁ x - deriv q₂ x) ((x + g x) * (q₁ x - q₂ x)) x :=
    ((h₁' x hx).sub (h₂' x hx)).congr_deriv (by
      simp only [g]
      ring)
  have hO₂ : q₂ =O[atTop] Real.airyAi := (hO.sub ho.isBigO).congr_left fun x ↦ by simp
  have hg : g =O[atTop] fun x ↦ Real.airyAi x ^ 2 := by
    refine .const_mul_left (((hO.pow 2).add ?_).add (hO₂.pow 2)) 2
    simpa only [sq] using hO.mul hO₂
  have hgc : ContinuousOn g (Ioi s₀) := by
    have c₁ : ContinuousOn q₁ (Ioi s₀) := fun x hx ↦ (h₁ x hx).continuousAt.continuousWithinAt
    have c₂ : ContinuousOn q₂ (Ioi s₀) := fun x hx ↦ (h₂ x hx).continuousAt.continuousWithinAt
    fun_prop
  exact fun x hx ↦ sub_eq_zero.1
    (eqOn_zero_of_eventually_eq_zero hw hw' hgc (eventually_eq_zero hw hw' hg ho) hx)

/-- **Uniqueness of the Hastings–McLeod solution.** A solution `q` of the Painlevé II equation
`q'' = x q + 2 q³` on a half-line `(s₀, ∞)` with `q ~ Ai` at `∞` is the Hastings–McLeod function. -/
theorem eqOn_hastingsMcLeod {q : ℝ → ℝ} {s₀ : ℝ} (hq : ∀ x ∈ Ioi s₀, DifferentiableAt ℝ q x)
    (hq' : ∀ x ∈ Ioi s₀, HasDerivAt (deriv q) (x * q x + 2 * q x ^ 3) x)
    (h : q ~[atTop] Real.airyAi) : EqOn q hastingsMcLeod (Ioi s₀) :=
  eqOn_of_painleveII hq hq' (fun x _ ↦ differentiable_hastingsMcLeod x)
    (fun x _ ↦ hasDerivAt_deriv_hastingsMcLeod x) h.isBigO
    ((h.isLittleO.sub isEquivalent_hastingsMcLeod.isLittleO).congr_left fun x ↦ by simp)

/-- **Existence and uniqueness of the Hastings–McLeod solution.** There is exactly one solution of
the Painlevé II equation `q'' = x q + 2 q³` on the whole real line with `q ~ Ai` at `∞`. -/
theorem existsUnique_painleveII_isEquivalent_airyAi :
    ∃! q : ℝ → ℝ, Differentiable ℝ q ∧
      (∀ x, HasDerivAt (deriv q) (x * q x + 2 * q x ^ 3) x) ∧ q ~[atTop] Real.airyAi :=
  ⟨hastingsMcLeod, ⟨differentiable_hastingsMcLeod, hasDerivAt_deriv_hastingsMcLeod,
    isEquivalent_hastingsMcLeod⟩, fun _ ⟨h1, h2, h3⟩ ↦ funext fun x ↦
      eqOn_hastingsMcLeod (fun x _ ↦ h1 x) (fun x _ ↦ h2 x) h3 (sub_one_lt x)⟩

end TauCeti
