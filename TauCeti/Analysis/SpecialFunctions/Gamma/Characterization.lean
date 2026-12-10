/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic

/-!
# Characterizations of the Gamma function by its functional equation

The functional equation `F (z + 1) = z F z` has many solutions besides `Γ`: any product of `Γ`
with a `1`-periodic function is one. This file proves two theorems that single out `Γ` among
them by a growth condition, complementing Mathlib's Bohr–Mollerup theorem
`Real.eq_Gamma_of_log_convex`, which does so by log-convexity.

* **Wielandt's theorem** (`Complex.eq_mul_Gamma_of_isBounded`): a function `F` holomorphic on
  the right half-plane, with `F (z + 1) = z F z` there and bounded on the strip `1 ≤ Re z < 2`,
  is `F 1 · Γ` on the right half-plane.
* **The limit characterization** (`Real.eq_Gamma_of_tendsto_ratio`): a function `f` on the
  positive reals with `f 1 = 1`, `f (x + 1) = x f x` and `f (x + n) / (n ^ x f n) → 1` as
  `n → ∞` agrees with `Γ` at `x`.

The example `Γ(z) sin(2πz)`, which satisfies the functional equation and vanishes at `1`, shows
that the boundedness in Wielandt's theorem cannot be dropped.

## Implementation notes

Wielandt's theorem follows Remmert's proof. The difference `v = F - F 1 · Γ` satisfies the
functional equation and vanishes at `1`, so `g z = v (z + 1) / z` has a removable singularity at
`0` (filled in with `dslope`) and extends `v` to the half-plane `Re z > -1`. Since `g` satisfies the
functional equation there, `g (z + n) / (z (z + 1) ⋯ (z + n - 1))` continues it to an entire
function `V` with `V (z + 1) = z V z`. On the strip `0 ≤ Re z ≤ 1` the function `V` is bounded, and
`u z = V z · V (1 - z)` satisfies `u (z + 1) = - u z`. Hence `u` is a bounded entire function,
constant by Liouville's theorem, and its value is `u 1 = V 1 · V 0 = 0`. Since the ring of entire
functions has no zero divisors, `V = 0`.

The limit characterization compares the functional equation with Euler's limit
`Real.GammaSeq_tendsto_Gamma`: the hypotheses give
`f (x + n) / (n ^ x f n) = f x · (n / (n + x)) / GammaSeq x n` for `n ≥ 1`.

## References

* R. Remmert, *Classical Topics in Complex Function Theory*, Ch. 2, §2.4 (Wielandt's theorem
  and its proof).
* R. Beals, R. Wong, *Special Functions*, Theorem 2.4.1.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Theorem 1.9.4 (the limit
  characterization).
-/

public section

open Filter Set Topology

namespace Complex

/-- Continuation of `g` by `g (z + M) / (z (z + 1) ⋯ (z + M - 1))`. -/
private noncomputable def recExt (g : ℂ → ℂ) (M : ℕ) (z : ℂ) : ℂ :=
  g (z + M) / ∏ k ∈ Finset.range M, (z + k)

/-- The continuation formula with `M + 1` factors agrees with the one with `M` factors once the
recurrence `g (w + 1) = w g w` holds at `w = z + M` and the new factor `z + M` is nonzero. -/
private theorem recExt_succ {g : ℂ → ℂ} {a : ℝ} (hrec : ∀ z : ℂ, a < z.re → g (z + 1) = z * g z)
    {z : ℂ} {M : ℕ} (hzM : a < z.re + M) (hz : z + M ≠ 0) :
    recExt g (M + 1) z = recExt g M z := by
  have h := hrec (z + M) (by simpa using hzM)
  rw [recExt, recExt, Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, h, mul_comm _ (z + M),
    mul_div_mul_left _ _ hz]

/-- Any two admissible numbers of factors give the same value of the continuation formula. -/
private theorem recExt_eq_of_le {g : ℂ → ℂ} {a : ℝ}
    (hrec : ∀ z : ℂ, a < z.re → g (z + 1) = z * g z) {z : ℂ} {M M' : ℕ} (hzM : a < z.re + M)
    (hMM' : M ≤ M') (hz : ∀ k ∈ Finset.range M', z + k ≠ 0) :
    recExt g M' z = recExt g M z := by
  induction M', hMM' using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hzm : a < z.re + m := hzM.trans_le (by gcongr)
    rw [recExt_succ hrec hzm (hz m (by simp)),
      ih fun k hk ↦ hz k (Finset.mem_range.2 ((Finset.mem_range.1 hk).trans (by omega)))]

/-- A function holomorphic on a half-plane `a < Re z` with `a < 0`, satisfying
`g (z + 1) = z g z` there, continues to an entire function satisfying the same recurrence. -/
private theorem exists_differentiable_eqOn_of_add_one_eq_mul {g : ℂ → ℂ} {a : ℝ} (ha : a < 0)
    (hg : DifferentiableOn ℂ g {z | a < z.re}) (hrec : ∀ z : ℂ, a < z.re → g (z + 1) = z * g z) :
    ∃ V : ℂ → ℂ, Differentiable ℂ V ∧ (∀ z : ℂ, a < z.re → V z = g z) ∧
      ∀ z, V (z + 1) = z * V z := by
  -- `M` factors are admissible at `z` if `a < Re z + M` and none of the factors vanishes.
  have hN (z : ℂ) : a < z.re + ⌈-z.re⌉₊ ∧ ∀ k ∈ Finset.range ⌈-z.re⌉₊, z + k ≠ 0 := by
    refine ⟨by linarith [Nat.le_ceil (-z.re)], fun k hk h ↦ ?_⟩
    have hk' := Nat.lt_ceil.1 (Finset.mem_range.1 hk)
    have := congrArg re h
    simp only [add_re, natCast_re, zero_re] at this
    linarith
  have hV {z : ℂ} {M : ℕ} (hzM : a < z.re + M) (hz : ∀ k ∈ Finset.range M, z + k ≠ 0) :
      recExt g ⌈-z.re⌉₊ z = recExt g M z := by
    have hmax : ∀ k ∈ Finset.range (max M ⌈-z.re⌉₊), z + k ≠ 0 := by
      intro k hk
      rcases le_total M ⌈-z.re⌉₊ with h | h
      · exact (hN z).2 k (by simpa [max_eq_right h] using hk)
      · exact hz k (by simpa [max_eq_left h] using hk)
    rw [← recExt_eq_of_le hrec (hN z).1 (le_max_right _ _) hmax,
      recExt_eq_of_le hrec hzM (le_max_left _ _) hmax]
  have hopen : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const continuous_re
  have hVg (z : ℂ) (hz : a < z.re) : recExt g ⌈-z.re⌉₊ z = g z := by
    rw [hV (M := 0) (by simpa using hz) (by simp)]
    simp [recExt]
  have hdiff : Differentiable ℂ fun z ↦ recExt g ⌈-z.re⌉₊ z := by
    intro z₀
    obtain ⟨h₁, h₂⟩ := hN z₀
    -- Near `z₀` the continuation is given by the formula with `⌈-Re z₀⌉₊` factors.
    have hev : (fun z ↦ recExt g ⌈-z.re⌉₊ z) =ᶠ[𝓝 z₀] recExt g ⌈-z₀.re⌉₊ := by
      have h₁' : ∀ᶠ z : ℂ in 𝓝 z₀, a < z.re + ⌈-z₀.re⌉₊ :=
        (isOpen_lt continuous_const (continuous_re.add continuous_const)).mem_nhds h₁
      have h₂' : ∀ᶠ z : ℂ in 𝓝 z₀, ∀ k ∈ Finset.range ⌈-z₀.re⌉₊, z + k ≠ 0 :=
        (Finset.eventually_all _).2 fun k hk ↦
          (continuous_id.add continuous_const : Continuous fun w : ℂ ↦ w + k).continuousAt
            |>.eventually_ne (h₂ k hk)
      filter_upwards [h₁', h₂'] with z hz₁ hz₂ using hV hz₁ hz₂
    have hd : DifferentiableAt ℂ (fun z ↦ g (z + ⌈-z₀.re⌉₊) / ∏ k ∈ Finset.range ⌈-z₀.re⌉₊, (z + k))
        z₀ :=
      ((hg.differentiableAt (hopen.mem_nhds (by simpa using h₁))).comp z₀
        (differentiableAt_id.add_const _)).div
        (DifferentiableAt.fun_finsetProd fun k _ ↦ differentiableAt_id.add_const _)
        (Finset.prod_ne_zero_iff.2 h₂)
    exact hd.congr_of_eventuallyEq hev
  refine ⟨_, hdiff, hVg, fun z ↦ ?_⟩
  -- Both sides of the recurrence are entire and agree near `1`, where the continuation is `g`.
  have hagree : (fun z ↦ recExt g ⌈-(z + 1).re⌉₊ (z + 1)) =ᶠ[𝓝 1]
      fun z ↦ z * recExt g ⌈-z.re⌉₊ z := by
    filter_upwards [hopen.mem_nhds (show a < (1 : ℂ).re by simp; linarith)] with w (hw : a < w.re)
    rw [hVg w hw, hVg (w + 1) (by simp; linarith), hrec w hw]
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (fun w _ ↦ (hdiff.comp (differentiable_id.add_const 1)).analyticAt w)
    (fun w _ ↦ (differentiable_id.mul hdiff).analyticAt w) hagree) z

/-- An entire function `V` with `V (z + 1) = z V z` and `V 1 = 0` that is bounded on the strip
`0 ≤ Re z ≤ 1` vanishes identically. -/
private theorem eq_zero_of_add_one_eq_mul {V : ℂ → ℂ} (hV : Differentiable ℂ V)
    (hrec : ∀ z, V (z + 1) = z * V z) (h₁ : V 1 = 0)
    {C : ℝ} (hC : ∀ z : ℂ, z.re ∈ Icc 0 1 → ‖V z‖ ≤ C) : V = 0 := by
  set u : ℂ → ℂ := fun z ↦ V z * V (1 - z) with hu
  have hudiff : Differentiable ℂ u :=
    hV.mul (hV.comp ((differentiable_const 1).sub differentiable_id))
  have hanti (z : ℂ) : u (z + 1) = -u z := by
    have e₁ : u (z + 1) = V (z + 1) * V (-z) := by rw [hu]; ring_nf
    have e₂ : u z = V z * V (-z + 1) := by rw [hu]; ring_nf
    rw [e₁, e₂, hrec z, hrec (-z)]
    ring
  have hper : Function.Periodic (fun z ↦ ‖u z‖) 1 := fun z ↦ by simp [hanti z]
  -- By antiperiodicity, the bound on the strip `0 ≤ Re z ≤ 1` bounds `u` everywhere.
  have hbound (z : ℂ) : ‖u z‖ ≤ C * C := by
    have hz := hper.sub_int_mul_eq (x := z) ⌊z.re⌋
    simp only [mul_one] at hz
    rw [← hz]
    have hre : (z - ⌊z.re⌋).re ∈ Icc 0 1 := by
      simp only [sub_re, intCast_re, mem_Icc, sub_nonneg]
      exact ⟨Int.floor_le _, by linarith [Int.lt_floor_add_one z.re]⟩
    have hre' : (1 - (z - ⌊z.re⌋)).re ∈ Icc 0 1 := by
      simp only [sub_re, one_re, mem_Icc] at hre ⊢
      constructor <;> linarith [hre.1, hre.2]
    rw [hu, norm_mul]
    exact mul_le_mul (hC _ hre) (hC _ hre') (norm_nonneg _) ((norm_nonneg _).trans (hC _ hre))
  have hu0 (z : ℂ) : u z = 0 := by
    rw [hudiff.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
      ⟨C * C, forall_mem_range.2 hbound⟩) z 1]
    simp [hu, h₁]
  -- `V z₀ ≠ 0` would force `V = 0` near `1 - z₀`, hence everywhere.
  by_contra hne
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hne
  have hev : V =ᶠ[𝓝 (1 - z₀)] 0 := by
    have hcont : Tendsto (fun w ↦ 1 - w) (𝓝 (1 - z₀)) (𝓝 z₀) :=
      (continuous_sub_left (1 : ℂ)).tendsto' _ _ (sub_sub_cancel _ _)
    filter_upwards [hcont.eventually (hV.continuous.continuousAt.eventually_ne hz₀)] with w hw
    have := hu0 (1 - w)
    simp only [hu, sub_sub_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left hw
  exact hz₀ (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun w _ ↦ hV.analyticAt w)
    (fun w _ ↦ analyticAt_const) hev) z₀)

/-- A function `v` holomorphic on the right half-plane with `v (z + 1) = z v z` there and
`v 1 = 0` continues to an entire function satisfying the same recurrence. -/
private theorem exists_differentiable_eqOn_of_add_one_eq_mul_of_eq_zero {v : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v {z | 0 < z.re}) (hrec : ∀ z : ℂ, 0 < z.re → v (z + 1) = z * v z)
    (h₁ : v 1 = 0) :
    ∃ V : ℂ → ℂ, Differentiable ℂ V ∧ (∀ z : ℂ, 0 < z.re → V z = v z) ∧
      ∀ z, V (z + 1) = z * V z := by
  -- Removing the singularity of `v (w + 1) / w` at `0` extends `v` to `-1 < Re w`.
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ w, g w = dslope v 1 (w + 1) := ⟨_, fun _ ↦ rfl⟩
  have hgv (w : ℂ) (hw : 0 < w.re) : g w = v w := by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    rw [hg, dslope_of_ne _ (by simpa using hw0), slope_def_field, hrec w hw, h₁, sub_zero,
      add_sub_cancel_right, mul_div_cancel_left₀ _ hw0]
  have hgdiff : DifferentiableOn ℂ g {w | -1 < w.re} := by
    rw [show g = _ from funext hg]
    exact ((differentiableOn_dslope ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by simp))).2 hv).comp (differentiableOn_id.add_const 1) fun w (hw : -1 < w.re) ↦
        show 0 < (w + 1).re by simp; linarith
  have hgrec (w : ℂ) (hw : -1 < w.re) : g (w + 1) = w * g w := by
    rw [hgv _ (by simp; linarith)]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [h₁]
    · rw [hg, dslope_of_ne _ (by simpa using hw0), slope_def_field, h₁, sub_zero,
        add_sub_cancel_right, mul_div_cancel₀ _ hw0]
  obtain ⟨V, hVdiff, hVg, hVrec⟩ :=
    exists_differentiable_eqOn_of_add_one_eq_mul (by norm_num) hgdiff hgrec
  exact ⟨V, hVdiff, fun w hw ↦ (hVg w (by linarith)).trans (hgv w hw), hVrec⟩

/-- A continuous function `V` with `V (z + 1) = z V z` that is bounded on the strip
`1 ≤ Re z < 2` is bounded on the strip `0 ≤ Re z ≤ 1`. -/
private theorem exists_bound_of_add_one_eq_mul {V : ℂ → ℂ} (hV : Continuous V)
    (hrec : ∀ z, V (z + 1) = z * V z) {B : ℝ}
    (hB : ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖V z‖ ≤ B) :
    ∃ C, ∀ z : ℂ, z.re ∈ Icc 0 1 → ‖V z‖ ≤ C := by
  -- Away from `0` use `‖V z‖ = ‖V (z + 1)‖ / ‖z‖`; on the unit disc use continuity.
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hV.continuousOn
  refine ⟨max B C, fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.2 with hz1 | hz1
  · exact (hB z hz1.ge (by linarith)).trans (le_max_left _ _)
  rcases le_or_gt ‖z‖ 1 with hn | hn
  · exact (hC z (by simpa using hn)).trans (le_max_right _ _)
  have h := congrArg norm (hrec z)
  rw [norm_mul] at h
  have hle := hB (z + 1) (by simp; linarith [hz.1]) (by simp; linarith)
  refine le_trans ?_ (le_max_left _ _)
  nlinarith [norm_nonneg (V z)]

/-- **Wielandt's theorem.** A function `F` holomorphic on the right half-plane, satisfying the
functional equation `F (z + 1) = z F z` there and bounded on the strip `1 ≤ Re z < 2`, is a
constant multiple of the Gamma function: `F z = F 1 · Γ(z)` for `Re z > 0`. -/
theorem eq_mul_Gamma_of_isBounded {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.re})
    (hrec : ∀ z : ℂ, 0 < z.re → F (z + 1) = z * F z)
    (hb : Bornology.IsBounded (F '' {z | 1 ≤ z.re ∧ z.re < 2})) {z : ℂ} (hz : 0 < z.re) :
    F z = F 1 * Gamma z := by
  -- The difference `v = F - F 1 · Γ` solves the functional equation and vanishes at `1`.
  set v : ℂ → ℂ := fun w ↦ F w - F 1 * Gamma w with hv
  have hvdiff : DifferentiableOn ℂ v {w | 0 < w.re} :=
    hF.sub (DifferentiableOn.const_mul (fun w hw ↦
      (differentiableAt_Gamma w fun m h ↦ by
        have := congrArg re h; simp at this hw; linarith [m.cast_nonneg (α := ℝ)]
        ).differentiableWithinAt) _)
  have hvrec (w : ℂ) (hw : 0 < w.re) : v (w + 1) = w * v w := by
    simp only [hv, hrec w hw, Gamma_add_one w (fun h ↦ by simp [h] at hw)]
    ring
  have hv1 : v 1 = 0 := by simp [hv]
  obtain ⟨V, hVdiff, hVv, hVrec⟩ :=
    exists_differentiable_eqOn_of_add_one_eq_mul_of_eq_zero hvdiff hvrec hv1
  -- `V = v` is bounded on `1 ≤ Re w < 2`, since `F` is and `‖Γ‖ ≤ 1` there.
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hb
  have hVb (w : ℂ) (hw₁ : 1 ≤ w.re) (hw₂ : w.re < 2) : ‖V w‖ ≤ B + ‖F 1‖ := by
    have hΓ := norm_Gamma_le_one_of_re_mem_Icc ⟨hw₁, hw₂.le⟩
    calc ‖V w‖ ≤ ‖F w‖ + ‖F 1‖ * ‖Gamma w‖ := by
          rw [hVv w (by linarith), hv, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ B + ‖F 1‖ * 1 := by
        gcongr
        exact hB _ (mem_image_of_mem _ ⟨hw₁, hw₂⟩)
      _ = B + ‖F 1‖ := by ring
  obtain ⟨C, hC⟩ := exists_bound_of_add_one_eq_mul hVdiff.continuous hVrec hVb
  have hV0 := eq_zero_of_add_one_eq_mul hVdiff hVrec (by rw [hVv 1 (by simp), hv1]) hC
  have := (hVv z hz).symm.trans (congrFun hV0 z)
  simpa [hv, sub_eq_zero] using this

end Complex

namespace Real

/-- **The limit characterization of `Γ`.** If `f` satisfies `f 1 = 1` and the functional equation
`f (x + 1) = x f x` on the positive reals, then at every `x > 0` where
`f (x + n) / (n ^ x f n) → 1` as `n → ∞`, the value of `f` is `Γ(x)`. -/
theorem eq_Gamma_of_tendsto_ratio {f : ℝ → ℝ} (h₁ : f 1 = 1)
    (hrec : ∀ x : ℝ, 0 < x → f (x + 1) = x * f x) {x : ℝ} (hx : 0 < x)
    (hlim : Tendsto (fun n : ℕ ↦ f (x + n) / ((n : ℝ) ^ x * f n)) atTop (𝓝 1)) :
    f x = Gamma x := by
  have hfac (n : ℕ) : f (n + 1) = n.factorial := by
    induction n with
    | zero => simpa using h₁
    | succ n ih =>
      rw [Nat.cast_succ, hrec _ (by positivity), ih, Nat.factorial_succ]
      push_cast
      ring
  have hprod (n : ℕ) : f (x + n) = (∏ k ∈ Finset.range n, (x + k)) * f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hrec _ (by positivity), ih, Finset.prod_range_succ]
      ring
  -- For `n ≥ 1` the ratio is `f x · (n / (n + x)) / GammaSeq x n`.
  have heq : ∀ᶠ n : ℕ in atTop, f (x + n) / ((n : ℝ) ^ x * f n) =
      f x * ((n : ℝ) / (n + x)) / GammaSeq x n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hP : (∏ k ∈ Finset.range (m + 1), (x + k)) ≠ 0 :=
      (Finset.prod_pos fun k _ ↦ by positivity).ne'
    rw [hprod, GammaSeq, Finset.prod_range_succ _ (m + 1)]
    generalize ∏ k ∈ Finset.range (m + 1), (x + (k : ℝ)) = P at hP ⊢
    push_cast [Nat.factorial_succ, hfac]
    have hxm : (m : ℝ) + 1 + x ≠ 0 := by positivity
    have hm : ((m : ℝ) + 1) ^ x ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlim' : Tendsto (fun n : ℕ ↦ f x * ((n : ℝ) / (n + x)) / GammaSeq x n) atTop
      (𝓝 (f x * 1 / Gamma x)) :=
    (tendsto_const_nhds.mul (tendsto_natCast_div_add_atTop x)).div (GammaSeq_tendsto_Gamma x)
      (Gamma_pos_of_pos hx).ne'
  have h := tendsto_nhds_unique (hlim.congr' heq) hlim'
  field_simp [(Gamma_pos_of_pos hx).ne'] at h
  linarith

end Real
