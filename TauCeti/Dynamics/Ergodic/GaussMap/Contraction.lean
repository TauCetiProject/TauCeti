/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.GaussMap.Transfer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lipschitz contraction of the normalized Gauss transfer

The branch values decrease with the branch index, and the mass of each initial segment
decreases with the argument. Finite summation by parts therefore shows that the normalized
transfer reverses monotonicity. Applying it to the two increasing functions `M x ± g x`
reduces the Lipschitz estimate to the case of the identity function.

For that case we differentiate finite sums of `(1 + x) / (n + 1 + x)^2`. The tail admits
a telescoping lower bound, so a linear correction makes each partial sum increasing.
Passing to the limit gives a contraction factor of 9/10, without interchanging an infinite
sum with a derivative.
-/

@[expose] public section

open Set Filter Topology

namespace TauCeti.Gauss

private noncomputable def prefixMass (n : ℕ) (x : ℝ) : ℝ := n / (n + 1 + x)

private theorem prefixMass_succ (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    prefixMass (n + 1) x = prefixMass n x + w n x := by
  have h₁ : 0 < (n : ℝ) + 1 + x := by positivity
  have h₂ : 0 < (n : ℝ) + 2 + x := by positivity
  simp only [prefixMass, w, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  field_simp [h₁.ne', h₂.ne']
  ring

/-- Every finite initial sum of the normalized transfer reverses a increasing
observable nonnegative at zero on the closed unit interval. -/
theorem sum_w_mul_antitone {g : ℝ → ℝ} (hg : MonotoneOn g (Icc 0 1)) (h0 : 0 ≤ g 0)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) (N : ℕ) :
    ∑ n ∈ Finset.range N, w n y * g (v n y) ≤ ∑ n ∈ Finset.range N, w n x * g (v n x) := by
  have hx0 := hx.1
  have hy0 := hy.1
  let f (n : ℕ) := g (v n y)
  let D (n : ℕ) := prefixMass n x - prefixMass n y
  have hD (n : ℕ) : 0 ≤ D n := by
    apply sub_nonneg.mpr
    unfold prefixMass
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  have hstep (n : ℕ) : f (n + 1) ≤ f n := by
    apply hg (v_mem_Icc _ hy) (v_mem_Icc _ hy)
    unfold v
    push_cast
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hbound (n : ℕ) :
      D n * f n ≤ ∑ j ∈ Finset.range n, (w j x - w j y) * f j := by
    induction n with
    | zero => simp [D, prefixMass]
    | succ n ih =>
      have he : D (n + 1) = D n + (w n x - w n y) := by
        simp only [D, prefixMass_succ n hx0, prefixMass_succ n hy0]
        ring
      rw [Finset.sum_range_succ]
      calc
        _ ≤ D (n + 1) * f n := mul_le_mul_of_nonneg_left (hstep n) (hD _)
        _ = D n * f n + (w n x - w n y) * f n := by rw [he, add_mul]
        _ ≤ _ := add_le_add_left ih _
  have hf : 0 ≤ f N := h0.trans (hg (by simp : (0 : ℝ) ∈ Icc 0 1)
    (v_mem_Icc N hy) (v_mem_Icc N hy).1)
  have hh := (mul_nonneg (hD N) hf).trans (hbound N)
  simp only [sub_mul, Finset.sum_sub_distrib, sub_nonneg] at hh
  refine hh.trans (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ ?_)
  · apply hg (v_mem_Icc n hy) (v_mem_Icc n hx)
    unfold v
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  · exact w_nonneg n hx

/-- A lower telescoping comparison for the tail starting at t = 6. -/
theorem tail_step_le {t x : ℝ} (ht : 6 ≤ t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1/t - 2/t^2) - (1/(t+1) - 2/(t+1)^2) ≤ (t-2*(1+x))/t^3 := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  calc
    _ ≤ (t - 4) / t^3 := by
      have hid : (t-4)/t^3 - ((1/t - 2/t^2) - (1/(t+1) - 2/(t+1)^2)) =
          (t^2-5*t-4)/(t^3*(t+1)^2) := by
        field_simp [ht0.ne', ht1.ne']
        ring
      apply sub_nonneg.mp
      rw [hid]
      exact div_nonneg (by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)]) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [hx.2]) (by positivity)

/-- The first two signed contributions together are bounded below by minus one. -/
theorem leading_pair_ge_neg_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    -1 ≤ -1/(1+x)^2 - x/(2+x)^3 := by
  have hx0 := hx.1
  have h1 : 0 < 1+x := by linarith
  have h2 : 0 < 2+x := by linarith
  have hden : (1+x)^2 ≤ (2+x)^3 := by
    nlinarith [sq_nonneg x, pow_nonneg hx0 3]
  have hsmall := div_le_div_of_nonneg_left hx0 (sq_pos_of_pos h1) hden
  have hbase : -1 ≤ -1/(1+x)^2 - x/(1+x)^2 := by
    rw [← sub_div, le_div_iff₀ (sq_pos_of_pos h1)]
    nlinarith [sq_nonneg x]
  linarith only [hbase, hsmall]

/-- The surviving endpoint of the telescoping comparison contributes at least 1/10. -/
theorem tail_endpoint_ge_tenth {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1/10 ≤ 1/(6+x) - 2/(6+x)^2 := by
  have h : 0 < 6+x := by linarith [hx.1]
  have he : 1/(6+x) - 2/(6+x)^2 = (4+x)/(6+x)^2 := by
    field_simp [h.ne']
    ring
  rw [he, le_div_iff₀ (sq_pos_of_pos h)]
  nlinarith [hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

private noncomputable def piece (n : ℕ) (x : ℝ) : ℝ :=
  (1 + x) / ((n : ℝ) + 1 + x)^2
private noncomputable def slope (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1 + x - 2 * (1+x)) / ((n : ℝ) + 1 + x)^3

private theorem hasDerivAt_piece (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivAt (piece n) (slope n x) x := by
  have hx0 := hx.1
  have h : (n : ℝ) + 1 + x ≠ 0 := by positivity
  unfold piece slope
  convert ((hasDerivAt_id' x).const_add 1).div
    (((hasDerivAt_id' x).const_add ((n : ℝ)+1)).pow 2) (pow_ne_zero 2 h) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem slope_prefix {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    -1 ≤ ∑ n ∈ Finset.range 5, slope n x := by
  have hx0 := hx.1
  have a : slope 0 x = -1/(1+x)^2 := by
    norm_num [slope]
    field_simp
    ring
  have b : slope 1 x = -x/(2+x)^3 := by
    norm_num [slope]
    ring
  have c (n : ℕ) (hn : 2 ≤ n) : 0 ≤ slope n x := by
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (by linarith [hx.2] : 0 ≤ (n : ℝ) + 1 + x - 2*(1+x)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, a, b]
  rw [neg_div ((2+x)^3)]
  linarith only [c 2 (by decide), c 3 (by decide), c 4 (by decide), leading_pair_ge_neg_one hx]

private noncomputable def R (t : ℝ) : ℝ := 1/t - 2/t^2

private theorem slope_sum (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    -(9/10) - R (N+6+x) ≤ ∑ n ∈ Finset.range (N+5), slope n x := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_add, R]
    linarith only [slope_prefix hx, tail_endpoint_ge_tenth hx]
  | succ N ih =>
    rw [show N.succ + 5 = (N+5)+1 by omega, Finset.sum_range_succ, Nat.cast_succ,
      show (N : ℝ)+1+6+x = (N+6+x)+1 by ring]
    have h : R (N+6+x) - R (N+6+x+1) ≤ slope (N+5) x := by
      unfold slope
      rw [Nat.cast_add, Nat.cast_ofNat, show (N : ℝ) + 5 + 1 + x = N + 6 + x by ring]
      exact tail_step_le (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) N]) hx
    linarith only [ih,h]

private theorem partial_monotone (N : ℕ) :
    MonotoneOn (fun x ↦ (∑ n ∈ Finset.range (N+5), piece n x) + (9/10 + 1/((N : ℝ)+6))*x)
      (Set.Icc 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
      HasDerivAt (fun y ↦ (∑ n ∈ Finset.range (N+5), piece n y) + (9/10 + 1/((N : ℝ)+6))*y)
        ((∑ n ∈ Finset.range (N+5), slope n x) + (9/10 + 1/((N : ℝ)+6))) x := by
    simpa only [mul_one] using (HasDerivAt.fun_sum (u := Finset.range (N+5))
      (A := piece) (A' := fun n ↦ slope n x) (fun n _ ↦ hasDerivAt_piece n hx)).fun_add
        ((hasDerivAt_id' x).const_mul (9/10 + 1/((N : ℝ)+6)))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  have h : R (N+6+x) ≤ 1 / ((N : ℝ)+6) :=
    (sub_le_self _ (div_nonneg (by norm_num) (sq_nonneg _))).trans
      (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right hx'.1))
  linarith only [slope_sum N hx', h]

private theorem hasSum_piece {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasSum (fun n ↦ piece n x) (normalizedGaussTransfer id x + 1) := by
  have hx0 := hx.1
  have h := (summable_w_mul_comp (g := id) continuousOn_id hx).hasSum.add (hasSum_w hx)
  refine h.congr_fun ?_
  intro n
  simp only [piece, w, v, id_eq]
  have h₁ : (n : ℝ)+1+x ≠ 0 := by positivity
  have h₂ : (n : ℝ)+2+x ≠ 0 := by positivity
  field_simp
  ring

private theorem corrected_limit {x : ℝ} (hx : x ∈ Icc 0 1) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range (N+5), piece n x) + (9/10 + 1/((N : ℝ)+6))*x)
      atTop (𝓝 (normalizedGaussTransfer id x + 1 + (9/10)*x)) := by
  have ht := (hasSum_piece hx).tendsto_sum_nat.comp (tendsto_add_atTop_nat 5)
  have he : Tendsto (fun n : ℕ ↦ 1/((n : ℝ)+6)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 6 tendsto_natCast_atTop_atTop).const_div_atTop 1
  simpa only [add_zero, Function.comp_def] using
    ht.add (((tendsto_const_nhds (x := (9/10 : ℝ))).add he).mul_const x)

/-- The mean inverse branch value decreases by at most nine tenths of the input increment. -/
theorem mean_decrease_le {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) :
    normalizedGaussTransfer id x - normalizedGaussTransfer id y ≤ 9/10*(y-x) := by
  have h := le_of_tendsto_of_tendsto (corrected_limit hx) (corrected_limit hy)
    (Eventually.of_forall fun N ↦ partial_monotone N hx hy hxy)
  linarith

/-- Normalized transfer reverses monotonicity on the closed unit interval. -/
theorem transfer_antitone {g : ℝ → ℝ}
    (hm : MonotoneOn g (Icc 0 1)) : AntitoneOn (normalizedGaussTransfer g) (Icc 0 1) := by
  intro x hx y hy hxy
  let f (z : ℝ) := g z - g 0
  have hf : MonotoneOn f (Icc 0 1) := fun _ ha _ hb hab ↦ by unfold f; linarith [hm ha hb hab]
  have hs (z : ℝ) (hz : z ∈ Icc 0 1) :
      HasSum (fun n ↦ w n z * f (v n z)) (normalizedGaussTransfer g z - g 0) := by
    have hg : Summable (fun n ↦ w n z * g (v n z)) := by
      let C := max |g 0| |g 1|
      refine Summable.of_norm_bounded ((hasSum_w hz).summable.mul_right C) fun n ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (w_nonneg n hz), Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (w_nonneg n hz)
      have hv := v_mem_Icc n hz
      have h₀ : |g 0| ≤ C := le_max_left _ _
      have h₁ : |g 1| ≤ C := le_max_right _ _
      exact abs_le.mpr ⟨(abs_le.mp h₀).1.trans (hm (by simp) hv hv.1),
        (hm hv (by simp) hv.2).trans (abs_le.mp h₁).2⟩
    simpa only [normalizedGaussTransfer, f, mul_sub, one_mul] using
      hg.hasSum.sub ((hasSum_w hz).mul_right (g 0))
  have hh := le_of_tendsto_of_tendsto (hs y hy).tendsto_sum_nat (hs x hx).tendsto_sum_nat
      (Eventually.of_forall fun N ↦ sum_w_mul_antitone hf (sub_nonneg.mpr le_rfl) hx hy hxy N)
  linarith

private theorem transfer_affine {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (a b : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    normalizedGaussTransfer (fun t ↦ a*t + b*g t) x =
      a * normalizedGaussTransfer id x + b * normalizedGaussTransfer g x := by
  have hh := ((summable_w_mul_comp (g := id) continuousOn_id hx).hasSum.mul_left a).add
    ((summable_w_mul_comp hg hx).hasSum.mul_left b)
  refine HasSum.tsum_eq (hh.congr_fun ?_)
  intro n
  simp only [id_eq]
  ring

private theorem lip_of_abs {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ M * |x - y|) :
    LipschitzOnWith ⟨M,hM⟩ f (Icc 0 1) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  exact h x hx y hy

private theorem nonneg_of_lip {g : ℝ → ℝ} {M : ℝ}
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ M * |x - y|) :
    0 ≤ M := by
  simpa using (abs_nonneg _).trans (hl 1 (by simp) 0 (by simp))

private theorem contraction_ordered {g : ℝ → ℝ} {M : ℝ}
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ M * |x - y|)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) :
    |normalizedGaussTransfer g x - normalizedGaussTransfer g y| ≤ 9/10*M*(y-x) := by
  have hM := nonneg_of_lip hl
  have hg := (lip_of_abs hM hl).continuousOn
  have he (b : ℝ) (hb : |b| ≤ 1) :
      M * normalizedGaussTransfer id y + b * normalizedGaussTransfer g y ≤
        M * normalizedGaussTransfer id x + b * normalizedGaussTransfer g x := by
    let f (z : ℝ) := M*z + b*g z
    have hm : MonotoneOn f (Icc 0 1) := by
      intro u hu v hv huv
      have hh := hl v hv u hu
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hh
      have h := (mul_le_mul_of_nonneg_right hb (abs_nonneg (g v - g u))).trans
        ((one_mul _).le.trans hh)
      rw [← abs_mul] at h
      unfold f
      linarith only [(abs_le.mp h).1]
    rw [← transfer_affine hg M b hy, ← transfer_affine hg M b hx]
    exact transfer_antitone hm hx hy hxy
  have hm := mul_le_mul_of_nonneg_left (mean_decrease_le hx hy hxy) hM
  exact abs_le.mpr ⟨by linarith only [hm, he 1 (by norm_num)],
    by linarith only [hm, he (-1) (by norm_num)]⟩

/-- A Lipschitz bound contracts on the whole closed interval, including both endpoints. -/
theorem transfer_lipschitz_contraction {g : ℝ → ℝ} {M : ℝ}
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ M * |x - y|)
    (x : ℝ) (hx : x ∈ Icc 0 1) (y : ℝ) (hy : y ∈ Icc 0 1) :
    |normalizedGaussTransfer g x - normalizedGaussTransfer g y| ≤ 9/10*M * |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact contraction_ordered hl hx hy h
  · rw [abs_sub_comm (normalizedGaussTransfer g x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact contraction_ordered hl hy hx h

/-- Each transfer reduces the Lipschitz bound by a factor of nine tenths. -/
theorem iterate_lipschitz_contraction {g : ℝ → ℝ} {M : ℝ}
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ M * |x - y|) (n : ℕ) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(normalizedGaussTransfer^[n] g) x - (normalizedGaussTransfer^[n] g) y| ≤
        (9/10)^n*M * |x - y| := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    intro x hx y hy
    have h := transfer_lipschitz_contraction ih x hx y hy
    simpa only [Function.iterate_succ_apply', pow_succ', mul_assoc] using h

end TauCeti.Gauss
