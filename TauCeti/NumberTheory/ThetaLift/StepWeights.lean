/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.RowParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Step weights at top, thick, and thin places

The first row node depends on the kind of place. At a top it is the bottom weight plus a
rounded offset. At a thick place it is the rounded thick scale, with a possible nonnegative
correction for roots of unity. Elsewhere it is the rounded thin scale. The midpoints of the
resulting rows give step weights. Their uniform bounds control the ratios between step weights
and the cost of replacing the thick weights by a constant in Frobenius-restricted Riesz sums.

The weight construction follows the row conventions of Levent Alpöge's
[formalization][source], in particular the thick-place correction in `UpperTheory.MUQ`.
The midpoint convention is implemented by `TauCeti.ThetaRow.stepWeight`.

[source]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open Filter Real

namespace TauCeti.ThetaRow

/-- The first primed node at a place: the top bottom weight plus a rounded offset, the
rounded thick scale plus a correction, or the rounded thin scale. -/
noncomputable def initialNode {ι : Type*} (tops thick : Set ι) (bottom : ι → ℤ)
    (correction : ι → ℕ) (offset b w : ℝ) (τ : ι) : ℤ := by
  classical
  exact if τ ∈ tops then bottom τ + ⌊offset⌋
    else if τ ∈ thick then ⌈b⌉ + (correction τ : ℤ) else ⌈w⌉

/-- At a top, the initial node adds the rounded offset to the bottom weight. -/
@[simp] theorem initialNode_of_mem_top {ι : Type*} {tops : Set ι} (thick : Set ι)
    (bottom : ι → ℤ) (correction : ι → ℕ) (offset b w : ℝ) {τ : ι} (hτ : τ ∈ tops) :
    initialNode tops thick bottom correction offset b w τ = bottom τ + ⌊offset⌋ := by
  simp [initialNode, hτ]

/-- At a thick place that is not a top, the initial node is the thick scale rounded up
and increased by the correction. -/
@[simp] theorem initialNode_of_mem_thick {ι : Type*} {tops thick : Set ι}
    (bottom : ι → ℤ) (correction : ι → ℕ) (offset b w : ℝ) {τ : ι}
    (hn : τ ∉ tops) (hτ : τ ∈ thick) :
    initialNode tops thick bottom correction offset b w τ = ⌈b⌉ + (correction τ : ℤ) := by
  simp [initialNode, hn, hτ]

/-- At a thin place the initial node is just the thin scale rounded up. -/
@[simp] theorem initialNode_of_notMem_of_notMem {ι : Type*} {tops thick : Set ι}
    (bottom : ι → ℤ) (correction : ι → ℕ) (offset b w : ℝ) {τ : ι}
    (hn : τ ∉ tops) (ht : τ ∉ thick) :
    initialNode tops thick bottom correction offset b w τ = ⌈w⌉ := by
  simp [initialNode, hn, ht]

/-- The step weights above the chosen nodes stay in the thick cap interval at thick places,
and are at most `2 * b'` elsewhere. The same lower bound `w` works at all places. -/
theorem stepWeight_initialNode_bounds {ι : Type*} {tops thick : Set ι} (hd : Disjoint tops thick)
    {bottom : ι → ℤ} {correction : ι → ℕ} {S h : ℕ} {m : ℕ}
    {offset b b' w : ℝ} (hw : w ≤ b') (hwb : w ≤ b) (ho₀ : 0 ≤ offset)
    (hmargin : offset + (2 * (m : ℝ) * h + S + 1) ≤ b' / 2)
    (hbottom : ∀ τ ∈ tops, (bottom τ : ℝ) ∈ Set.Icc b' (3 * b' / 2))
    (hcorrection : ∀ τ ∈ thick, correction τ ≤ S) (i : Fin m) (τ : ι) :
    let v := (stepWeight (initialNode tops thick bottom correction offset b w τ) h i : ℝ)
    w ≤ v ∧ (τ ∈ thick → v ∈ Set.Icc b (b + (2 * (m : ℝ) * h + S) + 1)) ∧
      (τ ∉ thick → v ≤ 2 * b') := by
  have him : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hih : (2 * (i : ℝ) + 1) * h ≤ 2 * (m : ℝ) * h := by gcongr; linarith
  have hh : 0 ≤ (2 * (i : ℝ) + 1) * h := by positivity
  have hS : 0 ≤ (S : ℝ) := Nat.cast_nonneg _
  have hv : (stepWeight (initialNode tops thick bottom correction offset b w τ) h i : ℝ) =
      (initialNode tops thick bottom correction offset b w τ : ℝ) + (2 * (i : ℝ) + 1) * h := by
    simp only [stepWeight_def, primedNode_def, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast]
    ring
  dsimp only
  rw [hv]
  by_cases ht : τ ∈ tops
  · have hn := Set.disjoint_left.mp hd ht
    have H := hbottom τ ht
    have hf : 0 ≤ (⌊offset⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr ho₀
    simp only [initialNode_of_mem_top _ _ _ _ _ _ ht, Int.cast_add]
    exact ⟨by linarith [H.1], fun h ↦ (hn h).elim, fun _ ↦
      by linarith [H.2, Int.floor_le offset, hS]⟩
  by_cases hT : τ ∈ thick
  · have hc : (correction τ : ℝ) ≤ S := by exact_mod_cast hcorrection τ hT
    simp only [initialNode_of_mem_thick _ _ _ _ _ ht hT, Int.cast_add, Int.cast_natCast]
    have hbv : b ≤ (⌈b⌉ : ℝ) + correction τ + (2 * (i : ℝ) + 1) * h :=
      (Int.le_ceil b).trans (by linarith [Nat.cast_nonneg (α := ℝ) (correction τ)])
    exact ⟨hwb.trans hbv, fun _ ↦ ⟨hbv, by linarith [Int.ceil_lt_add_one b]⟩,
      fun hn ↦ (hn hT).elim⟩
  · simp only [initialNode_of_notMem_of_notMem _ _ _ _ _ ht hT]
    exact ⟨by linarith [Int.le_ceil w], fun h ↦ (hT h).elim,
      fun _ ↦ by linarith [Int.ceil_lt_add_one w, hS]⟩

private theorem stepWeight_polynomial_budget {x C : ℝ} (hx : 96 ≤ x) (hC : 0 ≤ C)
    {A m h S : ℕ} (hA : (A : ℝ) ≤ x ^ C) (hm : (m : ℝ) ≤ x ^ C)
    (hh : (h : ℝ) ≤ x ^ C) (hS : (S : ℝ) ≤ x ^ C) :
    12 * (A : ℝ) * (x + 1) * (2 * (m : ℝ) * h + S + 1) * x ≤ x ^ (3 * C + 3) := by
  let u := x ^ C
  have hx₀ : 0 < x := by linarith
  have hu : 1 ≤ u := one_le_rpow (by linarith) hC
  have hwidth : 2 * (m : ℝ) * h + S + 1 ≤ 4 * u ^ 2 := by
    have hmh : (m : ℝ) * h ≤ u * u := mul_le_mul hm hh (by positivity) (by positivity)
    have hu₂ : u ≤ u ^ 2 := by
      simpa only [pow_two] using le_mul_of_one_le_right (zero_le_one.trans hu) hu
    linarith [hS, hmh, hu₂]
  calc
    _ ≤ 12 * u * (2 * x) * (4 * u ^ 2) * x := by gcongr; linarith
    _ = 96 * (u ^ 3 * x ^ 2) := by ring
    _ ≤ x * (u ^ 3 * x ^ 2) := by gcongr
    _ = _ := by
      have he : 3 * C + 3 = C * 3 + 3 := by ring
      rw [he, rpow_add hx₀, rpow_mul hx₀.le, rpow_ofNat, rpow_ofNat]
      ring

private theorem eventually_stepWeight_scale_bounds {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ A : ℕ, 0 < A → (A : ℝ) ≤ x ^ C →
      let b := exp (x ^ ε)
      let X' := exp (x ^ (ε / 3))
      let b' := x * b / X'
      let w := b / ((A : ℝ) * X')
      √b ≤ w ∧ w ≤ b' ∧ b' ≤ b ∧ x ^ (3 * C + 3) ≤ √b := by
  have hnonneg (e : ℝ) : ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ e :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ rpow_nonneg hx _
  have hlog := ((isLittleO_log_rpow_atTop hε).const_mul_left (3 * C + 3)).eventually_le_mul
    (by norm_num : (0 : ℝ) < 1 / 4) (hnonneg ε)
  have hlog' := (isLittleO_log_rpow_atTop (by positivity : 0 < ε / 3)).eventually_le_mul
    one_pos (hnonneg (ε / 3))
  have hsmall := eventually_const_mul_rpow_le_rpow (by linarith : ε / 3 < ε) 4
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog, hlog', hsmall] with x hx hlog hlog' hsmall
  intro A hA hAx b X' b' w
  have hx₀ := zero_lt_one.trans_le hx
  have hA₁ : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hpoly : x ^ (3 * C + 3) ≤ exp (x ^ ε / 4) := by
    rw [← exp_log (rpow_pos_of_pos hx₀ _), log_rpow hx₀]
    exact exp_le_exp.mpr (by linarith)
  have hsqrt : √b = exp (x ^ ε / 2) := by
    dsimp only [b]
    rw [sqrt_eq_rpow, ← exp_mul]
    congr 1
    ring
  have hX' : x ≤ X' := by
    rw [← exp_log hx₀]
    exact exp_le_exp.mpr (by simpa using hlog')
  -- The group order and the smaller exponential fit in two quarters of the main exponent.
  have hAb : (A : ℝ) * X' ≤ exp (x ^ ε / 2) := calc
    _ ≤ exp (x ^ ε / 4) * exp (x ^ ε / 4) :=
      mul_le_mul (hAx.trans ((rpow_le_rpow_of_exponent_le hx (by linarith)).trans hpoly))
        (exp_le_exp.mpr (by linarith)) (exp_pos _).le (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, hpoly.trans ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < (A : ℝ) * X')).mpr
    rw [hsqrt]
    calc
      _ ≤ exp (x ^ ε / 2) * exp (x ^ ε / 2) := by gcongr
      _ = b := by rw [← exp_add]; simp [b]
  · dsimp only [w, b']
    rw [← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_self (exp_pos _).le hA₁).trans (le_mul_of_one_le_left (exp_pos _).le hx))
      (exp_pos _).le
  · apply (div_le_iff₀ (exp_pos _)).mpr
    exact (mul_le_mul_of_nonneg_right hX' (exp_pos _).le).trans_eq (mul_comm ..)
  · rw [hsqrt]
    exact exp_le_exp.mpr (by linarith [rpow_pos_of_pos hx₀ ε])

/-- At the stretched-exponential scales of the chain, the step-weight and thick-cap bounds
hold uniformly for polynomially bounded group order `A`, length `m`, half-spacing `h`, and
correction bound `S`. The total width including rounding is at most `w / x`, the thick-cap
replacement cost is at most `b / x`, and any step weight is at most the cutoff `X''` times
any other. The threshold is independent of the places and the choice of bottom weights. -/
theorem eventually_stepWeight_initialNode_bounds {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ {ι : Type*} (tops thick : Set ι), Disjoint tops thick →
      ∀ (A m h S : ℕ), 0 < A → (A : ℝ) ≤ x ^ D → (m : ℝ) ≤ x ^ D →
        (h : ℝ) ≤ x ^ D → (S : ℝ) ≤ x ^ D →
      let b := exp (x ^ ε)
      let X' := exp (x ^ (ε / 3))
      let b' := x * b / X'
      let X'' := x * (A : ℝ) * X'
      let w := b / ((A : ℝ) * X')
      let θ := 2 * (m : ℝ) * h + S
      ∀ (bottom : ι → ℤ) (correction : ι → ℕ),
        (∀ τ ∈ tops, (bottom τ : ℝ) ∈ Set.Icc b' (3 * b' / 2)) →
        (∀ τ ∈ thick, correction τ ≤ S) →
        let weight (i : Fin m) (τ : ι) :=
          (stepWeight (initialNode tops thick bottom correction (b' / x) b w τ) h i : ℝ)
        √b ≤ w ∧ θ + 1 ≤ w / x ∧ 12 * (A : ℝ) * (x + 1) * (θ + 1) ≤ b / x ∧
        (∀ i τ, weight i τ ∈ Set.Icc (√b) (2 * b) ∧
          (τ ∈ thick → weight i τ ∈ Set.Icc b (b + θ + 1)) ∧
          (τ ∉ thick → weight i τ ≤ 2 * b')) ∧
        ∀ i j τ σ, weight i τ ≤ X'' * weight j σ := by
  let C := max D 0
  have hC : 0 ≤ C := le_max_right ..
  filter_upwards [eventually_ge_atTop (96 : ℝ), eventually_stepWeight_scale_bounds hε hC]
    with x hx hscales
  intro ι tops thick hd A m h S hA hAx hmx hhx hSx b X' b' X'' w θ
    bottom correction hbottom hc weight
  have hx₀ : 0 < x := by linarith
  have hDC : x ^ D ≤ x ^ C := rpow_le_rpow_of_exponent_le (by linarith) (le_max_left ..)
  obtain ⟨hw, hwb', hbb, hpoly⟩ := hscales A hA (hAx.trans hDC)
  have hcost : 12 * (A : ℝ) * (x + 1) * (θ + 1) * x ≤ √b :=
    (stepWeight_polynomial_budget hx hC (hAx.trans hDC) (hmx.trans hDC) (hhx.trans hDC)
      (hSx.trans hDC)).trans hpoly
  have hscale : 1 ≤ 12 * (A : ℝ) * (x + 1) := by
    have hA₁ : 1 ≤ (A : ℝ) := by exact_mod_cast hA
    calc
      (1 : ℝ) ≤ 12 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have hwidth : (θ + 1) * x ≤ √b := calc
    _ ≤ (12 * (A : ℝ) * (x + 1)) * ((θ + 1) * x) :=
      le_mul_of_one_le_left (by positivity) hscale
    _ = _ := (mul_assoc ..).symm
    _ ≤ _ := hcost
  have hmargin : 4 * (θ + 1) ≤ b' := calc
    _ ≤ (θ + 1) * x := by rw [mul_comm 4]; gcongr; linarith
    _ ≤ _ := hwidth.trans (hw.trans hwb')
  have hwidth' : θ + 1 ≤ b' / 4 := by linarith
  have hb' : 0 < b' := by positivity
  have hoffset : b' / x ≤ b' / 4 :=
    (div_le_div_iff_of_pos_left hb' hx₀ (by norm_num)).mpr (by linarith)
  have hnodes (i : Fin m) (τ : ι) := stepWeight_initialNode_bounds hd hwb' (hwb'.trans hbb)
    (by positivity : 0 ≤ b' / x) (by linarith [hoffset, hwidth'] : b' / x + (θ + 1) ≤ b' / 2)
    hbottom hc i τ
  have hupper (i : Fin m) (τ : ι) : weight i τ ≤ 2 * b := by
    by_cases hτ : τ ∈ thick
    · have hsize : b + θ + 1 ≤ 2 * b := by linarith
      exact ((hnodes i τ).2.1 hτ).2.trans hsize
    · exact ((hnodes i τ).2.2 hτ).trans (by linarith)
  refine ⟨hw, (le_div_iff₀ hx₀).mpr (hwidth.trans hw),
    (le_div_iff₀ hx₀).mpr (hcost.trans (hw.trans (hwb'.trans hbb))),
    fun i τ ↦ ⟨⟨hw.trans (hnodes i τ).1, hupper i τ⟩, (hnodes i τ).2⟩, fun i j τ σ ↦ ?_⟩
  have hmul : X'' * w = x * b := by
    dsimp only [X'', w]
    rw [mul_assoc x (A : ℝ) X', mul_assoc x,
      mul_div_cancel₀ _ (by positivity : (A : ℝ) * X' ≠ 0)]
  calc
    _ ≤ 2 * b := hupper i τ
    _ ≤ x * b := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = X'' * w := hmul.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hnodes j σ).1 (by positivity)

end TauCeti.ThetaRow
