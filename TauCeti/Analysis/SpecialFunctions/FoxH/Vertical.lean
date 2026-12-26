/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Affine

/-!
# Fox `H` kernels on vertical strips and lines

The Mellin–Barnes kernel `K(s)` of a Fox `H`-function is a ratio of products of factors
`Γ(b + β s)`, `Γ(1 - a - α s)` with positive weights. By Stirling's formula each factor with weight
`λ` has size `|Im s| ^ e e^{∓π λ |Im s| / 2}` on vertical strips, with the sign `-` in the numerator
and `+` in the denominator, so the kernel decays at the rate `πΔ/2`, where `Δ` is
`TauCeti.FoxHParams.delta`. This file proves the two forms of this estimate on which the contour
integrals defining Fox `H`- and Meijer `G`-functions rest:

* the **strip bound**: on a strip `u ≤ Re s ≤ v`, at distance at least `η > 0` from every pole,
  `‖K(s)‖ ≤ C (1 + |Im s|) ^ K e^{-πΔ |Im s| / 2}`;
* the **size on vertical lines**: on the line `Re s = σ`, with
  `γ(σ) = Re (Σ b_j - Σ a_j) + σ κ + (p - q) / 2` (`TauCeti.FoxHParams.verticalExponent`),
  `‖K(σ ± τ i)‖ / (τ ^ γ(σ) e^{-πΔτ/2})` tends to a positive limit as `τ → +∞`.

The two limits need not be equal: they differ through factors such as `e^{∓π Im b / 2}`.

## Main declarations

* `TauCeti.FoxHParams.verticalExponent`: the exponent `γ(σ)`.
* `TauCeti.FoxHParams.exists_norm_foxHKernel_le`: the strip bound.
* `TauCeti.FoxHParams.tendsto_norm_foxHKernel_vertical`: the size on vertical lines.

## References

* R. B. Paris, D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press,
  2001, (2.4.4), p. 64.
* A. P. Prudnikov, Yu. A. Brychkov, O. I. Marichev, *Integrals and Series*, vol. 3, Gordon and
  Breach, 1990, p. 627.
-/

public section

noncomputable section

open Complex Real Filter Set Topology

namespace TauCeti

namespace FoxHParams

variable (P : FoxHParams)

/-- The exponent `γ(σ) = Re (Σ b_j - Σ a_j) + σ κ + (p - q) / 2` of `|Im s|` in the size of the
kernel on the vertical line `Re s = σ`, where `p` and `q` are the numbers of `a`'s and `b`'s. -/
def verticalExponent (σ : ℝ) : ℝ :=
  (((P.bTop ++ P.bBot).map Prod.fst).sum - ((P.aTop ++ P.aBot).map Prod.fst).sum).re +
    σ * P.kappa + (((P.aTop ++ P.aBot).length : ℝ) - (P.bTop ++ P.bBot).length) / 2

theorem verticalExponent_def (σ : ℝ) :
    P.verticalExponent σ =
      (((P.bTop ++ P.bBot).map Prod.fst).sum - ((P.aTop ++ P.aBot).map Prod.fst).sum).re +
        σ * P.kappa + (((P.aTop ++ P.aBot).length : ℝ) - (P.bTop ++ P.bBot).length) / 2 :=
  (rfl)

/-! ### The strip bound -/

/-- `f` is bounded on `S` by `C (1 + |Im s|) ^ K e^{r |Im s|}` for some `C ≥ 0` and `K : ℕ`. -/
private def StripBound (S : Set ℂ) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C ≥ 0, ∃ K : ℕ, ∀ s ∈ S, ‖f s‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (r * |s.im|)

/-- Strip bounds multiply, adding the exponential rates. -/
private theorem StripBound.mul {S : Set ℂ} {r r' : ℝ} {f g : ℂ → ℂ} (hf : StripBound S r f)
    (hg : StripBound S r' g) : StripBound S (r + r') fun s => f s * g s := by
  obtain ⟨C, hC, K, hf⟩ := hf
  obtain ⟨C', hC', K', hg⟩ := hg
  refine ⟨C * C', mul_nonneg hC hC', K + K', fun s hs => ?_⟩
  rw [norm_mul]
  calc ‖f s‖ * ‖g s‖
      ≤ (C * (1 + |s.im|) ^ K * Real.exp (r * |s.im|)) *
          (C' * (1 + |s.im|) ^ K' * Real.exp (r' * |s.im|)) :=
        mul_le_mul (hf s hs) (hg s hs) (norm_nonneg _) (by positivity)
    _ = C * C' * (1 + |s.im|) ^ (K + K') * Real.exp ((r + r') * |s.im|) := by
        rw [pow_add, add_mul, Real.exp_add]
        ring

/-- A product over a list of factors with strip bounds has a strip bound, with the sum of the
rates. -/
private theorem StripBound.list_prod {ι : Type*} {S : Set ℂ} (L : List ι) (r : ι → ℝ)
    (f : ι → ℂ → ℂ) (h : ∀ x ∈ L, StripBound S (r x) (f x)) :
    StripBound S (L.map r).sum fun s => (L.map (f · s)).prod := by
  induction L with
  | nil => exact ⟨1, zero_le_one, 0, fun s _ => by simp⟩
  | cons x L ih =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons] using
      (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

variable {P}

/-- At distance at least `η` from the left poles, `‖b + β s + n‖ ≥ β η` for every factor
`Γ(b + β s)` of the group `bTop`. -/
private theorem le_norm_add_mul_add_natCast {η : ℝ} {s : ℂ}
    (hs : ∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖) {x : ℂ × ℝ} (hx : x ∈ P.bTop) (n : ℕ) :
    x.2 * η ≤ ‖x.1 + x.2 * s + n‖ := by
  have hβ := P.bTop_pos hx
  have hβ' : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  have he : x.1 + x.2 * s + n = x.2 * (s - -(x.1 + n) / x.2) := by
    field_simp
    ring
  rw [he, norm_mul, norm_real, Real.norm_of_nonneg hβ.le]
  exact mul_le_mul_of_nonneg_left (hs _ (Or.inl (mem_leftPoles_iff.2 ⟨x, hx, n, rfl⟩))) hβ.le

/-- At distance at least `η` from the right poles, `‖1 - a - α s + n‖ ≥ α η` for every factor
`Γ(1 - a - α s)` of the group `aTop`. -/
private theorem le_norm_one_sub_sub_mul_add_natCast {η : ℝ} {s : ℂ}
    (hs : ∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖) {x : ℂ × ℝ} (hx : x ∈ P.aTop) (n : ℕ) :
    x.2 * η ≤ ‖1 - x.1 + ((-x.2 : ℝ) : ℂ) * s + n‖ := by
  have hα := P.aTop_pos hx
  have hα' : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  have he : 1 - x.1 + ((-x.2 : ℝ) : ℂ) * s + n = -(x.2 * (s - (1 - x.1 + n) / x.2)) := by
    field_simp
    push_cast
    ring
  rw [he, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hα.le]
  exact mul_le_mul_of_nonneg_left (hs _ (Or.inr (mem_rightPoles_iff.2 ⟨x, hx, n, rfl⟩))) hα.le

variable (P)

/-- The rates of the four groups of factors add up to `-πΔ/2`. -/
private theorem sum_rates_eq :
    (P.bTop.map fun x => -(π / 2) * x.2).sum + (P.aTop.map fun x => -(π / 2) * x.2).sum +
        (P.bBot.map fun x => π / 2 * x.2).sum + (P.aBot.map fun x => π / 2 * x.2).sum =
      -(π / 2) * P.delta := by
  simp only [List.sum_map_mul_left, delta_def]
  ring

/-- **The strip bound for Fox `H` kernels.** For real `u`, `v` and `η > 0` there are `C` and `K`
such that `‖K(s)‖ ≤ C (1 + |Im s|) ^ K e^{-πΔ |Im s| / 2}` for every `s` with `u ≤ Re s ≤ v` at
distance at least `η` from every pole. -/
theorem exists_norm_foxHKernel_le {u v η : ℝ} (hη : 0 < η) :
    ∃ C K : ℝ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v → (∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖) →
      ‖P.foxHKernel s‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (-(π / 2) * P.delta * |s.im|) := by
  set S : Set ℂ := {s | u ≤ s.re ∧ s.re ≤ v ∧ ∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖}
  -- The numerator factors `Γ(b + β s)`, `j ≤ m`.
  have hbTop : StripBound S (P.bTop.map fun x => -(π / 2) * x.2).sum
      fun s => (P.bTop.map fun x => Gamma (x.1 + x.2 * s)).prod := by
    refine StripBound.list_prod P.bTop _ (fun (x : ℂ × ℝ) (s : ℂ) =>
      Gamma (x.1 + x.2 * s)) fun x hx => ?_
    have hβ := P.bTop_pos hx
    obtain ⟨C, hC, K, h⟩ := exists_norm_Gamma_add_mul_le x.1 x.2 (u := u) (v := v)
      (mul_pos hβ hη)
    refine ⟨C, hC.le, K, fun s ⟨hu, hv, hs⟩ => ?_⟩
    simpa only [abs_of_pos hβ] using
      h s hu hv (le_norm_add_mul_add_natCast hs hx)
  -- The numerator factors `Γ(1 - a - α s)`, `j ≤ n`.
  have haTop : StripBound S (P.aTop.map fun x => -(π / 2) * x.2).sum
      fun s => (P.aTop.map fun x => Gamma (1 - x.1 - x.2 * s)).prod := by
    refine StripBound.list_prod P.aTop _ (fun (x : ℂ × ℝ) (s : ℂ) =>
      Gamma (1 - x.1 - x.2 * s)) fun x hx => ?_
    have hα := P.aTop_pos hx
    obtain ⟨C, hC, K, h⟩ := exists_norm_Gamma_add_mul_le (1 - x.1) (-x.2) (u := u) (v := v)
      (mul_pos hα hη)
    refine ⟨C, hC.le, K, fun s ⟨hu, hv, hs⟩ => ?_⟩
    have he : (1 - x.1 + ((-x.2 : ℝ) : ℂ) * s) = 1 - x.1 - x.2 * s := by push_cast; ring
    simpa only [he, abs_neg, abs_of_pos hα] using
      h s hu hv (le_norm_one_sub_sub_mul_add_natCast hs hx)
  -- The denominator factors `Γ(1 - b - β s)⁻¹`, `j > m`.
  have hbBot : StripBound S (P.bBot.map fun x => π / 2 * x.2).sum
      fun s => (P.bBot.map fun x => (Gamma (1 - x.1 - x.2 * s))⁻¹).prod := by
    refine StripBound.list_prod P.bBot _ (fun (x : ℂ × ℝ) (s : ℂ) =>
      (Gamma (1 - x.1 - x.2 * s))⁻¹) fun x hx => ?_
    obtain ⟨C, hC, K, h⟩ := exists_norm_inv_Gamma_add_mul_le (1 - x.1) (-x.2) u v
    refine ⟨C, hC.le, K, fun s ⟨hu, hv, _⟩ => ?_⟩
    have he : (1 - x.1 + ((-x.2 : ℝ) : ℂ) * s) = 1 - x.1 - x.2 * s := by push_cast; ring
    simpa only [he, abs_neg, abs_of_pos (P.bBot_pos hx)] using h s hu hv
  -- The denominator factors `Γ(a + α s)⁻¹`, `j > n`.
  have haBot : StripBound S (P.aBot.map fun x => π / 2 * x.2).sum
      fun s => (P.aBot.map fun x => (Gamma (x.1 + x.2 * s))⁻¹).prod := by
    refine StripBound.list_prod P.aBot _ (fun (x : ℂ × ℝ) (s : ℂ) =>
      (Gamma (x.1 + x.2 * s))⁻¹) fun x hx => ?_
    obtain ⟨C, hC, K, h⟩ := exists_norm_inv_Gamma_add_mul_le x.1 x.2 u v
    refine ⟨C, hC.le, K, fun s ⟨hu, hv, _⟩ => ?_⟩
    simpa only [abs_of_pos (P.aBot_pos hx)] using h s hu hv
  obtain ⟨C, -, K, h⟩ := ((hbTop.mul haTop).mul hbBot).mul haBot
  refine ⟨C, K, fun s hu hv hs => ?_⟩
  have hb := h s ⟨hu, hv, hs⟩
  rw [sum_rates_eq] at hb
  rw [foxHKernel_def, Real.rpow_natCast]
  exact hb

/-! ### The size on vertical lines -/

/-- `f` is eventually non-zero, and `log ‖f τ‖ - (a log τ + b τ)` converges as `τ → +∞`. -/
private def LogAsymp (f : ℝ → ℂ) (a b : ℝ) : Prop :=
  (∀ᶠ τ in atTop, f τ ≠ 0) ∧
    ∃ l, Tendsto (fun τ => Real.log ‖f τ‖ - (a * Real.log τ + b * τ)) atTop (𝓝 l)

private theorem LogAsymp.of_eq {f : ℝ → ℂ} {a b a' b' : ℝ} (hf : LogAsymp f a b) (ha : a = a')
    (hb : b = b') : LogAsymp f a' b' :=
  ha ▸ hb ▸ hf

private theorem LogAsymp.congr {f g : ℝ → ℂ} {a b : ℝ} (hf : LogAsymp f a b)
    (h : ∀ τ, f τ = g τ) : LogAsymp g a b :=
  funext h ▸ hf

/-- Asymptotics of the logarithm add under products. -/
private theorem LogAsymp.mul {f g : ℝ → ℂ} {a b a' b' : ℝ} (hf : LogAsymp f a b)
    (hg : LogAsymp g a' b') : LogAsymp (fun τ => f τ * g τ) (a + a') (b + b') := by
  obtain ⟨hf0, l, hl⟩ := hf
  obtain ⟨hg0, l', hl'⟩ := hg
  refine ⟨(hf0.and hg0).mono fun τ h => mul_ne_zero h.1 h.2, l + l', (hl.add hl').congr' ?_⟩
  filter_upwards [hf0, hg0] with τ h1 h2
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2)]
  ring

/-- Asymptotics of the logarithm change sign under inversion. -/
private theorem LogAsymp.inv {f : ℝ → ℂ} {a b : ℝ} (hf : LogAsymp f a b) :
    LogAsymp (fun τ => (f τ)⁻¹) (-a) (-b) := by
  obtain ⟨hf0, l, hl⟩ := hf
  refine ⟨hf0.mono fun τ h => inv_ne_zero h, -l, hl.neg.congr fun τ => ?_⟩
  rw [norm_inv, Real.log_inv]
  ring

/-- Asymptotics of the logarithm add over a list of factors. -/
private theorem LogAsymp.list_prod {ι : Type*} (L : List ι) (a b : ι → ℝ) (f : ι → ℝ → ℂ)
    (h : ∀ x ∈ L, LogAsymp (f x) (a x) (b x)) :
    LogAsymp (fun τ => (L.map (f · τ)).prod) (L.map a).sum (L.map b).sum := by
  induction L with
  | nil => exact ⟨.of_forall fun _ => by simp, 0, by simp⟩
  | cons x L ih =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons] using
      (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- On the line `s = σ + ε τ i`, `|ε| = 1`, a factor `Γ(c + d s)` with `d ≠ 0` has
`log ‖Γ(c + d s)‖ = (Re c + d σ - 1/2) log τ - π |d| τ / 2 + O(1)`, with a limit for the
remainder. -/
private theorem logAsymp_Gamma_add_mul (c : ℂ) {d : ℝ} (hd : d ≠ 0) (σ : ℝ) {ε : ℝ}
    (hε : |ε| = 1) :
    LogAsymp (fun τ => Gamma (c + d * (σ + ε * τ * I))) (c.re + d * σ - 1 / 2)
      (-(π / 2) * |d|) := by
  have hdε : d * ε ≠ 0 := mul_ne_zero hd (by rintro rfl; simp at hε)
  have harg (τ : ℝ) : c + d * (σ + ε * τ * I) = (c + d * σ) + ((d * ε : ℝ) : ℂ) * τ * I := by
    push_cast
    ring
  have hre : (c + d * σ).re = c.re + d * σ := by simp
  simp only [harg]
  refine ⟨eventually_Gamma_add_mul_I_ne_zero _ hdε, _,
    (tendsto_log_norm_Gamma_add_mul_I_sub (c + d * σ) hdε).congr fun τ => ?_⟩
  rw [hre, abs_mul, hε, mul_one]
  ring

/-- A sum over a list of the affine expressions `p Re x.1 + q x.2 + r`. -/
private theorem sum_map_affine (L : List (ℂ × ℝ)) (p q r : ℝ) :
    (L.map fun x => p * x.1.re + q * x.2 + r).sum =
      p * (L.map Prod.fst).sum.re + q * (L.map Prod.snd).sum + r * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, add_re]
    push_cast
    ring

/-- On the line `s = σ + ε τ i`, `|ε| = 1`, the kernel has
`log ‖K(s)‖ = γ(σ) log τ - πΔτ/2 + O(1)`, with a limit for the remainder. -/
private theorem logAsymp_foxHKernel (σ : ℝ) {ε : ℝ} (hε : |ε| = 1) :
    LogAsymp (fun τ => P.foxHKernel (σ + ε * τ * I)) (P.verticalExponent σ)
      (-(π / 2) * P.delta) := by
  -- The factors `Γ(b + β s)` and `Γ(1 - a - α s)`, with exponents and rates in affine form.
  have hb (x : ℂ × ℝ) (hx : 0 < x.2) :
      LogAsymp (fun τ => Gamma (x.1 + x.2 * (σ + ε * τ * I)))
        (1 * x.1.re + σ * x.2 + -(1 / 2)) (0 * x.1.re + -(π / 2) * x.2 + 0) :=
    (logAsymp_Gamma_add_mul x.1 hx.ne' σ hε).of_eq (by ring) (by rw [abs_of_pos hx]; ring)
  have ha (x : ℂ × ℝ) (hx : 0 < x.2) :
      LogAsymp (fun τ => Gamma (1 - x.1 - x.2 * (σ + ε * τ * I)))
        (-1 * x.1.re + -σ * x.2 + 1 / 2) (0 * x.1.re + -(π / 2) * x.2 + 0) :=
    ((logAsymp_Gamma_add_mul (1 - x.1) (neg_ne_zero.2 hx.ne') σ hε).of_eq
      (by simp; ring) (by rw [abs_neg, abs_of_pos hx]; ring)).congr fun τ => by
        congr 1
        push_cast
        ring
  have hbTop := LogAsymp.list_prod P.bTop _ _
    (fun (x : ℂ × ℝ) τ => Gamma (x.1 + x.2 * (σ + ε * τ * I))) fun x hx => hb x (P.bTop_pos hx)
  have haTop := LogAsymp.list_prod P.aTop _ _
    (fun (x : ℂ × ℝ) τ => Gamma (1 - x.1 - x.2 * (σ + ε * τ * I))) fun x hx =>
      ha x (P.aTop_pos hx)
  have hbBot := LogAsymp.list_prod P.bBot (fun x => 1 * x.1.re + σ * x.2 + -(1 / 2))
    (fun x => 0 * x.1.re + π / 2 * x.2 + 0)
    (fun (x : ℂ × ℝ) τ => (Gamma (1 - x.1 - x.2 * (σ + ε * τ * I)))⁻¹) fun x hx =>
      (ha x (P.bBot_pos hx)).inv.of_eq (by ring) (by ring)
  have haBot := LogAsymp.list_prod P.aBot (fun x => -1 * x.1.re + -σ * x.2 + 1 / 2)
    (fun x => 0 * x.1.re + π / 2 * x.2 + 0)
    (fun (x : ℂ × ℝ) τ => (Gamma (x.1 + x.2 * (σ + ε * τ * I)))⁻¹) fun x hx =>
      (hb x (P.aBot_pos hx)).inv.of_eq (by ring) (by ring)
  refine ((((hbTop.mul haTop).mul hbBot).mul haBot).congr fun τ =>
    (P.foxHKernel_def _).symm).of_eq ?_ ?_
  · simp only [sum_map_affine, verticalExponent_def, kappa_def, List.map_append, List.sum_append,
      List.length_append, sub_re, add_re]
    push_cast
    ring
  · simp only [sum_map_affine, delta_def]
    ring

/-- On the line `s = σ + ε τ i`, `|ε| = 1`, `‖K(s)‖ / (τ ^ γ(σ) e^{-πΔτ/2})` tends to a positive
limit as `τ → +∞`. -/
private theorem exists_tendsto_norm_foxHKernel_div (σ : ℝ) {ε : ℝ} (hε : |ε| = 1) :
    ∃ C > 0, Tendsto (fun τ : ℝ => ‖P.foxHKernel (σ + ε * τ * I)‖ /
      (τ ^ P.verticalExponent σ * Real.exp (-(π / 2) * P.delta * τ))) atTop (𝓝 C) := by
  obtain ⟨hne, l, hl⟩ := P.logAsymp_foxHKernel σ hε
  refine ⟨Real.exp l, Real.exp_pos l, ((Real.continuous_exp.tendsto l).comp hl).congr' ?_⟩
  filter_upwards [hne, eventually_gt_atTop 0] with τ hK hτ
  rw [Function.comp_apply, Real.exp_sub, Real.exp_log (norm_pos_iff.2 hK), Real.exp_add,
    Real.rpow_def_of_pos hτ, mul_comm (Real.log τ)]

/-- **The size of a Fox `H` kernel on a vertical line.** On the line `Re s = σ`, with
`γ(σ) = Re (Σ b_j - Σ a_j) + σ κ + (p - q) / 2`, there are `C₊, C₋ > 0` such that
`‖K(σ ± τ i)‖ / (τ ^ γ(σ) e^{-πΔτ/2}) → C_±` as `τ → +∞`. -/
theorem tendsto_norm_foxHKernel_vertical (σ : ℝ) :
    ∃ Cp Cm : ℝ, 0 < Cp ∧ 0 < Cm ∧
      Tendsto (fun τ : ℝ => ‖P.foxHKernel (σ + τ * I)‖ /
        (τ ^ P.verticalExponent σ * Real.exp (-(π / 2) * P.delta * τ))) atTop (𝓝 Cp) ∧
      Tendsto (fun τ : ℝ => ‖P.foxHKernel (σ - τ * I)‖ /
        (τ ^ P.verticalExponent σ * Real.exp (-(π / 2) * P.delta * τ))) atTop (𝓝 Cm) := by
  obtain ⟨Cp, hCp, hp⟩ := P.exists_tendsto_norm_foxHKernel_div σ (ε := 1) (by simp)
  obtain ⟨Cm, hCm, hm⟩ := P.exists_tendsto_norm_foxHKernel_div σ (ε := -1) (by simp)
  refine ⟨Cp, Cm, hCp, hCm, by simpa using hp, by simpa [sub_eq_add_neg] using hm⟩

end FoxHParams

end TauCeti
