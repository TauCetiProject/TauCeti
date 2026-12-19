/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.AffineVertical

/-!
# The kernel of the Fox `H`-function on vertical strips and lines

Let `K` be the Mellin–Barnes kernel of a parameter set `P : FoxHParams`, with the constant `Δ`
(`P.delta`) and the exponent `γ(σ)` (`P.verticalExponent`). Stirling's formula for each Gamma
factor shows that `|K(σ + τ i)|` has the size `|τ| ^ γ(σ) exp (-π Δ |τ| / 2)`.

## Main results

* `TauCeti.FoxHParams.exists_norm_foxHKernel_le_rpow`: on a strip `u ≤ Re s ≤ v`, at distance at
  least `η > 0` from every left and right pole,
  `‖K(s)‖ ≤ C (1 + |Im s|) ^ γ(Re s) exp (-π Δ |Im s| / 2)`.
* `TauCeti.FoxHParams.exists_norm_foxHKernel_le`: the same with one exponent for the whole strip.
* `TauCeti.FoxHParams.tendsto_norm_foxHKernel_vertical`: on every line `Re s = σ` the quotient of
  `‖K(σ ± τ i)‖` by `τ ^ γ(σ) exp (-π Δ τ / 2)` tends to a positive constant as `τ → +∞`; the
  constants for the two signs are in general different.

No separation of the poles and no sign of `Δ` is assumed. The proofs treat each Gamma factor by
`TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.AffineVertical` and multiply.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §2.4, (2.4.4), p. 64.
* A. P. Prudnikov, Yu. A. Brychkov and O. I. Marichev, *Integrals and Series*, Vol. 3, Gordon and
  Breach, 1990, p. 627.
-/

public section

open Asymptotics Complex Filter Set
open scoped Real Topology

namespace TauCeti

namespace FoxHParams

/-! ### The strip bound -/

/-- The weight `(1 + |Im s|) ^ e exp (-π r |Im s| / 2)` of a Gamma factor with exponent `e` and
rate `r`. -/
private noncomputable def stripWeight (e r : ℝ) (s : ℂ) : ℝ :=
  (1 + |s.im|) ^ e * Real.exp (-(π / 2) * r * |s.im|)

private theorem stripWeight_nonneg (e r : ℝ) (s : ℂ) : 0 ≤ stripWeight e r s := by
  unfold stripWeight
  positivity

private theorem stripWeight_mul (e e' r r' : ℝ) (s : ℂ) :
    stripWeight e r s * stripWeight e' r' s = stripWeight (e + e') (r + r') s := by
  unfold stripWeight
  rw [Real.rpow_add (by positivity), mul_mul_mul_comm, ← Real.exp_add]
  ring_nf

private theorem prod_map_stripWeight {ι : Type*} (L : List ι) (e r : ι → ℝ) (s : ℂ) :
    (L.map fun x => stripWeight (e x) (r x) s).prod =
      stripWeight (L.map e).sum (L.map r).sum s := by
  induction L with
  | nil => simp [stripWeight]
  | cons x L ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, stripWeight_mul]

/-- A product of factors dominated by weights is dominated by the weight whose exponent and rate
are the sums. -/
private theorem isBigO_prod_stripWeight {ι : Type*} {S : Set ℂ} {L : List ι} {f : ι → ℂ → ℂ}
    {e : ι → ℂ → ℝ} {r : ι → ℝ}
    (h : ∀ x ∈ L, f x =O[𝓟 S] fun s => stripWeight (e x s) (r x) s) :
    (fun s => (L.map (f · s)).prod) =O[𝓟 S]
      fun s => stripWeight (L.map (e · s)).sum (L.map r).sum s :=
  (IsBigO.listProd h).congr_right fun s => prod_map_stripWeight L (e · s) r s

/-- The bound for one factor `Γ(w + β s)`, on a set in a strip that stays away from its poles. -/
private theorem isBigO_Gamma_stripWeight (w : ℂ) {β u v η : ℝ} (hβ : β ≠ 0) (hη : 0 < η)
    {S : Set ℂ} (hS : ∀ s ∈ S, s.re ∈ Icc u v)
    (hsep : ∀ s ∈ S, ∀ n : ℕ, η ≤ ‖w + β * s + n‖) :
    (fun s => Gamma (w + β * s)) =O[𝓟 S]
      fun s => stripWeight (w.re + β * s.re - 1 / 2) |β| s := by
  obtain ⟨C, -, h⟩ := exists_norm_Gamma_add_mul_le w hβ u v hη
  refine isBigO_principal.2 ⟨C, fun s hs => ?_⟩
  rw [Real.norm_of_nonneg (stripWeight_nonneg _ _ _)]
  exact h s (hS s hs) (hsep s hs)

/-- The bound for one factor `Γ(w + β s)⁻¹` on a set in a strip. -/
private theorem isBigO_inv_Gamma_stripWeight (w : ℂ) {β u v : ℝ} (hβ : β ≠ 0)
    {S : Set ℂ} (hS : ∀ s ∈ S, s.re ∈ Icc u v) :
    (fun s => (Gamma (w + β * s))⁻¹) =O[𝓟 S]
      fun s => stripWeight (-(w.re + β * s.re - 1 / 2)) (-|β|) s := by
  obtain ⟨C, -, h⟩ := exists_norm_inv_Gamma_add_mul_le w hβ u v
  refine isBigO_principal.2 ⟨C, fun s hs => ?_⟩
  rw [Real.norm_of_nonneg (stripWeight_nonneg _ _ _), stripWeight, neg_mul_neg]
  exact h s (hS s hs)

/-- A sum of negatives over a list, with the function applied pointwise. -/
private theorem sum_map_neg_eq {ι : Type*} (L : List ι) (f : ι → ℝ) :
    (L.map fun x => -f x).sum = -(L.map f).sum := by
  rw [List.sum_neg, List.map_map, Function.comp_def]

/-- The exponents of the four groups of factors add up to `γ(σ)`. -/
private theorem sum_exponents_eq (P : FoxHParams) (σ : ℝ) :
    (P.bTop.map fun x => x.1.re + x.2 * σ - 1 / 2).sum +
      (P.aTop.map fun x => -(x.1.re + x.2 * σ - 1 / 2)).sum +
      (P.bBot.map fun x => x.1.re + x.2 * σ - 1 / 2).sum +
      (P.aBot.map fun x => -(x.1.re + x.2 * σ - 1 / 2)).sum = P.verticalExponent σ := by
  rw [verticalExponent_eq_sum_sub_sum]
  simp only [List.map_append, List.sum_append, sum_map_neg_eq]
  ring

/-- The rates of the four groups of factors add up to `Δ`. -/
private theorem sum_rates_eq (P : FoxHParams) :
    (P.bTop.map Prod.snd).sum + (P.aTop.map Prod.snd).sum +
      (P.bBot.map fun x => -x.2).sum + (P.aBot.map fun x => -x.2).sum = P.delta := by
  rw [delta_def, sum_map_neg_eq, sum_map_neg_eq]
  ring

/-- The argument of a reflected factor as an affine function with negative slope. -/
private theorem one_sub_sub_mul_eq (x : ℂ × ℝ) (s : ℂ) :
    1 - x.1 - x.2 * s = (1 - x.1) + (-x.2 : ℝ) * s := by
  push_cast
  ring

/-- The Stirling exponent of a reflected factor. -/
private theorem one_sub_re_add_neg_mul_sub_half (x : ℂ × ℝ) (σ : ℝ) :
    (1 - x.1).re + -x.2 * σ - 1 / 2 = -(x.1.re + x.2 * σ - 1 / 2) := by
  rw [sub_re, one_re]
  ring

/-- Strip bound for a reflected numerator factor. -/
private theorem isBigO_Gamma_one_sub_stripWeight {x : ℂ × ℝ} {u v η : ℝ} (hx : 0 < x.2)
    (hη : 0 < η) {S : Set ℂ} (hS : ∀ s ∈ S, s.re ∈ Icc u v)
    (hsep : ∀ s ∈ S, ∀ n : ℕ, η ≤ ‖1 - x.1 - x.2 * s + n‖) :
    (fun s => Gamma (1 - x.1 - x.2 * s)) =O[𝓟 S]
      fun s => stripWeight (-(x.1.re + x.2 * s.re - 1 / 2)) x.2 s := by
  simp only [one_sub_sub_mul_eq] at hsep ⊢
  simpa only [abs_neg, abs_of_pos hx, one_sub_re_add_neg_mul_sub_half] using
    isBigO_Gamma_stripWeight (1 - x.1) (neg_ne_zero.2 hx.ne') hη hS hsep

/-- Strip bound for a reflected reciprocal factor. -/
private theorem isBigO_inv_Gamma_one_sub_stripWeight {x : ℂ × ℝ} {u v : ℝ} (hx : 0 < x.2)
    {S : Set ℂ} (hS : ∀ s ∈ S, s.re ∈ Icc u v) :
    (fun s => (Gamma (1 - x.1 - x.2 * s))⁻¹) =O[𝓟 S]
      fun s => stripWeight (x.1.re + x.2 * s.re - 1 / 2) (-x.2) s := by
  simpa only [one_sub_sub_mul_eq, abs_neg, abs_of_pos hx, one_sub_re_add_neg_mul_sub_half,
    neg_neg] using isBigO_inv_Gamma_stripWeight (1 - x.1) (neg_ne_zero.2 hx.ne') hS

/-- The argument of a factor `Γ(b_j + β_j s)` keeps the distance `β_j η` from the poles of `Γ`
if `s` keeps the distance `η` from the left poles. -/
private theorem mul_le_norm_of_mem_bTop {P : FoxHParams} {x : ℂ × ℝ} (hx : x ∈ P.bTop) {η : ℝ}
    {s : ℂ} (hs : ∀ p ∈ P.leftPoles, η ≤ ‖s - p‖) (n : ℕ) : x.2 * η ≤ ‖x.1 + x.2 * s + n‖ := by
  have hpos := pos_of_mem_bTop hx
  have h0 : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
  have h : x.1 + x.2 * s + n = x.2 * (s - -(x.1 + n) / x.2) := by
    field_simp
    ring
  rw [h, norm_mul, norm_real, Real.norm_of_nonneg hpos.le]
  exact mul_le_mul_of_nonneg_left (hs _ (mem_leftPoles.2 ⟨x, hx, n, rfl⟩)) hpos.le

/-- The argument of a factor `Γ(1 - a_j - α_j s)` keeps the distance `α_j η` from the poles of `Γ`
if `s` keeps the distance `η` from the right poles. -/
private theorem mul_le_norm_of_mem_aTop {P : FoxHParams} {x : ℂ × ℝ} (hx : x ∈ P.aTop) {η : ℝ}
    {s : ℂ} (hs : ∀ p ∈ P.rightPoles, η ≤ ‖s - p‖) (n : ℕ) :
    x.2 * η ≤ ‖1 - x.1 - x.2 * s + n‖ := by
  have hpos := pos_of_mem_aTop hx
  have h0 : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
  have h : 1 - x.1 - x.2 * s + n = -(x.2 * (s - (1 - x.1 + n) / x.2)) := by
    field_simp
    ring
  rw [h, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hpos.le]
  exact mul_le_mul_of_nonneg_left (hs _ (mem_rightPoles.2 ⟨x, hx, n, rfl⟩)) hpos.le

/-- **The kernel on vertical strips, sharp form.** For `η > 0` there is a constant `C` such that
`‖K(s)‖ ≤ C (1 + |Im s|) ^ γ(Re s) exp (-π Δ |Im s| / 2)` for every `s` with `u ≤ Re s ≤ v` at
distance at least `η` from every left and right pole. -/
theorem exists_norm_foxHKernel_le_rpow (P : FoxHParams) (u v : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc u v → (∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖) →
      ‖P.foxHKernel s‖ ≤
        C * (1 + |s.im|) ^ P.verticalExponent s.re * Real.exp (-(π / 2) * P.delta * |s.im|) := by
  let S : Set ℂ := {s | s.re ∈ Icc u v ∧ ∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖}
  have hS : ∀ s ∈ S, s.re ∈ Icc u v := fun s hs => hs.1
  have hbT := isBigO_prod_stripWeight (S := S) (L := P.bTop)
    (f := fun x s => Gamma (x.1 + x.2 * s)) (e := fun x s => x.1.re + x.2 * s.re - 1 / 2)
    (r := Prod.snd) fun x hx => by
      have hpos := pos_of_mem_bTop hx
      simpa only [abs_of_pos hpos] using isBigO_Gamma_stripWeight x.1 hpos.ne'
        (mul_pos hpos hη) hS fun s hs =>
          mul_le_norm_of_mem_bTop hx fun p hp => hs.2 p (Or.inl hp)
  have haT := isBigO_prod_stripWeight (S := S) (L := P.aTop)
    (f := fun x s => Gamma (1 - x.1 - x.2 * s))
    (e := fun x s => -(x.1.re + x.2 * s.re - 1 / 2)) (r := Prod.snd) fun x hx => by
      have hpos := pos_of_mem_aTop hx
      exact isBigO_Gamma_one_sub_stripWeight hpos (mul_pos hpos hη) hS fun s hs =>
        mul_le_norm_of_mem_aTop hx (fun p hp => hs.2 p (Or.inr hp))
  have hbB := isBigO_prod_stripWeight (S := S) (L := P.bBot)
    (f := fun x s => (Gamma (1 - x.1 - x.2 * s))⁻¹)
    (e := fun x s => x.1.re + x.2 * s.re - 1 / 2) (r := fun x => -x.2) fun x hx => by
      exact isBigO_inv_Gamma_one_sub_stripWeight (pos_of_mem_bBot hx) hS
  have haB := isBigO_prod_stripWeight (S := S) (L := P.aBot)
    (f := fun x s => (Gamma (x.1 + x.2 * s))⁻¹)
    (e := fun x s => -(x.1.re + x.2 * s.re - 1 / 2)) (r := fun x => -x.2) fun x hx => by
      have hpos := pos_of_mem_aBot hx
      simpa only [abs_of_pos hpos] using isBigO_inv_Gamma_stripWeight x.1 hpos.ne' hS
  have h := ((hbT.mul haT).mul hbB).mul haB
  simp only [stripWeight_mul, sum_exponents_eq, sum_rates_eq, ← foxHKernel_def] at h
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  refine ⟨C, hC, fun s hs hp => ?_⟩
  have hsC := isBigOWith_principal.1 hb s ⟨hs, hp⟩
  rwa [Real.norm_of_nonneg (stripWeight_nonneg _ _ _), stripWeight, ← mul_assoc] at hsC

/-- **The kernel on vertical strips.** For `η > 0` there are constants `C` and `K` such that
`‖K(s)‖ ≤ C (1 + |Im s|) ^ K exp (-π Δ |Im s| / 2)` for every `s` with `u ≤ Re s ≤ v` at distance
at least `η` from every left and right pole. One may take `K = max (γ u) (γ v)`. -/
theorem exists_norm_foxHKernel_le (P : FoxHParams) {u v η : ℝ} (hη : 0 < η) :
    ∃ C K : ℝ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v →
      (∀ p ∈ P.leftPoles ∪ P.rightPoles, η ≤ ‖s - p‖) →
      ‖P.foxHKernel s‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (-(π / 2) * P.delta * |s.im|) := by
  obtain ⟨C, hC, h⟩ := P.exists_norm_foxHKernel_le_rpow u v hη
  refine ⟨C, max (P.verticalExponent u) (P.verticalExponent v), fun s hu hv hp =>
    (h s ⟨hu, hv⟩ hp).trans ?_⟩
  gcongr
  · linarith [abs_nonneg s.im]
  · exact P.verticalExponent_le_max ⟨hu, hv⟩

/-! ### The size on vertical lines -/

/-- The function `f` has the size `τ ^ e exp (-π r τ / 2)` as `τ → +∞`, up to a positive
constant. -/
private def HasVerticalSize (f : ℝ → ℂ) (e r : ℝ) : Prop :=
  ∃ C > 0, Tendsto (fun τ : ℝ => ‖f τ‖ / (τ ^ e * Real.exp (-(π / 2) * r * τ))) atTop (𝓝 C)

private theorem HasVerticalSize.mul {f g : ℝ → ℂ} {e e' r r' : ℝ} (hf : HasVerticalSize f e r)
    (hg : HasVerticalSize g e' r') :
    HasVerticalSize (fun τ => f τ * g τ) (e + e') (r + r') := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_pos hC hD, (hf.mul hg).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [norm_mul, Real.rpow_add hτ, mul_add, add_mul, Real.exp_add, div_mul_div_comm,
    mul_mul_mul_comm]

private theorem HasVerticalSize.inv {f : ℝ → ℂ} {e r : ℝ} (hf : HasVerticalSize f e r) :
    HasVerticalSize (fun τ => (f τ)⁻¹) (-e) (-r) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C⁻¹, inv_pos.2 hC, (hf.inv₀ hC.ne').congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  have hexp : -(π / 2) * -r * τ = -(-(π / 2) * r * τ) := by ring
  rw [norm_inv, Real.rpow_neg hτ.le, hexp, Real.exp_neg, ← mul_inv, inv_div_inv, inv_div]

private theorem HasVerticalSize.listProd {ι : Type*} {L : List ι} {f : ι → ℝ → ℂ} {e r : ι → ℝ}
    (h : ∀ x ∈ L, HasVerticalSize (f x) (e x) (r x)) :
    HasVerticalSize (fun τ => (L.map (f · τ)).prod) (L.map e).sum (L.map r).sum := by
  induction L with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- The size of one factor `Γ(w + β s)` along `s = σ + ε τ i`, where `ε = ±1`. -/
private theorem hasVerticalSize_Gamma (w : ℂ) {β ε : ℝ} (hβ : β ≠ 0) (hε : |ε| = 1) (σ : ℝ) :
    HasVerticalSize (fun τ => Gamma (w + β * (σ + ε * τ * I))) (w.re + β * σ - 1 / 2) |β| := by
  have hβε : β * ε ≠ 0 := mul_ne_zero hβ (abs_ne_zero.1 (hε ▸ one_ne_zero))
  refine ⟨_, ?_, (tendsto_norm_Gamma_add_mul_mul_I_div_atTop (w + β * σ) hβε).congr fun τ => ?_⟩
  · positivity
  · rw [abs_mul, hε, mul_one, add_re, re_ofReal_mul, ofReal_re]
    congr 3
    push_cast
    ring

/-- Vertical size of a reflected Gamma factor. -/
private theorem hasVerticalSize_Gamma_one_sub {x : ℂ × ℝ} {ε : ℝ} (hx : 0 < x.2)
    (hε : |ε| = 1) (σ : ℝ) :
    HasVerticalSize (fun τ => Gamma (1 - x.1 - x.2 * (σ + ε * τ * I)))
      (-(x.1.re + x.2 * σ - 1 / 2)) x.2 := by
  simpa only [one_sub_sub_mul_eq, abs_neg, abs_of_pos hx, one_sub_re_add_neg_mul_sub_half] using
    hasVerticalSize_Gamma (1 - x.1) (neg_ne_zero.2 hx.ne') hε σ

/-- The size of the kernel along `s = σ + ε τ i` as `τ → +∞`, where `ε = ±1`. -/
private theorem hasVerticalSize_foxHKernel (P : FoxHParams) (σ : ℝ) {ε : ℝ} (hε : |ε| = 1) :
    HasVerticalSize (fun τ => P.foxHKernel (σ + ε * τ * I)) (P.verticalExponent σ) P.delta := by
  have hbT := HasVerticalSize.listProd (L := P.bTop)
    (f := fun x τ => Gamma (x.1 + x.2 * (σ + ε * τ * I)))
    (e := fun x => x.1.re + x.2 * σ - 1 / 2) (r := Prod.snd) fun x hx => by
      have hpos := pos_of_mem_bTop hx
      simpa only [abs_of_pos hpos] using hasVerticalSize_Gamma x.1 hpos.ne' hε σ
  have haT := HasVerticalSize.listProd (L := P.aTop)
    (f := fun x τ => Gamma (1 - x.1 - x.2 * (σ + ε * τ * I)))
    (e := fun x => -(x.1.re + x.2 * σ - 1 / 2)) (r := Prod.snd) fun x hx => by
      exact hasVerticalSize_Gamma_one_sub (pos_of_mem_aTop hx) hε σ
  have hbB := HasVerticalSize.listProd (L := P.bBot)
    (f := fun x τ => (Gamma (1 - x.1 - x.2 * (σ + ε * τ * I)))⁻¹)
    (e := fun x => x.1.re + x.2 * σ - 1 / 2) (r := fun x => -x.2) fun x hx => by
      simpa only [neg_neg] using (hasVerticalSize_Gamma_one_sub (pos_of_mem_bBot hx) hε σ).inv
  have haB := HasVerticalSize.listProd (L := P.aBot)
    (f := fun x τ => (Gamma (x.1 + x.2 * (σ + ε * τ * I)))⁻¹)
    (e := fun x => -(x.1.re + x.2 * σ - 1 / 2)) (r := fun x => -x.2) fun x hx => by
      have hpos := pos_of_mem_aBot hx
      simpa only [abs_of_pos hpos] using (hasVerticalSize_Gamma x.1 hpos.ne' hε σ).inv
  have h := ((hbT.mul haT).mul hbB).mul haB
  simpa only [sum_exponents_eq, sum_rates_eq, ← foxHKernel_def] using h

/-- **The exact size of the kernel on a vertical line.** For every real `σ` there are constants
`C₊, C₋ > 0` such that `‖K(σ ± τ i)‖ / (τ ^ γ(σ) exp (-π Δ τ / 2))` tends to `C_±` as
`τ → +∞`. The line may pass through poles of the kernel, which lie in a bounded part of it. -/
theorem tendsto_norm_foxHKernel_vertical (P : FoxHParams) (σ : ℝ) :
    ∃ Cp Cm : ℝ, 0 < Cp ∧ 0 < Cm ∧
      Tendsto (fun τ : ℝ => ‖P.foxHKernel (σ + τ * I)‖ /
        (τ ^ P.verticalExponent σ * Real.exp (-(π / 2) * P.delta * τ))) atTop (𝓝 Cp) ∧
      Tendsto (fun τ : ℝ => ‖P.foxHKernel (σ - τ * I)‖ /
        (τ ^ P.verticalExponent σ * Real.exp (-(π / 2) * P.delta * τ))) atTop (𝓝 Cm) := by
  obtain ⟨Cp, hCp, hp⟩ := P.hasVerticalSize_foxHKernel σ (ε := 1) abs_one
  obtain ⟨Cm, hCm, hm⟩ := P.hasVerticalSize_foxHKernel σ (ε := -1) (by rw [abs_neg, abs_one])
  refine ⟨Cp, Cm, hCp, hCm, ?_, ?_⟩
  · simpa only [ofReal_one, one_mul] using hp
  · simpa only [ofReal_neg, ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg] using hm

end FoxHParams

end TauCeti
