/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Compactness.Normed

/-!
# Vertical-strip asymptotic combinators

Asymptotics on vertical strips in the complex plane are stated in two standard filter forms:

* in product coordinates `(x, t) : α × ℝ` along the product filter `𝓟 s ×ˢ cocompact ℝ`, expressing
  uniformity in `x ∈ s` as `|t| → ∞`;
* directly on `z : ℂ` along `cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)` for a bounded set `s : Set ℝ`,
  where bounded real part forces `|z.im| → ∞` along `cocompact ℂ`.

This module packages explicit height-threshold inequalities `‖g p‖ ≤ C * ‖u p‖` (for `T ≤ |p.2|`)
and `‖f z‖ ≤ C * ‖u z‖` (for `T ≤ |z.im|`) into both `IsBigO` forms and provides the `O(1)` and
`O(|t|⁻¹)` specializations.

## Main results

* `Asymptotics.isBigO_vertical_of_exists`, `Asymptotics.isBigO_vertical_strip_of_exists`:
  scale-polymorphic `IsBigO` packaging from explicit height thresholds.
* `Asymptotics.isBigO_one_vertical_of_exists`, `Asymptotics.isBigO_one_vertical_strip_of_exists`,
  `Asymptotics.isBigO_inv_vertical_of_exists`, `Asymptotics.isBigO_inv_vertical_strip_of_exists`:
  `O(1)` and `O(|t|⁻¹)` specializations.
* `TauCeti.eventually_norm_prod_vertical_strip_le_exp`: exponential bounds for products of affine
  shifts on vertical strips.
-/

public section

open Filter Set

namespace Asymptotics

/-- Package a uniform bound `‖g p‖ ≤ C * ‖u p‖` for `p.1 ∈ s` and `T ≤ |p.2|` into
`g =O[𝓟 s ×ˢ cocompact ℝ] u`. -/
theorem isBigO_vertical_of_exists {α E F : Type*} [Norm E] [Norm F] {s : Set α}
    {g : α × ℝ → E} {u : α × ℝ → F}
    (h : ∃ C T : ℝ, ∀ p : α × ℝ, p.1 ∈ s → T ≤ |p.2| → ‖g p‖ ≤ C * ‖u p‖) :
    g =O[𝓟 s ×ˢ cocompact ℝ] u := by
  obtain ⟨C, T, hCT⟩ := h
  refine IsBigO.of_bound C ?_
  have hT : ∀ᶠ t : ℝ in cocompact ℝ, T ≤ |t| := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop T] with t ht
    rwa [Real.norm_eq_abs] at ht
  filter_upwards [(eventually_principal.2 fun _ hσ ↦ hσ).prod_mk hT] with p hp
  exact hCT p hp.1 hp.2

/-- Package a uniform bound `‖f z‖ ≤ C * ‖u z‖` on a vertical strip `z.re ∈ s` (with bounded
`s : Set ℝ`) for `T ≤ |z.im|` into `f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] u`. -/
theorem isBigO_vertical_strip_of_exists {E F : Type*} [Norm E] [Norm F] {s : Set ℝ}
    (hs : Bornology.IsBounded s) {f : ℂ → E} {u : ℂ → F}
    (h : ∃ C T : ℝ, ∀ z : ℂ, z.re ∈ s → T ≤ |z.im| → ‖f z‖ ≤ C * ‖u z‖) :
    f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] u := by
  obtain ⟨C, T, hCT⟩ := h
  obtain ⟨B, hB⟩ := hs.exists_norm_le
  refine IsBigO.of_bound C ?_
  have hT : ∀ᶠ z : ℂ in cocompact ℂ, T + B ≤ ‖z‖ :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop _
  filter_upwards [hT.filter_mono inf_le_left,
    (eventually_principal.2 fun _ hz ↦ hz).filter_mono inf_le_right] with z hz hre
  have hM : |z.re| ≤ B := by simpa [Real.norm_eq_abs] using hB z.re hre
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  exact hCT z hre (by linarith)

/-- Package a uniform bound `‖g p‖ ≤ C` for `p.1 ∈ s` and `T ≤ |p.2|` into
`g =O[𝓟 s ×ˢ cocompact ℝ] 1`. -/
theorem isBigO_one_vertical_of_exists {α E : Type*} [Norm E] {s : Set α} {g : α × ℝ → E}
    (h : ∃ C T : ℝ, ∀ p : α × ℝ, p.1 ∈ s → T ≤ |p.2| → ‖g p‖ ≤ C) :
    g =O[𝓟 s ×ˢ cocompact ℝ] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, T, hCT⟩ := h
  exact isBigO_vertical_of_exists ⟨C, T, fun p hp ht ↦ by simpa using hCT p hp ht⟩

/-- Package a uniform bound `‖f z‖ ≤ C` on a vertical strip `z.re ∈ s` (with bounded `s : Set ℝ`)
for `T ≤ |z.im|` into `f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] 1`. -/
theorem isBigO_one_vertical_strip_of_exists {E : Type*} [Norm E] {s : Set ℝ}
    (hs : Bornology.IsBounded s) {f : ℂ → E}
    (h : ∃ C T : ℝ, ∀ z : ℂ, z.re ∈ s → T ≤ |z.im| → ‖f z‖ ≤ C) :
    f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, T, hCT⟩ := h
  exact isBigO_vertical_strip_of_exists hs ⟨C, T, fun z hre ht ↦ by simpa using hCT z hre ht⟩

/-- Package a uniform bound `‖g p‖ ≤ C / |p.2|` for `p.1 ∈ s` and `T ≤ |p.2|` into
`g =O[𝓟 s ×ˢ cocompact ℝ] fun p ↦ |p.2|⁻¹`. -/
theorem isBigO_inv_vertical_of_exists {α E : Type*} [Norm E] {s : Set α} {g : α × ℝ → E}
    (h : ∃ C T : ℝ, ∀ p : α × ℝ, p.1 ∈ s → T ≤ |p.2| → ‖g p‖ ≤ C / |p.2|) :
    g =O[𝓟 s ×ˢ cocompact ℝ] fun p ↦ |p.2|⁻¹ := by
  obtain ⟨C, T, hCT⟩ := h
  refine isBigO_vertical_of_exists ⟨C, T, fun p hp ht ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_inv, abs_abs, ← div_eq_mul_inv]
  exact hCT p hp ht

/-- Package a uniform bound `‖f z‖ ≤ C / |z.im|` on a vertical strip `z.re ∈ s` (with bounded
`s : Set ℝ`) for `T ≤ |z.im|` into
`f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] fun z ↦ |z.im|⁻¹`. -/
theorem isBigO_inv_vertical_strip_of_exists {E : Type*} [Norm E] {s : Set ℝ}
    (hs : Bornology.IsBounded s) {f : ℂ → E}
    (h : ∃ C T : ℝ, ∀ z : ℂ, z.re ∈ s → T ≤ |z.im| → ‖f z‖ ≤ C / |z.im|) :
    f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] fun z ↦ |z.im|⁻¹ := by
  obtain ⟨C, T, hCT⟩ := h
  refine isBigO_vertical_strip_of_exists hs ⟨C, T, fun z hre ht ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_inv, abs_abs, ← div_eq_mul_inv]
  exact hCT z hre ht

end Asymptotics

namespace TauCeti

open Complex Topology

-- Single-factor estimate for the head of the product.
private theorem eventually_norm_affine_vertical_strip_le_exp (u v : ℝ) {G : ℂ → ℂ}
    {k : ℝ} {z : ℂ} (hG : ∀ a b : ℝ, ∃ C K T : ℝ, ∀ x ∈ Icc a b, ∀ t : ℝ, T ≤ |t| →
      ‖G (z + (x + t * I))‖ ≤ C * (1 + |t|) ^ K * Real.exp (k * |t|))
    {b a : ℝ} (ha : k * |b| < a) :
    ∀ᶠ t : ℝ in cocompact ℝ, ∀ x ∈ Icc u v,
      ‖G (z + b * (x + t * I))‖ ≤ Real.exp (a * |t|) := by
  by_cases hb : b = 0
  · simp only [hb, abs_zero, mul_zero] at ha
    have hlim := Real.tendsto_exp_atTop.comp (tendsto_abs_cocompact_atTop.const_mul_atTop ha)
    filter_upwards [hlim.eventually_ge_atTop ‖G z‖] with t ht
    intro x _
    simpa [hb] using ht
  have hp := abs_pos.mpr hb
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn
    (f := fun x => b * x) (by fun_prop)
  obtain ⟨C, K, T, h⟩ := hG (-M) M
  have hlim := (tendsto_one_add_abs_rpow_mul_exp_neg_mul_abs K
    (sub_pos.mpr ((lt_div_iff₀ hp).2 ha))).const_mul C
  rw [mul_zero] at hlim
  have hmul := tendsto_cocompact_mul_left₀ hb
  filter_upwards [hmul.eventually (hlim.eventually (gt_mem_nhds zero_lt_one)),
    (tendsto_abs_cocompact_atTop.comp hmul).eventually (eventually_ge_atTop T)]
    with t hsmall hlarge
  intro x hx
  have hx' : b * x ∈ Icc (-M) M := abs_le.mp (by simpa using hM x hx)
  have h₁ := h _ hx' (b * t) hlarge
  push_cast at h₁
  rw [mul_add, ← mul_assoc]
  refine h₁.trans ?_
  calc
    _ = C * ((1 + |b * t|) ^ K * Real.exp (-((a / |b| - k) * |b * t|))) *
        Real.exp (a * |t|) := by
      simp only [mul_assoc, ← Real.exp_add, abs_mul]
      congr 3
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le (le_of_lt hsmall)

/-- A finite product of affine shifts of a function with a polynomial times exponential
bound on vertical strips admits a uniform exponential bound on both tails. Each real
slope scales the rate by its absolute value, and any strict increase in the total
rate absorbs the polynomial factors. -/
theorem eventually_norm_prod_vertical_strip_le_exp {ι : Type*} (u v : ℝ) (G : ℂ → ℂ) (k : ℝ)
    (hG : ∀ (z : ℂ) (a b : ℝ), ∃ C K T : ℝ, ∀ x ∈ Icc a b, ∀ t : ℝ, T ≤ |t| →
      ‖G (z + (x + t * I))‖ ≤ C * (1 + |t|) ^ K * Real.exp (k * |t|))
    (z : ι → ℂ) (b : ι → ℝ) (l : List ι)
    {r : ℝ} (hr : k * (l.map fun i => |b i|).sum < r) :
    ∀ᶠ t : ℝ in cocompact ℝ, ∀ x ∈ Icc u v,
      ‖(l.map fun p => G (z p + b p * (x + t * I))).prod‖ ≤ Real.exp (r * |t|) := by
  induction l generalizing r with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero] at hr
    exact Eventually.of_forall fun t _ _ => by
      simpa using Real.one_le_exp (mul_nonneg hr.le (abs_nonneg t))
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add] at hr
    obtain ⟨a, ha, ha'⟩ := exists_between (show k * |b p| < r - k * (l.map fun i => |b i|).sum by
      linarith)
    have ht := ih (r := r - a) (by linarith)
    have hf := eventually_norm_affine_vertical_strip_le_exp u v (hG (z p)) ha
    filter_upwards [hf, ht] with t hf ht
    intro x hx
    simp only [List.map_cons, List.prod_cons]
    refine (norm_mul_le_of_le (hf x hx) (ht x hx)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

end TauCeti
