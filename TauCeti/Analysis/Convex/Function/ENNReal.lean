/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Affine inequalities for convex functions on `[0, ∞]`

Let `s` be a closed subset of `[0, ∞]` and let `φ : ℝ≥0∞ → ℝ≥0∞` be convex over `ℝ≥0` and lower
semicontinuous on `s`. It may take the value `∞`, and `∞` may belong to `s`. This file shows that
`s` and the values of `φ` on `s` are determined by the inequalities `p x + q ≤ φ x + r x + u`, with
nonnegative rational coefficients `p, q, r, u`, which hold for all `x ∈ s`.

Such an inequality compares two nonnegative affine expressions, because there is no subtraction on
`[0, ∞]`. At a finite `x` it says that the affine function `x ↦ (p - r) x + (q - u)`, with real
values, is at most `φ x`. This is not so at `x = ∞`: if `r > 0`, both sides are `∞` and the
inequality gives no information there, even if `p > r`. In this form the inequality can be
integrated, or conditioned, without any integrability hypothesis, which is how Jensen's inequality
for functions with values in `[0, ∞]` is proved.

Convexity on a subset matters for the functions through which `f`-divergences are written as one
integral. They are defined on `[0, 1]`, by `p ↦ (1 - p) f (p / (1 - p))` for `p < 1`, and by the
slope of `f` at infinity, the limit of `f x / x` as `x → ∞`, for `p = 1`.

## Main results

* `ConvexOn.exists_nnrat_affine_le_of_lt`: if `t < ∞`, and `y ∉ s` or `t < φ y`, some inequality
  `p x + q ≤ φ x + r x + u` with nonnegative rational coefficients holds for all `x ∈ s`, and fails
  at `y` when `φ y` is replaced by `t`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

variable {s : Set ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞}

/-- The function on `ℝ` which is `φ` on the nonnegative reals in `s`, and `⊤` elsewhere. -/
private noncomputable def realExtension (s : Set ℝ≥0∞) (φ : ℝ≥0∞ → ℝ≥0∞) (x : ℝ) : EReal :=
  open scoped Classical in if 0 ≤ x ∧ ENNReal.ofReal x ∈ s then φ (ENNReal.ofReal x) else ⊤

private lemma realExtension_ne_bot (x : ℝ) : realExtension s φ x ≠ ⊥ := by
  unfold realExtension
  split_ifs <;> simp

private lemma realExtension_le_coe_iff {x c : ℝ} :
    realExtension s φ x ≤ c ↔
      0 ≤ x ∧ ENNReal.ofReal x ∈ s ∧ φ (ENNReal.ofReal x) ≤ ENNReal.ofReal c ∧ 0 ≤ c := by
  have key (z : ℝ≥0∞) : (z : EReal) ≤ c ↔ z ≤ ENNReal.ofReal c ∧ 0 ≤ c := by
    rcases le_or_gt 0 c with hc | hc
    · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hc]
      simp [hc]
    · simpa [hc.not_ge] using (EReal.coe_neg'.2 hc).trans_le (EReal.coe_ennreal_nonneg z)
  unfold realExtension
  split_ifs with h
  · simp [key, h]
  · simp only [top_le_iff, EReal.coe_ne_top, false_iff]
    tauto

private lemma lowerSemicontinuous_realExtension (hs : IsClosed s)
    (hlsc : LowerSemicontinuousOn φ s) : LowerSemicontinuous (realExtension s φ) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ ?_
  induction c with
  | bot => simp [preimage, realExtension_ne_bot]
  | top => simp
  | coe c =>
    obtain ⟨v, hv, hsv⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hlsc (ENNReal.ofReal c)
    have hpre : realExtension s φ ⁻¹' Iic (c : EReal) =
        {x | 0 ≤ x} ∩ ENNReal.ofReal ⁻¹' (s ∩ φ ⁻¹' Iic (ENNReal.ofReal c)) ∩ {_x | 0 ≤ c} := by
      ext x
      simp only [mem_preimage, mem_Iic, realExtension_le_coe_iff, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hpre, hsv]
    exact (isClosed_Ici.inter ((hs.inter hv).preimage ENNReal.continuous_ofReal)).inter
      isClosed_const

private lemma convex_epigraph_realExtension (hφ : ConvexOn ℝ≥0 s φ) :
    Convex ℝ {p : ℝ × ℝ | realExtension s φ p.1 ≤ p.2} := by
  rintro ⟨x, c⟩ hx ⟨y, d⟩ hy a b ha hb hab
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  simp only [mem_ofPred_eq, realExtension_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hx hy ⊢
  obtain ⟨hx0, hxs, hxc, hc⟩ := hx
  obtain ⟨hy0, hys, hyd, hd⟩ := hy
  have hcomb {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ENNReal.ofReal (a * u + b * v) = a • ENNReal.ofReal u + b • ENNReal.ofReal v := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul a.coe_nonneg,
      ENNReal.ofReal_mul b.coe_nonneg]
    simp [ENNReal.smul_def]
  have hab' : a + b = 1 := by exact_mod_cast hab
  refine ⟨by positivity, ?_, ?_, by positivity⟩
  · rw [hcomb hx0 hy0]
    exact hφ.1 hxs hys zero_le zero_le hab'
  · rw [hcomb hx0 hy0, hcomb hc hd]
    exact (hφ.2 hxs hys zero_le zero_le hab').trans (by gcongr)

/-- The cast of a nonnegative rational to `ℝ` factors through `ℝ≥0`. -/
private lemma coe_nnratCast (q : ℚ≥0) : ((q : ℝ≥0) : ℝ) = (q : ℚ) := by
  rw [← NNReal.coe_toRealHom, map_nnratCast]
  simp

/-- A rational is the difference of its positive and negative parts, read in `ℝ`. -/
private lemma coe_toNNRat_eq_add (e : ℚ) :
    (((e.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = e + (((-e).toNNRat : ℚ≥0) : ℝ≥0) := by
  have : (e.toNNRat : ℚ) = e + (-e).toNNRat := by
    rcases le_total 0 e with he | he
    · rw [Rat.coe_toNNRat e he, Rat.toNNRat_of_nonpos (neg_nonpos.2 he)]
      simp
    · rw [Rat.coe_toNNRat _ (neg_nonneg.2 he), Rat.toNNRat_of_nonpos he]
      simp
  rw [coe_nnratCast, coe_nnratCast]
  exact_mod_cast this

private lemma exists_nnrat_btwn {a b : ℝ≥0∞} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ ((q : ℝ≥0) : ℝ≥0∞) < b := by
  obtain ⟨q, hq, haq, hqb⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
  lift q to ℚ≥0 using hq
  have : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    rw [coe_nnratCast, Real.coe_toNNReal _ (by positivity)]
  exact ⟨q, this ▸ haq, this ▸ hqb⟩

/-- A real affine function with rational coefficients below `φ` on the reals of `s`, with a value
above `t` at a real `y`. -/
private lemma exists_rat_affine_le (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s)
    (hs : IsClosed s) {y t : ℝ≥0} (hyt : (y : ℝ≥0∞) ∈ s → t < φ y) :
    ∃ b d : ℚ, (∀ x z : ℝ≥0, (x : ℝ≥0∞) ∈ s → φ x = z → (b * x + d : ℝ) ≤ z) ∧
      (t : ℝ) < b * y + d := by
  have hlt : ((t : ℝ) : EReal) < realExtension s φ y := by
    refine not_le.1 fun h ↦ ?_
    rw [realExtension_le_coe_iff] at h
    obtain ⟨-, hys, hle, -⟩ := h
    simp only [ENNReal.ofReal_coe_nnreal] at hys hle
    exact hle.not_gt (hyt hys)
  obtain ⟨t', htt', ht'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨ℓ, c, hle, hval⟩ := TauCeti.exists_affine_le_of_lt (convex_epigraph_realExtension hφ)
    (lowerSemicontinuous_realExtension hs hlsc) realExtension_ne_bot ht'
  have hℓ (x : ℝ) : ℓ x = ℓ 1 * x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  set β := ℓ 1
  have hδ : 0 < β * y + c - t := by
    rw [← hℓ, hval]
    exact sub_pos.2 (EReal.coe_lt_coe_iff.1 htt')
  -- Lowering the coefficients keeps the function below `φ`; a small change keeps the value at `y`.
  obtain ⟨b, hb, hbβ⟩ := exists_rat_btwn
    (show β - (β * y + c - t) / (2 * (y + 1)) < β from sub_lt_self _ (by positivity))
  obtain ⟨d, hd, hdc⟩ := exists_rat_btwn
    (show c - (β * y + c - t) / 2 < c from sub_lt_self _ (by positivity))
  refine ⟨b, d, fun x z hx hxz ↦ ?_, ?_⟩
  · have hx0 : ((β * x + c : ℝ) : EReal) ≤ ((z : ℝ) : EReal) := by
      simpa [realExtension, hx, hℓ, hxz, EReal.coe_nnreal_eq_coe_real] using hle x
    linarith [EReal.coe_le_coe_iff.1 hx0, mul_le_mul_of_nonneg_right hbβ.le x.coe_nonneg]
  · have h1 : (β * y + c - t) / (2 * (y + 1)) * y ≤ (β * y + c - t) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [y.coe_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hb.le y.coe_nonneg]

/-- The case `y ≠ ∞` of `ConvexOn.exists_nnrat_affine_le_of_lt`. -/
private lemma exists_nnrat_affine_le_of_ne_top (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) {y t : ℝ≥0∞} (hy : y ≠ ∞) (ht : t ≠ ∞)
    (hyt : y ∈ s → t < φ y) :
    ∃ p q r u : ℚ≥0, (∀ x ∈ s, (p : ℝ≥0) * x + (q : ℝ≥0) ≤ φ x + (r : ℝ≥0) * x + (u : ℝ≥0)) ∧
      t + (r : ℝ≥0) * y + (u : ℝ≥0) < (p : ℝ≥0) * y + (q : ℝ≥0) := by
  lift y to ℝ≥0 using hy
  lift t to ℝ≥0 using ht
  obtain ⟨b, d, hle, hlt⟩ := exists_rat_affine_le hφ hlsc hs hyt
  -- Write `b` and `d` as differences of nonnegative rationals, with `r ≥ 1` to cover `x = ∞`.
  have hb := coe_toNNRat_eq_add b
  have hd := coe_toNNRat_eq_add d
  refine ⟨b.toNNRat + 1, d.toNNRat, (-b).toNNRat + 1, (-d).toNNRat, fun x hx ↦ ?_, ?_⟩
  · rcases eq_or_ne x ∞ with rfl | hx'
    · simp [ENNReal.mul_top]
    lift x to ℝ≥0 using hx'
    rcases eq_or_ne (φ x) ∞ with hφx | hφx
    · simp [hφx]
    have hx1 := hle x (φ x).toNNReal hx (ENNReal.coe_toNNReal hφx).symm
    rw [← ENNReal.coe_toNNReal hφx]
    generalize (φ x).toNNReal = z at hx1 ⊢
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hb, hd]
    linarith
  · norm_cast
    rw [← NNReal.coe_lt_coe]
    push_cast
    rw [hb, hd]
    linarith

/-- If a convex function on `[0, ∞]` is finite at `∞`, its value there is its least value. -/
private lemma apply_top_le (hφ : ConvexOn ℝ≥0 s φ) (h : ∞ ∈ s) (hne : φ ∞ ≠ ∞) {x : ℝ≥0∞}
    (hx : x ∈ s) : φ ∞ ≤ φ x := by
  have h2 : φ ∞ ≤ (2⁻¹ : ℝ≥0) * φ x + (2⁻¹ : ℝ≥0) * φ ∞ := by
    simpa [ENNReal.smul_def, ENNReal.mul_top] using
      hφ.2 hx h (zero_le (a := (2⁻¹ : ℝ≥0))) (zero_le (a := (2⁻¹ : ℝ≥0))) (by norm_num)
  by_contra! hlt
  lift φ ∞ to ℝ≥0 using hne with z
  lift φ x to ℝ≥0 using hlt.ne_top with w
  norm_cast at h2 hlt
  rw [← NNReal.coe_le_coe] at h2
  rw [← NNReal.coe_lt_coe] at hlt
  push_cast at h2
  linarith

/-- A convex lower semicontinuous function which is infinite at `∞`, if `∞ ∈ s`, and finite at some
point of `s`, grows at least linearly on `s`. -/
private lemma exists_nnrat_mul_le_of_top (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) (htop : ∞ ∈ s → φ ∞ = ∞) {x₀ : ℝ≥0∞}
    (hx₀s : x₀ ∈ s) (hφx₀ : φ x₀ ≠ ∞) :
    ∃ d u : ℚ≥0, 0 < d ∧ ∀ x ∈ s, (d : ℝ≥0) * x ≤ φ x + (u : ℝ≥0) := by
  have hx₀ : x₀ ≠ ∞ := fun h ↦ hφx₀ (h ▸ htop (h ▸ hx₀s))
  -- Near `∞`, the points of `s` have values above `φ x₀`; choose a finite one, `N > x₀`.
  have hnear : ∀ᶠ x in 𝓝 ∞, x ∈ s → φ x₀ < φ x := by
    by_cases h : ∞ ∈ s
    · exact eventually_nhdsWithin_iff.1
        (hlsc ∞ h (φ x₀) (by simpa [htop h] using hφx₀.lt_top))
    · filter_upwards [hs.isOpen_compl.mem_nhds h] with x hx hxs using absurd hxs hx
  obtain ⟨N, hNφ, hN₀⟩ :=
    (ENNReal.tendsto_nat_nhds_top.eventually (hnear.and (lt_mem_nhds hx₀.lt_top))).exists
  -- An affine function below `φ` and above `φ x₀` at `N` has a positive slope.
  obtain ⟨p, q, r, u, hle, hlt⟩ := exists_nnrat_affine_le_of_ne_top hφ hlsc hs
    (ENNReal.natCast_ne_top N) hφx₀ hNφ
  have hrp : r < p := by
    by_contra! hpr
    have hpr' : (p : ℝ≥0) ≤ r := NNRat.cast_le.2 hpr
    have h := hle x₀ hx₀s
    lift x₀ to ℝ≥0 using hx₀
    lift φ x₀ to ℝ≥0 using hφx₀ with z
    norm_cast at h hlt hN₀
    rw [← NNReal.coe_le_coe] at h hpr'
    rw [← NNReal.coe_lt_coe] at hlt hN₀
    push_cast at h hlt hN₀
    nlinarith
  obtain ⟨d, hd, rfl⟩ := lt_iff_exists_pos_add.1 hrp
  refine ⟨d, u, hd, fun x hx ↦ ?_⟩
  rcases eq_or_ne x ∞ with rfl | hx'
  · simp [htop hx]
  have h := (le_self_add).trans (hle x hx)
  rw [NNRat.cast_add, ENNReal.coe_add, add_mul, add_right_comm, add_comm (φ x + _)] at h
  exact (ENNReal.add_le_add_iff_left (by finiteness)).1 h

/-- **Separation by pairs of affine expressions on `[0, ∞]`.** Let `φ` be convex and lower
semicontinuous on a closed set `s ⊆ [0, ∞]`. If `t < ∞` and `y` is not a point of `s` with
`φ y ≤ t`, then there are nonnegative rationals `p, q, r, u` such that `p x + q ≤ φ x + r x + u` for
all `x ∈ s`, while `t + r y + u < p y + q`.

At finite points this says that the affine function `x ↦ (p - r) x + (q - u)` is at most `φ` on `s`
and larger than `t` at `y`. At `x = ∞` the first inequality is weaker than that: it is trivial if
`r > 0`, whatever the sign of `p - r`. At `y = ∞` the second one forces `r = 0`. -/
theorem ConvexOn.exists_nnrat_affine_le_of_lt (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s) {y t : ℝ≥0∞} (ht : t ≠ ∞)
    (hyt : y ∈ s → t < φ y) :
    ∃ p q r u : ℚ≥0, (∀ x ∈ s, p * x + q ≤ φ x + r * x + u) ∧ t + r * y + u < p * y + q := by
  simp only [← ENNReal.coe_nnratCast]
  rcases ne_or_eq y ∞ with hy | rfl
  · exact exists_nnrat_affine_le_of_ne_top hφ hlsc hs hy ht hyt
  -- If the values of `φ` on `s` are bounded below by a rational `q > t`, the constant `q` works.
  by_cases hconst : ∃ q : ℚ≥0, t < (q : ℝ≥0) ∧ ∀ x ∈ s, ((q : ℝ≥0) : ℝ≥0∞) ≤ φ x
  · obtain ⟨q, htq, hq⟩ := hconst
    exact ⟨0, q, 0, 0, by simpa using hq, by simpa using htq⟩
  push Not at hconst
  -- Otherwise `φ` takes a finite value on `s`, and `φ ∞ = ∞` if `∞ ∈ s`.
  have htop (h : ∞ ∈ s) : φ ∞ = ∞ := by
    by_contra hne
    obtain ⟨q, htq, hq⟩ := exists_nnrat_btwn (hyt h)
    obtain ⟨x, hx, hxq⟩ := hconst q htq
    exact ((hxq.trans hq).trans_le (apply_top_le hφ h hne hx)).false
  obtain ⟨q₀, htq₀, -⟩ := exists_nnrat_btwn ht.lt_top
  obtain ⟨x₀, hx₀s, hx₀q⟩ := hconst q₀ htq₀
  obtain ⟨d, u, hd, hdu⟩ := exists_nnrat_mul_le_of_top hφ hlsc hs htop hx₀s hx₀q.ne_top
  have hd' : (d : ℝ≥0) ≠ 0 := NNRat.cast_ne_zero.2 hd.ne'
  exact ⟨d, 0, 0, u, by simpa using hdu, by simp [ENNReal.mul_top, hd', ht.lt_top]⟩
