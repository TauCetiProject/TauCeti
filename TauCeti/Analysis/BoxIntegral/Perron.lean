/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.MonotoneOfDini
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Perron major and minor functions

The Perron integral of `f : ℝ → ℝ` on `[a, b]` is defined by comparison functions with
one-sided Dini derivatives bounding `f`. A *major function* `M` (`TauCeti.IsPerronMajor`) has
lower right Dini derivative at least `f x` at every `x ∈ [a, b)` and lower left Dini derivative at
least `f x` at every `x ∈ (a, b]`; a *minor function* `m` (`TauCeti.IsPerronMinor`) has the upper
Dini derivatives at most `f x` at the same points. No continuity is required of either. The
*upper Perron integral* `TauCeti.perronUpper f a b` is the infimum of `M b - M a` over major
functions and the *lower Perron integral* `TauCeti.perronLower f a b` the supremum of `m b - m a`
over minor functions, both in `EReal`, so that they are `⊤` and `⊥` when there is no major or no
minor function. The function `f` has Perron integral `y` (`TauCeti.HasPerronIntegral`) when both
equal `y`. For `a ≤ b` this holds exactly when `f` has Henstock–Kurzweil integral `y` on `[a, b]`,
by `TauCeti.hasPerronIntegral_iff` in `TauCeti.Analysis.BoxIntegral.Oriented.Perron`.

The Perron integral is unoriented and is only meaningful for `a ≤ b`. When `b < a` the conditions
on `[a, b)` and `(a, b]` are vacuous, so every function is a major and a minor function
(`TauCeti.isPerronMajor_of_lt`, `TauCeti.isPerronMinor_of_lt`), the upper Perron integral is `⊥`
(`TauCeti.perronUpper_of_lt`), the lower one is `⊤` (`TauCeti.perronLower_of_lt`), and `f` has no
Perron integral (`TauCeti.not_hasPerronIntegral_of_lt`).

## Main results

* `TauCeti.IsPerronMajor.add`, `TauCeti.isPerronMajor_neg_iff`: major functions add, and `m` is a
  minor function of `f` exactly when `-m` is a major function of `-f`.
* `TauCeti.IsPerronMajor.monotoneOn_sub`: a major function minus a minor function of the same
  `f` is monotone on `[a, b]`. It rests on `TauCeti.Real.monotoneOn_of_lowerDini_nonneg`, the
  monotonicity of a function with nonnegative lower Dini derivatives from both sides, which needs
  no continuity.
* `TauCeti.perronLower_eq_neg_perronUpper_neg`: the lower Perron integral of `f` is the negative
  of the upper Perron integral of `-f`.
* `TauCeti.perronUpper_neg`, `TauCeti.perronLower_neg`, `TauCeti.hasPerronIntegral_neg_iff`:
  negation exchanges the upper and the lower Perron integral; `TauCeti.perronUpper_self`,
  `TauCeti.perronLower_self`, `TauCeti.hasPerronIntegral_self_iff`: on `[a, a]` both are `0`.
* `TauCeti.perronLower_le_perronUpper`: for `a ≤ b` the lower Perron integral is at most the
  upper one, so `f` has Perron integral `y` as soon as the upper Perron integral is at most `y`
  and the lower one at least `y`
  (`TauCeti.hasPerronIntegral_iff_perronUpper_le_and_le_perronLower`).
* `TauCeti.isPerronMajor_of_eventually_le` and
  `TauCeti.IsPerronMajor.exists_pos_forall_sub_mul_sub_le`: local bounds `f x * (z - x)` on the
  increments of `M` make it a major function, and conversely a major function satisfies them up to
  an arbitrarily small error in the slope, on all short intervals around a point.
* `TauCeti.hasPerronIntegral_of_hasDerivWithinAt`: a function with a derivative relative to
  `[a, b]` at every point of `[a, b]` is both a major and a minor function of its derivative, so the
  derivative has Perron integral `F b - F a`. This applies, for instance, to the derivative of
  `x ↦ x² sin (x⁻²)` on `[0, 1]`, which is not Lebesgue integrable there
  (`TauCeti.BoxIntegral.Examples.hasPerronIntegral_deriv_oscillatoryPrimitive`).
* `TauCeti.not_isPerronMajor_endpoint_jump`: the left condition at the endpoint `b` cannot be
  dropped. The function equal to `-1` at `1` and to `0` elsewhere has every Dini derivative `0` on
  `[0, 1)`, but it is not a major function of `0` on `[0, 1]`; with the left condition imposed only
  on `(a, b)` it would be one, and the upper Perron integral of `0` on `[0, 1]` would be at most
  `-1`.

## References

* R. M. Dudley and R. Norvaiša, *Concrete Functional Calculus*, Springer Monographs in
  Mathematics, Springer, 2011, Lemma 2.62, p. 62 (Ward-form major functions, defined by local
  inequalities with a gauge, dominate Ward-form minor functions; the Dini-derivative version here
  is derived instead from `TauCeti.Real.monotoneOn_of_lowerDini_nonneg`).
* R. A. Gordon, *The Integrals of Lebesgue, Denjoy, Perron, and Henstock*, Graduate Studies in
  Mathematics 4, American Mathematical Society, 1994, Chapter 8.
-/

public section

open Filter Set
open TauCeti.Real
open scoped Topology

namespace TauCeti

variable {f g M N m n F : ℝ → ℝ} {a b y : ℝ}

/-- `M` is a *Perron major function* of `f` on `[a, b]`: its lower right Dini derivative is at
least `f x` at every `x ∈ [a, b)`, and its lower left Dini derivative is at least `f x` at every
`x ∈ (a, b]`. Since `f x` is real, both lower Dini derivatives are `> ⊥` there. No continuity of
`M` is required. -/
@[mk_iff]
structure IsPerronMajor (f M : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The lower right Dini derivative of `M` is at least `f` on `[a, b)`. -/
  le_lowerRightDini : ∀ x ∈ Ico a b, (f x : EReal) ≤ lowerRightDini M x
  /-- The lower left Dini derivative of `M` is at least `f` on `(a, b]`. -/
  le_lowerLeftDini : ∀ x ∈ Ioc a b, (f x : EReal) ≤ lowerLeftDini M x

/-- `m` is a *Perron minor function* of `f` on `[a, b]`: its upper right Dini derivative is at
most `f x` at every `x ∈ [a, b)`, and its upper left Dini derivative is at most `f x` at every
`x ∈ (a, b]`. No continuity of `m` is required. -/
@[mk_iff]
structure IsPerronMinor (f m : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The upper right Dini derivative of `m` is at most `f` on `[a, b)`. -/
  upperRightDini_le : ∀ x ∈ Ico a b, upperRightDini m x ≤ (f x : EReal)
  /-- The upper left Dini derivative of `m` is at most `f` on `(a, b]`. -/
  upperLeftDini_le : ∀ x ∈ Ioc a b, upperLeftDini m x ≤ (f x : EReal)

/-- `-m` is a major function of `-f` exactly when `m` is a minor function of `f`. -/
@[simp]
theorem isPerronMajor_neg_iff : IsPerronMajor (-f) (-m) a b ↔ IsPerronMinor f m a b := by
  have hr (x : ℝ) : ((-f) x : EReal) ≤ lowerRightDini (-m) x ↔ upperRightDini m x ≤ f x := by
    rw [lowerRightDini_neg, Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff]
  have hl (x : ℝ) : ((-f) x : EReal) ≤ lowerLeftDini (-m) x ↔ upperLeftDini m x ≤ f x := by
    rw [lowerLeftDini_neg, Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff]
  simp only [isPerronMajor_iff, isPerronMinor_iff, hr, hl]

/-- `-M` is a minor function of `-f` exactly when `M` is a major function of `f`. -/
@[simp]
theorem isPerronMinor_neg_iff : IsPerronMinor (-f) (-M) a b ↔ IsPerronMajor f M a b := by
  simpa only [neg_neg] using (isPerronMajor_neg_iff (f := -f) (m := -M)).symm

/-- The sum of major functions of `f` and `g` is a major function of `f + g`. -/
theorem IsPerronMajor.add (hM : IsPerronMajor f M a b) (hN : IsPerronMajor g N a b) :
    IsPerronMajor (f + g) (M + N) a b where
  le_lowerRightDini x hx := by
    rw [Pi.add_apply, EReal.coe_add]
    exact (add_le_add (hM.le_lowerRightDini x hx) (hN.le_lowerRightDini x hx)).trans
      (le_lowerRightDini_add M N x)
  le_lowerLeftDini x hx := by
    rw [Pi.add_apply, EReal.coe_add]
    exact (add_le_add (hM.le_lowerLeftDini x hx) (hN.le_lowerLeftDini x hx)).trans
      (le_lowerLeftDini_add M N x)

/-- The sum of minor functions of `f` and `g` is a minor function of `f + g`. -/
theorem IsPerronMinor.add (hm : IsPerronMinor f m a b) (hn : IsPerronMinor g n a b) :
    IsPerronMinor (f + g) (m + n) a b := by
  rw [← isPerronMajor_neg_iff, neg_add, neg_add]
  exact (isPerronMajor_neg_iff.2 hm).add (isPerronMajor_neg_iff.2 hn)

/-- A major function of a function nonnegative on `[a, b]` is monotone on `[a, b]`. -/
theorem IsPerronMajor.monotoneOn (hM : IsPerronMajor f M a b) (hf : ∀ x ∈ Icc a b, 0 ≤ f x) :
    MonotoneOn M (Icc a b) :=
  monotoneOn_of_lowerDini_nonneg
    (fun x hx ↦ (EReal.coe_nonneg.2 (hf x (Ico_subset_Icc_self hx))).trans
      (hM.le_lowerRightDini x hx))
    fun x hx ↦ (EReal.coe_nonneg.2 (hf x (Ioc_subset_Icc_self hx))).trans
      (hM.le_lowerLeftDini x hx)

/-- **Major functions dominate minor functions.** A major function minus a minor function of the
same `f` is monotone on `[a, b]`. Dudley–Norvaiša, Lemma 2.62, proves the analogue for major and
minor functions of Ward's form; this Dini-derivative version follows from the monotonicity
criterion `TauCeti.Real.monotoneOn_of_lowerDini_nonneg`. -/
theorem IsPerronMajor.monotoneOn_sub (hM : IsPerronMajor f M a b) (hm : IsPerronMinor f m a b) :
    MonotoneOn (M - m) (Icc a b) := by
  rw [sub_eq_add_neg]
  exact (hM.add (isPerronMajor_neg_iff.2 hm)).monotoneOn fun x _ ↦ by simp

/-- On a reversed interval every function is a major function. -/
theorem isPerronMajor_of_lt (hba : b < a) : IsPerronMajor f M a b where
  le_lowerRightDini _ hx := (lt_asymm hba (hx.1.trans_lt hx.2)).elim
  le_lowerLeftDini _ hx := (lt_asymm hba (hx.1.trans_le hx.2)).elim

/-- On a reversed interval every function is a minor function. -/
theorem isPerronMinor_of_lt (hba : b < a) : IsPerronMinor f m a b := by
  rw [← isPerronMajor_neg_iff]
  exact isPerronMajor_of_lt hba

/-- **Local increments of a major function.** If at every `x ∈ [a, b)` the increment `M z - M x` is
at least `f x * (z - x)` for `z` close to `x` on the right, and at every `x ∈ (a, b]` it is at most
`f x * (z - x)` for `z` close to `x` on the left, then `M` is a major function of `f` on `[a, b]`.
These are the major functions of Ward's form (Dudley–Norvaiša, (2.57), p. 62). -/
theorem isPerronMajor_of_eventually_le
    (hr : ∀ x ∈ Ico a b, ∀ᶠ z in 𝓝[>] x, f x * (z - x) ≤ M z - M x)
    (hl : ∀ x ∈ Ioc a b, ∀ᶠ z in 𝓝[<] x, M z - M x ≤ f x * (z - x)) : IsPerronMajor f M a b where
  le_lowerRightDini x hx := by
    rw [lowerRightDini_def]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hr x hx, self_mem_nhdsWithin] with z hz hxz
    rw [EReal.coe_le_coe_iff, slope_def_field, le_div_iff₀ (sub_pos.2 hxz)]
    exact hz
  le_lowerLeftDini x hx := by
    rw [lowerLeftDini_def]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hl x hx, self_mem_nhdsWithin] with z hz hzx
    rw [EReal.coe_le_coe_iff, slope_def_field, le_div_iff_of_neg (sub_neg.2 hzx)]
    exact hz

/-- **Local increments of a minor function.** If at every `x ∈ [a, b)` the increment `m z - m x` is
at most `f x * (z - x)` for `z` close to `x` on the right, and at every `x ∈ (a, b]` it is at least
`f x * (z - x)` for `z` close to `x` on the left, then `m` is a minor function of `f` on
`[a, b]`. -/
theorem isPerronMinor_of_eventually_le
    (hr : ∀ x ∈ Ico a b, ∀ᶠ z in 𝓝[>] x, m z - m x ≤ f x * (z - x))
    (hl : ∀ x ∈ Ioc a b, ∀ᶠ z in 𝓝[<] x, f x * (z - x) ≤ m z - m x) : IsPerronMinor f m a b := by
  rw [← isPerronMajor_neg_iff]
  refine isPerronMajor_of_eventually_le (fun x hx ↦ (hr x hx).mono fun z hz ↦ ?_)
    fun x hx ↦ (hl x hx).mono fun z hz ↦ ?_
  all_goals
    simp only [Pi.neg_apply]
    linarith

/-- **A major function dominates the Riemann terms of short intervals.** For a major function `M` of
`f` on `[a, b]` and `ε > 0` there is a positive function `δ` such that every interval
`[u, v] ⊆ [a, b]` that contains `t` and lies within `δ t` of it satisfies
`(f t - ε) * (v - u) ≤ M v - M u`. -/
theorem IsPerronMajor.exists_pos_forall_sub_mul_sub_le (hM : IsPerronMajor f M a b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ t, 0 < δ t) ∧ ∀ u v t, a ≤ u → v ≤ b → t ∈ Icc u v → t - u ≤ δ t →
      v - t ≤ δ t → (f t - ε) * (v - u) ≤ M v - M u := by
  have hlt (t : ℝ) : ((f t - ε : ℝ) : EReal) < f t := EReal.coe_lt_coe_iff.2 (sub_lt_self _ hε)
  have hr (t : ℝ) : ∃ δ > 0, a ≤ t → ∀ v ∈ Ioc t b, v - t ≤ δ →
      (f t - ε) * (v - t) ≤ M v - M t := by
    by_cases ht : t ∈ Ico a b
    swap
    · exact ⟨1, one_pos, fun hat v hv _ ↦ (ht ⟨hat, hv.1.trans_le hv.2⟩).elim⟩
    have h := (hlt t).trans_le (hM.le_lowerRightDini t ht)
    rw [lowerRightDini_def] at h
    obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_lt_of_lt_liminf h)
    refine ⟨w - t, sub_pos.2 hw, fun _ v hv hvw ↦ ?_⟩
    have hs := EReal.coe_lt_coe_iff.1 (hsub ⟨hv.1, by linarith⟩)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hv.1)] at hs
    exact hs.le
  have hl (t : ℝ) : ∃ δ > 0, t ≤ b → ∀ u ∈ Ico a t, t - u ≤ δ →
      (f t - ε) * (t - u) ≤ M t - M u := by
    by_cases ht : t ∈ Ioc a b
    swap
    · exact ⟨1, one_pos, fun htb u hu _ ↦ (ht ⟨hu.1.trans_lt hu.2, htb⟩).elim⟩
    have h := (hlt t).trans_le (hM.le_lowerLeftDini t ht)
    rw [lowerLeftDini_def] at h
    obtain ⟨w, hw, hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 (eventually_lt_of_lt_liminf h)
    refine ⟨t - w, sub_pos.2 hw, fun _ u hu huw ↦ ?_⟩
    have hs := EReal.coe_lt_coe_iff.1 (hsub ⟨by linarith, hu.2⟩)
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.2 hu.2)] at hs
    linarith
  choose δr hδr hr using hr
  choose δl hδl hl using hl
  refine ⟨fun t ↦ min (δr t) (δl t), fun t ↦ lt_min (hδr t) (hδl t),
    fun u v t hau hvb ht hu hv ↦ ?_⟩
  have h₁ : (f t - ε) * (v - t) ≤ M v - M t := by
    rcases ht.2.eq_or_lt with rfl | htv
    · simp
    · exact hr t (hau.trans ht.1) v ⟨htv, hvb⟩ (hv.trans (min_le_left ..))
  have h₂ : (f t - ε) * (t - u) ≤ M t - M u := by
    rcases ht.1.eq_or_lt with rfl | hut
    · simp
    · exact hl t (ht.2.trans hvb) u ⟨hau, hut⟩ (hu.trans (min_le_right ..))
  linarith

/-- **A minor function is dominated by the Riemann terms of short intervals.** For a minor function
`m` of `f` on `[a, b]` and `ε > 0` there is a positive function `δ` such that every interval
`[u, v] ⊆ [a, b]` that contains `t` and lies within `δ t` of it satisfies
`m v - m u ≤ (f t + ε) * (v - u)`. -/
theorem IsPerronMinor.exists_pos_forall_sub_le_add_mul_sub (hm : IsPerronMinor f m a b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ → ℝ, (∀ t, 0 < δ t) ∧ ∀ u v t, a ≤ u → v ≤ b → t ∈ Icc u v → t - u ≤ δ t →
      v - t ≤ δ t → m v - m u ≤ (f t + ε) * (v - u) := by
  obtain ⟨δ, hδ, h⟩ := (isPerronMajor_neg_iff.2 hm).exists_pos_forall_sub_mul_sub_le hε
  refine ⟨δ, hδ, fun u v t hau hvb ht hu hv ↦ ?_⟩
  have := h u v t hau hvb ht hu hv
  simp only [Pi.neg_apply] at this
  linarith

/-- The increment of a major function over `[a, b]` is at least that of a minor function. -/
theorem IsPerronMajor.sub_le_sub (hM : IsPerronMajor f M a b) (hm : IsPerronMinor f m a b)
    (hab : a ≤ b) : m b - m a ≤ M b - M a := by
  have := hM.monotoneOn_sub hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only [Pi.sub_apply] at this
  linarith

/-- The *upper Perron integral* of `f` on `[a, b]`: the infimum of `M b - M a` over the major
functions `M` of `f` on `[a, b]`, in `EReal`. It is `⊤` when `f` has no major function, and `⊥`
when `b < a`, since then every function is a major function. -/
noncomputable def perronUpper (f : ℝ → ℝ) (a b : ℝ) : EReal :=
  ⨅ (M : ℝ → ℝ) (_ : IsPerronMajor f M a b), ((M b - M a : ℝ) : EReal)

/-- The *lower Perron integral* of `f` on `[a, b]`: the supremum of `m b - m a` over the minor
functions `m` of `f` on `[a, b]`, in `EReal`. It is `⊥` when `f` has no minor function, and `⊤`
when `b < a`, since then every function is a minor function. -/
noncomputable def perronLower (f : ℝ → ℝ) (a b : ℝ) : EReal :=
  ⨆ (m : ℝ → ℝ) (_ : IsPerronMinor f m a b), ((m b - m a : ℝ) : EReal)

/-- The upper Perron integral is the infimum of the increments of the major functions. -/
theorem perronUpper_def :
    perronUpper f a b = ⨅ (M : ℝ → ℝ) (_ : IsPerronMajor f M a b), ((M b - M a : ℝ) : EReal) :=
  (rfl)

/-- The lower Perron integral is the supremum of the increments of the minor functions. -/
theorem perronLower_def :
    perronLower f a b = ⨆ (m : ℝ → ℝ) (_ : IsPerronMinor f m a b), ((m b - m a : ℝ) : EReal) :=
  (rfl)

/-- The upper Perron integral is below `z` exactly when some major function has increment below
`z`. -/
theorem perronUpper_lt_iff {z : EReal} :
    perronUpper f a b < z ↔ ∃ M, IsPerronMajor f M a b ∧ ((M b - M a : ℝ) : EReal) < z := by
  simp only [perronUpper_def, iInf_lt_iff, exists_prop]

/-- The lower Perron integral is above `z` exactly when some minor function has increment above
`z`. -/
theorem lt_perronLower_iff {z : EReal} :
    z < perronLower f a b ↔ ∃ m, IsPerronMinor f m a b ∧ z < ((m b - m a : ℝ) : EReal) := by
  simp only [perronLower_def, lt_iSup_iff, exists_prop]

/-- A lower bound for the upper Perron integral is a lower bound for the increment of every
major function. -/
theorem le_perronUpper_iff {z : EReal} :
    z ≤ perronUpper f a b ↔ ∀ M, IsPerronMajor f M a b → z ≤ ((M b - M a : ℝ) : EReal) :=
  le_iInf₂_iff

/-- An upper bound for the lower Perron integral is an upper bound for the increment of every
minor function. -/
theorem perronLower_le_iff {z : EReal} :
    perronLower f a b ≤ z ↔ ∀ m, IsPerronMinor f m a b → ((m b - m a : ℝ) : EReal) ≤ z :=
  iSup₂_le_iff

/-- The upper Perron integral is at most the increment of any major function. -/
theorem IsPerronMajor.perronUpper_le (hM : IsPerronMajor f M a b) :
    perronUpper f a b ≤ ((M b - M a : ℝ) : EReal) :=
  iInf₂_le M hM

/-- The lower Perron integral is at least the increment of any minor function. -/
theorem IsPerronMinor.le_perronLower (hm : IsPerronMinor f m a b) :
    ((m b - m a : ℝ) : EReal) ≤ perronLower f a b :=
  le_iSup₂ (f := fun m (_ : IsPerronMinor f m a b) ↦ ((m b - m a : ℝ) : EReal)) m hm

/-- The upper Perron integral is `⊤` exactly when there is no major function. -/
@[simp]
theorem perronUpper_eq_top_iff : perronUpper f a b = ⊤ ↔ ∀ M, ¬IsPerronMajor f M a b := by
  simp only [perronUpper, iInf_eq_top, EReal.coe_ne_top, imp_false]

/-- The lower Perron integral is `⊥` exactly when there is no minor function. -/
@[simp]
theorem perronLower_eq_bot_iff : perronLower f a b = ⊥ ↔ ∀ m, ¬IsPerronMinor f m a b := by
  simp only [perronLower, iSup_eq_bot, EReal.coe_ne_bot, imp_false]

/-- The lower Perron integral of `f` is the negative of the upper Perron integral of `-f`. -/
theorem perronLower_eq_neg_perronUpper_neg : perronLower f a b = -perronUpper (-f) a b := by
  refine le_antisymm (perronLower_le_iff.2 fun m hm ↦ ?_) (EReal.neg_le.1 ?_)
  · refine EReal.le_neg.1 ((isPerronMajor_neg_iff.2 hm).perronUpper_le.trans_eq ?_)
    simp only [Pi.neg_apply, ← EReal.coe_neg, neg_sub_neg, neg_sub]
  · refine le_perronUpper_iff.2 fun M hM ↦ EReal.neg_le.1 ?_
    have hM' : IsPerronMinor f (-M) a b := by
      simpa only [neg_neg] using (isPerronMinor_neg_iff (f := -f)).2 hM
    refine Eq.trans_le ?_ hM'.le_perronLower
    simp only [Pi.neg_apply, ← EReal.coe_neg, neg_sub_neg, neg_sub]

/-- On a reversed interval the upper Perron integral is `⊥`. -/
theorem perronUpper_of_lt (hba : b < a) : perronUpper f a b = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y ↦ perronUpper_lt_iff.2
    ⟨fun x ↦ if x = b then y - 1 else 0, isPerronMajor_of_lt hba, ?_⟩
  simp only [hba.ne', ↓reduceIte, sub_zero, EReal.coe_lt_coe_iff]
  linarith

/-- On a reversed interval the lower Perron integral is `⊤`. -/
theorem perronLower_of_lt (hba : b < a) : perronLower f a b = ⊤ := by
  rw [perronLower_eq_neg_perronUpper_neg, perronUpper_of_lt hba, EReal.neg_bot]

/-- **The lower Perron integral is at most the upper one** on an interval `[a, b]` with
`a ≤ b`. -/
theorem perronLower_le_perronUpper (hab : a ≤ b) : perronLower f a b ≤ perronUpper f a b :=
  perronLower_le_iff.2 fun _ hm ↦ le_perronUpper_iff.2 fun _ hM ↦
    EReal.coe_le_coe_iff.2 (hM.sub_le_sub hm hab)

/-- `f` has *Perron integral* `y` on `[a, b]`: its upper and lower Perron integrals both equal
`y`. The integral is unoriented and only meaningful for `a ≤ b`: when `b < a` the upper Perron
integral is `⊥`, so `HasPerronIntegral f a b y` holds for no `y`. -/
@[mk_iff hasPerronIntegral_def]
structure HasPerronIntegral (f : ℝ → ℝ) (a b y : ℝ) : Prop where
  /-- The upper Perron integral is `y`. -/
  perronUpper_eq : perronUpper f a b = y
  /-- The lower Perron integral is `y`. -/
  perronLower_eq : perronLower f a b = y

/-- The upper Perron integral of `-f` is the negative of the lower Perron integral of `f`. -/
@[simp]
theorem perronUpper_neg (f : ℝ → ℝ) (a b : ℝ) : perronUpper (-f) a b = -perronLower f a b := by
  rw [perronLower_eq_neg_perronUpper_neg, neg_neg]

/-- The lower Perron integral of `-f` is the negative of the upper Perron integral of `f`. -/
@[simp]
theorem perronLower_neg (f : ℝ → ℝ) (a b : ℝ) : perronLower (-f) a b = -perronUpper f a b := by
  rw [perronLower_eq_neg_perronUpper_neg, neg_neg]

/-- `-f` has Perron integral `y` exactly when `f` has Perron integral `-y`. -/
@[simp]
theorem hasPerronIntegral_neg_iff :
    HasPerronIntegral (-f) a b y ↔ HasPerronIntegral f a b (-y) := by
  simp only [hasPerronIntegral_def, perronUpper_neg, perronLower_neg, EReal.coe_neg,
    neg_eq_iff_eq_neg, and_comm]

/-- On the degenerate interval `[a, a]` the upper Perron integral is `0`: every function is a
major function there. -/
@[simp]
theorem perronUpper_self (f : ℝ → ℝ) (a : ℝ) : perronUpper f a a = 0 := by
  simp [perronUpper_def, isPerronMajor_iff]

/-- On the degenerate interval `[a, a]` the lower Perron integral is `0`: every function is a
minor function there. -/
@[simp]
theorem perronLower_self (f : ℝ → ℝ) (a : ℝ) : perronLower f a a = 0 := by
  rw [perronLower_eq_neg_perronUpper_neg, perronUpper_self, neg_zero]

/-- The Perron integral is unique. -/
theorem HasPerronIntegral.unique {y' : ℝ} (h : HasPerronIntegral f a b y)
    (h' : HasPerronIntegral f a b y') : y = y' :=
  EReal.coe_injective (h.perronUpper_eq.symm.trans h'.perronUpper_eq)

/-- On a reversed interval no function has a Perron integral. -/
theorem not_hasPerronIntegral_of_lt (hba : b < a) : ¬HasPerronIntegral f a b y := fun h ↦
  EReal.bot_ne_coe y ((perronUpper_of_lt hba).symm.trans h.perronUpper_eq)

/-- For `a ≤ b`, `f` has Perron integral `y` on `[a, b]` exactly when the upper Perron integral is
at most `y` and the lower one is at least `y`. -/
theorem hasPerronIntegral_iff_perronUpper_le_and_le_perronLower (hab : a ≤ b) :
    HasPerronIntegral f a b y ↔ perronUpper f a b ≤ y ∧ (y : EReal) ≤ perronLower f a b := by
  refine ⟨fun h ↦ ⟨h.perronUpper_eq.le, h.perronLower_eq.ge⟩, fun ⟨hu, hl⟩ ↦ ?_⟩
  have := perronLower_le_perronUpper (f := f) hab
  exact ⟨le_antisymm hu (hl.trans this), le_antisymm (this.trans hu) hl⟩

/-- For `a ≤ b`, a function that is both a major and a minor function of `f` on `[a, b]` gives the
Perron integral of `f` as its increment. -/
theorem IsPerronMajor.hasPerronIntegral (hab : a ≤ b) (hM : IsPerronMajor f F a b)
    (hm : IsPerronMinor f F a b) : HasPerronIntegral f a b (F b - F a) :=
  (hasPerronIntegral_iff_perronUpper_le_and_le_perronLower hab).2
    ⟨hM.perronUpper_le, hm.le_perronLower⟩

/-- Over the degenerate interval `[a, a]` every function has Perron integral `0`. -/
@[simp]
theorem hasPerronIntegral_self_iff : HasPerronIntegral f a a y ↔ y = 0 := by
  rw [hasPerronIntegral_def, perronUpper_self, perronLower_self, and_self, eq_comm,
    EReal.coe_eq_zero]

/-- A function with derivative `f x` relative to `[a, b]` at every `x ∈ [a, b]` is a major function
of `f` on `[a, b]`. -/
theorem isPerronMajor_of_hasDerivWithinAt
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) : IsPerronMajor f F a b where
  le_lowerRightDini x hx := (hasDerivWithinAt_Ioi_iff_dini.1 <|
    (hF x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hx)).2.ge
  le_lowerLeftDini x hx := (hasDerivWithinAt_Iio_iff_dini.1 <|
    (hF x (Ioc_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem hx)).2.ge

/-- A function with derivative `f x` relative to `[a, b]` at every `x ∈ [a, b]` is a minor function
of `f` on `[a, b]`. -/
theorem isPerronMinor_of_hasDerivWithinAt
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) : IsPerronMinor f F a b := by
  rw [← isPerronMajor_neg_iff]
  exact isPerronMajor_of_hasDerivWithinAt fun x hx ↦ (hF x hx).neg

/-- **Derivatives are Perron integrable.** If `F` has derivative `f x` relative to `[a, b]` at
every `x ∈ [a, b]`, then `f` has Perron integral `F b - F a` on `[a, b]`. -/
theorem hasPerronIntegral_of_hasDerivWithinAt (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) :
    HasPerronIntegral f a b (F b - F a) :=
  (isPerronMajor_of_hasDerivWithinAt hF).hasPerronIntegral hab
    (isPerronMinor_of_hasDerivWithinAt hF)

/-- A constant `c` has Perron integral `c * (b - a)` on `[a, b]`, with the major and minor function
`x ↦ x * c`. -/
theorem hasPerronIntegral_const (c : ℝ) (hab : a ≤ b) :
    HasPerronIntegral (fun _ ↦ c) a b (c * (b - a)) := by
  rw [mul_sub, mul_comm c b, mul_comm c a]
  exact hasPerronIntegral_of_hasDerivWithinAt hab fun _ _ ↦
    (hasDerivAt_mul_const c).hasDerivWithinAt

/-- The left condition at the right endpoint cannot be dropped from `TauCeti.IsPerronMajor`. The
function equal to `-1` at `1` and to `0` elsewhere has every Dini derivative `0` on `[0, 1)`, but
its left difference quotients at `1` tend to `-∞`, so it is not a major function of `0` on
`[0, 1]`. -/
theorem not_isPerronMajor_endpoint_jump :
    ¬IsPerronMajor (fun _ ↦ 0) (fun x ↦ if x = 1 then -1 else 0) 0 1 := by
  intro h
  have h1 := (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < (fun _ : ℝ ↦ (0 : ℝ)) 1)).trans_le
    (h.le_lowerLeftDini 1 ⟨one_pos, le_rfl⟩)
  rw [lowerLeftDini_def] at h1
  obtain ⟨y, hy, hy01⟩ :=
    ((eventually_lt_of_lt_liminf h1).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hy1 : y - 1 < 0 := by linarith [hy01.2]
  simp only [EReal.coe_lt_coe_iff, slope_def_field, hy01.2.ne, ↓reduceIte] at hy
  rw [lt_div_iff_of_neg hy1] at hy
  linarith [hy01.1]

end TauCeti
