/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Real.MonotoneOfDini

/-!
# The Perron integral

The Perron integral of `f : ℝ → ℝ` over `[a, b]` is defined by major and minor functions. A major
function `M` (`IsPerronMajor`) has lower one-sided Dini derivatives at least `f x`, and a minor
function `m` (`IsPerronMinor`) has upper one-sided Dini derivatives at most `f x`, where the
right-hand condition is imposed on `[a, b)` and the left-hand condition on `(a, b]`. Neither is
required to be continuous. The upper integral `perronUpper` is the infimum of `M b - M a` over major
functions and the lower integral `perronLower` is the supremum of `m b - m a` over minor functions,
both in `EReal`; `f` has Perron integral `y` (`HasPerronIntegral`) when both equal the real
number `y`.

## Main results

* `IsPerronMajor.monotoneOn_sub`: a major function minus a minor function is monotone on `[a, b]`.
* `perronLower_le_perronUpper`: for `a ≤ b` the lower integral is at most the upper one.
* `perronUpper_neg`, `perronLower_neg`, `hasPerronIntegral_neg_iff`: passing from `f` to `-f`
  exchanges major and minor functions.
* `hasPerronIntegral_of_hasDerivWithinAt`: a function `F` differentiable relative to `[a, b]` at
  every point of `[a, b]` is a major and a minor function of its derivative, which therefore has
  Perron integral `F b - F a`, with no integrability assumption on the derivative.
* `not_isPerronMajor_endpoint_jump`: the condition at the endpoint `b` excludes a jump at `b`.

The definitions are meant for `a ≤ b`. For `b < a` the conditions on major and minor functions are
empty, so that the upper integral is `⊥`, the lower one is `⊤`, and no function has a Perron
integral.

## References

* R. M. Dudley and R. Norvaiša, *Concrete Functional Calculus*, Springer Monographs in Mathematics,
  2011, Lemma 2.62, p. 62, where the major and minor functions are those of Ward, defined by local
  inequalities in place of Dini derivatives.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.BoxIntegral

open TauCeti.Real

variable {f F M m : ℝ → ℝ} {a b y y' : ℝ}

/-- `M` is a Perron major function of `f` on `[a, b]`: its lower right Dini derivative is at
least `f x` at every `x ∈ [a, b)`, and its lower left Dini derivative is at least `f x` at every
`x ∈ (a, b]`. Since `f x` is real, both lower derivatives are then different from `⊥`. -/
def IsPerronMajor (f M : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x ∈ Ico a b, (f x : EReal) ≤ lowerRightDini M x) ∧
    ∀ x ∈ Ioc a b, (f x : EReal) ≤ lowerLeftDini M x

/-- `m` is a Perron minor function of `f` on `[a, b]`: its upper right Dini derivative is at most
`f x` at every `x ∈ [a, b)`, and its upper left Dini derivative is at most `f x` at every
`x ∈ (a, b]`. -/
def IsPerronMinor (f m : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x ∈ Ico a b, upperRightDini m x ≤ (f x : EReal)) ∧
    ∀ x ∈ Ioc a b, upperLeftDini m x ≤ (f x : EReal)

/-- The upper Perron integral of `f` over `[a, b]`: the infimum of `M b - M a` over the major
functions `M` of `f`, in `EReal`. It is `⊤` when there is no major function. -/
noncomputable def perronUpper (f : ℝ → ℝ) (a b : ℝ) : EReal :=
  ⨅ (M : ℝ → ℝ) (_ : IsPerronMajor f M a b), ((M b - M a : ℝ) : EReal)

/-- The lower Perron integral of `f` over `[a, b]`: the supremum of `m b - m a` over the minor
functions `m` of `f`, in `EReal`. It is `⊥` when there is no minor function. -/
noncomputable def perronLower (f : ℝ → ℝ) (a b : ℝ) : EReal :=
  ⨆ (m : ℝ → ℝ) (_ : IsPerronMinor f m a b), ((m b - m a : ℝ) : EReal)

/-- `f` has Perron integral `y` over `[a, b]`: the upper and the lower Perron integral both equal
the real number `y`. -/
def HasPerronIntegral (f : ℝ → ℝ) (a b y : ℝ) : Prop :=
  perronUpper f a b = y ∧ perronLower f a b = y

/-- The defining conditions of a Perron major function. -/
theorem isPerronMajor_iff :
    IsPerronMajor f M a b ↔ (∀ x ∈ Ico a b, (f x : EReal) ≤ lowerRightDini M x) ∧
      ∀ x ∈ Ioc a b, (f x : EReal) ≤ lowerLeftDini M x := Iff.rfl

/-- The defining conditions of a Perron minor function. -/
theorem isPerronMinor_iff :
    IsPerronMinor f m a b ↔ (∀ x ∈ Ico a b, upperRightDini m x ≤ (f x : EReal)) ∧
      ∀ x ∈ Ioc a b, upperLeftDini m x ≤ (f x : EReal) := Iff.rfl

/-- The upper Perron integral as an infimum over major functions. -/
theorem perronUpper_def (f : ℝ → ℝ) (a b : ℝ) :
    perronUpper f a b =
      ⨅ (M : ℝ → ℝ) (_ : IsPerronMajor f M a b), ((M b - M a : ℝ) : EReal) := (rfl)

/-- The lower Perron integral as a supremum over minor functions. -/
theorem perronLower_def (f : ℝ → ℝ) (a b : ℝ) :
    perronLower f a b =
      ⨆ (m : ℝ → ℝ) (_ : IsPerronMinor f m a b), ((m b - m a : ℝ) : EReal) := (rfl)

/-- The Perron integral is `y` exactly when the upper and the lower Perron integral are `y`. -/
theorem hasPerronIntegral_def :
    HasPerronIntegral f a b y ↔ perronUpper f a b = y ∧ perronLower f a b = y := Iff.rfl

/-! ### Bounds by one major or minor function -/

/-- The increment of a major function bounds the upper Perron integral from above. -/
theorem IsPerronMajor.perronUpper_le (hM : IsPerronMajor f M a b) :
    perronUpper f a b ≤ ((M b - M a : ℝ) : EReal) :=
  (perronUpper_def f a b).trans_le (iInf₂_le M hM)

/-- The increment of a minor function bounds the lower Perron integral from below. -/
theorem IsPerronMinor.le_perronLower (hm : IsPerronMinor f m a b) :
    ((m b - m a : ℝ) : EReal) ≤ perronLower f a b :=
  (le_iSup₂_of_le m hm le_rfl).trans_eq (perronLower_def f a b).symm

/-! ### Negation -/

/-- `-m` is a major function of `-f` exactly when `m` is a minor function of `f`. -/
@[simp]
theorem isPerronMajor_neg_iff : IsPerronMajor (-f) (-m) a b ↔ IsPerronMinor f m a b := by
  simp only [isPerronMajor_iff, isPerronMinor_iff, lowerRightDini_neg, lowerLeftDini_neg,
    Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff]

/-- `-M` is a minor function of `-f` exactly when `M` is a major function of `f`. -/
@[simp]
theorem isPerronMinor_neg_iff : IsPerronMinor (-f) (-M) a b ↔ IsPerronMajor f M a b := by
  rw [← isPerronMajor_neg_iff, neg_neg, neg_neg]

/-- The upper Perron integral of `-f` is the negative of the lower Perron integral of `f`. -/
@[simp]
theorem perronUpper_neg (f : ℝ → ℝ) (a b : ℝ) : perronUpper (-f) a b = -perronLower f a b := by
  have h (m : ℝ → ℝ) : (((-m) b - (-m) a : ℝ) : EReal) = -((m b - m a : ℝ) : EReal) := by
    rw [← EReal.coe_neg, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, neg_sub]
  refine le_antisymm (EReal.le_neg_of_le_neg ?_) ?_
  · rw [perronLower_def]
    exact iSup₂_le fun m hm ↦ EReal.le_neg_of_le_neg <|
      (isPerronMajor_neg_iff.mpr hm).perronUpper_le.trans_eq (h m)
  · rw [perronUpper_def]
    refine le_iInf₂ fun M hM ↦ EReal.neg_le_of_neg_le ?_
    have hm : IsPerronMinor f (-M) a b := isPerronMajor_neg_iff.mp ((neg_neg M).symm ▸ hM)
    exact (h M).symm.trans_le hm.le_perronLower

/-- The lower Perron integral of `-f` is the negative of the upper Perron integral of `f`. -/
@[simp]
theorem perronLower_neg (f : ℝ → ℝ) (a b : ℝ) : perronLower (-f) a b = -perronUpper f a b := by
  rw [← neg_neg (perronLower (-f) a b), ← perronUpper_neg, neg_neg]

/-- `-f` has Perron integral `-y` exactly when `f` has Perron integral `y`. -/
@[simp]
theorem hasPerronIntegral_neg_iff :
    HasPerronIntegral (-f) a b (-y) ↔ HasPerronIntegral f a b y := by
  simp only [hasPerronIntegral_def, perronUpper_neg, perronLower_neg, EReal.coe_neg, neg_inj,
    and_comm]

/-! ### Comparison of major and minor functions -/

/-- A major function minus a minor function of the same function is monotone on `[a, b]`. -/
theorem IsPerronMajor.monotoneOn_sub (hM : IsPerronMajor f M a b) (hm : IsPerronMinor f m a b) :
    MonotoneOn (M - m) (Icc a b) := by
  have h (x : ℝ) : (0 : EReal) = f x - f x := by rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  refine monotoneOn_of_lowerDini_nonneg (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact (h x).trans_le <| (EReal.sub_le_sub (hM.1 x hx) (hm.1 x hx)).trans
      (lowerRightDini_sub_upperRightDini_le M m x)
  · exact (h x).trans_le <| (EReal.sub_le_sub (hM.2 x hx) (hm.2 x hx)).trans
      (lowerLeftDini_sub_upperLeftDini_le M m x)

/-- For `a ≤ b` the lower Perron integral is at most the upper one. For `b < a` this fails: the
lower one is then `⊤` and the upper one is `⊥`. -/
theorem perronLower_le_perronUpper (hab : a ≤ b) : perronLower f a b ≤ perronUpper f a b := by
  rw [perronLower_def, perronUpper_def]
  refine iSup₂_le fun m hm ↦ le_iInf₂ fun M hM ↦ EReal.coe_le_coe_iff.mpr ?_
  have := hM.monotoneOn_sub hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [Pi.sub_apply] at this
  linarith

/-- The Perron integral is unique. -/
theorem HasPerronIntegral.unique (h : HasPerronIntegral f a b y) (h' : HasPerronIntegral f a b y') :
    y = y' :=
  EReal.coe_injective (h.1.symm.trans h'.1)

/-- For `a ≤ b`, a function that is both a major and a minor function of `f` on `[a, b]` gives the
Perron integral of `f` as its increment. -/
theorem IsPerronMajor.hasPerronIntegral (hab : a ≤ b) (hM : IsPerronMajor f F a b)
    (hm : IsPerronMinor f F a b) : HasPerronIntegral f a b (F b - F a) :=
  have hle := perronLower_le_perronUpper (f := f) hab
  ⟨hM.perronUpper_le.antisymm (hm.le_perronLower.trans hle),
    (hle.trans hM.perronUpper_le).antisymm hm.le_perronLower⟩

/-! ### Derivatives -/

/-- A function with derivative `f x` relative to `[a, b]` at every point `x` of `[a, b]` is a major
function of `f`. -/
theorem isPerronMajor_of_hasDerivWithinAt
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) : IsPerronMajor f F a b := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hasDerivWithinAt_Ioi_iff_dini.mp <|
      (hF x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hx)).2.ge
  · exact (hasDerivWithinAt_Iio_iff_dini.mp <|
      (hF x (Ioc_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem hx)).2.ge

/-- A function with derivative `f x` relative to `[a, b]` at every point `x` of `[a, b]` is a minor
function of `f`. -/
theorem isPerronMinor_of_hasDerivWithinAt
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) : IsPerronMinor f F a b :=
  isPerronMajor_neg_iff.mp <| isPerronMajor_of_hasDerivWithinAt fun x hx ↦ (hF x hx).neg

/-- A function `f` that is at every point of `[a, b]` the derivative of `F` relative to `[a, b]` has
Perron integral `F b - F a`. No integrability of `f` is assumed. -/
theorem hasPerronIntegral_of_hasDerivWithinAt (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) :
    HasPerronIntegral f a b (F b - F a) :=
  (isPerronMajor_of_hasDerivWithinAt hF).hasPerronIntegral hab
    (isPerronMinor_of_hasDerivWithinAt hF)

/-- For `a ≤ b` the constant `c` has Perron integral `c * (b - a)` over `[a, b]`. -/
theorem hasPerronIntegral_const (hab : a ≤ b) (c : ℝ) :
    HasPerronIntegral (fun _ ↦ c) a b (c * (b - a)) := by
  simpa only [mul_comm c, sub_mul] using hasPerronIntegral_of_hasDerivWithinAt hab
    fun x _ ↦ (hasDerivAt_mul_const c).hasDerivWithinAt

/-- Over the degenerate interval `[a, a]` every function has Perron integral `0`. -/
@[simp]
theorem hasPerronIntegral_self_iff : HasPerronIntegral f a a y ↔ y = 0 := by
  have h : HasPerronIntegral f a a 0 := by
    simpa using IsPerronMajor.hasPerronIntegral (f := f) (F := 0) le_rfl
      (by simp [isPerronMajor_iff]) (by simp [isPerronMinor_iff])
  exact ⟨fun hy ↦ hy.unique h, fun hy ↦ hy ▸ h⟩

/-! ### The condition at the endpoint -/

/-- The left-hand condition at the endpoint `b` is not redundant. The function equal to `-1` at `1`
and to `0` elsewhere is not a major function of `0` on `[0, 1]`, since its left difference quotients
at `1` tend to `-∞`, although all its Dini derivatives on `[0, 1)` are `0`. -/
theorem not_isPerronMajor_endpoint_jump :
    ¬ IsPerronMajor (fun _ ↦ 0) (fun x ↦ if x = 1 then -1 else 0) 0 1 := by
  intro h
  have h1 := h.2 1 (right_mem_Ioc.mpr one_pos)
  rw [lowerLeftDini_def] at h1
  have hev := eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr neg_one_lt_zero).trans_le h1)
  obtain ⟨t, ht, ht'⟩ := (hev.and (Ioo_mem_nhdsLT one_pos)).exists
  have hslope := EReal.coe_lt_coe_iff.mp ht
  rw [slope_comm, slope_def_field, ite_eq_left rfl, ite_eq_right ht'.2.ne,
    lt_div_iff₀ (sub_pos.mpr ht'.2)] at hslope
  linarith [ht'.1]

end TauCeti.BoxIntegral
