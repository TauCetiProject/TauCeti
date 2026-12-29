/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Slope
import TauCeti.Analysis.Convex.Deriv

/-!
# The least concave majorant on `[0, ∞)`

For a function `F : ℝ → ℝ` with an affine majorant on `[0, ∞)`, the *least concave majorant*
`TauCeti.leastConcaveMajorant F` is the infimum of the affine functions that are at least `F` on
`[0, ∞)`. It is concave on `[0, ∞)`, it lies above `F` there, and it lies below every concave
majorant of `F` at every `t > 0`. At `t = 0` a concave majorant may be smaller: the function that
is `0` at `0` and `1` on `(0, ∞)` is concave on `[0, ∞)`, and its affine majorants are at least
`1` at `0`.

The structure theorem says that the majorant is affine on an interval where it does not touch `F`.
It is stated for functions whose values on `[u, w)` are controlled by those at `u` and at one
inner point `t`, such as the nondecreasing step functions of statistics.

## Main definitions

* `TauCeti.leastConcaveMajorant`: the least concave majorant on `[0, ∞)`.

## Main results

* `TauCeti.concaveOn_leastConcaveMajorant`, `TauCeti.le_leastConcaveMajorant`,
  `TauCeti.leastConcaveMajorant_le_of_concaveOn`: it is the least concave majorant on `(0, ∞)`.
* `TauCeti.exists_eq_leastConcaveMajorant`: the infimum is attained at every `t > 0`.
* `TauCeti.exists_affine_eqOn_leastConcaveMajorant`,
  `TauCeti.exists_affine_eqOn_leastConcaveMajorant_of_le`: the majorant is affine where it does not
  touch.

The file is written for Tau Ceti with AI assistance (Claude). The same notion is
`leastConcaveMajorant` in `CKSD/Nonparametric/Density/Grenander.lean` of B. Braams, `lean-CKSD`,
defined there as the infimum of the concave majorants.

## References

* P. Groeneboom and G. Jongbloed, *Nonparametric Estimation under Shape Constraints*, Cambridge
  University Press, 2014.
-/

public section

open Set

namespace TauCeti

variable {F : ℝ → ℝ} {a b t u w : ℝ}

/-- A concave function on `[0, ∞)` has a supporting line at every `t > 0`. -/
private theorem exists_slope_forall_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g) (ht : 0 < t) :
    ∃ b : ℝ, ∀ s, 0 ≤ s → g s ≤ g t + b * (s - t) := by
  refine ⟨-derivWithin (-g) (Ioi t) t, fun s hs ↦ ?_⟩
  have h := hg.neg.add_rightDeriv_mul_sub_le (x := t) (y := s) (by simpa using ht) hs
  simp only [Pi.neg_apply] at h
  linarith

open scoped Classical in
/-- The **least concave majorant** on `[0, ∞)` of a function `F` with an affine majorant there:
the infimum of the values of the affine majorants. For `t ≥ 0` this family is nonempty and bounded
below by `F t`. The value is `0` by convention for `t < 0`, and for every `t` if `F` has no affine
majorant on `[0, ∞)`. -/
noncomputable def leastConcaveMajorant (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ ∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s then
    ⨅ ab : {ab : ℝ × ℝ // ∀ s, 0 ≤ s → F s ≤ ab.1 + ab.2 * s}, ab.val.1 + ab.val.2 * t
  else 0

/-- By convention the least concave majorant is `0` at negative arguments. -/
theorem leastConcaveMajorant_of_neg (F : ℝ → ℝ) (ht : t < 0) : leastConcaveMajorant F t = 0 := by
  rw [leastConcaveMajorant, ite_eq_right fun h ↦ absurd h.1 (not_le.2 ht)]

/-- By convention the least concave majorant is `0` for a function without affine majorant on
`[0, ∞)`. -/
theorem leastConcaveMajorant_of_not_exists (hF : ¬∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s)
    (t : ℝ) : leastConcaveMajorant F t = 0 := by
  rw [leastConcaveMajorant, ite_eq_right fun h ↦ hF h.2]

/-- The least concave majorant lies below every affine majorant. -/
theorem leastConcaveMajorant_le (h : ∀ s, 0 ≤ s → F s ≤ a + b * s) (ht : 0 ≤ t) :
    leastConcaveMajorant F t ≤ a + b * t := by
  rw [leastConcaveMajorant, ite_eq_left ⟨ht, a, b, h⟩]
  exact ciInf_le ⟨F t, by rintro _ ⟨ab, rfl⟩; exact ab.property t ht⟩
    (⟨(a, b), h⟩ : {ab : ℝ × ℝ // ∀ s, 0 ≤ s → F s ≤ ab.1 + ab.2 * s})

/-- A number is at most the least concave majorant at `t ≥ 0` if and only if it is at most the
value there of every affine majorant. -/
theorem le_leastConcaveMajorant_iff (hF : ∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s) (ht : 0 ≤ t)
    {c : ℝ} : c ≤ leastConcaveMajorant F t ↔
      ∀ a b : ℝ, (∀ s, 0 ≤ s → F s ≤ a + b * s) → c ≤ a + b * t := by
  refine ⟨fun h a b hab ↦ h.trans (leastConcaveMajorant_le hab ht), fun h ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hF
  have : Nonempty {ab : ℝ × ℝ // ∀ s, 0 ≤ s → F s ≤ ab.1 + ab.2 * s} := ⟨⟨(a, b), hab⟩⟩
  rw [leastConcaveMajorant, ite_eq_left ⟨ht, a, b, hab⟩]
  exact le_ciInf fun ab ↦ h _ _ ab.property

/-- A function with an affine majorant on `[0, ∞)` lies below its least concave majorant there. -/
theorem le_leastConcaveMajorant (hF : ∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s) (ht : 0 ≤ t) :
    F t ≤ leastConcaveMajorant F t :=
  (le_leastConcaveMajorant_iff hF ht).2 fun _ _ h ↦ h t ht

/-- The least concave majorant is concave on `[0, ∞)`. -/
theorem concaveOn_leastConcaveMajorant (F : ℝ → ℝ) :
    ConcaveOn ℝ (Ici 0) (leastConcaveMajorant F) := by
  by_cases hF : ∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s
  · refine ⟨convex_Ici 0, fun x hx y hy p q hp hq hpq ↦ ?_⟩
    refine (le_leastConcaveMajorant_iff hF (convex_Ici 0 hx hy hp hq hpq)).2 fun a b hab ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (leastConcaveMajorant_le hab hx) hp
    have h2 := mul_le_mul_of_nonneg_left (leastConcaveMajorant_le hab hy) hq
    simp only [smul_eq_mul]
    linear_combination h1 + h2 + a * hpq
  · rw [funext (leastConcaveMajorant_of_not_exists hF)]
    exact concaveOn_const 0 (convex_Ici 0)

/-- On `(0, ∞)` the least concave majorant lies below every concave majorant. -/
theorem leastConcaveMajorant_le_of_concaveOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g)
    (h : ∀ s, 0 ≤ s → F s ≤ g s) (ht : 0 < t) : leastConcaveMajorant F t ≤ g t := by
  obtain ⟨b, hb⟩ := exists_slope_forall_le hg ht
  exact (leastConcaveMajorant_le (a := g t - b * t) (b := b)
    (fun s hs ↦ by linarith [h s hs, hb s hs]) ht.le).trans_eq (by ring)

/-- At `t > 0` the infimum defining the least concave majorant is attained. -/
theorem exists_eq_leastConcaveMajorant (hF : ∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s)
    (ht : 0 < t) : ∃ a b : ℝ, (∀ s, 0 ≤ s → F s ≤ a + b * s) ∧
      a + b * t = leastConcaveMajorant F t := by
  obtain ⟨b, hb⟩ := exists_slope_forall_le (concaveOn_leastConcaveMajorant F) ht
  exact ⟨leastConcaveMajorant F t - b * t, b,
    fun s hs ↦ by linarith [le_leastConcaveMajorant hF hs, hb s hs], by ring⟩

/-- The three-point inequality for the least concave majorant. -/
private theorem leastConcaveMajorant_three_point (F : ℝ → ℝ) {x y z : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - y) * leastConcaveMajorant F x + (y - x) * leastConcaveMajorant F z ≤
      (z - x) * leastConcaveMajorant F y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rcases hyz.eq_or_lt with rfl | hyz
  · simp
  have h := ConcaveOn.slope_anti_adjacent (concaveOn_leastConcaveMajorant F) (mem_Ici.2 hx)
    (mem_Ici.2 (hx.trans (hxy.trans hyz).le)) hxy hyz
  rw [div_le_div_iff₀ (sub_pos.2 hyz) (sub_pos.2 hxy)] at h
  linarith

/-- An affine function is a majorant of `F` as soon as it is one outside `(u, w)` and at `t`, if `F`
is at most `F u` on `[u, t)` and at most `max (F u) (F t)` on `[t, w)`. -/
private theorem forall_le_of_outside (h1 : ∀ s ∈ Ico u t, F s ≤ F u)
    (h2 : ∀ s ∈ Ico t w, F s ≤ max (F u) (F t)) (hu : 0 ≤ u) (hFuw : F u ≤ F w) (hFtw : F t ≤ F w)
    (hlow : ∀ s, 0 ≤ s → s ≤ u → F s ≤ a + b * s) (hhigh : ∀ s, w ≤ s → F s ≤ a + b * s)
    (h : F t ≤ F u ∨ F t ≤ a + b * t) (s : ℝ) (hs : 0 ≤ s) : F s ≤ a + b * s := by
  -- An affine function that is at least `c` at both ends of an interval is at least `c` on it.
  have key {c p q r : ℝ} (hp : c ≤ a + b * p) (hq : c ≤ a + b * q) (hpr : p ≤ r) (hrq : r ≤ q) :
      c ≤ a + b * r := by
    rcases le_total 0 b with hb | hb
    · linarith [mul_le_mul_of_nonneg_left hpr hb]
    · linarith [mul_le_mul_of_nonpos_left hrq hb]
  rcases le_or_gt s u with hsu | hus
  · exact hlow s hs hsu
  rcases le_or_gt w s with hws | hsw
  · exact hhigh s hws
  have hu' := hlow u hu le_rfl
  have hw' := hhigh w le_rfl
  rcases lt_or_ge s t with hst | hts
  · exact (h1 s ⟨hus.le, hst⟩).trans (key hu' (hFuw.trans hw') hus.le hsw.le)
  · refine (h2 s ⟨hts, hsw⟩).trans (max_le (key hu' (hFuw.trans hw') hus.le hsw.le) ?_)
    rcases h with h | h
    · exact h.trans (key hu' (hFuw.trans hw') hus.le hsw.le)
    · exact key h (hFtw.trans hw') hts hsw.le

/-- A positive number below `x` and, if `y` is positive, below `y`. -/
private theorem exists_pos_mul_le {x y p q : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) :
    ∃ e > 0, e * p ≤ x ∧ (0 < y → e * q ≤ y) := by
  by_cases hy : 0 < y
  · refine ⟨min (x / p) (y / q), by positivity, ?_, fun _ ↦ ?_⟩
    · exact (le_div_iff₀ hp).1 (min_le_left _ _)
    · exact (le_div_iff₀ hq).1 (min_le_right _ _)
  · exact ⟨x / p, by positivity, (div_mul_cancel₀ x hp.ne').le, fun h ↦ absurd h hy⟩

/-- The case `u < t < w` of `TauCeti.exists_affine_eqOn_leastConcaveMajorant`, for a function with
an affine majorant. -/
private theorem exists_affine_eqOn_of_lt_of_lt
    (hF : ∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s) (hu : 0 ≤ u) (hut : u < t) (htw : t < w)
    (h1 : ∀ s ∈ Ico u t, F s ≤ F u) (h2 : ∀ s ∈ Ico t w, F s ≤ max (F u) (F t))
    (hFuw : F u ≤ F w) (hFtw : F t ≤ F w) (h : F t ≤ F u ∨ F t < leastConcaveMajorant F t) :
    ∃ a b : ℝ, ∀ s ∈ Icc u w, leastConcaveMajorant F s = a + b * s := by
  have ht : 0 < t := hu.trans_lt hut
  obtain ⟨a, b, hab, habt⟩ := exists_eq_leastConcaveMajorant hF ht
  have hle (s : ℝ) (hs : 0 ≤ s) := leastConcaveMajorant_le hab hs
  -- The supporting line at `t` meets the majorant at `w`: otherwise lower it to the right of `u`.
  have hw : a + b * w ≤ leastConcaveMajorant F w := by
    by_contra! hlt
    obtain ⟨e, he, he1, he2⟩ := exists_pos_mul_le (y := leastConcaveMajorant F t - F t)
      (sub_pos.2 hlt) (sub_pos.2 (hut.trans htw)) (sub_pos.2 hut)
    refine absurd (leastConcaveMajorant_le (F := F) (a := a + e * u) (b := b - e)
      (forall_le_of_outside h1 h2 hu hFuw hFtw (fun s hs hsu ↦ ?_) (fun s hws ↦ ?_) ?_) ht.le) ?_
    · nlinarith [hab s hs]
    · have h3 := leastConcaveMajorant_three_point F ht.le htw.le hws
      have h4 := le_leastConcaveMajorant hF (ht.le.trans (htw.le.trans hws))
      have h5 : e * (s - u) * (w - t) ≤ (a + b * s - leastConcaveMajorant F s) * (w - t) := by
        nlinarith [mul_le_mul_of_nonneg_right he1 (sub_nonneg.2 (htw.le.trans hws)),
          mul_nonneg he.le (mul_nonneg (sub_nonneg.2 hws) (sub_nonneg.2 hut.le))]
      linarith [le_of_mul_le_mul_right h5 (sub_pos.2 htw)]
    · exact h.imp_right fun h ↦ by linarith [he2 (sub_pos.2 h)]
    · nlinarith [mul_pos he (sub_pos.2 hut)]
  -- It meets the majorant at `u`: otherwise lower it to the left of `w`.
  have hu' : a + b * u ≤ leastConcaveMajorant F u := by
    by_contra! hlt
    obtain ⟨e, he, he1, he2⟩ := exists_pos_mul_le (y := leastConcaveMajorant F t - F t)
      (sub_pos.2 hlt) (sub_pos.2 (hut.trans htw)) (sub_pos.2 htw)
    refine absurd (leastConcaveMajorant_le (F := F) (a := a - e * w) (b := b + e)
      (forall_le_of_outside h1 h2 hu hFuw hFtw (fun s hs hsu ↦ ?_) (fun s hws ↦ ?_) ?_) ht.le) ?_
    · have h3 := leastConcaveMajorant_three_point F hs hsu hut.le
      have h4 := le_leastConcaveMajorant hF hs
      have h5 : e * (w - s) * (t - u) ≤ (a + b * s - leastConcaveMajorant F s) * (t - u) := by
        nlinarith [mul_le_mul_of_nonneg_right he1 (sub_nonneg.2 (hsu.trans hut.le)),
          mul_nonneg he.le (mul_nonneg (sub_nonneg.2 hsu) (sub_nonneg.2 htw.le))]
      linarith [le_of_mul_le_mul_right h5 (sub_pos.2 hut)]
    · nlinarith [hab s (ht.le.trans (htw.le.trans hws))]
    · exact h.imp_right fun h ↦ by linarith [he2 (sub_pos.2 h)]
    · nlinarith [mul_pos he (sub_pos.2 htw)]
  refine ⟨a, b, fun s hs ↦ (hle s (hu.trans hs.1)).antisymm ?_⟩
  have h3 := leastConcaveMajorant_three_point F hu hs.1 hs.2
  have h4 : (a + b * s) * (w - u) ≤ leastConcaveMajorant F s * (w - u) := by
    nlinarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.2 hs.1),
      mul_le_mul_of_nonneg_left hu' (sub_nonneg.2 hs.2)]
  exact le_of_mul_le_mul_right h4 (sub_pos.2 (hut.trans htw))

/-- The least concave majorant is affine on `[u, w]`, `0 ≤ u`, if `F` is at most `F u` on
`[u, w)` and `F u ≤ F w`. -/
theorem exists_affine_eqOn_leastConcaveMajorant_of_le (hu : 0 ≤ u)
    (h : ∀ s ∈ Ico u w, F s ≤ F u) (hFuw : F u ≤ F w) :
    ∃ a b : ℝ, ∀ s ∈ Icc u w, leastConcaveMajorant F s = a + b * s := by
  by_cases hF : ∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s
  · rcases le_or_gt w u with hwu | huw
    · exact ⟨leastConcaveMajorant F u, 0, fun s hs ↦ by simp [(hs.2.trans hwu).antisymm hs.1]⟩
    obtain ⟨t, hut, htw⟩ := exists_between huw
    have ht := h t ⟨hut.le, htw⟩
    exact exists_affine_eqOn_of_lt_of_lt hF hu hut htw (fun s hs ↦ h s ⟨hs.1, hs.2.trans htw⟩)
      (fun s hs ↦ (h s ⟨hut.le.trans hs.1, hs.2⟩).trans (le_max_left _ _)) hFuw (ht.trans hFuw)
      (Or.inl ht)
  · exact ⟨0, 0, fun s _ ↦ by simp [leastConcaveMajorant_of_not_exists hF]⟩

/-- **The least concave majorant is affine where it does not touch.** Let `0 ≤ u ≤ t`, let `F`
be at most `F u` on `[u, t)` and at most `max (F u) (F t)` on `[t, w)`, and let `F u` and `F t` be
at most `F w`. If `F t ≤ F u`, or the least concave majorant exceeds `F` at `t`, then it is affine
on `[u, w]`. -/
theorem exists_affine_eqOn_leastConcaveMajorant (hu : 0 ≤ u) (hut : u ≤ t)
    (h1 : ∀ s ∈ Ico u t, F s ≤ F u) (h2 : ∀ s ∈ Ico t w, F s ≤ max (F u) (F t))
    (hFuw : F u ≤ F w) (hFtw : F t ≤ F w) (h : F t ≤ F u ∨ F t < leastConcaveMajorant F t) :
    ∃ a b : ℝ, ∀ s ∈ Icc u w, leastConcaveMajorant F s = a + b * s := by
  by_cases hF : ∃ a b : ℝ, ∀ s, 0 ≤ s → F s ≤ a + b * s
  · rcases hut.eq_or_lt with rfl | hut
    · exact exists_affine_eqOn_leastConcaveMajorant_of_le hu (by simpa using h2) hFuw
    rcases le_or_gt w t with hwt | htw
    · exact exists_affine_eqOn_leastConcaveMajorant_of_le hu
        (fun s hs ↦ h1 s ⟨hs.1, hs.2.trans_le hwt⟩) hFuw
    exact exists_affine_eqOn_of_lt_of_lt hF hu hut htw h1 h2 hFuw hFtw h
  · exact ⟨0, 0, fun s _ ↦ by simp [leastConcaveMajorant_of_not_exists hF]⟩

end TauCeti
