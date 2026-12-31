/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Relations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The number of positive zeros of Kummer's function

For real parameters `a` and `b`, this file counts the positive zeros of the regularized Kummer
function `𝐌(a, b, x) = ∑ (a)ₙ xⁿ / (n! Γ(b + n))`, which is `Complex.regularizedHGFun {a} {b} x`
(DLMF §13.9(i)). For `b ∉ {0, -1, -2, …}` its zeros are those of `M(a, b, x) = Γ(b) 𝐌(a, b, x)`.

The counts for `(a, b)` follow from those for `(a + 1, b + 1)`. Put `f = M(a, b, ·)` and
`g = M(a + 1, b + 1, ·)`. Then `f 0 = 1`, `f' = (a / b) g`, and by Kummer's equation
`f x = (x / b) g' x` at the zeros `x` of `g`. So the signs of `f` at `0` and at the zeros of `g` are
known, `f` is monotone between them, and beyond the last one it is monotone and either unbounded or
bounded away from `0`. If `g` has `m` positive zeros, `f` has `m + 1` of them for `a < 0 < b`, `m`
for `a, b < 0`, and `1 - m` for `b < 0 < a`, where `m ≤ 1`. For `a ≥ 0` and `b > 0` there are none,
since the series has nonnegative terms.

## Main results

* `Complex.inv_Gamma_le_regularizedHGFun_singleton_ofReal_re`: `𝐌(a, b, x) ≥ 1 / Γ(b)` for `a ≥ 0`,
  `b ≥ -1` and `x ≥ 0`.
* `Complex.regularizedHGFun_ne_zero_of_nonneg`: there are no zeros on `[0, ∞)` for `a ≥ 0` and
  `b > 0` (DLMF 13.9.2).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_pos_right`: `⌈-a⌉₊` positive zeros for `b > 0`
  (DLMF 13.9.1).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_pos_of_neg`: one positive zero for `a > 0` and
  `-1 < b < 0` (DLMF 13.9.3).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_pos_of_lt_one`: one or no positive zero, by the
  parity of `⌈-b⌉`, for `a > 0` and `b < 1`, `b ∉ {0, -1, -2, …}` (DLMF 13.9.4).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_ceil_le`: `⌈-a⌉ - ⌈-b⌉` positive zeros for
  `⌈-b⌉ ≤ ⌈-a⌉` and `b < 1`, `b ∉ {0, -1, -2, …}` (DLMF 13.9.5).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_ceil_lt`: one or no positive zero, by the parity of
  `⌈-b⌉ - ⌈-a⌉`, for `⌈-a⌉ < ⌈-b⌉`, `a < 1` and `a, b ∉ {0, -1, -2, …}` (DLMF 13.9.6).
* `Complex.ncard_neg_zeros_regularizedHGFun`: the negative zeros of `𝐌(a, b, ·)` are as many as the
  positive zeros of `𝐌(b - a, b, ·)` (DLMF 13.9.7).
* `Complex.finite_real_zeros_regularizedHGFun`: finitely many real zeros for
  `b ∉ {0, -1, -2, …}`. Hence `Set.ncard` in the counts above is the number of zeros of a finite
  set.

## References

* *NIST Digital Library of Mathematical Functions*, [§13.9(i)](https://dlmf.nist.gov/13.9.i).
  Release 1.2.8 prints 13.9.3 and 13.9.4 for `a ≥ 0` and 13.9.6 without excluding negative integers
  `a`; the statements here have the hypotheses under which they hold.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer (1969), Section 17.
* The induction on `(a, b) ↦ (a + 1, b + 1)` is adapted from B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Confluent/Zeros/PositiveZeroCounts.lean`
  and `DLMF/Confluent/Zeros/RealZeros.lean`.
-/

public section

open Filter Set

namespace Complex

/-! ### Sign changes of a function and of its derivative -/

/-- `ZeroPattern f f' p m` says that on `(p, ∞)` the function `f` is first positive, then changes
sign at exactly `m` zeros, at each of which `f'` has the sign of the change, and finally stays
bounded away from `0`. The function `f'` stands for the derivative of `f`. -/
private inductive ZeroPattern : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℕ → Prop
  | nil {f f' : ℝ → ℝ} {p δ X : ℝ} (hpos : ∀ x, p < x → 0 < f x) (hδ : 0 < δ)
      (hX : ∀ x, X ≤ x → δ ≤ f x) : ZeroPattern f f' p 0
  | cons {f f' : ℝ → ℝ} {p y : ℝ} {m : ℕ} (hpy : p < y) (hpos : ∀ x, p < x → x < y → 0 < f x)
      (hy : f y = 0) (hd : f' y < 0) (h : ZeroPattern (-f) (-f') y m) : ZeroPattern f f' p (m + 1)

namespace ZeroPattern

variable {f f' g g' : ℝ → ℝ} {c p q : ℝ} {m : ℕ}

/-- A zero pattern with `m` sign changes has exactly `m` zeros. -/
private theorem encard_eq (h : ZeroPattern f f' p m) : {x | p < x ∧ f x = 0}.encard = m := by
  induction h with
  | nil hpos => simpa [Set.eq_empty_iff_forall_notMem] using fun x hx ↦ (hpos x hx).ne'
  | @cons f f' p y m hpy hpos hy hd h ih =>
    have hset : {x | p < x ∧ f x = 0} = insert y {x | y < x ∧ (-f) x = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, Pi.neg_apply, neg_eq_zero]
      refine ⟨fun ⟨hx, h0⟩ ↦ ?_, ?_⟩
      · rcases lt_trichotomy x y with hxy | rfl | hxy
        · exact absurd h0 (hpos x hx hxy).ne'
        · exact .inl rfl
        · exact .inr ⟨hxy, h0⟩
      · rintro (rfl | ⟨hx, h0⟩)
        exacts [⟨hpy, hy⟩, ⟨hpy.trans hx, h0⟩]
    rw [hset, encard_insert_of_notMem (by simp), ih]
    rfl

/-- A function with a zero pattern takes a positive value. -/
private theorem exists_pos (h : ZeroPattern f f' p m) : ∃ x, 0 < f x := by
  cases h with
  | nil hpos => exact ⟨p + 1, hpos _ (lt_add_one p)⟩
  | cons hpy hpos =>
    obtain ⟨x, hpx, hxy⟩ := exists_between hpy
    exact ⟨x, hpos x hpx hxy⟩

/-- A zero pattern extends to the left as long as the function is positive. -/
private theorem extend (h : ZeroPattern f f' q m) (hpq : p ≤ q)
    (hpos : ∀ x, p < x → x ≤ q → 0 < f x) : ZeroPattern f f' p m := by
  cases h with
  | nil h hδ hX => exact .nil (fun x hx ↦ (le_or_gt x q).elim (hpos x hx) (h x)) hδ hX
  | cons hqy h hy hd ht =>
    exact .cons (hpq.trans_lt hqy)
      (fun x hx hxy ↦ (le_or_gt x q).elim (hpos x hx) fun hqx ↦ h x hqx hxy) hy hd ht

/-- If `f' = c g` with `c < 0` and `g` is eventually bounded below by a positive constant, then `f`
is eventually at most `-1`. -/
private theorem exists_forall_ge_le_neg_one (hf : ∀ x, HasDerivAt f (c * g x) x) (hc : c < 0)
    {δ X : ℝ} (hδ : 0 < δ) (hX : ∀ x, X ≤ x → δ ≤ g x) : ∃ Y, ∀ x, Y ≤ x → f x ≤ -1 := by
  have h : Tendsto (-f) atTop atTop := TauCeti.tendsto_atTop_atTop_of_hasDerivAt_le
    (g := fun x ↦ -c * δ * x) (.of_forall fun x ↦ (hf x).neg)
    (.of_forall fun x ↦ (hasDerivAt_id x).const_mul (-c * δ))
    (by
      filter_upwards [eventually_ge_atTop X] with x hx
      linarith [mul_le_mul_of_nonpos_left (hX x hx) hc.le])
    (tendsto_id.const_mul_atTop (mul_pos (neg_pos.2 hc) hδ))
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (h.eventually_ge_atTop 1)
  exact ⟨Y, fun x hx ↦ le_neg_of_le_neg (hY x hx)⟩

/-- `f` is strictly decreasing where `f' = c g` with `c < 0` and `g > 0`. -/
private theorem strictAntiOn (hf : ∀ x, HasDerivAt f (c * g x) x) (hc : c < 0) {s : Set ℝ}
    (hs : Convex ℝ s) (hg : ∀ x ∈ interior s, 0 < g x) : StrictAntiOn f s :=
  strictAntiOn_of_deriv_neg hs (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) fun x hx ↦ by
    rw [(hf x).deriv]
    exact mul_neg_of_neg_of_pos hc (hg x hx)

/-- If `f' = c g` with `c < 0`, `f` is positive at `p`, and `f` has the sign of `g'` at the zeros
of `g`, then `f` has one zero more than `g`. -/
private theorem of_neg_of_pos (h : ZeroPattern g g' p m) (hf : ∀ x, HasDerivAt f (c * g x) x)
    (hc : c < 0) (hz : ∀ y, p < y → g y = 0 → ∃ k > 0, f y = k * g' y) (hp : 0 < f p) :
    ZeroPattern f (fun x ↦ c * g x) p (m + 1) := by
  have hcont (s : Set ℝ) : ContinuousOn f s := fun x _ ↦ (hf x).continuousAt.continuousWithinAt
  induction h generalizing f with
  | @nil g g' p δ X hpos hδ hX =>
    obtain ⟨Y, hY⟩ := exists_forall_ge_le_neg_one hf hc hδ hX
    have hanti : StrictAntiOn f (Ici p) := strictAntiOn hf hc (convex_Ici p) (by simpa using hpos)
    have hq : f (max p Y) < 0 := (hY _ (le_max_right _ _)).trans_lt (by norm_num)
    obtain ⟨z, ⟨hpz, -⟩, hz0⟩ := intermediate_value_Ioo' (le_max_left p Y) (hcont _) ⟨hq, hp⟩
    refine .cons hpz (fun x hx hxz ↦ hz0 ▸ hanti hx.le hpz.le hxz) hz0
      (mul_neg_of_neg_of_pos hc (hpos z hpz)) (.nil (δ := 1) (X := Y) (fun x hx ↦ ?_) one_pos
        fun x hx ↦ le_neg_of_le_neg (hY x hx))
    exact neg_pos.2 (hz0 ▸ hanti hpz.le (hpz.trans hx).le hx)
  | @cons g g' p y m hpy hpos hy hd _ ih =>
    obtain ⟨k, hk, hfy⟩ := hz y hpy hy
    have hfy' : f y < 0 := hfy ▸ mul_neg_of_pos_of_neg hk hd
    have hanti : StrictAntiOn f (Icc p y) :=
      strictAntiOn hf hc (convex_Icc p y) (by simpa using hpos)
    obtain ⟨z, ⟨hpz, hzy⟩, hz0⟩ := intermediate_value_Ioo' hpy.le (hcont _) ⟨hfy', hp⟩
    have ht := ih (f := -f) (fun x ↦ by simpa using (hf x).neg) (fun x hx h0 ↦ by
      obtain ⟨k, hk, h⟩ := hz x (hpy.trans hx) (by simpa using h0)
      exact ⟨k, hk, by simp [h]⟩) (neg_pos.2 hfy') (fun s ↦ (hcont s).neg)
    refine .cons hpz (fun x hx hxz ↦ hz0 ▸ hanti ⟨hx.le, (hxz.trans hzy).le⟩ ⟨hpz.le, hzy.le⟩ hxz)
      hz0 (mul_neg_of_neg_of_pos hc (hpos z hpz hzy)) (.extend ?_ hzy.le fun x hx hxy ↦
        neg_pos.2 (hz0 ▸ hanti ⟨hpz.le, hzy.le⟩ ⟨(hpz.trans hx).le, hxy⟩ hx))
    simpa [Pi.neg_def] using ht

/-- If `f' = c g` with `c > 0`, `f` is positive at `p`, and `f` has the opposite sign to `g'` at the
zeros of `g`, then `f` has as many zeros as `g`. -/
private theorem of_pos_of_neg (h : ZeroPattern g g' p m) (hf : ∀ x, HasDerivAt f (c * g x) x)
    (hc : 0 < c) (hz : ∀ y, p < y → g y = 0 → ∃ k < 0, f y = k * g' y) (hp : 0 < f p) :
    ZeroPattern f (fun x ↦ c * g x) p m := by
  have hf' (x : ℝ) : HasDerivAt (-f) (-c * g x) x := by simpa using (hf x).neg
  cases h with
  | nil hpos hδ hX =>
    have hanti : StrictAntiOn (-f) (Ici p) :=
      strictAntiOn hf' (neg_neg_of_pos hc) (convex_Ici p) (by simpa using hpos)
    have hle (x : ℝ) (hx : p ≤ x) : f p ≤ f x :=
      neg_le_neg_iff.1 (hanti.antitoneOn self_mem_Ici hx hx)
    exact .nil (fun x hx ↦ hp.trans_le (hle x hx.le)) hp hle
  | @cons _ _ _ y m hpy hpos hy hd h =>
    have hanti : StrictAntiOn (-f) (Icc p y) :=
      strictAntiOn hf' (neg_neg_of_pos hc) (convex_Icc p y) (by simpa using hpos)
    have hle (x : ℝ) (hx : p < x) (hxy : x ≤ y) : 0 < f x :=
      hp.trans_le (neg_le_neg_iff.1 (hanti.antitoneOn (left_mem_Icc.2 hpy.le) ⟨hx.le, hxy⟩ hx.le))
    have ht := h.of_neg_of_pos (f := f) (c := -c) (fun x ↦ by simpa using hf x)
      (neg_neg_of_pos hc) (fun x hx h0 ↦ by
        obtain ⟨k, hk, h⟩ := hz x (hpy.trans hx) (by simpa using h0)
        exact ⟨-k, neg_pos.2 hk, by simp [h]⟩) (hle y hpy le_rfl)
    exact .extend (by simpa using ht) hpy.le hle

/-- If `f' = c g` with `c < 0`, `f` is positive at `p`, `f` has the opposite sign to `g'` at the
zeros of `g`, then one of `f` and `g` has exactly one zero and the other has none. In particular
`m ≤ 1`. -/
private theorem of_neg_of_neg (h : ZeroPattern g g' p m) (hf : ∀ x, HasDerivAt f (c * g x) x)
    (hc : c < 0) (hz : ∀ y, p < y → g y = 0 → ∃ k < 0, f y = k * g' y) (hp : 0 < f p) :
    m ≤ 1 ∧ ZeroPattern f (fun x ↦ c * g x) p (1 - m) := by
  cases h with
  | nil hpos hδ hX =>
    refine ⟨zero_le_one, ?_⟩
    exact of_neg_of_pos (g' := g') (.nil hpos hδ hX) hf hc
      (fun y hy h0 ↦ absurd h0 (hpos y hy).ne') hp
  | @cons _ _ _ y m hpy hpos hy hd h =>
    obtain ⟨k, hk, hfy⟩ := hz y hpy hy
    have hfy' : 0 < f y := hfy ▸ mul_pos_of_neg_of_neg hk hd
    have hf' (x : ℝ) : HasDerivAt f (-c * (-g) x) x := by simpa using hf x
    cases h with
    | nil hpos' hδ hX =>
      have ht := of_pos_of_neg (g' := -g') (.nil hpos' hδ hX) hf' (neg_pos.2 hc)
        (fun x hx h0 ↦ absurd h0 (hpos' x hx).ne') hfy'
      have hanti : StrictAntiOn f (Icc p y) :=
        strictAntiOn hf hc (convex_Icc p y) (by simpa using hpos)
      exact ⟨le_rfl, .extend (by simpa using ht) hpy.le fun x hx hxy ↦
        hfy'.trans_le (hanti.antitoneOn ⟨hx.le, hxy⟩ (right_mem_Icc.2 hpy.le) hxy)⟩
    | @cons _ _ _ z _ hyz hpos' hz' hd' _ =>
      -- A second zero `z` of `g` is impossible: `f` increases from `f y > 0` to `f z < 0`.
      obtain ⟨k, hk, hfz⟩ := hz z (hpy.trans hyz) (neg_eq_zero.1 hz')
      have hanti : StrictAntiOn (-f) (Icc y z) :=
        strictAntiOn (g := -g) (c := c) (fun x ↦ by simpa using (hf x).neg) hc (convex_Icc y z)
          (by simpa using hpos')
      have h₁ := neg_lt_neg_iff.1 (hanti (left_mem_Icc.2 hyz.le) (right_mem_Icc.2 hyz.le) hyz)
      have h₂ : f z < 0 := hfz ▸ mul_neg_of_neg_of_pos hk (neg_neg_iff_pos.1 hd')
      exact absurd (hfy'.trans h₁) h₂.not_gt

end ZeroPattern

/-! ### The pattern of Kummer's function -/

variable {a b : ℝ}

/-- Kummer's function `M(a, b, x) = Γ(b) 𝐌(a, b, x)` for real parameters and argument. -/
private noncomputable def kummerReal (a b x : ℝ) : ℝ :=
  Real.Gamma b * (regularizedHGFun {(a : ℂ)} {(b : ℂ)} x).re

/-- `M(a, b, ·)` has exactly `m` positive zeros, with the sign changes recorded by
`ZeroPattern`. -/
private abbrev KummerPattern (a b : ℝ) (m : ℕ) : Prop :=
  ZeroPattern (kummerReal a b) (fun x ↦ a / b * kummerReal (a + 1) (b + 1) x) 0 m

private theorem kummerReal_apply_zero (hb : ∀ n : ℕ, b ≠ -n) : kummerReal a b 0 = 1 := by
  rw [kummerReal, ofReal_zero, regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero,
    Gamma_ofReal, ← ofReal_inv, ofReal_re, mul_inv_cancel₀ (Real.Gamma_ne_zero hb)]

private theorem hasDerivAt_kummerReal (a b x : ℝ) :
    HasDerivAt (kummerReal a b) (a / b * kummerReal (a + 1) (b + 1) x) x := by
  rcases eq_or_ne b 0 with rfl | hb
  · have h : kummerReal a 0 = fun _ ↦ 0 := funext fun x ↦ by simp [kummerReal]
    simpa [h] using hasDerivAt_const x (0 : ℝ)
  refine ((hasDerivAt_regularizedHGFun_singleton a b x).real_of_complex.const_mul
    (Real.Gamma b)).congr_deriv ?_
  rw [kummerReal, Real.Gamma_add_one hb, re_ofReal_mul]
  push_cast
  field_simp

/-- At a zero of `M(a + 1, b + 1, ·)`, Kummer's equation gives
`M(a, b, x) = (x / b) M'(a + 1, b + 1, x)`. -/
private theorem kummerReal_eq_of_eq_zero {x : ℝ} (hx : kummerReal (a + 1) (b + 1) x = 0) :
    kummerReal a b x =
      x / b * ((a + 1) / (b + 1) * kummerReal (a + 1 + 1) (b + 1 + 1) x) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [kummerReal]
  rcases eq_or_ne (b + 1) 0 with hb₁ | hb₁
  · have hΓ : Real.Gamma b = 0 := Real.Gamma_eq_zero_iff b |>.2 ⟨1, by push_cast; linarith⟩
    simp [kummerReal, hb₁, hΓ]
  have h := congrArg re (regularizedHGFun_singleton_contiguous_diagonal a b x)
  have hK₂ : kummerReal (a + 1 + 1) (b + 1 + 1) x =
      (b + 1) * (b * Real.Gamma b) * (regularizedHGFun {(a : ℂ) + 2} {(b : ℂ) + 2} x).re := by
    rw [kummerReal, Real.Gamma_add_one hb₁, Real.Gamma_add_one hb]
    push_cast
    simp only [add_assoc, one_add_one_eq_two]
  rw [kummerReal, Real.Gamma_add_one hb] at hx
  push_cast at hx
  have h' : (a + 1) * x * (regularizedHGFun {(a : ℂ) + 2} {(b : ℂ) + 2} x).re +
      (b - x) * (regularizedHGFun {(a : ℂ) + 1} {(b : ℂ) + 1} x).re -
        (regularizedHGFun {(a : ℂ)} {(b : ℂ)} x).re = 0 := by
    simpa [← ofReal_one, ← ofReal_add, ← ofReal_mul, ← ofReal_sub, -ofReal_add, -ofReal_mul,
      -ofReal_sub, -ofReal_one] using h
  have hK₁ : Real.Gamma b * (regularizedHGFun {(a : ℂ) + 1} {(b : ℂ) + 1} x).re = 0 :=
    (mul_eq_zero.1 ((mul_assoc _ _ _).symm.trans hx)).resolve_left hb
  have hcancel : x / b * ((a + 1) / (b + 1) * ((b + 1) * (b * Real.Gamma b) *
      (regularizedHGFun {(a : ℂ) + 2} {(b : ℂ) + 2} x).re)) =
        x * (a + 1) * Real.Gamma b * (regularizedHGFun {(a : ℂ) + 2} {(b : ℂ) + 2} x).re := by
    field_simp
  rw [hK₂, hcancel, kummerReal]
  linear_combination (-Real.Gamma b) * h' + (b - x) * hK₁

private theorem setOf_pos_zeros_eq (hb : ∀ n : ℕ, b ≠ -n) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0} =
      {x | 0 < x ∧ kummerReal a b x = 0} := by
  ext x
  simp [kummerReal, Complex.ext_iff, Real.Gamma_ne_zero hb]

namespace KummerPattern

variable {m : ℕ}

/-- Kummer's function `M(a, b, ·)` has a zero pattern only for `b ∉ {0, -1, -2, …}`. -/
private theorem ne_neg_natCast (h : KummerPattern a b m) (n : ℕ) : b ≠ -n := by
  rintro rfl
  obtain ⟨x, hx⟩ := ZeroPattern.exists_pos h
  simp [kummerReal, Real.Gamma_neg_nat_eq_zero] at hx

private theorem encard_eq (h : KummerPattern a b m) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.encard = m := by
  rw [setOf_pos_zeros_eq h.ne_neg_natCast, ZeroPattern.encard_eq h]

private theorem ncard_eq (h : KummerPattern a b m) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard = m := by
  rw [ncard, h.encard_eq, ENat.toNat_natCast]

end KummerPattern

/-- For `a ≥ 0`, `b ≥ -1` and `x ≥ 0` all terms of the series of `𝐌(a, b, x)` after the first are
nonnegative, so `𝐌(a, b, x)` is at least its first term `1 / Γ(b)`. -/
theorem inv_Gamma_le_regularizedHGFun_singleton_ofReal_re (ha : 0 ≤ a) (hb : -1 ≤ b) {x : ℝ}
    (hx : 0 ≤ x) : (Real.Gamma b)⁻¹ ≤ (regularizedHGFun {(a : ℂ)} {(b : ℂ)} x).re := by
  have hcoeff (n : ℕ) : regularizedHGFunCoeff {(a : ℂ)} {(b : ℂ)} n * (x : ℂ) ^ n =
      (((ascPochhammer ℝ n).eval a / (n.factorial * Real.Gamma (b + n)) * x ^ n : ℝ) : ℂ) := by
    have h := regularizedHGFunCoeff_map_ofReal {a} {b} n
    simp only [Multiset.map_singleton, Multiset.prod_singleton] at h
    rw [h, ofReal_mul, ofReal_pow]
  have hsum := hasSum_re (hasSum_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)}) (by simp) x)
  simp only [hcoeff, ofReal_re] at hsum
  have h := le_hasSum hsum 0 fun n hn ↦ by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have := Real.Gamma_nonneg_of_nonneg (show 0 ≤ b + n by linarith)
    have := TauCeti.ascPochhammer_eval_nonneg ha n
    positivity
  simpa using h

namespace KummerPattern

variable {m : ℕ}

private theorem of_nonneg_of_pos (ha : 0 ≤ a) (hb : 0 < b) : KummerPattern a b 0 := by
  have h (x : ℝ) (hx : 0 ≤ x) : 1 ≤ kummerReal a b x := by
    have hΓ := Real.Gamma_pos_of_pos hb
    simpa [kummerReal, hΓ.ne'] using mul_le_mul_of_nonneg_left
      (inv_Gamma_le_regularizedHGFun_singleton_ofReal_re ha (neg_one_lt_zero.trans hb).le hx) hΓ.le
  exact .nil (fun x hx ↦ one_pos.trans_le (h x hx.le)) one_pos h

private theorem of_eq_zero (hb : ∀ n : ℕ, b ≠ -n) : KummerPattern 0 b 0 := by
  have h (x : ℝ) : kummerReal 0 b x = 1 := by
    rw [kummerReal, ofReal_zero, regularizedHGFun_zero_singleton, Gamma_ofReal, ← ofReal_inv,
      ofReal_re, mul_inv_cancel₀ (Real.Gamma_ne_zero hb)]
  exact .nil (δ := 1) (X := 0) (fun x _ ↦ by simp [h]) one_pos fun x _ ↦ (h x).ge

/-- If `b ≠ 0` and `M(a + 1, b + 1, ·)` has a zero pattern, then `M(a, b, 0) = 1`. -/
private theorem kummerReal_zero_pos (h : KummerPattern (a + 1) (b + 1) m) (hb : b ≠ 0) :
    0 < kummerReal a b 0 := by
  rw [kummerReal_apply_zero fun n hn ↦ ?_]
  · exact one_pos
  · cases n with
    | zero => exact hb (by simpa using hn)
    | succ n => exact h.ne_neg_natCast n (by rw [hn]; push_cast; ring)

/-- For `a < 0 < b`, `M(a, b, ·)` has one sign change more than `M(a + 1, b + 1, ·)`. -/
private theorem of_neg_of_pos (h : KummerPattern (a + 1) (b + 1) m) (ha : a < 0) (hb : 0 < b) :
    KummerPattern a b (m + 1) :=
  ZeroPattern.of_neg_of_pos h (hasDerivAt_kummerReal a b) (div_neg_of_neg_of_pos ha hb)
    (fun y hy h0 ↦ ⟨y / b, div_pos hy hb, kummerReal_eq_of_eq_zero h0⟩)
    (h.kummerReal_zero_pos hb.ne')

/-- For `a, b < 0`, `M(a, b, ·)` has as many sign changes as `M(a + 1, b + 1, ·)`. -/
private theorem of_neg_of_neg (h : KummerPattern (a + 1) (b + 1) m) (ha : a < 0) (hb : b < 0) :
    KummerPattern a b m :=
  ZeroPattern.of_pos_of_neg h (hasDerivAt_kummerReal a b) (div_pos_of_neg_of_neg ha hb)
    (fun y hy h0 ↦ ⟨y / b, div_neg_of_pos_of_neg hy hb, kummerReal_eq_of_eq_zero h0⟩)
    (h.kummerReal_zero_pos hb.ne)

/-- For `b < 0 < a`, `M(a + 1, b + 1, ·)` has `m ≤ 1` sign changes and `M(a, b, ·)` has `1 - m`. -/
private theorem of_pos_of_neg (h : KummerPattern (a + 1) (b + 1) m) (ha : 0 < a) (hb : b < 0) :
    m ≤ 1 ∧ KummerPattern a b (1 - m) :=
  ZeroPattern.of_neg_of_neg h (hasDerivAt_kummerReal a b) (div_neg_of_pos_of_neg ha hb)
    (fun y hy h0 ↦ ⟨y / b, div_neg_of_pos_of_neg hy hb, kummerReal_eq_of_eq_zero h0⟩)
    (h.kummerReal_zero_pos hb.ne)

/-- If `b` is not a nonpositive integer, neither is `b + 1`. -/
private theorem add_one_ne_neg_natCast (hb : ∀ n : ℕ, b ≠ -n) (n : ℕ) : b + 1 ≠ -n := fun h ↦
  hb (n + 1) (by push_cast; linarith)

/-- For `b < 1` that is not a nonpositive integer, `⌈-b⌉` lies strictly between `-b` and
`1 - b`. -/
private theorem natCeil_neg_bounds (hb : ∀ n : ℕ, b ≠ -n) (hb₁ : b < 1) :
    -b < ⌈-b⌉₊ ∧ (⌈-b⌉₊ : ℝ) < 1 - b := by
  refine ⟨lt_of_le_of_ne (Nat.le_ceil _) fun h ↦ hb ⌈-b⌉₊ (by linarith), ?_⟩
  rcases le_or_gt 0 (-b) with h | h
  · linarith [Nat.ceil_lt_add_one h]
  · rw [Nat.ceil_eq_zero.2 h.le, Nat.cast_zero]
    linarith

/-- For `b > 0` there are `⌈-a⌉` sign changes, by induction from `a ≥ 0`. -/
private theorem of_pos_right (hb : 0 < b) : KummerPattern a b ⌈-a⌉₊ := by
  induction hn : ⌈-a⌉₊ generalizing a b with
  | zero => exact .of_nonneg_of_pos (by simpa using hn) hb
  | succ n ih =>
    have ha : a < 0 := neg_pos.1 (Nat.ceil_pos.1 (by omega))
    refine of_neg_of_pos (ih (add_pos hb one_pos) ?_) ha hb
    rw [neg_add', Nat.ceil_sub_one, hn, Nat.add_sub_cancel]

/-- For `a > 0` the number of sign changes is the parity of `⌈-b⌉`, by induction from `b > 0`. -/
private theorem of_pos_left (ha : 0 < a) (hb : ∀ n : ℕ, b ≠ -n) :
    KummerPattern a b (⌈-b⌉₊ % 2) := by
  induction hn : ⌈-b⌉₊ generalizing a b with
  | zero =>
    exact .of_nonneg_of_pos ha.le <| lt_of_le_of_ne (by simpa using hn) fun h ↦ hb 0 (by simp [← h])
  | succ n ih =>
    have hb₀ : b < 0 := neg_pos.1 (Nat.ceil_pos.1 (by omega))
    obtain ⟨-, h⟩ := of_pos_of_neg (ih (add_pos ha one_pos) (add_one_ne_neg_natCast hb)
      (by rw [neg_add', Nat.ceil_sub_one, hn, Nat.add_sub_cancel])) ha hb₀
    rwa [show (n + 1) % 2 = 1 - n % 2 by omega]

/-- As long as both parameters are negative, raising them by `1` does not change the number of sign
changes. -/
private theorem of_add_natCast (n : ℕ) (ha : n < 1 - a) (hb₀ : n < 1 - b)
    (h : KummerPattern (a + n) (b + n) m) : KummerPattern a b m := by
  induction n generalizing a b with
  | zero => simpa using h
  | succ n ih =>
    push_cast at ha hb₀ h
    have := n.cast_nonneg (α := ℝ)
    refine of_neg_of_neg (ih (by linarith) (by linarith) ?_) (by linarith) (by linarith)
    rwa [add_right_comm a, add_right_comm b, add_assoc a, add_assoc b]

/-- For all real `a` and `b ∉ {0, -1, -2, …}` there are finitely many sign changes. -/
private theorem exists_kummerPattern (a : ℝ) (hb : ∀ n : ℕ, b ≠ -n) :
    ∃ m, KummerPattern a b m := by
  induction hn : ⌈-b⌉₊ generalizing a b with
  | zero =>
    exact ⟨_, .of_pos_right <| lt_of_le_of_ne (by simpa using hn) fun h ↦ hb 0 (by simp [← h])⟩
  | succ n ih =>
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · obtain ⟨m, hm⟩ := ih (a + 1) (add_one_ne_neg_natCast hb)
        (by rw [neg_add', Nat.ceil_sub_one, hn, Nat.add_sub_cancel])
      exact ⟨m, of_neg_of_neg hm ha (neg_pos.1 (Nat.ceil_pos.1 (by omega)))⟩
    · exact ⟨0, .of_eq_zero hb⟩
    · exact ⟨_, .of_pos_left ha hb⟩

end KummerPattern

/-! ### The number of positive zeros -/

/-- For `a ≥ 0` and `b > 0`, Kummer's function `𝐌(a, b, ·)` has no zeros on `[0, ∞)`
(DLMF 13.9.2). -/
theorem regularizedHGFun_ne_zero_of_nonneg (ha : 0 ≤ a) (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    regularizedHGFun {(a : ℂ)} {(b : ℂ)} x ≠ 0 := fun h ↦ by
  have h' := (inv_pos.2 (Real.Gamma_pos_of_pos hb)).trans_le
    (inv_Gamma_le_regularizedHGFun_singleton_ofReal_re ha (by linarith) hx)
  simp [h] at h'

/-- For real `a` and `b > 0`, Kummer's function `𝐌(a, b, ·)` has `⌈-a⌉` positive zeros if `a < 0`
(DLMF 13.9.1), and none if `a ≥ 0`. -/
theorem ncard_pos_zeros_regularizedHGFun_of_pos_right (a : ℝ) (hb : 0 < b) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard = ⌈-a⌉₊ :=
  (KummerPattern.of_pos_right hb).ncard_eq

/-- For `a > 0` and `b < 1` with `b ∉ {0, -1, -2, …}`, Kummer's function `𝐌(a, b, ·)` has
`⌊-b / 2⌋ - ⌊-(b + 1) / 2⌋` positive zeros, which is `1` if `⌈-b⌉` is odd and `0` if it is even
(DLMF 13.9.4, printed there for `a ≥ 0` and `b ≤ -1`; for `a = 0` there are no zeros). -/
theorem ncard_pos_zeros_regularizedHGFun_of_pos_of_lt_one (ha : 0 < a) (hb : b < 1)
    (hb' : ∀ n : ℕ, b ≠ -n) :
    ({x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard : ℤ) =
      ⌊-b / 2⌋ - ⌊-(b + 1) / 2⌋ := by
  rw [(KummerPattern.of_pos_left ha hb').ncard_eq]
  obtain ⟨h₁, h₂⟩ := KummerPattern.natCeil_neg_bounds hb' hb
  generalize ⌈-b⌉₊ = n at h₁ h₂
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · push_cast at h₁ h₂
    rw [show ⌊-b / 2⌋ = (k : ℤ) - 1 from
        Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith),
      show ⌊-(b + 1) / 2⌋ = (k : ℤ) - 1 from
        Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith)]
    simp
  · push_cast at h₁ h₂
    rw [show ⌊-b / 2⌋ = (k : ℤ) from Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith),
      show ⌊-(b + 1) / 2⌋ = (k : ℤ) - 1 from
        Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith)]
    simp [Nat.add_mod]

/-- For `a > 0` and `-1 < b < 0`, Kummer's function `𝐌(a, b, ·)` has exactly one positive zero
(DLMF 13.9.3, printed there for `a ≥ 0`; for `a = 0` there are no zeros). -/
theorem ncard_pos_zeros_regularizedHGFun_of_pos_of_neg (ha : 0 < a) (hb : -1 < b) (hb₀ : b < 0) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard = 1 := by
  have hb' (n : ℕ) : b ≠ -n := by
    rintro rfl
    have h₁ : n < 1 := by exact_mod_cast (neg_lt_neg_iff.1 hb)
    simp [Nat.lt_one_iff.1 h₁] at hb₀
  have hc : ⌈-b⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using hb₀, by norm_num; linarith⟩
  simpa [hc] using (KummerPattern.of_pos_left ha hb').ncard_eq

/-- For `b < 1` with `b ∉ {0, -1, -2, …}` and `⌈-b⌉ ≤ ⌈-a⌉`, Kummer's function `𝐌(a, b, ·)` has
`⌈-a⌉ - ⌈-b⌉` positive zeros (DLMF 13.9.5). -/
theorem ncard_pos_zeros_regularizedHGFun_of_ceil_le (hb : ∀ n : ℕ, b ≠ -n) (hb₁ : b < 1)
    (h : ⌈-b⌉ ≤ ⌈-a⌉) :
    ({x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard : ℤ) = ⌈-a⌉ - ⌈-b⌉ := by
  obtain ⟨hbl, hbr⟩ := KummerPattern.natCeil_neg_bounds hb hb₁
  have hn : (⌈-b⌉₊ : ℤ) = ⌈-b⌉ := Int.natCast_ceil_eq_ceil_of_neg_one_lt (by linarith)
  have han : (⌈-b⌉₊ : ℝ) < 1 - a := by
    have h₁ : ((⌈-b⌉₊ : ℤ) : ℝ) ≤ ⌈-a⌉ := by exact_mod_cast hn.trans_le h
    rw [Int.cast_natCast] at h₁
    linarith [Int.ceil_lt_add_one (-a)]
  have hc : ⌈-(a + ⌈-b⌉₊)⌉ = ⌈-a⌉ - ⌈-b⌉ := by rw [neg_add', Int.ceil_sub_natCast, hn]
  rw [((KummerPattern.of_pos_right (by linarith)).of_add_natCast _ han hbr).ncard_eq, ← hc]
  exact Int.natCast_ceil_eq_ceil_of_neg_one_lt (by linarith)

/-- For `a < 1` and `a, b ∉ {0, -1, -2, …}` with `⌈-a⌉ < ⌈-b⌉`, the number of positive zeros of
Kummer's function `𝐌(a, b, ·)` is `⌊(d + 1) / 2⌋ - ⌊d / 2⌋` with `d = ⌈-b⌉ - ⌈-a⌉`, which is `1` if
`d` is odd and `0` if it is even (DLMF 13.9.6, printed there without excluding the nonpositive
integers `a`; for `a = -1` and `b = -3 / 2` the zero of the polynomial is negative). -/
theorem ncard_pos_zeros_regularizedHGFun_of_ceil_lt (ha : ∀ n : ℕ, a ≠ -n) (hb : ∀ n : ℕ, b ≠ -n)
    (ha₁ : a < 1) (h : ⌈-a⌉ < ⌈-b⌉) :
    ({x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard : ℤ) =
      (⌈-b⌉ - ⌈-a⌉ + 1) / 2 - (⌈-b⌉ - ⌈-a⌉) / 2 := by
  obtain ⟨hal, har⟩ := KummerPattern.natCeil_neg_bounds ha ha₁
  have hn : (⌈-a⌉₊ : ℤ) = ⌈-a⌉ := Int.natCast_ceil_eq_ceil_of_neg_one_lt (by linarith)
  have hbn : (⌈-a⌉₊ : ℝ) < -b := by exact_mod_cast Int.lt_ceil.1 (hn.trans_lt h)
  have hb' (k : ℕ) : b + ⌈-a⌉₊ ≠ -k := fun hk ↦ hb (k + ⌈-a⌉₊) (by push_cast; linarith)
  have hc : (⌈-(b + ⌈-a⌉₊)⌉₊ : ℤ) = ⌈-b⌉ - ⌈-a⌉ := by
    rw [Int.natCast_ceil_eq_ceil_of_neg_one_lt (by linarith), neg_add', Int.ceil_sub_natCast, hn]
  rw [((KummerPattern.of_pos_left (by linarith) hb').of_add_natCast _ har
    (by linarith)).ncard_eq]
  omega

/-! ### Negative zeros and finiteness -/

/-- The negative zeros of `𝐌(a, b, ·)` are as many as the positive zeros of `𝐌(b - a, b, ·)`, for
all real `a` and `b` (DLMF 13.9.7). -/
theorem ncard_neg_zeros_regularizedHGFun (a b : ℝ) :
    {x : ℝ | x < 0 ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard =
      {x : ℝ | 0 < x ∧ regularizedHGFun {((b - a : ℝ) : ℂ)} {(b : ℂ)} x = 0}.ncard := by
  rw [← ncard_image_of_injective _ neg_injective]
  congr 1
  ext x
  rw [image_neg_eq_neg, Set.mem_neg]
  simp [regularizedHGFun_singleton_eq_exp_mul (a : ℂ), exp_ne_zero]

/-- For real `a` and real `b ∉ {0, -1, -2, …}`, Kummer's function `𝐌(a, b, ·)` has finitely many
real zeros. -/
theorem finite_real_zeros_regularizedHGFun (a : ℝ) (hb : ∀ n : ℕ, b ≠ -n) :
    {x : ℝ | regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.Finite := by
  have hpos (a : ℝ) : {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.Finite := by
    obtain ⟨m, hm⟩ := KummerPattern.exists_kummerPattern a hb
    exact finite_of_encard_eq_coe (hm.encard_eq)
  refine (((hpos a).union ((hpos (b - a)).image Neg.neg)).insert 0).subset fun x hx ↦ ?_
  rcases lt_trichotomy x 0 with h | h | h
  · refine .inr (.inr ⟨-x, ⟨neg_pos.2 h, ?_⟩, neg_neg x⟩)
    rw [mem_ofPred_eq, regularizedHGFun_singleton_eq_exp_mul] at hx
    simpa [exp_ne_zero] using hx
  · exact .inl h
  · exact .inr (.inl ⟨h, hx⟩)

end Complex
