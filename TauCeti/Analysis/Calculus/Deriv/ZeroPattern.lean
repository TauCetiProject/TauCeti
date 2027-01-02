/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Calculus.Deriv.MeanValue

/-!
# Counting sign changes on a real half-line

`TauCeti.ZeroPattern` records successive crossings and a final bound away from zero.
When the derivative is a constant multiple of a function with such a pattern, the signs
at its zeros determine the crossings of the antiderivative.

The argument is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Confluent/Zeros/PositiveZeroCounts.lean` and `DLMF/Confluent/Zeros/RealZeros.lean`.
-/

public section

open Set

namespace TauCeti

/-- `ZeroPattern f f' p m` says that on `(p, ∞)` the function `f` is first positive, then changes
sign at exactly `m` zeros, at each of which `f'` has the sign of the change, and finally stays
bounded away from `0`. The function `f'` stands for the derivative of `f`. -/
inductive ZeroPattern : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℕ → Prop
  | nil {f f' : ℝ → ℝ} {p δ X : ℝ} (hpos : ∀ x, p < x → 0 < f x) (hδ : 0 < δ)
      (hX : ∀ x, X ≤ x → δ ≤ f x) : ZeroPattern f f' p 0
  | cons {f f' : ℝ → ℝ} {p y : ℝ} {m : ℕ} (hpy : p < y) (hpos : ∀ x, p < x → x < y → 0 < f x)
      (hy : f y = 0) (hd : f' y < 0) (h : ZeroPattern (-f) (-f') y m) : ZeroPattern f f' p (m + 1)

namespace ZeroPattern

variable {f f' g g' : ℝ → ℝ} {c p q : ℝ} {m : ℕ}

/-- A zero pattern with `m` sign changes has exactly `m` zeros. -/
theorem encard_eq (h : ZeroPattern f f' p m) : {x | p < x ∧ f x = 0}.encard = m := by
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
    simp only [Nat.cast_add, Nat.cast_one]

/-- A function with a zero pattern takes a positive value. -/
theorem exists_pos (h : ZeroPattern f f' p m) : ∃ x, 0 < f x := by
  cases h with
  | nil hpos => exact ⟨p + 1, hpos _ (lt_add_one p)⟩
  | cons hpy hpos =>
    obtain ⟨x, hpx, hxy⟩ := exists_between hpy
    exact ⟨x, hpos x hpx hxy⟩

/-- A zero pattern extends to the left as long as the function is positive. -/
theorem extend (h : ZeroPattern f f' q m) (hpq : p ≤ q)
    (hpos : ∀ x, p < x → x ≤ q → 0 < f x) : ZeroPattern f f' p m := by
  cases h with
  | nil h hδ hX => exact .nil (fun x hx ↦ (le_or_gt x q).elim (hpos x hx) (h x)) hδ hX
  | cons hqy h hy hd ht =>
    exact .cons (hpq.trans_lt hqy)
      (fun x hx hxy ↦ (le_or_gt x q).elim (hpos x hx) fun hqx ↦ h x hqx hxy) hy hd ht

/-- A strictly decreasing crossing on `[p, q]` adds one zero to the pattern after `q`. -/
theorem cons_of_strictAntiOn (hpq : p ≤ q) (hcont : ContinuousOn f (Icc p q))
    (hanti : StrictAntiOn f (Icc p q)) (hp : 0 < f p) (hq : f q < 0)
    (hd : ∀ x ∈ Ioo p q, f' x < 0) (ht : ZeroPattern (-f) (-f') q m) :
    ZeroPattern f f' p (m + 1) := by
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hpq hcont ⟨hq, hp⟩
  have hz' := Ioo_subset_Icc_self hz
  refine .cons hz.1 (fun x hx hxz ↦ ?_) hz0 (hd z hz) (ht.extend hz.2.le fun x hx hxq ↦ ?_)
  · exact hz0 ▸ hanti ⟨hx.le, (hxz.trans hz.2).le⟩ hz' hxz
  · exact neg_pos.2 (hz0 ▸ hanti hz' ⟨(hz.1.trans hx).le, hxq⟩ hx)

/-- If `f' = c g` with `c < 0`, `f` is positive at `p`, and `f` has the sign of `g'` at the zeros
of `g`, then `f` has one zero more than `g`. -/
theorem of_neg_of_pos (h : ZeroPattern g g' p m) (hf : ∀ x, HasDerivAt f (c * g x) x)
    (hc : c < 0) (hz : ∀ y, p < y → g y = 0 → ∃ k > 0, f y = k * g' y) (hp : 0 < f p) :
    ZeroPattern f (fun x ↦ c * g x) p (m + 1) := by
  have hcont (s : Set ℝ) : ContinuousOn f s := fun x _ ↦ (hf x).continuousAt.continuousWithinAt
  induction h generalizing f with
  | @nil g g' p δ X hpos hδ hX =>
    obtain ⟨Y, hY⟩ := exists_forall_ge_le_of_hasDerivAt_neg_mul hf hc hδ hX (-1)
    have hneg (x : ℝ) (hx : Y ≤ x) : 1 ≤ (-f) x := le_neg_of_le_neg (hY x hx)
    refine cons_of_strictAntiOn (le_max_left p Y) (hcont _)
      (strictAntiOn_of_hasDerivAt_neg_mul hf hc (convex_Icc _ _) ?_) hp
      ((hY _ (le_max_right _ _)).trans_lt (by norm_num))
      (fun x hx ↦ mul_neg_of_neg_of_pos hc (hpos x hx.1))
      (.nil (fun x hx ↦ one_pos.trans_le (hneg x ((le_max_right _ _).trans hx.le))) one_pos hneg)
    rw [interior_Icc]
    exact fun x hx ↦ hpos x hx.1
  | @cons g g' p y m hpy hpos hy hd _ ih =>
    obtain ⟨k, hk, hfy⟩ := hz y hpy hy
    have hfy' : f y < 0 := hfy ▸ mul_neg_of_pos_of_neg hk hd
    have hanti : StrictAntiOn f (Icc p y) :=
      strictAntiOn_of_hasDerivAt_neg_mul hf hc (convex_Icc p y)
        (by simpa using hpos)
    have ht := ih (f := -f) (fun x ↦ by simpa using (hf x).neg) (fun x hx h0 ↦ by
      obtain ⟨k, hk, h⟩ := hz x (hpy.trans hx) (by simpa using h0)
      exact ⟨k, hk, by simp [h]⟩) (neg_pos.2 hfy') (fun s ↦ (hcont s).neg)
    refine cons_of_strictAntiOn hpy.le (hcont _) hanti hp hfy'
      (fun x hx ↦ mul_neg_of_neg_of_pos hc (hpos x hx.1 hx.2)) ?_
    simpa [Pi.neg_def] using ht

/-- If `f' = c g` with `c > 0`, `f` is positive at `p`, and `f` has the opposite sign to `g'` at the
zeros of `g`, then `f` has as many zeros as `g`. -/
theorem of_pos_of_neg (h : ZeroPattern g g' p m) (hf : ∀ x, HasDerivAt f (c * g x) x)
    (hc : 0 < c) (hz : ∀ y, p < y → g y = 0 → ∃ k < 0, f y = k * g' y) (hp : 0 < f p) :
    ZeroPattern f (fun x ↦ c * g x) p m := by
  have hf' (x : ℝ) : HasDerivAt (-f) (-c * g x) x := by simpa using (hf x).neg
  cases h with
  | nil hpos hδ hX =>
    have hanti : StrictAntiOn (-f) (Ici p) :=
      strictAntiOn_of_hasDerivAt_neg_mul hf' (neg_neg_of_pos hc) (convex_Ici p)
        (by simpa using hpos)
    have hle (x : ℝ) (hx : p ≤ x) : f p ≤ f x :=
      neg_le_neg_iff.1 (hanti.antitoneOn self_mem_Ici hx hx)
    exact .nil (fun x hx ↦ hp.trans_le (hle x hx.le)) hp hle
  | @cons _ _ _ y m hpy hpos hy hd h =>
    have hanti : StrictAntiOn (-f) (Icc p y) :=
      strictAntiOn_of_hasDerivAt_neg_mul hf' (neg_neg_of_pos hc) (convex_Icc p y)
        (by simpa using hpos)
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
theorem of_neg_of_neg (h : ZeroPattern g g' p m) (hf : ∀ x, HasDerivAt f (c * g x) x)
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
        strictAntiOn_of_hasDerivAt_neg_mul hf hc (convex_Icc p y)
        (by simpa using hpos)
      exact ⟨le_rfl, .extend (by simpa using ht) hpy.le fun x hx hxy ↦
        hfy'.trans_le (hanti.antitoneOn ⟨hx.le, hxy⟩ (right_mem_Icc.2 hpy.le) hxy)⟩
    | @cons _ _ _ z _ hyz hpos' hz' hd' _ =>
      -- A second zero `z` of `g` is impossible: `f` increases from `f y > 0` to `f z < 0`.
      obtain ⟨k, hk, hfz⟩ := hz z (hpy.trans hyz) (neg_eq_zero.1 hz')
      have hanti : StrictAntiOn (-f) (Icc y z) :=
        strictAntiOn_of_hasDerivAt_neg_mul (g := -g) (c := c)
          (fun x ↦ by simpa using (hf x).neg) hc (convex_Icc y z)
          (by simpa using hpos')
      have h₁ := neg_lt_neg_iff.1 (hanti (left_mem_Icc.2 hyz.le) (right_mem_Icc.2 hyz.le) hyz)
      have h₂ : f z < 0 := hfz ▸ mul_neg_of_neg_of_pos hk (neg_neg_iff_pos.1 hd')
      exact absurd (hfy'.trans h₁) h₂.not_gt

end ZeroPattern

end TauCeti
