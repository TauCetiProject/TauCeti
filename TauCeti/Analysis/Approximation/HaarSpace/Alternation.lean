/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.HaarSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Approximation.BestUniformApproximation
import TauCeti.Analysis.Normed.Module.FiniteDimension.InfDist
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.Order.IntermediateValue

/-!
# The alternation theorem in a Haar space

Let `V` be a Haar space of dimension `n + 1` on a nondegenerate interval `[a, b]`
(`TauCeti.IsHaarSpace V (n + 1)`), and `f ∈ C([a, b], ℝ)`. A function `g ∈ C([a, b], ℝ)`
*equioscillates between `k` extreme points* (`TauCeti.Equioscillates g k`) if it takes the values
`σ (-1)ⁱ ‖g‖` at `k` increasing points, for a sign `σ = ±1`.

## Main results

* `TauCeti.inf'_abs_le_infDist_of_isHaarSpace`, **de la Vallée Poussin's bound**: if `f - v`,
  `v ∈ V`, alternates strictly in sign at `n + 2` increasing points, the least of the
  `|(f - v) xᵢ|` is at most the distance from `f` to `V`.
* `TauCeti.norm_sub_eq_infDist_iff_equioscillates`, **the alternation theorem**: for `a < b`,
  `v ∈ V` is a best uniform approximation of `f` iff `f - v` equioscillates between `n + 2`
  extreme points.
* `TauCeti.existsUnique_norm_sub_eq_infDist_of_isHaarSpace`: for `a < b`, `f` has exactly one
  best uniform approximation from `V`.

The sufficiency of equioscillation is de la Vallée Poussin's bound. Its necessity combines the
characterization of best approximation by at most `n + 2` extremal points with positive weights
(`TauCeti.norm_sub_eq_infDist_iff_exists_sum_mul_eq_zero`) with the zero count of a Haar space:
the weighted relation forces exactly `n + 2` points, and an element of `V` vanishing at all of
them but two neighbours shows that the error has opposite signs at those neighbours. Uniqueness
follows by averaging two best approximations.

For the polynomials of degree at most `n` these are de la Vallée Poussin's bound and Chebyshev's
alternation theorem.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 3,
  Theorems 5.1 and 5.2, pp. 74–75, with Theorem 4.2, p. 72.
* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill, 1966, Chapter 3, §4.
-/

public section

noncomputable section

open Finset Metric Set

namespace TauCeti

variable {a b : ℝ}

/-- `g ∈ C([a, b], ℝ)` **equioscillates between `k` extreme points** if it takes the values
`σ (-1)ⁱ ‖g‖` at `k` increasing points `x₀ < ⋯ < x_{k-1}` of `[a, b]`, for a sign `σ = ±1`. -/
def Equioscillates (g : C(Icc a b, ℝ)) (k : ℕ) : Prop :=
  ∃ x : Fin k → Icc a b, StrictMono x ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ i, g (x i) = σ * (-1) ^ (i : ℕ) * ‖g‖

/-- The defining property of `TauCeti.Equioscillates`. -/
theorem equioscillates_iff {g : C(Icc a b, ℝ)} {k : ℕ} :
    Equioscillates g k ↔ ∃ x : Fin k → Icc a b, StrictMono x ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ i, g (x i) = σ * (-1) ^ (i : ℕ) * ‖g‖ :=
  Iff.rfl

/-- If `|g| ≤ E` on `[a, b]` and `g` takes the values `±E` with alternating signs at `k + 1`
strictly increasing points, then `‖g‖ = E` and `g` equioscillates between `k + 1` extreme points. -/
theorem norm_eq_and_equioscillates_of_forall_abs_le {g : C(Icc a b, ℝ)} {k : ℕ} {E : ℝ}
    (hE : ∀ t, |g t| ≤ E) {x : Fin (k + 1) → Icc a b} (hx : StrictMono x)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (halt : ∀ i, g (x i) = σ * (-1) ^ (i : ℕ) * E) :
    ‖g‖ = E ∧ Equioscillates g (k + 1) := by
  have hE₀ := (abs_nonneg _).trans (hE (x 0))
  have hnorm : ‖g‖ = E := by
    refine le_antisymm ((g.norm_le hE₀).mpr fun t ↦ ?_) ?_
    · simpa using hE t
    · rcases hσ with rfl | rfl <;> simpa [halt, abs_of_nonneg hE₀] using g.abs_apply_le_norm (x 0)
  exact ⟨hnorm, x, hx, σ, hσ, by rwa [hnorm]⟩

/-- On a nondegenerate interval the zero function equioscillates between any number of extreme
points. -/
theorem equioscillates_zero (hab : a < b) (k : ℕ) : Equioscillates (0 : C(Icc a b, ℝ)) k := by
  obtain ⟨x, hx⟩ := Set.exists_strictMono_fin_Icc hab k
  exact ⟨x, hx, 1, Or.inl rfl, fun _ ↦ by simp⟩

/-- At the extreme points of an equioscillating `g`, `|g|` attains `‖g‖`. -/
theorem Equioscillates.exists_abs_apply_eq_norm {g : C(Icc a b, ℝ)} {k : ℕ}
    (h : Equioscillates g k) : ∃ x : Fin k → Icc a b, StrictMono x ∧ ∀ i, |g (x i)| = ‖g‖ := by
  obtain ⟨x, hx, σ, hσ, hval⟩ := h
  exact ⟨x, hx, fun i ↦ by rcases hσ with rfl | rfl <;> simp [hval, abs_mul]⟩

/-- At the extreme points of a nonzero equioscillating `g`, `|g|` attains `‖g‖` and `g` has
opposite signs at neighbouring points. -/
theorem Equioscillates.exists_abs_apply_eq_norm_and_mul_apply_neg {g : C(Icc a b, ℝ)} {k : ℕ}
    (h : Equioscillates g (k + 1)) (hg : g ≠ 0) :
    ∃ x : Fin (k + 1) → Icc a b, StrictMono x ∧ (∀ i, |g (x i)| = ‖g‖) ∧
      ∀ i : Fin k, g (x i.castSucc) * g (x i.succ) < 0 := by
  obtain ⟨x, hx, σ, hσ, hval⟩ := h
  have habs (i : Fin (k + 1)) : |g (x i)| = ‖g‖ := by
    rcases hσ with rfl | rfl <;> simp [hval, abs_mul]
  refine ⟨x, hx, habs, fun i ↦ ?_⟩
  -- The two values are `y` and `-y` for `y = g (x i) ≠ 0`.
  have hy : g (x i.castSucc) ≠ 0 := by
    rw [← abs_pos, habs]
    exact norm_pos_iff.2 hg
  have hsucc : g (x i.succ) = -g (x i.castSucc) := by
    rw [hval, hval, Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  rw [hsucc]
  nlinarith [sq_pos_of_ne_zero hy]

/-- If `|g|` attains `‖g‖` at `k + 1` increasing points of `[a, b]` and `g` has opposite signs at
neighbouring points, then `g` equioscillates between `k + 1` extreme points. -/
theorem Equioscillates.of_abs_apply_eq_norm_of_mul_apply_neg {g : C(Icc a b, ℝ)} {k : ℕ}
    {x : Fin (k + 1) → Icc a b} (hx : StrictMono x) (habs : ∀ i, |g (x i)| = ‖g‖)
    (halt : ∀ i : Fin k, g (x i.castSucc) * g (x i.succ) < 0) : Equioscillates g (k + 1) := by
  rcases (norm_nonneg g).eq_or_lt with hg | hg
  · refine ⟨x, hx, 1, Or.inl rfl, fun i ↦ ?_⟩
    rw [← hg, mul_zero]
    exact abs_eq_zero.1 ((habs i).trans hg.symm)
  -- The sign is that of `g (x 0)`, and it flips at each step.
  refine ⟨x, hx, g (x 0) / ‖g‖, ?_, fun i ↦ ?_⟩
  · rcases eq_or_eq_neg_of_abs_eq (habs 0) with h0 | h0 <;> rw [h0]
    · exact Or.inl (div_self hg.ne')
    · exact Or.inr (by rw [neg_div, div_self hg.ne'])
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero, pow_zero, mul_one, div_mul_cancel₀ _ hg.ne']
  | succ i ih =>
    rcases abs_eq_abs.1 ((habs _).trans (habs _).symm :
        |g (x i.succ)| = |g (x i.castSucc)|) with h1 | h1
    · have := halt i
      rw [h1] at this
      nlinarith [mul_self_nonneg (g (x i.castSucc))]
    · rw [h1, ih, Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring

/-- **de la Vallée Poussin's bound in a Haar space.** Let `V` be a Haar space of dimension `n + 1`
on `[a, b]` and `v ∈ V`. If `f - v` alternates strictly in sign at `n + 2` increasing points
`xᵢ`, then the least of the `|(f - v) xᵢ|` is at most the distance from `f` to `V`. -/
theorem inf'_abs_le_infDist_of_isHaarSpace {n : ℕ} (V : Submodule ℝ C(Icc a b, ℝ))
    (hV : IsHaarSpace V (n + 1)) (f : C(Icc a b, ℝ)) {v : C(Icc a b, ℝ)} (hv : v ∈ V)
    (x : Fin (n + 2) → Icc a b) (hx : StrictMono x)
    (hsign : ∀ i : Fin (n + 1), (f - v) (x i.castSucc) * (f - v) (x i.succ) < 0) :
    univ.inf' univ_nonempty (fun i ↦ |(f - v) (x i)|) ≤ infDist f (V : Set C(Icc a b, ℝ)) := by
  by_contra! hlt
  obtain ⟨w, hw, hfw⟩ := (infDist_lt_iff ⟨0, V.zero_mem⟩).1 hlt
  rw [dist_eq_norm] at hfw
  -- `w - v = (f - v) - (f - w)` has the sign of `f - v` at every `xᵢ`, as `‖f - w‖` is smaller.
  have hpos (i : Fin (n + 2)) : 0 < (w - v) (x i) * (f - v) (x i) := by
    have h1 : |(f - w) (x i)| < |(f - v) (x i)| :=
      ((f - w).abs_apply_le_norm (x i)).trans_lt (hfw.trans_le (inf'_le _ (mem_univ i)))
    have h2 : (w - v) (x i) = (f - v) (x i) - (f - w) (x i) := by simp
    rw [h2, mul_comm]
    exact mul_sub_pos_of_abs_lt h1
  -- Hence `w - v` changes sign, and vanishes, strictly between consecutive points `xᵢ`.
  have hzero (i : Fin (n + 1)) :
      ∃ z, x i.castSucc < z ∧ z < x i.succ ∧ (w - v) z = 0 := by
    have hneg : (w - v) (x i.castSucc) * (w - v) (x i.succ) < 0 := by
      have := mul_pos (hpos i.castSucc) (hpos i.succ)
      nlinarith [hsign i]
    obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ := (w - v).continuous.exists_mem_Icc_eq_zero_of_mul_nonpos
      (hx.monotone (Fin.castSucc_le_succ i)) hneg.le
    refine ⟨z, hz₁.lt_of_ne ?_, hz₂.lt_of_ne ?_, hz⟩ <;> rintro rfl
    · exact (hpos i.castSucc).ne' (by rw [hz, zero_mul])
    · exact (hpos i.succ).ne' (by rw [hz, zero_mul])
  choose z hz₁ hz₂ hz using hzero
  have hzmono : StrictMono z := fun i j hij ↦
    (hz₂ i).trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.2 hij)).trans (hz₁ j).le)
  have hwv := hV.eq_zero_of_card_le (s := univ.image z)
    (by rw [card_image_of_injective _ hzmono.injective, card_univ, Fintype.card_fin])
    (V.sub_mem hw hv) (by simpa using hz)
  simpa [hwv] using hpos 0

/-- **Sufficiency of equioscillation.** If `V` is a Haar space of dimension `n + 1` on `[a, b]`,
`v ∈ V`, and `f - v` equioscillates between `n + 2` extreme points, then `v` is a best uniform
approximation of `f` from `V`. -/
theorem norm_sub_eq_infDist_of_equioscillates {n : ℕ} {V : Submodule ℝ C(Icc a b, ℝ)}
    (hV : IsHaarSpace V (n + 1)) {f v : C(Icc a b, ℝ)} (hv : v ∈ V)
    (h : Equioscillates (f - v) (n + 2)) :
    ‖f - v‖ = infDist f (V : Set C(Icc a b, ℝ)) := by
  refine le_antisymm ?_ ((infDist_le_dist_of_mem hv).trans_eq (dist_eq_norm f v))
  rcases eq_or_ne (f - v) 0 with h0 | he
  · rw [h0, norm_zero]
    exact infDist_nonneg
  obtain ⟨x, hx, habs', hsign⟩ := h.exists_abs_apply_eq_norm_and_mul_apply_neg he
  calc ‖f - v‖ = univ.inf' univ_nonempty (fun i ↦ |(f - v) (x i)|) := by
        simp only [habs', inf'_const]
    _ ≤ _ := inf'_abs_le_infDist_of_isHaarSpace V hV f hv x hx hsign

/-- Let `V` be a Haar space of dimension `n + 1` on `[a, b]`, and let positive weights `c` on a
set `s` of `n + 2` points satisfy `∑ x ∈ s, c x * e x * w x = 0` for every `w ∈ V`. Then `e` has
opposite signs at any two neighbouring points `p < q` of `s` at which it does not vanish. -/
private theorem mul_neg_of_forall_sum_mul_eq_zero (hab : a < b) {n : ℕ}
    {V : Submodule ℝ C(Icc a b, ℝ)} (hV : IsHaarSpace V (n + 1)) {e : C(Icc a b, ℝ)}
    {s : Finset (Icc a b)} (hs : s.card = n + 2) {c : Icc a b → ℝ} (hc : ∀ x ∈ s, 0 < c x)
    (hsum : ∀ w ∈ V, ∑ x ∈ s, c x * e x * w x = 0) {p q : Icc a b} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p < q) (hnb : ∀ x ∈ s, p < x → q ≤ x) (hep : e p ≠ 0) (heq : e q ≠ 0) :
    e p * e q < 0 := by
  classical
  obtain ⟨_, hy⟩ := Set.exists_strictMono_fin_Icc hab (n + 1)
  have hp' : p ∈ s.erase q := mem_erase.2 ⟨hpq.ne, hp⟩
  -- Some `w ∈ V` is `1` at `p` and vanishes on `s \ {p, q}`.
  obtain ⟨w, hw, hwy⟩ := hV.exists_mem_forall_eq hy.injective (s := s.erase q)
    (by rw [card_erase_of_mem hq, hs]; omega) fun x ↦ if x = p then 1 else 0
  have hwp : w p = 1 := by simpa using hwy p hp'
  have hw0 (x : Icc a b) (hx : x ∈ (s.erase q).erase p) : w x = 0 := by
    simpa [ne_of_mem_erase hx] using hwy x (mem_of_mem_erase hx)
  -- `w` cannot vanish on `[p, q]`: with `s \ {p, q}` that would be `n + 1` zeros.
  have hwq : 0 < w q := by
    by_contra! hwq
    obtain ⟨z, ⟨hpz, hzq⟩, hz⟩ :=
      w.continuous.exists_mem_Icc_eq_zero_of_mul_nonpos hpq.le (by rwa [hwp, one_mul])
    have hzs : z ∉ (s.erase q).erase p := fun hzs ↦ ne_of_mem_erase (mem_of_mem_erase hzs)
      (le_antisymm hzq (hnb z (mem_of_mem_erase (mem_of_mem_erase hzs))
        (hpz.lt_of_ne (ne_of_mem_erase hzs).symm)))
    have hcard : n + 1 ≤ (insert z ((s.erase q).erase p)).card := by
      rw [card_insert_of_notMem hzs, card_erase_of_mem hp', card_erase_of_mem hq, hs]
      omega
    have hw' := hV.eq_zero_of_card_le hcard hw fun x hx ↦ by
      rcases mem_insert.1 hx with rfl | hx
      exacts [hz, hw0 x hx]
    simp [hw'] at hwp
  -- The relation at `w` reads `c p * e p + c q * e q * w q = 0`, two terms of the sign of
  -- `e p` and of `e q`.
  have hrel : c q * e q * w q + c p * e p = 0 := by
    have h := hsum w hw
    rw [← add_sum_erase s _ hq, ← add_sum_erase _ _ hp',
      sum_eq_zero fun x hx ↦ by rw [hw0 x hx, mul_zero], hwp] at h
    linarith
  by_contra! hpq'
  have hpos : 0 < c p * c q * w q * (e p * e q) :=
    mul_pos (mul_pos (mul_pos (hc p hp) (hc q hq)) hwq)
      (hpq'.lt_of_ne (mul_ne_zero hep heq).symm)
  have hprod : c p * c q * w q * (e p * e q) = -(c p * e p) ^ 2 := by
    rw [show c p * c q * w q * (e p * e q) = (c p * e p) * (c q * e q * w q) by ring,
      eq_neg_of_add_eq_zero_left hrel]
    ring
  nlinarith [sq_nonneg (c p * e p)]

/-- **Necessity of equioscillation.** If `V` is a Haar space of dimension `n + 1` on `[a, b]`,
`a < b`, and `v ∈ V` is a best uniform approximation of `f` from `V`, then `f - v` equioscillates
between `n + 2` extreme points. -/
theorem equioscillates_of_norm_sub_eq_infDist (hab : a < b) {n : ℕ}
    {V : Submodule ℝ C(Icc a b, ℝ)} (hV : IsHaarSpace V (n + 1)) {f v : C(Icc a b, ℝ)}
    (hv : v ∈ V) (h : ‖f - v‖ = infDist f (V : Set C(Icc a b, ℝ))) :
    Equioscillates (f - v) (n + 2) := by
  classical
  have := (Set.nonempty_Icc.2 hab.le).to_subtype
  obtain ⟨_, hx⟩ := Set.exists_strictMono_fin_Icc hab (n + 1)
  replace hx := hx.injective
  have hdim := hV.finrank_eq hx
  have := hV.finiteDimensional hx
  rcases eq_or_ne (f - v) 0 with he | he
  · rw [he]
    exact equioscillates_zero hab _
  have he' : 0 < ‖f - v‖ := norm_pos_iff.2 he
  obtain ⟨s, c, ⟨x₀, hx₀⟩, hcard, hsc, hsum⟩ :=
    (norm_sub_eq_infDist_iff_exists_sum_mul_eq_zero hv).1 h
  have hne (x : Icc a b) (hx : x ∈ s) : (f - v) x ≠ 0 := fun h0 ↦ by
    have := (hsc x hx).1
    rw [h0, abs_zero] at this
    exact he'.ne this
  -- The weights sit on exactly `n + 2` points: on fewer, `V` would contain a function vanishing
  -- at all of them but one.
  have hs : s.card = n + 2 := by
    refine le_antisymm (by omega) (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨w, hw, hwy⟩ := hV.exists_mem_forall_eq hx (s := s) (by omega)
      fun x ↦ if x = x₀ then 1 else 0
    have h0 := hsum w hw
    rw [sum_eq_single_of_mem x₀ hx₀ fun x hx hxx₀ ↦ by simp [hwy x hx, hxx₀], hwy x₀ hx₀,
      ite_eq_left rfl, mul_one] at h0
    exact hne x₀ hx₀ ((mul_eq_zero.1 h0).resolve_left (hsc x₀ hx₀).2.ne')
  -- Listed in increasing order, neighbouring points of `s` carry opposite signs of `f - v`.
  set y := s.orderEmbOfFin hs
  have hy (k : Fin (n + 2)) : y k ∈ s := s.orderEmbOfFin_mem hs k
  have halt (i : Fin (n + 1)) : (f - v) (y i.castSucc) * (f - v) (y i.succ) < 0 := by
    refine mul_neg_of_forall_sum_mul_eq_zero hab hV hs (fun x hx ↦ (hsc x hx).2) hsum (hy _)
      (hy _) (y.strictMono Fin.castSucc_lt_succ) (fun x hx hlt ↦ ?_) (hne _ (hy _))
      (hne _ (hy _))
    obtain ⟨k, rfl⟩ : x ∈ Set.range y := by rwa [range_orderEmbOfFin]
    exact y.monotone (Fin.castSucc_lt_iff_succ_le.1 (y.lt_iff_lt.1 hlt))
  -- Hence `f - v` alternates between `±‖f - v‖` along `y`.
  exact .of_abs_apply_eq_norm_of_mul_apply_neg y.strictMono (fun i ↦ (hsc _ (hy i)).1) halt

/-- **The alternation theorem in a Haar space.** Let `V` be a Haar space of dimension `n + 1` on
`[a, b]`, `a < b`. Then `v ∈ V` is a best uniform approximation of `f` from `V` iff `f - v`
equioscillates between `n + 2` extreme points. -/
theorem norm_sub_eq_infDist_iff_equioscillates (hab : a < b) {n : ℕ}
    (V : Submodule ℝ C(Icc a b, ℝ)) (hV : IsHaarSpace V (n + 1)) (f : C(Icc a b, ℝ))
    {v : C(Icc a b, ℝ)} (hv : v ∈ V) :
    ‖f - v‖ = infDist f (V : Set C(Icc a b, ℝ)) ↔ Equioscillates (f - v) (n + 2) :=
  ⟨equioscillates_of_norm_sub_eq_infDist hab hV hv, norm_sub_eq_infDist_of_equioscillates hV hv⟩

/-- **Existence and uniqueness of best approximation from a Haar space.** If `V` is a Haar space
of dimension `n + 1` on `[a, b]`, `a < b`, every `f ∈ C([a, b], ℝ)` has exactly one best uniform
approximation from `V`. -/
theorem existsUnique_norm_sub_eq_infDist_of_isHaarSpace (hab : a < b) {n : ℕ}
    (V : Submodule ℝ C(Icc a b, ℝ)) (hV : IsHaarSpace V (n + 1)) (f : C(Icc a b, ℝ)) :
    ∃! v : V, ‖f - (v : C(Icc a b, ℝ))‖ = infDist f (V : Set C(Icc a b, ℝ)) := by
  obtain ⟨_, hx⟩ := Set.exists_strictMono_fin_Icc hab (n + 1)
  have := hV.finiteDimensional hx.injective
  obtain ⟨v, hv, hfv⟩ := V.exists_infDist_eq_dist_of_finiteDimensional f
  rw [dist_eq_norm] at hfv
  refine ⟨⟨v, hv⟩, hfv.symm, fun ⟨w, hw⟩ hfw ↦ Subtype.ext ?_⟩
  set E := infDist f (V : Set C(Icc a b, ℝ))
  -- The midpoint `u` of two best approximations is a best approximation.
  set u := (2⁻¹ : ℝ) • (v + w)
  have hu : u ∈ V := V.smul_mem _ (V.add_mem hv hw)
  have hfu : ‖f - u‖ = E := by
    refine le_antisymm ?_ ((infDist_le_dist_of_mem hu).trans_eq (dist_eq_norm f u))
    calc ‖f - u‖ = ‖(2⁻¹ : ℝ) • ((f - v) + (f - w))‖ := by
          congr 1
          simp only [u, smul_add]
          module
      _ ≤ 2⁻¹ * (‖f - v‖ + ‖f - (w : C(Icc a b, ℝ))‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          gcongr
          exact norm_add_le _ _
      _ = E := by rw [← hfv, hfw]; ring
  -- At its `n + 2` extreme points, `|f - v|, |f - w| ≤ E` while their mean has absolute value `E`.
  obtain ⟨x, hx, habs⟩ :=
    (equioscillates_of_norm_sub_eq_infDist hab hV hu hfu).exists_abs_apply_eq_norm
  have heq (i : Fin (n + 2)) : (w - v) (x i) = 0 := by
    have h1 : |(f - v) (x i)| ≤ E := hfv ▸ (f - v).abs_apply_le_norm (x i)
    have h2 : |(f - w) (x i)| ≤ E := hfw ▸ (f - w).abs_apply_le_norm (x i)
    have h3 : |(f - u) (x i)| = E := by rw [habs, hfu]
    have h4 : (f - u) (x i) = ((f - v) (x i) + (f - w) (x i)) / 2 := by
      simp only [u, sub_apply, smul_apply, add_apply, smul_eq_mul]
      ring
    rw [h4] at h3
    simp only [sub_apply] at h1 h2 h3 ⊢
    rcases abs_le.1 h1 with ⟨h1, h1'⟩
    rcases abs_le.1 h2 with ⟨h2, h2'⟩
    rcases eq_or_eq_neg_of_abs_eq h3 with h3 | h3 <;> linarith
  have hwv := hV.eq_zero_of_card_le (s := univ.image x)
    (by rw [Finset.card_image_of_injective _ hx.injective, card_univ, Fintype.card_fin]; omega)
    (V.sub_mem hw hv) (by simpa using heq)
  exact sub_eq_zero.1 hwv

end TauCeti
