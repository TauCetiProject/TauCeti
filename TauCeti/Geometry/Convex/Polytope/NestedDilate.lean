/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import TauCeti.Geometry.Convex.Polytope.LowerFace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Analysis.Convex.Combination

/-!
# Heights that subdivide a simplex along nested dilates

Let `Δ c = {x | 0 ≤ x, ∑ i, x i = c}` be a dilate of the standard simplex, and let `F` be a set of
coordinates. Points `0 = u 0, u 1, …, u L` that vanish off `F`, increase strictly at the coordinates
in `F` and end at a point `u L` of `Δ c` cut out nested simplices
`{x ∈ Δ c | u k ≤ x} = u k + Δ (c - ∑ i, u k i)`, which shrink from `Δ c` to the point `u L`. The
region between two consecutive simplices is a union of Cayley polytopes, one for each `p ∈ F`: the
convex hull of the facets `x p = u k p` and `x p = u (k + 1) p` of the two simplices.

This file constructs heights for which every lower face lies in one of these Cayley polytopes, and
this remains true for all small perturbations of the heights and on all faces of the simplex. The
heights are constant on the relevant facets of each simplex, and decrease fast from one simplex to
the next. This is the first step of index reduction for lattice triangulations: the points `u k` are
the multiples of the sum of the vertices of a face and their translates by a box point.

## Main definitions

* `TauCeti.dilateFacet u p k`: the points with `u k ≤ x` and `x p = u k p`.

## Main statements

* `TauCeti.exists_mem_convexHull_corners`: every point of the simplex lies in the Cayley polytope of
  some `p ∈ F` and some `k < L`.
* `TauCeti.exists_heights_forall_isLowerFace_subset_dilateFacet`: the heights described above.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 4.16.
-/

public section

open Finset

namespace TauCeti

variable {𝕜 ι : Type*}

/-- The part of the hyperplane `x p = u k p` where `u k ≤ x`. In a simplex
`{x | 0 ≤ x, ∑ i, x i = c}`, it is the facet at the coordinate `p` of the `k`-th nested
simplex `{x | u k ≤ x, ∑ i, x i = c}`. -/
def dilateFacet [LE 𝕜] (u : ℕ → ι → 𝕜) (p : ι) (k : ℕ) : Set (ι → 𝕜) :=
  {x | u k ≤ x ∧ x p = u k p}

/-- Membership in `dilateFacet`. -/
@[simp]
theorem mem_dilateFacet [LE 𝕜] {u : ℕ → ι → 𝕜} {p : ι} {k : ℕ} {x : ι → 𝕜} :
    x ∈ dilateFacet u p k ↔ u k ≤ x ∧ x p = u k p := Iff.rfl

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The values `β ^ k` at the points `a k` of a strictly increasing sequence are strictly convex and
decreasing when `β` is small. So the secant through the points of index `l` and `l + 1` is at most
`β ^ k` to the right of `a k`, with equality only at `a k` for `k = l` and `k = l + 1`. -/
private theorem secant_le_pow {a : ℕ → 𝕜} (ha : StrictMono a) {β c t : 𝕜} {k l : ℕ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hlt : k < l → β * (a (l + 1) - a k) < a (l + 1) - a l)
    (hgt : l + 1 < k → β * (a k - a l) < a k - a (l + 1))
    (hc : c * (a (l + 1) - a l) = β ^ l * (1 - β)) (ht : a k ≤ t) :
    β ^ l - c * (t - a l) ≤ β ^ k ∧
      (β ^ l - c * (t - a l) = β ^ k ↔ t = a k ∧ (k = l ∨ k = l + 1)) := by
  have hD : 0 < a (l + 1) - a l := sub_pos.2 (ha l.lt_succ_self)
  have hβl : 0 < β ^ l := pow_pos hβ₀ l
  have hc₀ : 0 < c := pos_of_mul_pos_left (hc ▸ mul_pos hβl (sub_pos.2 hβ₁)) hD.le
  have hct : c * a k ≤ c * t := mul_le_mul_of_nonneg_left ht hc₀.le
  have heq (hk : β ^ l - c * (a k - a l) = β ^ k) : β ^ l - c * (t - a l) ≤ β ^ k ∧
      (β ^ l - c * (t - a l) = β ^ k ↔ t = a k) := by
    refine ⟨by linarith, fun h => ?_, fun h => h ▸ hk⟩
    exact mul_left_cancel₀ hc₀.ne' (by linarith)
  have hne (hk : β ^ l - c * (a k - a l) < β ^ k) (h : ¬(k = l ∨ k = l + 1)) :
      β ^ l - c * (t - a l) ≤ β ^ k ∧
        (β ^ l - c * (t - a l) = β ^ k ↔ t = a k ∧ (k = l ∨ k = l + 1)) :=
    ⟨by linarith, fun h' => by linarith, fun h' => absurd h'.2 h⟩
  obtain hkl | rfl | hkl := lt_trichotomy k l
  · refine hne ?_ (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have hj : β ^ j ≤ β ^ k := pow_le_pow_of_le_one hβ₀.le hβ₁.le (by omega)
    have hak : 0 < a (j + 1) - a k := sub_pos.2 (ha hkl)
    refine lt_of_lt_of_le ?_ hj
    refine lt_of_mul_lt_mul_right (a := a (j + 1 + 1) - a (j + 1)) ?_ hD.le
    have h₁ := mul_lt_mul_of_pos_left (hlt hkl) (pow_pos hβ₀ j)
    have h₂ : 0 < β ^ (j + 1) * β * (a (j + 1) - a k) := by positivity
    linear_combination h₁ + h₂ + (a (j + 1) - a k) * hc
  · simpa using heq (by ring)
  · obtain rfl | hkl := (show l + 1 = k ∨ l + 1 < k by omega)
    · simpa using heq (by linear_combination -hc)
    · refine hne (lt_of_le_of_lt ?_ (pow_pos hβ₀ k)) (by omega)
      refine nonpos_of_mul_nonpos_left (b := a (l + 1) - a l) ?_ hD
      have h₁ := mul_le_mul_of_nonneg_left (hgt hkl).le hβl.le
      linear_combination h₁ - (a k - a l) * hc

variable {F : Finset ι} {u : ℕ → ι → 𝕜} {L : ℕ}

/-- Heights with a prescribed supporting affine function for every `p ∈ F` and every pair of
consecutive simplices: `Φ` has the value `h k` on the facets of the `k`-th simplex, and `g p l` is
at most this value on the whole `k`-th simplex, with equality exactly on the facet at `p` for `k =
l` and `k = l + 1`. -/
private theorem exists_heights_and_supporting [Finite ι] (hF : F.Nonempty) (hL : 0 < L)
    (hmono : ∀ p ∈ F, StrictMono (u · p)) :
    ∃ (h : ℕ → 𝕜) (Φ : (ι → 𝕜) → 𝕜) (g : ι → ℕ → (ι → 𝕜) →ᵃ[𝕜] 𝕜),
      (∀ p ∈ F, ∀ k ≤ L, ∀ x ∈ dilateFacet u p k, Φ x = h k) ∧
      ∀ p ∈ F, ∀ l < L, ∀ k ≤ L, ∀ x, u k ≤ x →
        g p l x ≤ h k ∧ (g p l x = h k ↔ x p = u k p ∧ (k = l ∨ k = l + 1)) := by
  -- Choose `β` small for all pairs of indices and all `p ∈ F` at once.
  obtain ⟨δ₁, hδ₁, hβ₁⟩ := exists_pos_forall_mul_lt
    (fun i : F × Fin (L + 1) × Fin L => u (i.2.2 + 1) i.1 - u i.2.1 i.1)
    (d := fun i => u (i.2.2 + 1) i.1 - u i.2.2 i.1)
    fun i => sub_pos.2 (hmono i.1 i.1.property (Nat.lt_succ_self _))
  obtain ⟨δ₂, hδ₂, hβ₂⟩ := exists_pos_forall_mul_lt
    (fun i : {i : F × Fin (L + 1) × Fin L // i.2.2.val + 1 < i.2.1} =>
      u i.val.2.1 i.val.1 - u i.val.2.2 i.val.1)
    (d := fun i => u i.val.2.1 i.val.1 - u (i.val.2.2 + 1) i.val.1)
    fun i => sub_pos.2 (hmono i.val.1 i.val.1.property i.property)
  obtain ⟨β, hβ₀, hβ⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂) zero_lt_one)
  obtain ⟨⟨hβδ₁, hβδ₂⟩, hβ1⟩ := (lt_min_iff.1 hβ).imp_left lt_min_iff.1
  let c (p : ι) (l : ℕ) : 𝕜 := β ^ l * (1 - β) / (u (l + 1) p - u l p)
  let g (p : ι) (l : ℕ) : (ι → 𝕜) →ᵃ[𝕜] 𝕜 :=
    AffineMap.const 𝕜 _ (β ^ l + c p l * u l p) - c p l • (LinearMap.proj p).toAffineMap
  have hg (p : ι) (l : ℕ) (x : ι → 𝕜) : g p l x = β ^ l - c p l * (x p - u l p) := by
    simp only [g, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply, smul_eq_mul]
    ring
  have key : ∀ p ∈ F, ∀ l < L, ∀ k ≤ L, ∀ x, u k ≤ x →
      g p l x ≤ β ^ k ∧ (g p l x = β ^ k ↔ x p = u k p ∧ (k = l ∨ k = l + 1)) := by
    intro p hp l hl k hk x hx
    rw [hg]
    refine secant_le_pow (hmono p hp) hβ₀ hβ1
      (fun _ => hβ₁ β hβ₀ hβδ₁ (⟨p, hp⟩, ⟨k, by omega⟩, ⟨l, hl⟩))
      (fun h => hβ₂ β hβ₀ hβδ₂ ⟨(⟨p, hp⟩, ⟨k, by omega⟩, ⟨l, hl⟩), h⟩) ?_ (hx p)
    exact div_mul_cancel₀ _ (sub_pos.2 (hmono p hp l.lt_succ_self)).ne'
  have hne : (F ×ˢ range L).Nonempty := hF.product (nonempty_range_iff.2 hL.ne')
  refine ⟨fun k => β ^ k, fun x => (F ×ˢ range L).sup' hne fun i => g i.1 i.2 x, g,
    fun p hp k hk x hx => le_antisymm (sup'_le _ _ fun i hi => ?_) ?_, key⟩
  · obtain ⟨hi, hi'⟩ := mem_product.1 hi
    exact (key i.1 hi i.2 (mem_range.1 hi') k hk x hx.1).1
  · -- The value is attained by `g p k`, or by `g p (k - 1)` for the last simplex.
    obtain ⟨l, hl, hkl⟩ : ∃ l < L, k = l ∨ k = l + 1 := by
      obtain hk | rfl := hk.lt_or_eq
      exacts [⟨k, hk, .inl rfl⟩, ⟨k - 1, by omega, .inr (by omega)⟩]
    exact ((key p hp l hl k hk x hx.1).2.2 ⟨hx.2, hkl⟩).ge.trans
      (le_sup' (fun i : ι × ℕ => g i.1 i.2 x) (mk_mem_product hp (mem_range.2 hl)))

omit [IsStrictOrderedRing 𝕜] in
private theorem monotone_of_forall_strictMono (hmono : ∀ p ∈ F, StrictMono (u · p))
    (hoff : ∀ k, ∀ i ∉ F, u k i = 0) : Monotone u := fun k k' h i => by
  by_cases hi : i ∈ F
  exacts [(hmono i hi).monotone h, by simp [hoff _ i hi]]

/-- A point `x` that lies in the `l`-th simplex but not in the next one lies on a simplex between
them: `x` is the sum of a convex combination of `u l` and `u (l + 1)` and a nonnegative vector that
vanishes at some `p ∈ F`. -/
private theorem exists_combination_le (hmono : ∀ p ∈ F, StrictMono (u · p))
    (hoff : ∀ k, ∀ i ∉ F, u k i = 0) {x : ι → 𝕜} (hx : 0 ≤ x) {l : ℕ} (hl : u l ≤ x)
    (hl' : ¬ u (l + 1) ≤ x) :
    ∃ p ∈ F, ∃ r : 𝕜, 0 ≤ r ∧ r < 1 ∧ (1 - r) • u l + r • u (l + 1) ≤ x ∧
      x p = (1 - r) * u l p + r * u (l + 1) p := by
  have hD (q : ι) (hq : q ∈ F) : 0 < u (l + 1) q - u l q := sub_pos.2 (hmono q hq l.lt_succ_self)
  obtain ⟨i, hi⟩ : ∃ i, x i < u (l + 1) i := by simpa [Pi.le_def] using hl'
  have hiF : i ∈ F := by_contra fun h => (hi.trans_eq (hoff _ i h)).not_ge (hx i)
  obtain ⟨p, hp, hmin⟩ := F.exists_min_image
    (fun q => (x q - u l q) / (u (l + 1) q - u l q)) ⟨i, hiF⟩
  refine ⟨p, hp, _, div_nonneg (sub_nonneg.2 (hl p)) (hD p hp).le,
    (hmin i hiF).trans_lt ((div_lt_one (hD i hiF)).2 (by linarith)), fun q => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ F
    · have := (le_div_iff₀ (hD q hq)).1 (hmin q hq)
      linarith
    · simpa [hoff _ q hq] using hx q
  · have := div_mul_cancel₀ (x p - u l p) (hD p hp).ne'
    linarith

variable [Fintype ι] [DecidableEq ι]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Distribute a vector `w` over the segments between the points `b + N e_q` and `b' + N' e_q` with
the same `q`. -/
private theorem sum_div_smul_segment_corners {b b' w : ι → 𝕜} {N N' r : 𝕜}
    (hw : ∑ q, w q = (1 - r) * N + r * N') (hw₀ : ∑ q, w q ≠ 0) :
    ∑ q, (w q / ∑ q, w q) • ((1 - r) • (b + Pi.single q N) + r • (b' + Pi.single q N')) =
      ((1 - r) • b + r • b') + w := by
  have hcorner (q : ι) : (1 - r) • (b + Pi.single q N) + r • (b' + Pi.single q N') =
      ((1 - r) • b + r • b') + Pi.single q (∑ q, w q) := by
    rw [hw, Pi.single_add, ← smul_eq_mul, ← smul_eq_mul, Pi.single_smul, Pi.single_smul]
    module
  simp only [hcorner]
  generalize (1 - r) • b + r • b' = d
  simp only [smul_add, sum_add_distrib, ← sum_smul, ← sum_div, div_self hw₀, one_smul,
    ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ hw₀, univ_sum_single]

/-- **The Cayley polytopes between nested simplices cover.** Let `F` have at least two elements and
let `L > 0`. Let `u 0 = 0` and let the points `u k` increase strictly at the coordinates in `F` and
vanish at the others. Every point `x ≥ 0` with the coordinate sum of `u L` lies, for some `p ∈ F`
and `l < L`, in the convex hull of the corners `u k + (∑ i, u L i - ∑ i, u k i) e_q` with `q ≠ p` of
the simplices with `k = l` and `k = l + 1`. Only corners with `x q ≠ 0` are needed. -/
theorem exists_mem_convexHull_corners (hF : F.Nontrivial) (hL : 0 < L)
    (hmono : ∀ p ∈ F, StrictMono (u · p)) (h0 : u 0 = 0) (hoff : ∀ k, ∀ i ∉ F, u k i = 0)
    {x : ι → 𝕜} (hx : 0 ≤ x) (hsum : ∑ i, x i = ∑ i, u L i) :
    ∃ p ∈ F, ∃ l < L, x ∈ convexHull 𝕜 {y | ∃ k, (k = l ∨ k = l + 1) ∧ ∃ q, q ≠ p ∧ x q ≠ 0 ∧
      y = u k + Pi.single q (∑ i, u L i - ∑ i, u k i)} := by
  have hle := monotone_of_forall_strictMono hmono hoff
  by_cases hxL : u L ≤ x
  · -- Then `x` is the last point.
    obtain rfl : u L = x := funext fun i =>
      (sum_eq_sum_iff_of_le fun i _ => hxL i).1 hsum.symm i (mem_univ i)
    obtain ⟨p, hp, q, hq, hpq⟩ := hF
    refine ⟨p, hp, L - 1, by omega, subset_convexHull 𝕜 _
      ⟨L, .inr (by omega), q, hpq.symm, ?_, by simp⟩⟩
    simpa [h0] using (hmono q hq hL).ne'
  -- Otherwise `x` lies between two consecutive simplices.
  obtain ⟨l, hl, hl'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ¬ u k ≤ x)
    (not_not.2 (h0.trans_le hx)) ⟨L, hxL⟩
  replace hl := not_not.1 hl
  have hlL : l < L := not_le.1 fun h => hxL ((hle h).trans hl)
  obtain ⟨p, hp, r, hr0, hr1, hrx, hxp⟩ := exists_combination_le hmono hoff hx hl hl'
  refine ⟨p, hp, l, hlL, ?_⟩
  set w : ι → 𝕜 := x - ((1 - r) • u l + r • u (l + 1)) with hw
  have hw0 : 0 ≤ w := fun q => sub_nonneg.2 (hrx q)
  have hW : ∑ q, w q = (1 - r) * (∑ i, u L i - ∑ i, u l i) +
      r * (∑ i, u L i - ∑ i, u (l + 1) i) := by
    simp only [hw, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, hsum]
    ring
  have hWpos : 0 < ∑ q, w q := by
    have h₁ : ∑ i, u l i < ∑ i, u L i :=
      sum_lt_sum (fun i _ => hle hlL.le i) ⟨p, mem_univ p, hmono p hp hlL⟩
    have h₂ : ∑ i, u (l + 1) i ≤ ∑ i, u L i := sum_le_sum fun i _ => hle hlL i
    rw [hW]
    have := mul_pos (sub_pos.2 hr1) (sub_pos.2 h₁)
    have := mul_nonneg hr0 (sub_nonneg.2 h₂)
    linarith
  refine Set.mem_of_eq_of_mem (add_eq_of_eq_sub' hw).symm ?_
  rw [← sum_div_smul_segment_corners hW hWpos.ne']
  refine (convex_convexHull 𝕜 _).sum_mem_of_ne_zero (fun q _ => div_nonneg (hw0 q) hWpos.le)
    (by rw [← sum_div, div_self hWpos.ne']) fun q _ hq => ?_
  have hwq : w q ≠ 0 := fun h => hq (by rw [h, zero_div])
  have hqp : q ≠ p := by
    rintro rfl
    exact hwq (by simp [hw, hxp])
  have hnonneg (k : ℕ) : 0 ≤ u k q := by simpa [h0] using hle k.zero_le q
  have hxq : x q ≠ 0 := fun h => hwq <| le_antisymm (by
    rw [hw, Pi.sub_apply, h, zero_sub]
    exact neg_nonpos.2 (add_nonneg (mul_nonneg (sub_nonneg.2 hr1.le) (hnonneg l))
      (mul_nonneg hr0 (hnonneg (l + 1))))) (hw0 q)
  refine convex_iff_add_mem.1 (convex_convexHull 𝕜 _) (subset_convexHull 𝕜 _ ?_)
    (subset_convexHull 𝕜 _ ?_) (sub_nonneg.2 hr1.le) hr0 (sub_add_cancel 1 r)
  exacts [⟨l, .inl rfl, q, hqp, hxq, rfl⟩, ⟨l + 1, .inr rfl, q, hqp, hxq, rfl⟩]

/-- The Cayley polytopes cover the convex hull of a set `A` that contains the corners. -/
private theorem convexHull_subset_iUnion (hF : F.Nontrivial) (hL : 0 < L)
    (hmono : ∀ p ∈ F, StrictMono (u · p)) (h0 : u 0 = 0) (hoff : ∀ k, ∀ i ∉ F, u k i = 0)
    {s : Finset ι} {A : Set (ι → 𝕜)}
    (hA : ∀ x ∈ A, 0 ≤ x ∧ (∀ i ∉ s, x i = 0) ∧ ∑ i, x i = ∑ i, u L i)
    (hcorner : ∀ k ≤ L, ∀ q ∈ s, u k + Pi.single q (∑ i, u L i - ∑ i, u k i) ∈ A) {x : ι → 𝕜}
    (hx : x ∈ convexHull 𝕜 A) : ∃ p ∈ F, ∃ l < L,
      x ∈ convexHull 𝕜 {y | y ∈ A ∧ (y ∈ dilateFacet u p l ∨ y ∈ dilateFacet u p (l + 1))} := by
  have hconv : Convex 𝕜 {x : ι → 𝕜 | 0 ≤ x ∧ (∀ i ∉ s, x i = 0) ∧ ∑ i, x i = ∑ i, u L i} := by
    rintro x ⟨hx, hxs, hxc⟩ y ⟨hy, hys, hyc⟩ a b ha hb hab
    refine ⟨add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy),
      fun i hi => by simp [hxs i hi, hys i hi], ?_⟩
    simp [sum_add_distrib, ← mul_sum, hxc, hyc, ← add_mul, hab]
  obtain ⟨hx0, hxs, hxc⟩ := hconv.convexHull_subset_iff.2 (fun x hx => hA x hx) hx
  obtain ⟨p, hp, l, hl, hxl⟩ := exists_mem_convexHull_corners hF hL hmono h0 hoff hx0 hxc
  refine ⟨p, hp, l, hl, convexHull_mono ?_ hxl⟩
  rintro _ ⟨k, hk, q, hqp, hxq, rfl⟩
  have hkL : k ≤ L := by omega
  have hmem : u k + Pi.single q (∑ i, u L i - ∑ i, u k i) ∈ dilateFacet u p k :=
    ⟨le_add_of_nonneg_right (Pi.single_nonneg.2 (sub_nonneg.2
      (sum_le_sum fun i _ => monotone_of_forall_strictMono hmono hoff hkL i))),
      by simp [hqp.symm]⟩
  refine ⟨hcorner k hkL q (by_contra fun h => hxq (hxs q h)), ?_⟩
  obtain rfl | rfl := hk
  exacts [.inl hmem, .inr hmem]

/-- **Heights that subdivide a simplex along nested dilates.** Let `F` have at least two elements
and let `L > 0`. Let `u 0 = 0` and let the points `u k` increase strictly at the coordinates in `F`
and vanish at the others. There are heights `Φ`, constant on the facets `x p = u k p`, `p ∈ F`, of
the simplex `{x | u k ≤ x, ∑ i, x i = ∑ i, u L i}` for every `k ≤ L`, with the following property.
Let `A` be a finite set of points on these facets, with support in `s`. If `F ⊆ s`, suppose that `A`
contains the corners `u k + (∑ i, u L i - ∑ i, u k i) e_q` with `q ∈ s`. Then every nonempty lower
face of `A`, for all heights close enough to `Φ`, lies on the facets at one `p ∈ F` of two
consecutive simplices.

The heights `Φ` do not depend on `s`, so they subdivide all faces of the simplex in a compatible
way. A face `s` that does not contain `F` lies in the facet of the first simplex at every `p ∈ F`
outside `s`, so no corners are needed there. -/
theorem exists_heights_forall_isLowerFace_subset_dilateFacet (hF : F.Nontrivial) (hL : 0 < L)
    (hmono : ∀ p ∈ F, StrictMono (u · p)) (h0 : u 0 = 0) (hoff : ∀ k, ∀ i ∉ F, u k i = 0) :
    ∃ (h : ℕ → 𝕜) (Φ : (ι → 𝕜) → 𝕜), (∀ p ∈ F, ∀ k ≤ L, ∀ x ∈ dilateFacet u p k, Φ x = h k) ∧
      ∀ (s : Finset ι) (A : Set (ι → 𝕜)), A.Finite →
        (∀ x ∈ A, (∀ i ∉ s, x i = 0) ∧ ∑ i, x i = ∑ i, u L i ∧
          ∃ p ∈ F, ∃ k ≤ L, x ∈ dilateFacet u p k) →
        (F ⊆ s → ∀ k ≤ L, ∀ q ∈ s, u k + Pi.single q (∑ i, u L i - ∑ i, u k i) ∈ A) →
        ∃ δ > 0, ∀ ω : (ι → 𝕜) → 𝕜, (∀ x ∈ A, |ω x - Φ x| < δ) →
          ∀ S : Finset (ι → 𝕜), S.Nonempty → A.IsLowerFace ω S →
            ∃ p ∈ F, ∃ l < L, ∀ x ∈ S, x ∈ dilateFacet u p l ∨ x ∈ dilateFacet u p (l + 1) := by
  classical
  obtain ⟨h, Φ, g, hΦ, hg⟩ := exists_heights_and_supporting hF.nonempty hL hmono
  refine ⟨h, Φ, hΦ, fun s A hA hAx hcorner => ?_⟩
  have hA0 (x : ι → 𝕜) (hx : x ∈ A) : 0 ≤ x := by
    obtain ⟨-, -, p, -, k, -, hxk⟩ := hAx x hx
    exact (h0.ge.trans (monotone_of_forall_strictMono hmono hoff k.zero_le)).trans hxk.1
  by_cases hFs : F ⊆ s
  swap
  · -- All points lie on the facet of the first simplex at an element of `F` outside `s`.
    obtain ⟨p, hp, hps⟩ := not_subset.1 hFs
    exact ⟨1, one_pos, fun ω _ S _ hS => ⟨p, hp, 0, hL, fun x hx => .inl
      ⟨h0.trans_le (hA0 x (hS.subset hx)), by simp [h0, (hAx x (hS.subset hx)).1 p hps]⟩⟩⟩
  let cell (p : ι) (l : ℕ) : Finset (ι → 𝕜) :=
    hA.toFinset.filter fun x => x ∈ dilateFacet u p l ∨ x ∈ dilateFacet u p (l + 1)
  have hcell {p : ι} {l : ℕ} {x : ι → 𝕜} : x ∈ cell p l ↔
      x ∈ A ∧ (x ∈ dilateFacet u p l ∨ x ∈ dilateFacet u p (l + 1)) := by simp [cell]
  -- The cells are lower faces, with the supporting functions `g p l`.
  have hlower : ∀ t ∈ {t | ∃ p ∈ F, ∃ l < L, cell p l = t}, A.IsLowerFace Φ t := by
    rintro _ ⟨p, hp, l, hl, rfl⟩
    refine Set.isLowerFace_iff_le.2 ⟨fun x hx => (hcell.1 hx).1, g p l, fun x hx => ?_⟩
    obtain ⟨-, -, q, hq, k, hk, hxk⟩ := hAx x hx
    have hgk := hg p hp l hl k hk x hxk.1
    rw [hΦ q hq k hk x hxk, hcell, and_iff_right hx, hgk.2]
    refine ⟨hgk.1, ?_, fun hx' => ?_⟩
    · rintro ⟨hxp, rfl | rfl⟩
      exacts [.inl ⟨hxk.1, hxp⟩, .inr ⟨hxk.1, hxp⟩]
    · -- The value `h k` of `Φ` at `x` is attained by `g p l` at the facets of the cell.
      obtain ⟨j, hj, hjl, hxj⟩ : ∃ j ≤ L, (j = l ∨ j = l + 1) ∧ x ∈ dilateFacet u p j := by
        obtain hx' | hx' := hx'
        exacts [⟨l, hl.le, .inl rfl, hx'⟩, ⟨l + 1, hl, .inr rfl, hx'⟩]
      rw [← hgk.2, ← hΦ q hq k hk x hxk, hΦ p hp j hj x hxj, (hg p hp l hl j hj x hxj.1).2]
      exact ⟨hxj.2, hjl⟩
  -- The cells cover the convex hull of `A`, because they contain the corners.
  have hcover : convexHull 𝕜 A ⊆
      ⋃ t ∈ {t | ∃ p ∈ F, ∃ l < L, cell p l = t}, convexHull 𝕜 (t : Set (ι → 𝕜)) := by
    intro x hx
    obtain ⟨p, hp, l, hl, hxl⟩ := convexHull_subset_iUnion hF hL hmono h0 hoff
      (fun x hx => ⟨hA0 x hx, (hAx x hx).1, (hAx x hx).2.1⟩) (hcorner hFs) hx
    exact Set.mem_iUnion₂.2 ⟨_, ⟨p, hp, l, hl, rfl⟩, convexHull_mono (fun y hy => hcell.2 hy) hxl⟩
  obtain ⟨δ, hδ, hδω⟩ := hA.exists_pos_forall_isLowerFace_subset hlower hcover
  refine ⟨δ, hδ, fun ω hω S hS hSl => ?_⟩
  obtain ⟨_, ⟨p, hp, l, hl, rfl⟩, hSt⟩ := hδω ω hω S hS hSl
  exact ⟨p, hp, l, hl, fun x hx => (hcell.1 (hSt hx)).2⟩

end TauCeti
