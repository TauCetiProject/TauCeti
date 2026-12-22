/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LocalProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import TauCeti.Dynamics.Flow.Basic

/-!
# Shadowing for flows with hyperbolic local product structure

A pseudo-orbit of a flow `g` is a sequence of orbit segments `(x j, T j)`, starting at `x j` and of
length `T j`, such that the end `g (T j) (x j)` of each segment is close to the start `x (j + 1)` of
the next. A point `z` shadows it when there are start times `s j`, with `s 0 = 0`, such that the
orbit of `z` follows the `j`-th segment from time `s j` on. Consecutive start times differ by the
length `T j` only up to a small error, because a flow with hyperbolic local product structure glues
two orbits up to a small shift of time.

This file proves that a flow on a compact space with hyperbolic local product structure shadows
the pseudo-orbits whose segments are long enough: for every `β > 0` there are `α > 0` and `R > 0`
such that every pseudo-orbit with jumps smaller than `α` and segments of length at least `R` is
shadowed up to `β`, both in space and in the differences of the start times.

## Main results

* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_forall_dist_apply_le`: shadowing of
  finite pseudo-orbits.
* `TauCeti.HasFlowHyperbolicLocalProductStructure.exists_forall_int_dist_apply_le`: shadowing of
  bi-infinite pseudo-orbits.

## Proof

The segments are glued one after the other: `y (j + 1)` is the local product point of `x (j + 1)`
and of the end `g (T j - v j) (y j)` of the orbit glued so far, and `v (j + 1)` is its time shift.
The contraction along strong stable sets over the time `R` keeps that end close to `x (j + 1)`, so
the gluing can go on, and the contraction along strong unstable sets makes the corrections at the
later junctions, seen from a fixed time, a geometric series.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397: the gluing of orbit segments by brackets, for homeomorphisms.
* A. Katok and B. Hasselblatt, *Introduction to the modern theory of dynamical systems*,
  Cambridge University Press (1995), Section 18.1.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.HasFlowHyperbolicLocalProductStructure

open Flow

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}

/-- The chain of local product points along a finite pseudo-orbit `(x j, T j)`: points `y j` and
time shifts `v j ∈ [-δ, δ]`, starting at `x 0` and `0`, with `y j` in the local strong stable set
of `g (v j) (x j)` and `y (j + 1)` in the local strong unstable set of `g (T j - v j) (y j)`. The
hypothesis `hcon` is the contraction of the local strong stable sets over the time `R - δ`. -/
private theorem exists_gluing_chain {δ e R : ℝ} (hδ : 0 ≤ δ)
    (hprod : ∀ ⦃a b : X⦄, dist a b < e → ∃ v ∈ Icc (-δ) δ,
      (g.localStrongStableSet (g v a) δ ∩ g.localStrongUnstableSet b δ).Nonempty)
    (hcon : ∀ ⦃a b : X⦄, b ∈ g.localStrongStableSet a δ → ∀ t, R - δ ≤ t →
      dist (g t a) (g t b) ≤ e / 2)
    {x : ℕ → X} {T : ℕ → ℝ} {K : ℕ} (hT : ∀ j < K, R ≤ T j)
    (hx : ∀ j < K, dist (g (T j) (x j)) (x (j + 1)) < e / 2) :
    ∃ (v : ℕ → ℝ) (y : ℕ → X), v 0 = 0 ∧
      (∀ j ≤ K, v j ∈ Icc (-δ) δ ∧ y j ∈ g.localStrongStableSet (g (v j) (x j)) δ) ∧
      ∀ j < K, y (j + 1) ∈ g.localStrongUnstableSet (g (T j - v j) (y j)) δ := by
  -- a choice of a time shift and of a local product point for all `e`-close `a` and `b`
  have hbr (a b : X) : ∃ p : ℝ × X, dist a b < e → p.1 ∈ Icc (-δ) δ ∧
      p.2 ∈ g.localStrongStableSet (g p.1 a) δ ∩ g.localStrongUnstableSet b δ := by
    by_cases h : dist a b < e
    · obtain ⟨v, hv, w, hw⟩ := hprod h
      exact ⟨(v, w), fun _ ↦ ⟨hv, hw⟩⟩
    · exact ⟨(0, a), fun h' ↦ (h h').elim⟩
  choose br hbr using hbr
  obtain ⟨p, hp₀, hp⟩ : ∃ p : ℕ → ℝ × X, p 0 = (0, x 0) ∧
      ∀ j, p (j + 1) = br (x (j + 1)) (g (T j - (p j).1) (p j).2) :=
    ⟨fun j ↦ Nat.rec (0, x 0) (fun j q ↦ br (x (j + 1)) (g (T j - q.1) q.2)) j, rfl, fun _ ↦ rfl⟩
  -- the end of the orbit glued up to step `j` is `e`-close to `x (j + 1)`
  have hclose (j : ℕ) (hj : j < K) (h : (p j).1 ∈ Icc (-δ) δ ∧
      (p j).2 ∈ g.localStrongStableSet (g (p j).1 (x j)) δ) :
      dist (x (j + 1)) (g (T j - (p j).1) (p j).2) < e := by
    have h₁ := hcon h.2 (T j - (p j).1) (by linarith [hT j hj, h.1.2])
    rw [← g.map_add, sub_add_cancel] at h₁
    linarith [hx j hj, dist_triangle_left (x (j + 1)) (g (T j - (p j).1) (p j).2) (g (T j) (x j))]
  have hs (j : ℕ) (hj : j ≤ K) : (p j).1 ∈ Icc (-δ) δ ∧
      (p j).2 ∈ g.localStrongStableSet (g (p j).1 (x j)) δ := by
    induction j with
    | zero =>
      rw [hp₀, g.map_zero_apply]
      exact ⟨⟨neg_nonpos.2 hδ, hδ⟩, mem_localStrongStableSet_self hδ⟩
    | succ j ih =>
      have h := hbr _ _ (hclose j hj (ih (by omega)))
      rw [hp]
      exact ⟨h.1, h.2.1⟩
  refine ⟨fun j ↦ (p j).1, fun j ↦ (p j).2, by simp [hp₀], hs, fun j hj ↦ ?_⟩
  have h := hbr _ _ (hclose j hj (hs j hj.le))
  rw [← hp] at h
  exact h.2.2

/-- The corrections of a gluing chain sum up to at most `2 C`: if `y (n + 1)` is in the local
strong unstable set of `g (a n) (y n)`, which contracts to `C` in backward time and by a further
factor `1 / 2` over each of the times `a n`, then the orbit of `y K`, pulled back to the time when
the `j`-th segment starts, follows the orbit of `y j` for the time `a j`. -/
private theorem dist_apply_sub_sum_le {C δ L : ℝ}
    (hcon : ∀ ⦃a b : X⦄, b ∈ g.localStrongUnstableSet a δ → ∀ (i : ℕ) (t : ℝ), i * L ≤ t →
      dist (g (-t) a) (g (-t) b) ≤ C * (1 / 2) ^ i)
    {y : ℕ → X} {a : ℕ → ℝ} {K : ℕ} (ha : ∀ j ≤ K, L ≤ a j)
    (hy : ∀ j < K, y (j + 1) ∈ g.localStrongUnstableSet (g (a j) (y j)) δ) {j : ℕ} (hj : j ≤ K)
    {r : ℝ} (hr : r ≤ a j) (hC : 0 ≤ C) :
    dist (g r (y j)) (g (∑ i ∈ Finset.range j, a i + r - ∑ i ∈ Finset.range K, a i) (y K)) ≤
      2 * C := by
  set S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, a i
  -- the points `y (j + i)` pulled back to the time `S j + r`
  let q (i : ℕ) : X := g (S j + r - S (j + i)) (y (j + i))
  have hS (i : ℕ) (hi : j + i ≤ K) : i * L + S j + a j ≤ S (j + i) + a (j + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := ha (j + (i + 1)) hi
      have h₃ : S (j + (i + 1)) = S (j + i) + a (j + i) := Finset.sum_range_succ _ _
      push_cast
      linarith
  have hstep (i : ℕ) (hi : i < K - j) : dist (q i) (q (i + 1)) ≤ C * (1 / 2) ^ i := by
    have h₃ : S (j + (i + 1)) = S (j + i) + a (j + i) := Finset.sum_range_succ _ _
    have h := hcon (hy (j + i) (by omega)) i (S (j + (i + 1)) - S j - r)
      (by linarith [hS i (by omega)])
    rw [← g.map_add, show -(S (j + (i + 1)) - S j - r) + a (j + i) = S j + r - S (j + i) by
      rw [h₃]; ring, show -(S (j + (i + 1)) - S j - r) = S j + r - S (j + (i + 1)) by ring] at h
    exact h
  have hsum := dist_le_range_sum_of_dist_le (f := q) (K - j) fun {i} hi ↦ hstep i hi
  have hq₀ : q 0 = g r (y j) := by simp [q]
  have hqK : q (K - j) = g (S j + r - S K) (y K) := by simp only [q, Nat.add_sub_cancel' hj]
  rw [hq₀, hqK, ← Finset.mul_sum] at hsum
  exact hsum.trans (by nlinarith [sum_geometric_two_le (K - j)])

/-- On a compact space the flow moves no point far in a short time. -/
private theorem exists_forall_abs_le_dist_apply_le [CompactSpace X] (g : Flow ℝ X) {η : ℝ}
    (hη : 0 < η) : ∃ τ > (0 : ℝ), ∀ u : ℝ, |u| ≤ τ → ∀ a, dist (g u a) a ≤ η := by
  obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendstoUniformly_iff.1 (g.tendstoUniformly_nhds 0) η hη)
  refine ⟨τ / 2, half_pos hτ, fun u hu a ↦ ?_⟩
  have := hball (y := u) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith) a
  rw [g.map_zero_apply, dist_comm] at this
  exact this.le

/-- The constants of the shadowing lemma: a small scale `δ`, a closeness `e` at which points are
glued at scale `δ`, and a time `L` over which both contractions gain what the gluing needs. -/
private theorem exists_gluing_constants [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) {β : ℝ} (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ e > (0 : ℝ), ∃ L ≥ (0 : ℝ),
      δ ≤ β ∧ 2 * C + δ + 2 * (β / 4) ≤ β ∧
      (∀ u : ℝ, |u| ≤ δ → ∀ a, dist (g u a) a ≤ β / 4) ∧
      (∀ ⦃a b : X⦄, dist a b < e → ∃ v ∈ Icc (-δ) δ,
        (g.localStrongStableSet (g v a) δ ∩ g.localStrongUnstableSet b δ).Nonempty) ∧
      (∀ ⦃a b : X⦄, b ∈ g.localStrongStableSet a δ → ∀ t, L ≤ t →
        dist (g t a) (g t b) ≤ e / 2) ∧
      ∀ ⦃a b : X⦄, b ∈ g.localStrongUnstableSet a δ → ∀ (i : ℕ) (t : ℝ), i * L ≤ t →
        dist (g (-t) a) (g (-t) b) ≤ C * (1 / 2) ^ i := by
  obtain ⟨δ₀, hδ₀, hglue⟩ := h.gluing
  obtain ⟨δs, hδs, κ, hκ, c, hc, hs, hu⟩ := h.contraction
  obtain ⟨τ, hτ, hdisp⟩ := exists_forall_abs_le_dist_apply_le g (η := β / 4) (by positivity)
  obtain ⟨δ, hδ, hδle⟩ := exists_between
    (show 0 < min (min δ₀ δs) (min τ (β / (8 * c))) by positivity)
  simp only [lt_min_iff] at hδle
  obtain ⟨⟨hδδ₀, hδδs⟩, hδτ, hδβ⟩ := hδle
  have hcδ₀ : 0 < c * δ := mul_pos (one_pos.trans_le hc) hδ
  have hcδ : c * δ ≤ β / 8 := by
    calc c * δ ≤ c * (β / (8 * c)) := by gcongr
      _ = β / 8 := by field_simp
  have hδc : δ ≤ c * δ := le_mul_of_one_le_left hδ.le hc
  obtain ⟨e, he, hprod⟩ := hglue δ ⟨hδ, hδδ₀.le⟩
  -- a time `L` after which the contraction factor is small
  obtain ⟨L, hL₀, hL⟩ : ∃ L ≥ (0 : ℝ), Real.exp (-(κ * L)) ≤ min (1 / 2) (e / 2 / (c * δ)) := by
    have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).eventually (ge_mem_nhds
        (show 0 < min (1 / 2) (e / 2 / (c * δ)) by positivity))
    obtain ⟨L, hL, hL₀⟩ := (hlim.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨L, hL₀, hL⟩
  rw [le_min_iff] at hL
  have hexp {t s : ℝ} (hst : s ≤ t) : Real.exp (-(κ * t)) ≤ Real.exp (-(κ * s)) := by gcongr
  refine ⟨δ, hδ, c * δ, by positivity, e, he, L, hL₀, by linarith, by linarith,
    fun u hu ↦ hdisp u (hu.trans hδτ.le), fun a b hab ↦ (hprod hab).exists,
    fun a b hb t ht ↦ ?_, fun a b hb i t ht ↦ ?_⟩
  · have hab : dist a b ≤ δ := by
      simpa only [g.map_zero_apply] using (mem_localStrongStableSet_iff.1 hb).1 0 le_rfl
    calc dist (g t a) (g t b) ≤ c * Real.exp (-(κ * t)) * dist a b :=
          hs (localStrongStableSet_mono hδδs.le hb) t (hL₀.trans ht)
      _ ≤ c * (e / 2 / (c * δ)) * δ := by
          gcongr
          exact (hexp ht).trans hL.2
      _ = e / 2 := by field_simp
  · have hab : dist a b ≤ δ := by
      simpa only [neg_zero, g.map_zero_apply] using
        (mem_localStrongUnstableSet_iff.1 hb).1 0 le_rfl
    have hpow : Real.exp (-(κ * t)) ≤ (1 / 2) ^ i := by
      calc Real.exp (-(κ * t)) ≤ Real.exp (-(κ * (i * L))) := hexp ht
        _ = Real.exp (-(κ * L)) ^ i := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ (1 / 2) ^ i := by gcongr; exact hL.1
    calc dist (g (-t) a) (g (-t) b) ≤ c * Real.exp (-(κ * t)) * dist a b :=
          hu (localStrongUnstableSet_mono hδδs.le hb) t ((by positivity : (0 : ℝ) ≤ i * L).trans ht)
      _ ≤ c * (1 / 2) ^ i * δ := by gcongr
      _ = c * δ * (1 / 2) ^ i := by ring

/-- **Shadowing lemma** for finite pseudo-orbits of a flow. Let `g` be a flow on a compact space
with hyperbolic local product structure. For every `β > 0` there are `α > 0` and `R > 0` such that
for orbit segments `(x 0, T 0), …, (x K, T K)` of lengths at least `R`, each ending `α`-close to
the start of the next, there are a point `z` and start times `s j` with `s 0 = 0` such that
`s (j + 1)` is `β`-close to `s j + T j` and the orbit of `z` from time `s j` on follows the `j`-th
segment up to `β`. -/
theorem exists_forall_dist_apply_le [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) {β : ℝ} (hβ : 0 < β) :
    ∃ α > (0 : ℝ), ∃ R > (0 : ℝ), ∀ (x : ℕ → X) (T : ℕ → ℝ) (K : ℕ), (∀ j ≤ K, R ≤ T j) →
      (∀ j < K, dist (g (T j) (x j)) (x (j + 1)) < α) →
        ∃ (z : X) (s : ℕ → ℝ), s 0 = 0 ∧ (∀ j < K, |s (j + 1) - (s j + T j)| ≤ β) ∧
          ∀ j ≤ K, ∀ t ∈ Icc 0 (T j), dist (g (s j + t) z) (g t (x j)) ≤ β := by
  obtain ⟨δ, hδ, C, hC, e, he, L, hL, hδβ, hCβ, hdisp, hprod, hs, hu⟩ :=
    h.exists_gluing_constants hβ
  refine ⟨e / 2, half_pos he, L + δ, by positivity, fun x T K hT hx ↦ ?_⟩
  obtain ⟨v, y, hv₀, hvy, hy⟩ := exists_gluing_chain (R := L + δ) hδ.le hprod
    (fun a b hb t ht ↦ hs hb t (by linarith)) (fun j hj ↦ hT j hj.le) hx
  -- the orbit of `y j` follows the `j`-th segment for the time `T j - v j`
  set a : ℕ → ℝ := fun j ↦ T j - v j
  have ha (j : ℕ) (hj : j ≤ K) : L ≤ a j := by linarith [hT j hj, (hvy j hj).1.2]
  set S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, a i
  have hfollow (j : ℕ) (hj : j ≤ K) (r : ℝ) (hr₀ : 0 ≤ r) (hr : r ≤ a j) :
      dist (g (S j + r) (g (-S K) (y K))) (g (r + v j) (x j)) ≤ 2 * C + δ := by
    have h₁ := dist_apply_sub_sum_le hu ha hy hj hr hC
    have h₂ := (mem_localStrongStableSet_iff.1 (hvy j hj).2).1 r hr₀
    rw [← g.map_add] at h₂ ⊢
    rw [← sub_eq_add_neg]
    linarith [dist_triangle_left (g (S j + r - S K) (y K)) (g (r + v j) (x j)) (g r (y j)),
      dist_comm (g (r + v j) (x j)) (g r (y j))]
  refine ⟨g (-S K) (y K), fun j ↦ S j - v j, by simp [S, hv₀], fun j hj ↦ ?_,
    fun j hj t ⟨ht₀, ht⟩ ↦ ?_⟩
  · have hS : S (j + 1) = S j + a j := Finset.sum_range_succ _ _
    rw [show S (j + 1) - v (j + 1) - (S j - v j + T j) = -v (j + 1) by rw [hS]; ring, abs_neg]
    exact (abs_le.2 (hvy (j + 1) hj).1).trans hδβ
  · rcases le_total (v j) t with hvt | hvt
    · have := hfollow j hj (t - v j) (sub_nonneg.2 hvt) (sub_le_sub_right ht _)
      rw [sub_add_cancel] at this
      rw [show S j - v j + t = S j + (t - v j) by ring]
      linarith
    · -- the first moments of the segment, if the time shift is positive
      have hsmall : |t - v j| ≤ δ :=
        abs_le.2 ⟨by linarith [(hvy j hj).1.2], by linarith [(hvy j hj).1.1]⟩
      have h₀ := hfollow j hj 0 le_rfl (hL.trans (ha j hj))
      rw [add_zero, zero_add] at h₀
      rw [show S j - v j + t = (t - v j) + S j by ring, g.map_add,
        show g t (x j) = g (t - v j) (g (v j) (x j)) by rw [← g.map_add, sub_add_cancel]]
      linarith [dist_triangle4 (g (t - v j) (g (S j) (g (-S K) (y K)))) (g (S j) (g (-S K) (y K)))
        (g (v j) (x j)) (g (t - v j) (g (v j) (x j))), hdisp _ hsmall (g (S j) (g (-S K) (y K))),
        hdisp _ hsmall (g (v j) (x j)),
        dist_comm (g (v j) (x j)) (g (t - v j) (g (v j) (x j)))]

/-- Start times that follow the lengths `T j` up to an error `β` for `-n ≤ j < n` are bounded for
each `j`, independently of `n`. -/
private theorem exists_abs_le_of_abs_sub_add_le (T : ℤ → ℝ) (β : ℝ) (j : ℤ) :
    ∃ B : ℝ, ∀ s : ℤ → ℝ, s 0 = 0 →
      (∀ i : ℤ, |i| ≤ |j| → |i + 1| ≤ |j| → |s (i + 1) - (s i + T i)| ≤ β) → |s j| ≤ B := by
  induction j using Int.induction_on with
  | zero => exact ⟨0, fun s hs _ ↦ by simp [hs]⟩
  | succ j ih =>
    obtain ⟨B, hB⟩ := ih
    have hj : |(j : ℤ)| ≤ |(j : ℤ) + 1| := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      omega
    refine ⟨B + |T j| + β, fun s hs₀ hs ↦ ?_⟩
    have h₁ := hB s hs₀ fun i hi hi' ↦ hs i (hi.trans hj) (hi'.trans hj)
    have h₂ := hs j hj le_rfl
    calc |s (j + 1)| = |s j + T j + (s (j + 1) - (s j + T j))| := by congr 1; ring
      _ ≤ |s j| + |T j| + |s (j + 1) - (s j + T j)| := abs_add_three _ _ _
      _ ≤ B + |T j| + β := by gcongr
  | pred j ih =>
    obtain ⟨B, hB⟩ := ih
    have hj : |-(j : ℤ)| ≤ |-(j : ℤ) - 1| := by
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
      omega
    refine ⟨B + |T (-j - 1)| + β, fun s hs₀ hs ↦ ?_⟩
    have h₁ := hB s hs₀ fun i hi hi' ↦ hs i (hi.trans hj) (hi'.trans hj)
    have h₂ := hs (-j - 1) le_rfl (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at h₂
    calc |s (-j - 1)| = |s (-j) + -T (-j - 1) + -(s (-j) - (s (-j - 1) + T (-j - 1)))| := by
          congr 1; ring
      _ ≤ |s (-j)| + |-T (-j - 1)| + |-(s (-j) - (s (-j - 1) + T (-j - 1)))| :=
          abs_add_three _ _ _
      _ ≤ B + |T (-j - 1)| + β := by rw [abs_neg, abs_neg]; gcongr

/-- A point shadowing the segments `(x (l - n), T (l - n))` for `0 ≤ l ≤ 2 n` gives, moved to the
start of the segment with `l = n`, a point shadowing the segments `(x j, T j)` for `|j| ≤ n`. -/
private theorem exists_shadow_of_shift {β : ℝ} {x : ℤ → X} {T : ℤ → ℝ} {n : ℕ}
    (h : ∃ (z : X) (s : ℕ → ℝ), (∀ l < 2 * n, |s (l + 1) - (s l + T (l - n))| ≤ β) ∧
      ∀ l ≤ 2 * n, ∀ t ∈ Icc 0 (T (l - n)), dist (g (s l + t) z) (g t (x (l - n))) ≤ β) :
    ∃ (z : X) (s : ℤ → ℝ), s 0 = 0 ∧
      (∀ j : ℤ, |j| ≤ n → |j + 1| ≤ n → |s (j + 1) - (s j + T j)| ≤ β) ∧
      ∀ j : ℤ, |j| ≤ n → ∀ t ∈ Icc 0 (T j), dist (g (s j + t) z) (g t (x j)) ≤ β := by
  obtain ⟨z, s, hstep, hclose⟩ := h
  refine ⟨g (s n) z, fun j ↦ s (j + n).toNat - s n, by simp, fun j hj hj' ↦ ?_,
    fun j hj t ht ↦ ?_⟩
  all_goals
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = j + n :=
      ⟨(j + n).toNat, Int.toNat_of_nonneg (by linarith [(abs_le.1 hj).1])⟩
    have hlj : (l : ℤ) - n = j := by omega
  · beta_reduce
    have hl' : (j + 1 + n).toNat = l + 1 := by omega
    have := hstep l (by have := (abs_le.1 hj').2; omega)
    rw [hlj] at this
    rw [hl', ← hl, Int.toNat_natCast]
    convert this using 2
    ring
  · beta_reduce
    have := hclose l (by have := (abs_le.1 hj).2; omega) t (by rwa [hlj])
    rw [hlj] at this
    rwa [← hl, Int.toNat_natCast, ← g.map_add,
      show s l - s n + t + s n = s l + t by ring]

/-- **Shadowing lemma** for bi-infinite pseudo-orbits of a flow. Let `g` be a flow on a compact
space with hyperbolic local product structure. For every `β > 0` there are `α > 0` and `R > 0` such
that for orbit segments `(x j, T j)`, `j : ℤ`, of lengths at least `R`, each ending `α`-close to
the start of the next, there are a point `z` and start times `s j` with `s 0 = 0` such that
`s (j + 1)` is `β`-close to `s j + T j` and the orbit of `z` from time `s j` on follows the `j`-th
segment up to `β`. -/
theorem exists_forall_int_dist_apply_le [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) {β : ℝ} (hβ : 0 < β) :
    ∃ α > (0 : ℝ), ∃ R > (0 : ℝ), ∀ (x : ℤ → X) (T : ℤ → ℝ), (∀ j, R ≤ T j) →
      (∀ j, dist (g (T j) (x j)) (x (j + 1)) < α) →
        ∃ (z : X) (s : ℤ → ℝ), s 0 = 0 ∧ (∀ j, |s (j + 1) - (s j + T j)| ≤ β) ∧
          ∀ j, ∀ t ∈ Icc 0 (T j), dist (g (s j + t) z) (g t (x j)) ≤ β := by
  obtain ⟨α, hα, R, hR, hshadow⟩ := h.exists_forall_dist_apply_le hβ
  refine ⟨α, hα, R, hR, fun x T hT hx ↦ ?_⟩
  -- for each `n`, a point `z n` shadowing the segments with index `|j| ≤ n`
  have hfin (n : ℕ) := exists_shadow_of_shift (n := n) <|
    let ⟨z, s, _, hstep, hclose⟩ := hshadow (fun l ↦ x (l - n)) (fun l ↦ T (l - n)) (2 * n)
      (fun _ _ ↦ hT _) fun l _ ↦ by
        simpa only [Nat.cast_succ, sub_add_eq_add_sub] using hx (l - n)
    ⟨z, s, hstep, hclose⟩
  choose z s hs₀ hstep hclose using hfin
  -- pass to the limit along a free ultrafilter
  have hlarge (j : ℤ) : ∀ᶠ n : ℕ in hyperfilter ℕ, |j| ≤ n := by
    have : ∀ᶠ n : ℕ in atTop, |j| ≤ n :=
      eventually_atTop.2 ⟨j.natAbs, fun n hn ↦ by rw [Int.abs_eq_natAbs]; exact_mod_cast hn⟩
    exact this.filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨z', -, hz'⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map z) (by simp)
  have hlim (j : ℤ) : ∃ r, Tendsto (fun n ↦ s n j) (hyperfilter ℕ) (𝓝 r) := by
    obtain ⟨B, hB⟩ := exists_abs_le_of_abs_sub_add_le T β j
    obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n ↦ s n j) (by
        rw [le_principal_iff]
        change ∀ᶠ n in hyperfilter ℕ, s n j ∈ Icc (-B) B
        filter_upwards [hlarge j] with n hn
        exact abs_le.1 (hB (s n) (hs₀ n) fun i hi hi' ↦ hstep n i (hi.trans hn) (hi'.trans hn)))
    exact ⟨r, hr⟩
  choose s' hs' using hlim
  refine ⟨z', s', ?_, fun j ↦ ?_, fun j t ht ↦ ?_⟩
  · exact tendsto_nhds_unique (hs' 0) (by simp [hs₀])
  · refine le_of_tendsto (((hs' (j + 1)).sub ((hs' j).add_const (T j))).abs) ?_
    filter_upwards [hlarge j, hlarge (j + 1)] with n hn hn' using hstep n j hn hn'
  · have hcont := (g.continuous (continuous_fst.add_const t) continuous_snd).tendsto (s' j, z')
    refine le_of_tendsto ((hcont.comp ((hs' j).prodMk_nhds hz')).dist tendsto_const_nhds) ?_
    filter_upwards [hlarge j] with n hn using hclose n j hn t ht

end TauCeti.HasFlowHyperbolicLocalProductStructure
