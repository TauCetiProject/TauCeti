/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.PeriodicConfiguration
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Birkhoff's maximal periodic orbits

Let `γ` be a convex table of perimeter `ℓ` and let `0 < p < q`. The perimeter `W`
(`TauCeti.ConvexTable.configurationPerimeter`) attains its maximum on the space `cl D_{p,q}`
(`TauCeti.closedBirkhoffConfigurations`) of possibly degenerate configurations
(`TauCeti.ConvexTable.exists_isMaxOn_configurationPerimeter`), because this space is compact modulo
translation. **Every maximiser is nondegenerate**
(`TauCeti.ConvexTable.mem_birkhoffConfigurations_of_isMaxOn`): in a degenerate configuration of
positive perimeter some collapsed chord is followed by a nondegenerate one, and moving their common
vertex off the collapsed position lengthens the first chord at rate `1` and changes the second at a
rate less than `1` in absolute value. So **every maximiser is a periodic configuration**
(`TauCeti.ConvexTable.isPeriodicConfiguration_of_isMaxOn`), and every convex table of class `C¹` has
periodic billiard orbits of every type `(p, q)`
(`TauCeti.ConvexTable.exists_isPeriodicConfiguration_isMaxOn`), with least period `q` when `p` and
`q` are coprime (`TauCeti.ConvexTable.exists_minimalPeriod_billiardMap_eq`).

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) {p q : ℕ} {s : ℤ → ℝ}

/-- **The perimeter attains its maximum** on `cl D_{p,q}`, for `0 < p < q`. -/
theorem exists_isMaxOn_configurationPerimeter (hp : 0 < p) (hpq : p < q) :
    ∃ s ∈ closedBirkhoffConfigurations ℓ p q,
      IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s := by
  have hℓ : 0 < ℓ := Fact.out
  have hne : (closedBirkhoffConfigurations ℓ p q ∩ {s | s 0 ∈ Icc 0 ℓ}).Nonempty :=
    ⟨equalGapConfiguration ℓ p q 0, birkhoffConfigurations_subset_closedBirkhoffConfigurations
      (equalGapConfiguration_mem hℓ hp hpq 0), by simp [equalGapConfiguration_apply, hℓ.le]⟩
  obtain ⟨s, hs, hmax⟩ := isCompact_closedBirkhoffConfigurations_inter.exists_isMaxOn hne
    T.continuous_configurationPerimeter.continuousOn
  refine ⟨s, hs.1, fun s' hs' => ?_⟩
  obtain ⟨n, hn⟩ := exists_configurationShift_zero_mem_Icc hℓ s'
  rw [mem_ofPred_eq, ← T.configurationPerimeter_configurationShift hs'.1 0 n]
  exact hmax ⟨configurationShift_mem_closedBirkhoffConfigurations 0 n hs', hn⟩

/-- The configuration obtained by moving the vertices `s_j`, `j ≡ 1 mod q`, by `t`. -/
private def moveVertex (q : ℕ) (s : ℤ → ℝ) (t : ℝ) : ℤ → ℝ :=
  fun j => s j + if (q : ℤ) ∣ j - 1 then t else 0

private theorem moveVertex_one (q : ℕ) (s : ℤ → ℝ) (t : ℝ) : moveVertex q s t 1 = s 1 + t := by
  simp [moveVertex]

private theorem moveVertex_of_lt {j : ℕ} (hq : 2 ≤ q) (hj : j ≠ 1) (hjq : j ≤ q) (s : ℤ → ℝ)
    (t : ℝ) : moveVertex q s t j = s j := by
  have h : ¬(q : ℤ) ∣ j - 1 := by
    intro h
    rcases Nat.lt_or_ge j 1 with hj' | hj'
    · obtain rfl : j = 0 := by omega
      rw [Nat.cast_zero, zero_sub, dvd_neg] at h
      have := Int.le_of_dvd one_pos h
      omega
    · have := Int.le_of_dvd (by omega) h
      omega
  simp [moveVertex, h]

private theorem moveVertex_mem_quasiPeriodicSequences {ℓ : ℝ}
    (hs : s ∈ quasiPeriodicSequences ℓ p q) (t : ℝ) :
    moveVertex q s t ∈ quasiPeriodicSequences ℓ p q := by
  intro j
  have h : (q : ℤ) ∣ j + q - 1 ↔ (q : ℤ) ∣ j - 1 := by
    rw [add_sub_right_comm, dvd_add_left dvd_rfl]
  simp only [moveVertex, hs j, h]
  ring

/-- At a maximiser, moving the vertex `s₁` to `r` between its neighbours does not lengthen the two
adjacent chords. -/
private theorem chordLength_add_chordLength_le (hq : 2 ≤ q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) {r : ℝ}
    (h₀ : r ∈ Icc (s 0) (s 0 + ℓ)) (h₂ : s 2 ∈ Icc r (r + ℓ)) :
    T.chordLength (s 0) r + T.chordLength r (s 2) ≤
      T.chordLength (s 0) (s 1) + T.chordLength (s 1) (s 2) := by
  set s' := moveVertex q s (r - s 1) with hs'
  have h1 : s' 1 = r := by rw [hs', moveVertex_one, add_sub_cancel]
  have hj {j : ℕ} (hj : j ≠ 1) (hjq : j ≤ q) : s' j = s j := moveVertex_of_lt hq hj hjq s _
  have h0 : s' 0 = s 0 := hj (j := 0) zero_ne_one (Nat.zero_le q)
  have h2 : s' 2 = s 2 := hj (j := 2) (by omega) hq
  have hper := moveVertex_mem_quasiPeriodicSequences hs.1 (r - s 1)
  have hmem : s' ∈ closedBirkhoffConfigurations ℓ p q := by
    refine ⟨hper, ?_⟩
    have key := forall_iff_forall_lt_of_mem_quasiPeriodicSequences (by omega) hper
      (P := (· ∈ Icc 0 ℓ))
    have hiff (j : ℤ) : s' (j + 1) - s' j ∈ Icc 0 ℓ ↔ s' (j + 1) ∈ Icc (s' j) (s' j + ℓ) := by
      simp only [mem_Icc, sub_nonneg, sub_le_iff_le_add']
    rw [← hs'] at key
    simp only [hiff] at key
    refine key.2 fun j hjq => ?_
    match j with
    | 0 => simpa [h0, h1] using h₀
    | 1 =>
      have : ((1 : ℕ) : ℤ) + 1 = 2 := by norm_num
      rw [this, Nat.cast_one, h1, h2]
      exact h₂
    | j + 2 =>
      have h := hj (j := j + 2 + 1) (by omega) (by omega)
      rw [Nat.cast_succ (j + 2)] at h
      rw [h, hj (by omega) hjq.le]
      exact hs.2 _
  have hle : T.configurationPerimeter q s' ≤ T.configurationPerimeter q s := hmax hmem
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hsum : ∑ j ∈ Finset.range n, T.chordLength (s' (j + 1 + 1 : ℕ)) (s' ((j + 1 + 1 : ℕ) + 1)) =
      ∑ j ∈ Finset.range n, T.chordLength (s (j + 1 + 1 : ℕ)) (s ((j + 1 + 1 : ℕ) + 1)) := by
    refine Finset.sum_congr rfl fun j hjn => ?_
    have hjn := Finset.mem_range.1 hjn
    have h := hj (j := j + 1 + 1 + 1) (by omega) (by omega)
    rw [Nat.cast_succ (j + 1 + 1)] at h
    rw [h, hj (by omega) (by omega)]
  rw [configurationPerimeter_def, configurationPerimeter_def, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', hsum] at hle
  have h11 : ((0 + 1 : ℕ) : ℤ) + 1 = 2 := by norm_num
  rw [h11] at hle
  simp only [zero_add, Nat.cast_one, Nat.cast_zero, h0, h1, h2] at hle
  linarith

private theorem eventually_lt_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (h : HasDerivWithinAt f f' (Ici a) a) (hf' : 0 < f') : ∀ᶠ r in 𝓝[>] a, f a < f r := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (h.mono Ioi_subset_Ici_self)
  filter_upwards [ht.eventually (eventually_gt_nhds hf'), self_mem_nhdsWithin] with r hr har
  rw [slope_def_field] at hr
  exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 har)).1 hr)

private theorem eventually_lt_of_hasDerivWithinAt_Iic {f : ℝ → ℝ} {f' a : ℝ}
    (h : HasDerivWithinAt f f' (Iic a) a) (hf' : f' < 0) : ∀ᶠ r in 𝓝[<] a, f a < f r := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 (h.mono Iio_subset_Iic_self)
  filter_upwards [ht.eventually (eventually_lt_nhds hf'), self_mem_nhdsWithin] with r hr har
  rw [slope_def_field] at hr
  have := (div_neg_iff.1 hr).resolve_right fun h' => (sub_neg.2 har).not_gt h'.2
  exact sub_pos.1 this.1

/-- At a maximiser, a collapsed chord is followed by a collapsed chord: otherwise the run-end
variation lengthens the polygon. -/
private theorem notMem_Ioo_of_isMaxOn (hq : 2 ≤ q) (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s)
    (h₀ : s 1 ∉ Ioo (s 0) (s 0 + ℓ)) : s 2 ∉ Ioo (s 1) (s 1 + ℓ) := by
  intro h₂
  have hℓ : 0 < ℓ := Fact.out
  have hle := fun r => T.chordLength_add_chordLength_le hq hs hmax (r := r)
  have hd := T.hasDerivAt_chordLength_fst h₂
  have hc := T.inner_deriv_chordDir_left_mem_Ioo (s 1) (s 2)
  have h01 : s 1 = s 0 ∨ s 1 = s 0 + ℓ := by
    have h := hs.2 0
    rw [zero_add] at h
    by_contra! hne
    exact h₀ ⟨lt_of_le_of_ne h.1 hne.1.symm, lt_of_le_of_ne h.2 hne.2⟩
  rcases h01 with h01 | h01
  · have h' : HasDerivWithinAt (T.chordLength (s 0)) 1 (Ici (s 1)) (s 1) := by
      rw [h01]
      exact T.hasDerivWithinAt_chordLength_Ici (s 0)
    have h := h'.add
      (hd.hasDerivWithinAt (s := Ici (s 1)))
    have hev : ∀ᶠ r in 𝓝[>] s 1, r < s 2 ∧ r < s 1 + ℓ ∧ s 1 < r :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h₂.1)).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))).and
          self_mem_nhdsWithin)
    obtain ⟨r, hr, h1, h2, h3⟩ :=
      ((eventually_lt_of_hasDerivWithinAt_Ici h (by linarith [hc.2])).and hev).exists
    refine absurd (hle r ⟨by linarith, by linarith⟩ ⟨h1.le, by linarith [h₂.2]⟩) (not_le.2 ?_)
    exact hr
  · have h' : HasDerivWithinAt (T.chordLength (s 0)) (-1) (Iic (s 1)) (s 1) := by
      rw [h01]
      exact T.hasDerivWithinAt_chordLength_Iic_add_period (s 0)
    have h := h'.add
      (hd.hasDerivWithinAt (s := Iic (s 1)))
    have hev : ∀ᶠ r in 𝓝[<] s 1, s 2 - ℓ < r ∧ s 1 - ℓ < r ∧ r < s 1 :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by linarith [h₂.2]))).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by linarith))).and
          self_mem_nhdsWithin)
    obtain ⟨r, hr, h1, h2, h3⟩ :=
      ((eventually_lt_of_hasDerivWithinAt_Iic h (by linarith [hc.1])).and hev).exists
    refine absurd (hle r ⟨by linarith, by linarith⟩ ⟨by linarith [h₂.1], by linarith⟩)
      (not_le.2 ?_)
    exact hr

private theorem isMaxOn_configurationShift (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) (m : ℤ) :
    IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q)
      (configurationShift ℓ m 0 s) := fun s' hs' => by
  rw [mem_ofPred_eq, T.configurationPerimeter_configurationShift hs.1]
  exact hmax hs'

/-- **Maximisers of the perimeter are nondegenerate**: for `0 < p < q`, a maximiser of `W` on
`cl D_{p,q}` lies in `D_{p,q}`. -/
theorem mem_birkhoffConfigurations_of_isMaxOn (hp : 0 < p) (hpq : p < q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) :
    s ∈ birkhoffConfigurations ℓ p q := by
  have hℓ : 0 < ℓ := Fact.out
  refine ⟨hs.1, fun j => ?_⟩
  by_contra hj
  -- Every chord after the collapsed one is collapsed, by the run-end variation.
  have hall : ∀ m : ℤ, j ≤ m → s (m + 1) ∉ Ioo (s m) (s m + ℓ) := by
    refine fun m hm => Int.leInduction (motive := fun m _ => s (m + 1) ∉ Ioo (s m) (s m + ℓ)) hj
      (fun m _ ih => ?_) m hm
    have h := T.notMem_Ioo_of_isMaxOn (by omega)
      (configurationShift_mem_closedBirkhoffConfigurations m 0 hs)
      (T.isMaxOn_configurationShift hs hmax m)
    simp only [configurationShift_apply, Int.cast_zero, zero_mul, add_zero, zero_add] at h
    rw [add_comm 1 m, add_comm 2 m] at h
    rw [add_assoc, one_add_one_eq_two]
    exact h ih
  -- So the maximal perimeter would be `0`.
  have hzero : T.configurationPerimeter q s = 0 := by
    rw [← T.configurationPerimeter_configurationShift hs.1 j 0, configurationPerimeter_def]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := hall (i + j) (by omega)
    have h' := hs.2 (i + j)
    simp only [configurationShift_apply, Int.cast_zero, zero_mul, add_zero, add_right_comm _ 1 j]
    rcases h'.1.eq_or_lt with h₁ | h₁
    · rw [← h₁, chordLength_self]
    · rcases h'.2.eq_or_lt with h₂ | h₂
      · rw [h₂, chordLength_self_add_period]
      · exact absurd ⟨h₁, h₂⟩ h
  have heq := equalGapConfiguration_mem hℓ hp hpq 0
  have hpos := T.configurationPerimeter_pos (hp.trans hpq) heq
  have hle : T.configurationPerimeter q (equalGapConfiguration ℓ p q 0) ≤
      T.configurationPerimeter q s :=
    hmax (birkhoffConfigurations_subset_closedBirkhoffConfigurations heq)
  linarith

/-- The reflection law at the vertex `s₁` of a nondegenerate maximiser. -/
private theorem inner_deriv_chordDir_eq_of_isMaxOn (hq : 2 ≤ q)
    (hs : s ∈ birkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) :
    ⟪deriv T (s 1), T.chordDir (s 0) (s 1)⟫ = ⟪deriv T (s 1), T.chordDir (s 1) (s 2)⟫ := by
  have h₀ : s 1 ∈ Ioo (s 0) (s 0 + ℓ) := by simpa using hs.2 0
  have h₂ : s 2 ∈ Ioo (s 1) (s 1 + ℓ) := hs.2 1
  have hd := (T.hasDerivAt_chordLength_snd h₀).add (T.hasDerivAt_chordLength_fst h₂)
  have hloc : IsLocalMax (T.chordLength (s 0) + fun r => T.chordLength r (s 2)) (s 1) := by
    filter_upwards [Ioo_mem_nhds h₀.1 h₀.2, eventually_lt_nhds h₂.1,
      eventually_gt_nhds (show s 2 - ℓ < s 1 by linarith [h₂.2])] with r hr h1 h2
    exact T.chordLength_add_chordLength_le hq
      (birkhoffConfigurations_subset_closedBirkhoffConfigurations hs) hmax
      (Ioo_subset_Icc_self hr) ⟨h1.le, by linarith⟩
  linarith [hloc.hasDerivAt_eq_zero hd]

/-- **Birkhoff's maximal orbit.** For `0 < p < q`, every maximiser of the perimeter on `cl D_{p,q}`
is a periodic configuration of type `(p, q)`. -/
theorem isPeriodicConfiguration_of_isMaxOn (hp : 0 < p) (hpq : p < q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) :
    T.IsPeriodicConfiguration p q s := by
  have hs' := T.mem_birkhoffConfigurations_of_isMaxOn hp hpq hs hmax
  refine isPeriodicConfiguration_iff.2 ⟨hp.trans hpq, hs', fun j => ?_⟩
  have h := T.inner_deriv_chordDir_eq_of_isMaxOn (by omega)
    (configurationShift_mem_birkhoffConfigurations (j - 1) 0 hs')
    (T.isMaxOn_configurationShift hs hmax (j - 1))
  simp only [configurationShift_apply, Int.cast_zero, zero_mul, add_zero, zero_add] at h
  rwa [add_sub_cancel, show 2 + (j - 1) = j + 1 by ring] at h

/-- **Periodic billiard orbits of every type.** For `0 < p < q`, every convex table has a periodic
configuration of type `(p, q)`, of maximal perimeter among all configurations of this type. -/
theorem exists_isPeriodicConfiguration_isMaxOn (hp : 0 < p) (hpq : p < q) :
    ∃ s, T.IsPeriodicConfiguration p q s ∧
      IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s := by
  obtain ⟨s, hs, hmax⟩ := T.exists_isMaxOn_configurationPerimeter hp hpq
  exact ⟨s, T.isPeriodicConfiguration_of_isMaxOn hp hpq hs hmax, hmax⟩

/-- For coprime `0 < p < q`, the billiard map of every convex table has a point of least period `q`
in the open phase cylinder, whose orbit winds `p` times around the table: `F^q(x) = x + (p ℓ, 0)`
for a lift `x`. -/
theorem exists_minimalPeriod_billiardMap_eq (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) :
    ∃ (s : ℝ) (δ : ℝ), δ ∈ Ioo 0 Real.pi ∧
      T.billiardLift^[q] (s, δ) = (s + p * ℓ, δ) ∧
      minimalPeriod T.billiardMap ((s : AddCircle ℓ), δ) = q := by
  obtain ⟨s, hs, -⟩ := T.exists_isPeriodicConfiguration_isMaxOn hp hpq
  have h := hs.iterate_billiardLift_configurationState_zero
  rw [configurationState_def, Prod.mk_add_mk, add_zero] at h
  have hmin := hs.minimalPeriod_billiardMap hc
  rw [configurationPhase_def] at hmin
  exact ⟨s 0, _, T.chordAngle_mem_Ioo _ _, h, hmin⟩

end ConvexTable

end TauCeti
