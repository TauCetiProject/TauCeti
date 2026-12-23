/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Perimeter
public import TauCeti.Dynamics.Billiard.ConvexTable.PeriodicConfiguration
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Deriv.Slope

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
      (equalGapConfiguration_mem_birkhoffConfigurations hℓ hp hpq 0), by simp [hℓ.le]⟩
  obtain ⟨s, hs, hmax⟩ := isCompact_closedBirkhoffConfigurations_inter.exists_isMaxOn hne
    T.continuous_configurationPerimeter.continuousOn
  refine ⟨s, hs.1, fun s' hs' => ?_⟩
  obtain ⟨n, hn⟩ := exists_configurationShift_zero_mem_Icc hℓ s'
  rw [mem_ofPred_eq, ← T.configurationPerimeter_configurationShift
    (mem_closedBirkhoffConfigurations.1 hs').1 0 n]
  exact hmax ⟨configurationShift_mem_closedBirkhoffConfigurations 0 n hs', hn⟩

/-- The vertices `s₀`, `s₁`, `γ(s₂)` read off the inscribed polygon with vertices `γ(s_k)`,
`k ∈ ℤ/q`, at the indices `1 - 1`, `1` and `1 + 1`. -/
private theorem apply_val_zmod [Fact (1 < q)] (hs : s ∈ quasiPeriodicSequences ℓ p q) :
    s ((1 - 1 : ZMod q).val) = s 0 ∧ s ((1 : ZMod q).val) = s 1 ∧
      T (s ((1 + 1 : ZMod q).val)) = T (s 2) := by
  have h := T.apply_val_natCast_of_mem_quasiPeriodicSequences hs 2
  simp only [Nat.cast_ofNat] at h
  refine ⟨by simp, by simp [ZMod.val_one], ?_⟩
  rw [one_add_one_eq_two, h]

/-- Changing the vertex `s₁` of a quasi-periodic sequence, through its coordinates
`s₀, …, s_{q-1}`, does not change its other vertices `s_j`, `0 ≤ j ≤ q`. -/
private theorem quasiPeriodicExtend_update_apply [NeZero q] {ℓ : ℝ}
    (hs : s ∈ quasiPeriodicSequences ℓ p q) (hq : 1 < q) (r : ℝ) {j : ℕ} (hj : j ≠ 1)
    (hjq : j ≤ q) :
    quasiPeriodicExtend ℓ p (update (fun i : Fin q => s (i : ℕ)) ⟨1, hq⟩ r) j = s j := by
  have hlt {i : ℕ} (hi : i ≠ 1) (hiq : i < q) :
      quasiPeriodicExtend ℓ p (update (fun i : Fin q => s (i : ℕ)) ⟨1, hq⟩ r) i = s i :=
    (quasiPeriodicExtend_coe _ ⟨i, hiq⟩).trans
      (update_of_ne (fun h => hi (congrArg Fin.val h)) _ _)
  rcases hjq.eq_or_lt with h | h
  · have h₀ := hlt zero_ne_one (NeZero.pos q)
    have h₁ := mem_quasiPeriodicSequences.1 (quasiPeriodicExtend_mem_quasiPeriodicSequences
      (ℓ := ℓ) (p := p) (update (fun i : Fin q => s (i : ℕ)) ⟨1, hq⟩ r)) 0
    have h₂ := mem_quasiPeriodicSequences.1 hs 0
    rw [Nat.cast_zero] at h₀
    rw [zero_add] at h₁ h₂
    rw [h, h₁, h₂, h₀]
  · exact hlt hj h

/-- At a maximiser, moving the vertex `s₁` to `r` between its neighbours does not lengthen the
inscribed polygon with vertices `γ(s₀), …, γ(s_{q-1})`. -/
private theorem inscribedPerimeter_update_le [NeZero q] (hq : 2 ≤ q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) {r : ℝ}
    (h₀ : r ∈ Icc (s 0) (s 0 + ℓ)) (h₂ : s 2 ∈ Icc r (r + ℓ)) :
    inscribedPerimeter T (update (fun k : ZMod q => s k.val) 1 r) ≤
      inscribedPerimeter T (fun k : ZMod q => s k.val) := by
  have : Fact (1 < q) := ⟨hq⟩
  obtain ⟨hs₁, hs₂⟩ := mem_closedBirkhoffConfigurations.1 hs
  -- The quasi-periodic sequence with the values of `s` at `0, …, q - 1`, except for `r` at `1`.
  set s' := quasiPeriodicExtend ℓ p (update (fun i : Fin q => s (i : ℕ)) ⟨1, hq⟩ r)
  have hper : s' ∈ quasiPeriodicSequences ℓ p q := quasiPeriodicExtend_mem_quasiPeriodicSequences _
  have h1 : s' 1 = r := by
    simpa using quasiPeriodicExtend_coe (ℓ := ℓ) (p := p)
      (update (fun i : Fin q => s (i : ℕ)) ⟨1, hq⟩ r) ⟨1, hq⟩
  have hj {j : ℕ} (hj : j ≠ 1) (hjq : j ≤ q) : s' j = s j :=
    quasiPeriodicExtend_update_apply hs₁ hq r hj hjq
  have h0 : s' 0 = s 0 := by simpa using hj (j := 0) zero_ne_one (Nat.zero_le q)
  have h2 : s' 2 = s 2 := by simpa using hj (j := 2) (by omega) hq
  have hmem : s' ∈ closedBirkhoffConfigurations ℓ p q := by
    refine mem_closedBirkhoffConfigurations.2 ⟨hper, ?_⟩
    have key := forall_iff_forall_lt_of_mem_quasiPeriodicSequences (by omega) hper
      (P := (· ∈ Icc 0 ℓ))
    have hiff (j : ℤ) : s' (j + 1) - s' j ∈ Icc 0 ℓ ↔ s' (j + 1) ∈ Icc (s' j) (s' j + ℓ) := by
      simp only [mem_Icc, sub_nonneg, sub_le_iff_le_add']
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
      exact hs₂ _
  -- In the coordinates `k ∈ ℤ/q`, the moved configuration is the update of the vertex `1`.
  have hupd : (fun k : ZMod q => s' k.val) = update (fun k : ZMod q => s k.val) 1 r := by
    funext k
    rcases eq_or_ne k 1 with rfl | hk
    · rw [update_self, ZMod.val_one, Nat.cast_one, h1]
    · rw [update_of_ne hk, hj (fun h => hk (ZMod.val_injective q (h.trans (ZMod.val_one q).symm)))
        (ZMod.val_lt k).le]
  rw [← hupd, ← T.configurationPerimeter_eq_inscribedPerimeter hper,
    ← T.configurationPerimeter_eq_inscribedPerimeter hs₁]
  exact hmax hmem

/-- At a maximiser, moving the vertex `s₁` to `r` between its neighbours does not lengthen the two
adjacent chords. -/
private theorem chordLength_add_chordLength_le (hq : 2 ≤ q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) {r : ℝ}
    (h₀ : r ∈ Icc (s 0) (s 0 + ℓ)) (h₂ : s 2 ∈ Icc r (r + ℓ)) :
    T.chordLength (s 0) r + T.chordLength r (s 2) ≤
      T.chordLength (s 0) (s 1) + T.chordLength (s 1) (s 2) := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨hq⟩
  have h := T.inscribedPerimeter_update_le hq hs hmax h₀ h₂
  obtain ⟨hσ₀, hσ₁, hσ₂⟩ := T.apply_val_zmod (mem_closedBirkhoffConfigurations.1 hs).1
  rw [inscribedPerimeter_update hq] at h
  simp only [hσ₀, hσ₁, hσ₂] at h
  simp only [chordLength_def]
  linarith

/-- At a maximiser, a collapsed chord is followed by a collapsed chord: otherwise the run-end
variation lengthens the polygon. -/
private theorem notMem_Ioo_of_isMaxOn (hq : 2 ≤ q) (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s)
    (h₀ : s 1 ∉ Ioo (s 0) (s 0 + ℓ)) : s 2 ∉ Ioo (s 1) (s 1 + ℓ) := by
  intro h₂
  have hℓ : 0 < ℓ := Fact.out
  have hle := fun r => T.chordLength_add_chordLength_le hq hs hmax (r := r)
  have h01 : s 1 = s 0 ∨ s 1 = s 0 + ℓ := by
    have h := (mem_closedBirkhoffConfigurations.1 hs).2 0
    rw [zero_add] at h
    by_contra! hne
    exact h₀ ⟨lt_of_le_of_ne h.1 hne.1.symm, lt_of_le_of_ne h.2 hne.2⟩
  rcases h01 with h01 | h01
  · rw [h01] at h₂ hle
    have hc := T.inner_deriv_chordDir_left_mem_Ioo (s 0) (s 2)
    have hev : ∀ᶠ r in 𝓝[>] s 0, r < s 2 ∧ r < s 0 + ℓ ∧ s 0 < r :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h₂.1)).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))).and
          self_mem_nhdsWithin)
    obtain ⟨r, hr, h1, h2, h3⟩ :=
      (((T.hasDerivWithinAt_chordLength_add_chordLength_Ici (T.apply_ne_of_mem_Ioo h₂)).mono
        Ioi_subset_Ici_self).eventually_nhdsGT_lt_of_pos (by linarith [hc.2])).and hev |>.exists
    exact absurd (hle r ⟨by linarith, by linarith⟩ ⟨h1.le, by linarith [h₂.2]⟩) (not_le.2 hr)
  · rw [h01] at h₂ hle
    have hc := T.inner_deriv_chordDir_left_mem_Ioo (s 0 + ℓ) (s 2)
    have hev : ∀ᶠ r in 𝓝[<] (s 0 + ℓ), s 2 - ℓ < r ∧ s 0 < r ∧ r < s 0 + ℓ :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by linarith [h₂.2]))).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by linarith))).and
          self_mem_nhdsWithin)
    obtain ⟨r, hr, h1, h2, h3⟩ :=
      (((T.hasDerivWithinAt_chordLength_add_chordLength_Iic (T.apply_ne_of_mem_Ioo h₂)).mono
        Iio_subset_Iic_self).eventually_nhdsLT_lt_of_neg (by linarith [hc.1])).and hev |>.exists
    exact absurd (hle r ⟨by linarith, by linarith⟩ ⟨by linarith [h₂.1], by linarith⟩)
      (not_le.2 hr)

private theorem isMaxOn_configurationShift (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) (m : ℤ) :
    IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q)
      (configurationShift ℓ m 0 s) := fun s' hs' => by
  rw [mem_ofPred_eq, T.configurationPerimeter_configurationShift
    (mem_closedBirkhoffConfigurations.1 hs).1]
  exact hmax hs'

/-- **Maximisers of the perimeter are nondegenerate**: for `0 < p < q`, a maximiser of `W` on
`cl D_{p,q}` lies in `D_{p,q}`. -/
theorem mem_birkhoffConfigurations_of_isMaxOn (hp : 0 < p) (hpq : p < q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) :
    s ∈ birkhoffConfigurations ℓ p q := by
  have hℓ : 0 < ℓ := Fact.out
  obtain ⟨hs₁, hs₂⟩ := mem_closedBirkhoffConfigurations.1 hs
  refine mem_birkhoffConfigurations.2 ⟨hs₁, fun j => ?_⟩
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
    rw [← T.configurationPerimeter_configurationShift hs₁ j 0, configurationPerimeter_def]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := hall (i + j) (by omega)
    have h' := hs₂ (i + j)
    simp only [configurationShift_apply, Int.cast_zero, zero_mul, add_zero, add_right_comm _ 1 j]
    rcases h'.1.eq_or_lt with h₁ | h₁
    · rw [← h₁, chordLength_self]
    · rcases h'.2.eq_or_lt with h₂ | h₂
      · rw [h₂, chordLength_self_add_period]
      · exact absurd ⟨h₁, h₂⟩ h
  have heq := equalGapConfiguration_mem_birkhoffConfigurations hℓ hp hpq 0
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
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨hq⟩
  have h₀ : s 1 ∈ Ioo (s 0) (s 0 + ℓ) := by
    simpa using (mem_birkhoffConfigurations.1 hs).2 0
  have h₂ : s 2 ∈ Ioo (s 1) (s 1 + ℓ) := by
    simpa using (mem_birkhoffConfigurations.1 hs).2 1
  obtain ⟨hσ₀, hσ₁, hσ₂⟩ := T.apply_val_zmod (mem_birkhoffConfigurations.1 hs).1
  -- The perimeter of the inscribed polygon, as a function of its vertex `1`, is maximal at `s₁`.
  have hloc : IsLocalMax (fun r => inscribedPerimeter T (update (fun k : ZMod q => s k.val) 1 r))
      (s ((1 : ZMod q).val)) := by
    rw [hσ₁]
    filter_upwards [Ioo_mem_nhds h₀.1 h₀.2, eventually_lt_nhds h₂.1,
      eventually_gt_nhds (show s 2 - ℓ < s 1 by linarith [h₂.2])] with r hr h1 h2
    rw [← hσ₁, update_eq_self]
    exact T.inscribedPerimeter_update_le hq
      (birkhoffConfigurations_subset_closedBirkhoffConfigurations hs) hmax
      (Ioo_subset_Icc_self hr) ⟨h1.le, by linarith⟩
  have hk₁ : T (s ((1 : ZMod q).val)) ≠ T (s ((1 - 1 : ZMod q).val)) := by
    rw [hσ₀, hσ₁]
    exact T.apply_ne_of_mem_Ioo h₀
  have hk₂ : T (s ((1 + 1 : ZMod q).val)) ≠ T (s ((1 : ZMod q).val)) := by
    rw [hσ₁, hσ₂]
    exact T.apply_ne_of_mem_Ioo h₂
  have hd := hasDerivAt_inscribedPerimeter_update (χ := T) (s := fun k : ZMod q => s k.val)
    (k := 1) (T.hasDerivAt _).differentiableAt hk₁ hk₂
  have h := hloc.hasDerivAt_eq_zero hd
  simp only [hσ₀, hσ₁, hσ₂, ← chordDir_eq_inv_norm_smul, real_inner_comm (deriv T (s 1))] at h
  linarith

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
  have h := hs.iterate_billiardLift_configurationState_period 0
  rw [configurationState_def, Prod.mk_add_mk, add_zero] at h
  have hmin := hs.minimalPeriod_billiardMap hc 0
  rw [configurationPhase_def] at hmin
  exact ⟨s 0, _, T.chordAngle_mem_Ioo _ _, h, hmin⟩

end ConvexTable

end TauCeti
