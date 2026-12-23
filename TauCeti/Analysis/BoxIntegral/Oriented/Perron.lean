/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Basic
public import TauCeti.Analysis.BoxIntegral.Perron
import TauCeti.Analysis.BoxIntegral.Oriented.SaksHenstock

/-!
# The Perron integral is the Henstock–Kurzweil integral

For `a ≤ b`, a function `f : ℝ → ℝ` has Perron integral `y` on `[a, b]`
(`TauCeti.HasPerronIntegral`) if and only if it has Henstock–Kurzweil integral `y` there
(`TauCeti.BoxIntegral.HasHenstockIntervalIntegral`). This is `TauCeti.hasPerronIntegral_iff`. The
first integral is defined by comparison with functions whose Dini derivatives bound `f`, the second
by Riemann sums; the theorem transfers results between the two definitions.

The two directions rest on the following facts, of independent use.

* `TauCeti.IsPerronMajor.exists_gauge_sum_le`: a major function `M` bounds the Riemann sums of `f`
  over all sufficiently fine Henstock partitions of `[a, b]` by `M b - M a + ε`.
* `TauCeti.BoxIntegral.HasHenstockIntervalIntegral.exists_isPerronMajor`: a function with
  Henstock–Kurzweil integral `y` has major functions with increment at most `y + ε`. Such a major
  function is `F + V`, where `F` is the primitive of `f` and `V x` is the supremum of the
  Saks–Henstock sums `∑ᵢ |F(yᵢ) - F(xᵢ) - f(xᵢ) (yᵢ - xᵢ)|` over fine families of nonoverlapping
  intervals in `[a, x]`.

The corresponding facts for minor functions are `TauCeti.IsPerronMinor.exists_gauge_le_sum` and
`TauCeti.BoxIntegral.HasHenstockIntervalIntegral.exists_isPerronMinor`.

## References

* R. M. Dudley and R. Norvaiša, *Concrete Functional Calculus*, Springer Monographs in
  Mathematics, Springer, 2011, Theorem 2.65, p. 64 (for Ward's major and minor functions; there
  the major functions come from suprema of Riemann sums rather than of Saks–Henstock sums).
-/

public section

open Set Metric
open BoxIntegral TauCeti.BoxIntegral

namespace TauCeti

variable {f M m : ℝ → ℝ} {a b y : ℝ}

/-- **A major function bounds the fine Riemann sums.** For a major function `M` of `f` on `[a, b]`,
`a < b`, and `ε > 0` there is a gauge such that every Henstock tagged partition of `(a, b]`
subordinate to it has Riemann sum at most `M b - M a + ε`. -/
theorem IsPerronMajor.exists_gauge_sum_le (hab : a < b) (hM : IsPerronMajor f M a b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r → π.IsPartition →
        ∑ J ∈ π.boxes, f (π.tag J 0) * (J.upper 0 - J.lower 0) ≤ M b - M a + ε := by
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨δ, hδ, h⟩ := hM.exists_pos_forall_sub_mul_sub_le (div_pos hε hba)
  refine ⟨fun x ↦ ⟨δ (x 0), hδ _⟩, fun π hH hs hp ↦ ?_⟩
  have hJ : ∀ J ∈ π.boxes, f (π.tag J 0) * (J.upper 0 - J.lower 0) ≤
      (M (J.upper 0) - M (J.lower 0)) + ε / (b - a) * (J.upper 0 - J.lower 0) := by
    intro J hJ
    have hle := π.le_of_mem hJ
    rw [J.eq_intervalBox_lower_upper, intervalBox_le_intervalBox_iff] at hle
    have ht := hH J hJ
    rw [Box.Icc_def] at ht
    have hdist {z : Fin 1 → ℝ} (hz : z ∈ Box.Icc J) : |z 0 - π.tag J 0| ≤ δ (π.tag J 0) :=
      (dist_le_pi_dist z (π.tag J) 0).trans (mem_closedBall.1 (hs J hJ hz))
    have := h _ _ _ hle.1 hle.2 ⟨ht.1 0, ht.2 0⟩
      (by linarith [neg_abs_le (J.lower 0 - π.tag J 0), hdist J.lower_mem_Icc])
      ((le_abs_self _).trans (hdist J.upper_mem_Icc))
    linarith
  -- the increments of `G` over the boxes of a partition add up to the increment over `[a, b]`
  have htel (G : ℝ → ℝ) : ∑ J ∈ π.boxes, (G (J.upper 0) - G (J.lower 0)) = G b - G a := by
    simpa only [intervalBox_lower, intervalBox_upper, neg_sub_neg] using
      hp.sum_sub_lower_upper_fin_one (fun x ↦ -G x)
  refine (Finset.sum_le_sum hJ).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel M, htel fun x ↦ x,
    div_mul_cancel₀ _ hba.ne']

/-- **A minor function bounds the fine Riemann sums.** For a minor function `m` of `f` on `[a, b]`,
`a < b`, and `ε > 0` there is a gauge such that every Henstock tagged partition of `(a, b]`
subordinate to it has Riemann sum at least `m b - m a - ε`. -/
theorem IsPerronMinor.exists_gauge_le_sum (hab : a < b) (hm : IsPerronMinor f m a b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r → π.IsPartition →
        m b - m a - ε ≤ ∑ J ∈ π.boxes, f (π.tag J 0) * (J.upper 0 - J.lower 0) := by
  obtain ⟨r, hr⟩ := (isPerronMajor_neg_iff.2 hm).exists_gauge_sum_le hab hε
  refine ⟨r, fun π hH hs hp ↦ ?_⟩
  have := hr π hH hs hp
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at this
  linarith

/-- If the sums of `g` over the `δ`-fine finite families of nonoverlapping intervals in `[a, b]`
attached at an endpoint are at most `ε`, then `g` is dominated on such intervals by the increments
of a function `V` with `V b - V a ≤ ε`. The value `V x` is the supremum of these sums over the
families in `[a, x]`. -/
private theorem exists_forall_le_sub_of_sum_le {δ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {ε : ℝ} (hab : a ≤ b)
    (hg : ∀ s : Finset (ℝ × ℝ),
      (∀ p ∈ s, p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ |p.2 - p.1| ≤ δ p.1) →
      (s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ uIoo p.1 p.2) → ∑ p ∈ s, g p.1 p.2 ≤ ε) :
    ∃ V : ℝ → ℝ, V b - V a ≤ ε ∧ ∀ c d, a ≤ c → c < d → d ≤ b →
      (d - c ≤ δ c → g c d ≤ V d - V c) ∧ (d - c ≤ δ d → g d c ≤ V d - V c) := by
  classical
  let P (x : ℝ) : Set (Finset (ℝ × ℝ)) :=
    {s | (∀ p ∈ s, p.1 ∈ Icc a x ∧ p.2 ∈ Icc a x ∧ |p.2 - p.1| ≤ δ p.1) ∧
      (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ uIoo p.1 p.2}
  let S (s : Finset (ℝ × ℝ)) : ℝ := ∑ p ∈ s, g p.1 p.2
  have hne (x : ℝ) : (S '' P x).Nonempty := ⟨S ∅, ∅, by simp [P], rfl⟩
  have hbdd {x : ℝ} (hx : x ≤ b) : ε ∈ upperBounds (S '' P x) := by
    rintro _ ⟨s, hs, rfl⟩
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx
    exact hg s (fun p hp ↦ ⟨hsub (hs.1 p hp).1, hsub (hs.1 p hp).2.1, (hs.1 p hp).2.2⟩) hs.2
  -- a family in `[a, c]` extends by an interval with endpoints `c` and `d`
  have hstep {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) {q : ℝ × ℝ}
      (hq : q = (c, d) ∨ q = (d, c)) (hδ : d - c ≤ δ q.1) :
      g q.1 q.2 ≤ sSup (S '' P d) - sSup (S '' P c) := by
    rw [le_sub_comm]
    refine csSup_le (hne c) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsub : Icc a c ⊆ Icc a d := Icc_subset_Icc_right hcd.le
    have hqs : q ∉ s := fun h ↦ by
      rcases hq with rfl | rfl
      · exact hcd.not_ge (hs.1 _ h).2.1.2
      · exact hcd.not_ge (hs.1 _ h).1.2
    have hqI : uIoo q.1 q.2 = Ioo c d := by
      rcases hq with rfl | rfl <;> simp [hcd.le]
    have hmem : insert q s ∈ P d := by
      refine ⟨Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun p hp ↦
        ⟨hsub (hs.1 p hp).1, hsub (hs.1 p hp).2.1, (hs.1 p hp).2.2⟩⟩, ?_⟩
      · have hc : c ∈ Icc a d := ⟨hac, hcd.le⟩
        have hd : d ∈ Icc a d := ⟨hac.trans hcd.le, le_rfl⟩
        rcases hq with rfl | rfl
        · exact ⟨hc, hd, by rwa [abs_of_pos (sub_pos.2 hcd)]⟩
        · exact ⟨hd, hc, by rwa [abs_sub_comm, abs_of_pos (sub_pos.2 hcd)]⟩
      · rw [Finset.coe_insert]
        refine hs.2.insert fun p hp _ ↦ disjoint_left.2 fun z hz hz' ↦ ?_
        rw [hqI] at hz
        exact (hz'.2.trans_le (sup_le (hs.1 p hp).1.2 (hs.1 p hp).2.1.2)).not_ge hz.1.le
    have := le_csSup ⟨ε, hbdd hdb⟩ (mem_image_of_mem S hmem)
    simp only [S, Finset.sum_insert hqs] at this ⊢
    linarith
  refine ⟨fun x ↦ sSup (S '' P x), ?_, fun c d hac hcd hdb ↦
    ⟨hstep hac hcd hdb (.inl rfl), hstep hac hcd hdb (.inr rfl)⟩⟩
  have h₀ : 0 ≤ sSup (S '' P a) := le_csSup ⟨ε, hbdd hab⟩ ⟨∅, by simp [P], by simp [S]⟩
  linarith [csSup_le (hne b) (hbdd le_rfl)]

/-- **Henstock–Kurzweil integrable functions have tight major functions.** If `f` has
Henstock–Kurzweil integral `y` from `a` to `b`, then for every `ε > 0` it has a major function `M`
on `[a, b]` with `M b - M a ≤ y + ε`. (For `b < a` every function is a major function.) -/
theorem BoxIntegral.HasHenstockIntervalIntegral.exists_isPerronMajor
    (h : HasHenstockIntervalIntegral f a b y) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, IsPerronMajor f M a b ∧ M b - M a ≤ y + ε := by
  rcases lt_or_ge b a with hba | hab
  · obtain ⟨M, hM, hMy⟩ := perronUpper_lt_iff.1
      ((perronUpper_of_lt (f := f) hba).trans_lt (EReal.bot_lt_coe (y + ε)))
    exact ⟨M, hM, (EReal.coe_lt_coe_iff.1 hMy).le⟩
  obtain ⟨F, hF⟩ := h.henstockIntervalIntegrable.exists_primitive
  obtain ⟨δ, hδ, hsum⟩ := exists_pos_sum_abs_sub_le_of_hasHenstockIntervalIntegral hF hε
  obtain ⟨V, hVε, hV⟩ := exists_forall_le_sub_of_sum_le
    (g := fun x z ↦ |F z - F x - f x * (z - x)|) hab fun s ↦ hsum s Prod.fst Prod.snd
  refine ⟨F + V, isPerronMajor_of_eventually_le (fun x hx ↦ ?_) fun x hx ↦ ?_, ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hx.2, Ioc_mem_nhdsGT (lt_add_of_pos_right x (hδ x))]
      with z hz hzδ
    have := (hV x z hx.1 hz.1 hz.2).1 (by linarith [hzδ.2])
    simp only [Pi.add_apply]
    linarith [neg_abs_le (F z - F x - f x * (z - x))]
  · filter_upwards [Ico_mem_nhdsLT hx.1, Ico_mem_nhdsLT (sub_lt_self x (hδ x))] with z hz hzδ
    have := (hV z x hz.1 hz.2 hx.2).2 (by linarith [hzδ.1])
    simp only [Pi.add_apply]
    linarith [le_abs_self (F z - F x - f x * (z - x))]
  · have ha : F a = 0 := hasHenstockIntervalIntegral_same.1 (hF a ⟨le_rfl, hab⟩)
    have hb : F b = y := (hF b ⟨hab, le_rfl⟩).unique h
    simp only [Pi.add_apply]
    linarith

/-- **Henstock–Kurzweil integrable functions have tight minor functions.** If `f` has
Henstock–Kurzweil integral `y` from `a` to `b`, then for every `ε > 0` it has a minor function `m`
on `[a, b]` with `y - ε ≤ m b - m a`. (For `b < a` every function is a minor function.) -/
theorem BoxIntegral.HasHenstockIntervalIntegral.exists_isPerronMinor
    (h : HasHenstockIntervalIntegral f a b y) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, IsPerronMinor f m a b ∧ y - ε ≤ m b - m a := by
  obtain ⟨M, hM, hMy⟩ := h.neg.exists_isPerronMajor hε
  refine ⟨-M, isPerronMajor_neg_iff.1 (by rwa [neg_neg]), ?_⟩
  simp only [Pi.neg_apply]
  linarith

/-- **The Perron integral is the Henstock–Kurzweil integral.** For `a ≤ b`, a function `f` has
Perron integral `y` on `[a, b]` if and only if it has Henstock–Kurzweil integral `y` there. For
`b < a` no function has a Perron integral, while the Henstock–Kurzweil integral is oriented. -/
theorem hasPerronIntegral_iff (hab : a ≤ b) :
    HasPerronIntegral f a b y ↔ HasHenstockIntervalIntegral f a b y := by
  have hback {y : ℝ} (h : HasHenstockIntervalIntegral f a b y) : HasPerronIntegral f a b y := by
    refine (hasPerronIntegral_iff_perronUpper_le_and_le_perronLower hab).2
      ⟨EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_, EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_⟩
    · obtain ⟨M, hM, hMy⟩ := h.exists_isPerronMajor (sub_pos.2 (EReal.coe_lt_coe_iff.1 hz))
      exact hM.perronUpper_le.trans (EReal.coe_le_coe_iff.2 (by linarith))
    · obtain ⟨m, hm, hmy⟩ := h.exists_isPerronMinor (sub_pos.2 (EReal.coe_lt_coe_iff.1 hz))
      exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hm.le_perronLower
  refine ⟨fun h ↦ ?_, hback⟩
  rcases hab.eq_or_lt with rfl | hab
  · exact hasHenstockIntervalIntegral_same.2
      (h.unique (hback (hasHenstockIntervalIntegral_refl f a)))
  refine (hasHenstockIntervalIntegral_iff_of_lt hab).2 (HasIntegral.of_mul 2 fun ε hε ↦ ?_)
  -- a major and a minor function whose increments are within `ε` of `y` bound the Riemann sums
  obtain ⟨M, hM, hMy⟩ := perronUpper_lt_iff.1 (h.perronUpper_eq.trans_lt
    (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right y hε)))
  obtain ⟨m, hm, hmy⟩ := lt_perronLower_iff.1 ((EReal.coe_lt_coe_iff.2
    (sub_lt_self y hε)).trans_eq h.perronLower_eq.symm)
  rw [EReal.coe_lt_coe_iff] at hMy hmy
  obtain ⟨r₁, hr₁⟩ := hM.exists_gauge_sum_le hab hε
  obtain ⟨r₂, hr₂⟩ := hm.exists_gauge_le_sum hab hε
  refine ⟨fun _ x ↦ min (r₁ x) (r₂ x),
    fun _ ↦ IntegrationParams.rCond_of_bRiemann_eq_false _ rfl, fun _ π hπ hp ↦ ?_⟩
  have h₁ := hr₁ π (hπ.isHenstock rfl) (hπ.isSubordinate.mono' fun _ _ ↦ min_le_left ..) hp
  have h₂ := hr₂ π (hπ.isHenstock rfl) (hπ.isSubordinate.mono' fun _ _ ↦ min_le_right ..) hp
  simp only [π.integralSum_volume_fin_one, smul_eq_mul, Real.dist_eq, mul_comm (_ - _)]
  rw [abs_le]
  constructor <;> linarith

end TauCeti
