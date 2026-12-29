/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Primitive
import TauCeti.Topology.Order.Interval.Basic

/-!
# Hake’s endpoint theorems for the Henstock integral

`hasHenstockIntervalIntegral_iff_tendsto_left` and `hasHenstockIntervalIntegral_iff_tendsto_right`
characterize the integral on `[a, b]` by the one-sided limit of integrals on intervals truncated
at the corresponding endpoint. `hasHenstockIntervalIntegral_of_exhaustion` recovers the full
integral from local primitives and continuity at the exceptional point. It is a case of
`hasIntegral_of_countable_cover`, which obtains an integral from local estimates of the Riemann sums
on countably many sets of tags.
-/

public section

open Set Filter Topology Metric BoxIntegral
namespace TauCeti.BoxIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f G : ℝ → E} {a b : ℝ} {y : E}

/-- **Integrals from countably many local estimates.** Let countably many boxes `K n` with sets
`S n` of allowed tags be such that every point `x` of the closed box of `I` lies in some `S n` and
has a neighborhood relative to that closed box contained in the closed box of `K n`. If for every
`n` the Riemann sums of `f` over fine Henstock prepartitions of `K n` with tags in `S n` are close
to the corresponding sums of increments of `G`, then the integral of `f` over `I` is the increment
of `G` over `I`. -/
theorem hasIntegral_of_countable_cover {κ : Type*} [Countable κ] {I : Box (Fin 1)}
    {K : κ → Box (Fin 1)} {S : κ → Set (Fin 1 → ℝ)}
    (hcover : ∀ x ∈ Box.Icc I, ∃ n, x ∈ S n ∧ ∃ δ > 0,
      Box.Icc I ∩ closedBall x δ ⊆ Box.Icc (K n))
    (hlocal : ∀ n, ∀ ε > (0 : ℝ), ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ),
      ∀ π : TaggedPrepartition (K n), π.IsHenstock → π.IsSubordinate r →
        (∀ J ∈ π, π.tag J ∈ S n) →
        ‖∑ J ∈ π.boxes, ((J.upper 0 - J.lower 0) • f (π.tag J 0) -
          (G (J.upper 0) - G (J.lower 0)))‖ ≤ ε) :
    HasIntegral I IntegrationParams.Henstock (fun x ↦ f (x 0)) BoxAdditiveMap.volume
      (G (I.upper 0) - G (I.lower 0)) := by
  refine hasIntegral_iff.2 fun ε hε ↦ ?_
  have := Encodable.ofCountable κ
  obtain ⟨e, he, c, hc, hcε⟩ := posSumOfEncodable hε κ
  obtain ⟨r, hr⟩ := exists_gauge_norm_sum_le_of_tsum_le
    (g := fun J t ↦ (J.upper 0 - J.lower 0) • f (t 0) - (G (J.upper 0) - G (J.lower 0)))
    hc.summable (hc.tsum_eq.trans_le hcε) hcover fun n ↦ hlocal n (e n) (he n)
  refine ⟨fun _ ↦ r, fun _ ↦ IntegrationParams.rCond_of_bRiemann_eq_false _ rfl, fun _ π hπ hp ↦ ?_⟩
  have htel : ∑ J ∈ π.boxes, (G (J.upper 0) - G (J.lower 0)) = G (I.upper 0) - G (I.lower 0) := by
    simpa only [neg_sub_neg] using hp.sum_sub_lower_upper_fin_one (fun x ↦ -G x)
  simpa only [dist_eq_norm, π.integralSum_volume_fin_one, Finset.sum_sub_distrib, htel] using
    hr π (hπ.isHenstock rfl) hπ.isSubordinate

/-- If every point of `[a, b]` other than `c` has a relative neighborhood in one of the
intervals `K n` where `G` is a primitive of `f`, continuity of `G` at `c` within `[a, b]`
gives the integral `G b - G a`. -/
theorem hasHenstockIntervalIntegral_of_exhaustion (hab : a ≤ b) {c : ℝ} {K : ℕ → Box (Fin 1)}
    (hcover : ∀ x ∈ Icc a b, x ≠ c →
      ∃ n, Icc ((K n).lower 0) ((K n).upper 0) ∈ 𝓝[Icc a b] x)
    (hG : ∀ n, ∀ x ∈ Icc ((K n).lower 0) ((K n).upper 0),
      HasHenstockIntervalIntegral f ((K n).lower 0) x (G x - G ((K n).lower 0)))
    (hc : ContinuousWithinAt G (Icc a b) c) :
    HasHenstockIntervalIntegral f a b (G b - G a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simpa only [sub_self] using hasHenstockIntervalIntegral_refl f a
  let I := intervalBox a b hab
  let L : ℕ → Box (Fin 1) := fun n ↦ n.casesOn I K
  let S : ℕ → Set (Fin 1 → ℝ) := fun n ↦ n.casesOn {x | x 0 = c} (fun _ ↦ univ)
  have hlocal : ∀ x ∈ Box.Icc I, ∃ n, x ∈ S n ∧ ∃ δ > 0,
      Box.Icc I ∩ closedBall x δ ⊆ Box.Icc (L n) := by
    intro x hx
    by_cases hxc : x 0 = c
    · exact ⟨0, hxc, 1, one_pos, inter_subset_left⟩
    obtain ⟨n, hn⟩ := hcover _ (mem_Icc_intervalBox.1 hx) hxc
    obtain ⟨d, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hn
    refine ⟨n + 1, mem_univ _, d / 2, half_pos hd, fun z hz ↦ ?_⟩
    have hz' : z 0 ∈ ball (x 0) d ∩ Icc a b :=
      ⟨mem_ball.2 ((dist_le_pi_dist z x 0).trans_lt
        ((mem_closedBall.1 hz.2).trans_lt (by linarith))), mem_Icc_intervalBox.1 hz.1⟩
    have hzn := hsub hz'
    rw [Box.Icc_def]
    exact ⟨fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ hzn.1,
      fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ hzn.2⟩
  have h := hasIntegral_of_countable_cover (f := f) (G := G) hlocal fun n ε hε ↦ ?_
  · simpa only [I, intervalBox_lower, intervalBox_upper] using
      (hasHenstockIntervalIntegral_iff_of_lt hab).2 h
  cases n with
  | zero =>
    have h : ContinuousWithinAt G (Icc (I.lower 0) (I.upper 0)) c := by
      simpa only [I, intervalBox_lower, intervalBox_upper] using hc
    obtain ⟨r, hr⟩ := I.exists_radius_norm_sum_sub_le_of_continuousWithinAt (f := f) h hε
    exact ⟨fun _ ↦ r, hr⟩
  | succ n =>
    have hbox : L (n + 1) =
        intervalBox ((K n).lower 0) ((K n).upper 0) ((K n).lower_lt_upper 0) :=
      (K n).eq_intervalBox_lower_upper
    rw [hbox]
    obtain ⟨r, hr⟩ := norm_sum_sub_le_of_hasHenstockIntervalIntegral
      ((K n).lower_lt_upper 0) (hG n) hε
    exact ⟨r, fun π hπ hf _ ↦ by simpa only [sub_sub_sub_cancel_right] using hr π hπ hf⟩

/-- Hake’s left-endpoint theorem: tail integrals `G c` on `[c, b]` converge to `y` from the
right at `a` exactly when `f` integrates to `y` on `[a, b]`.
See Dudley–Norvaiša, *Concrete Functional Calculus*, Proposition 2.58. -/
theorem hasHenstockIntervalIntegral_iff_tendsto_left (hab : a < b)
    (hG : ∀ c ∈ Ioo a b, HasHenstockIntervalIntegral f c b (G c)) :
    HasHenstockIntervalIntegral f a b y ↔ Tendsto G (𝓝[>] a) (𝓝 y) := by
  classical
  let F (c : ℝ) := if c = a then y else if c = b then 0 else G c
  have ha : F a = y := by simp [F]
  have hF : ∀ c ∈ Ioc a b, HasHenstockIntervalIntegral f c b (F c) := by
    intro c hc
    rcases hc.2.eq_or_lt with rfl | hcb
    · simp [F, hab.ne']
    simpa [F, hc.1.ne', hcb.ne] using hG c ⟨hc.1, hcb⟩
  have hEq : G =ᶠ[𝓝[>] a] F := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    filter_upwards [eventually_mem_nhdsWithin (a := a) (s := Ioo a b)] with c hc
    simp [F, hc.1.ne', hc.2.ne]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hP (c) (hc : c ∈ Icc a b) : HasHenstockIntervalIntegral f a c (y - F c) := by
      rcases hc.1.eq_or_lt with rfl | hlt
      · simpa only [ha, sub_self] using hasHenstockIntervalIntegral_refl f a
      simpa only [sub_eq_add_neg] using h.trans (hF c ⟨hlt, hc.2⟩).symm
    have hlim := (tendsto_const_nhds (x := y)).sub
      (((continuousOn_henstockPrimitive hP) a ⟨le_rfl, hab.le⟩).tendsto)
    simp only [sub_sub_cancel, ha] at hlim
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab] at hEq ⊢
    exact (hlim.mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)).congr' hEq.symm
  · have hlim : Tendsto F (𝓝[>] a) (𝓝 (F a)) := ha.symm ▸ h.congr' hEq
    obtain ⟨u, _, hu, htu⟩ := exists_seq_strictAnti_tendsto' hab
    have hcont : ContinuousWithinAt (fun x ↦ -F x) (Icc a b) a := by
      rw [← continuousWithinAt_sdiff_self, Icc_sdiff_left]
      exact hlim.neg.mono_left (nhdsWithin_mono _ fun _ hx ↦ hx.1)
    have htotal : HasHenstockIntervalIntegral f a b (-F b - -F a) :=
      hasHenstockIntervalIntegral_of_exhaustion (f := f) (c := a) (G := fun x ↦ -F x)
        (K := fun n ↦ intervalBox (u n) b (hu n).2) hab.le ?_ ?_ hcont
    · simpa only [ha, hasHenstockIntervalIntegral_same.1 (hF b ⟨hab, le_rfl⟩), neg_zero,
        zero_sub, neg_neg] using htotal
    · intro x hx hxa
      simpa only [intervalBox_lower, intervalBox_upper] using
        (htu.eventually_Icc_mem_nhdsWithin_Icc_left (a := b)
          (lt_of_le_of_ne hx.1 hxa.symm)).exists
    · intro n x hx
      simp only [intervalBox_lower, intervalBox_upper] at hx ⊢
      simpa only [sub_neg_eq_add, add_comm] using
        (hF _ ⟨(hu n).1, (hu n).2.le⟩).trans (hF x ⟨(hu n).1.trans_le hx.1, hx.2⟩).symm

/-- Hake’s right-endpoint theorem: initial integrals `G c` on `[a, c]` converge to `y` from the
left at `b` exactly when `f` integrates to `y` on `[a, b]`.
See Dudley–Norvaiša, *Concrete Functional Calculus*, Proposition 2.58. -/
theorem hasHenstockIntervalIntegral_iff_tendsto_right (hab : a < b)
    (hG : ∀ c ∈ Ioo a b, HasHenstockIntervalIntegral f a c (G c)) :
    HasHenstockIntervalIntegral f a b y ↔ Tendsto G (𝓝[<] b) (𝓝 y) := by
  classical
  let F (c : ℝ) := if c = b then y else if c = a then 0 else G c
  have hb : F b = y := by simp [F]
  have ha : F a = 0 := by simp [F, hab.ne]
  have hF : ∀ c ∈ Ico a b, HasHenstockIntervalIntegral f a c (F c) := by
    intro c hc
    rcases hc.1.eq_or_lt with rfl | hac
    · rw [ha]
      exact hasHenstockIntervalIntegral_refl f a
    simpa [F, hc.2.ne, hac.ne'] using hG c ⟨hac, hc.2⟩
  have hEq : G =ᶠ[𝓝[<] b] F := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
    filter_upwards [eventually_mem_nhdsWithin (a := b) (s := Ioo a b)] with c hc
    simp [F, hc.1.ne', hc.2.ne]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hP (c) (hc : c ∈ Icc a b) : HasHenstockIntervalIntegral f a c (F c) := by
      rcases hc.2.eq_or_lt with rfl | hcb
      · exact hb.symm ▸ h
      exact hF c ⟨hc.1, hcb⟩
    have hlim : Tendsto F (𝓝[Icc a b] b) (𝓝 y) :=
      hb ▸ (continuousOn_henstockPrimitive hP b ⟨hab.le, le_rfl⟩).tendsto
    rw [← nhdsWithin_Ioo_eq_nhdsLT hab] at hEq ⊢
    exact (hlim.mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)).congr' hEq.symm
  · have hcont : ContinuousWithinAt F (Icc a b) b := by
      rw [← continuousWithinAt_sdiff_self, Icc_sdiff_right, continuousWithinAt_Ico_iff_Iio hab]
      simpa only [ContinuousWithinAt, hb] using h.congr' hEq
    obtain ⟨u, _, hu, htu⟩ := exists_seq_strictMono_tendsto' hab
    have htotal : HasHenstockIntervalIntegral f a b (F b - F a) :=
      hasHenstockIntervalIntegral_of_exhaustion (f := f) (c := b) (G := F)
        (K := fun n ↦ intervalBox a (u n) (hu n).1) hab.le ?_ ?_ hcont
    · simpa only [hb, ha, sub_zero] using htotal
    · intro x hx hxb
      simpa only [intervalBox_lower, intervalBox_upper] using
        (htu.eventually_Icc_mem_nhdsWithin_Icc_right (a := a)
          (lt_of_le_of_ne hx.2 hxb)).exists
    · intro n x hx
      simp only [intervalBox_lower, intervalBox_upper] at hx ⊢
      simpa only [ha, sub_zero] using
        hF x ⟨hx.1, hx.2.trans_lt (hu n).2⟩

end TauCeti.BoxIntegral
