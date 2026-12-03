/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Primitive

/-!
# Hake’s left-endpoint theorem for the Henstock integral

`hasHenstockIntervalIntegral_iff_tendsto_left`: if `a < b` and `f` has Henstock integral `G c`
on `[c, b]` for every `c ∈ (a, b)`, then `f` has Henstock integral `y` on `[a, b]` if and only
if `G c` tends to `y` as `c` approaches `a` from the right.
-/

public section

open Set Filter Topology Metric BoxIntegral
namespace TauCeti.BoxIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f G : ℝ → E} {a b : ℝ} {y : E}

/-- For tags at `a`, the total error between Riemann terms and increments of a right-continuous
tail-integral candidate `G` is small in a sufficiently fine Henstock prepartition. -/
private theorem exists_gauge_norm_sum_le_of_tag_eq_left (hab : a < b)
    (hG : Tendsto G (𝓝[>] a) (𝓝 (G a))) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r → (∀ J ∈ π, π.tag J 0 = a) →
      ‖∑ J ∈ π.boxes, ((J.upper 0 - J.lower 0) • f (π.tag J 0) -
        (G (J.lower 0) - G (J.upper 0)))‖ ≤ ε := by
  classical
  have hz : Tendsto (fun x ↦ (x - a) • f a - (G a - G x)) (𝓝[>] a) (𝓝 0) := by
    have hl : Continuous (fun x : ℝ ↦ (x - a) • f a) := by fun_prop
    simpa only [sub_self, zero_smul] using
      (hl.continuousWithinAt (s := Ioi a) (x := a)).tendsto.sub
        ((tendsto_const_nhds (x := G a)).sub hG)
  obtain ⟨d, hd, hclose⟩ := tendsto_nhdsWithin_nhds.1 hz (ε / 2) (by positivity)
  refine ⟨fun _ ↦ ⟨d / 2, half_pos hd⟩, fun π hH hs ht ↦ ?_⟩
  have hc : π.boxes.card ≤ 2 := by
    have h := hH.card_filter_tag_eq_le (fun _ ↦ a)
    have htags (J) (hJ : J ∈ π.boxes) : π.tag J = fun _ ↦ a :=
      funext fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ ht J hJ
    simpa only [Finset.filter_true_of_mem htags, Fintype.card_fin, pow_one] using h
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ ↦ ε / 2) fun J hJ ↦ ?_).trans ?_)
  · have hlo : J.lower 0 = a := le_antisymm ((hH J hJ).1 0 |>.trans_eq (ht J hJ))
      (by simpa only [intervalBox_lower] using (Box.le_iff_bounds.1 (π.le_of_mem hJ)).1 0)
    have hlen : dist (J.upper 0) a ≤ d / 2 := ht J hJ ▸
      (dist_le_pi_dist J.upper (π.tag J) 0).trans (hs J hJ J.upper_mem_Icc)
    simpa only [ht J hJ, hlo, dist_zero_right] using
      (hclose (hlo ▸ J.lower_lt_upper 0) (hlen.trans_lt (by linarith))).le
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc' : (π.boxes.card : ℝ) ≤ 2 := by exact_mod_cast hc
    nlinarith

/-- If the tail values `G` extend continuously from the right to `a`, their value there is the
integral on the whole interval. -/
private theorem hasHenstockIntervalIntegral_of_tendsto_left (hab : a < b)
    (hG : ∀ c ∈ Ioc a b, HasHenstockIntervalIntegral f c b (G c))
    (hlim : Tendsto G (𝓝[>] a) (𝓝 (G a))) :
    HasHenstockIntervalIntegral f a b (G a) := by
  obtain ⟨u, _, hu, htu⟩ := exists_seq_strictAnti_tendsto' hab
  let I := intervalBox a b hab
  let K (n : ℕ) : Box (Fin 1) := n.casesOn I (fun i ↦ intervalBox (u i) b (hu i).2)
  let S : ℕ → Set (Fin 1 → ℝ) := fun n ↦ n.casesOn {x | x 0 = a} (fun _ ↦ univ)
  have hc : ∀ x ∈ Box.Icc I, ∃ n, x ∈ S n ∧ ∃ δ > 0,
      Box.Icc I ∩ closedBall x δ ⊆ Box.Icc (K n) := by
    intro x hx
    rcases (mem_Icc_intervalBox.1 hx).1.eq_or_lt with he | hlt
    · exact ⟨0, he.symm, 1, one_pos, inter_subset_left⟩
    obtain ⟨n, hn⟩ := (htu.eventually (gt_mem_nhds hlt)).exists
    refine ⟨n + 1, mem_univ _, x 0 - u n, sub_pos.2 hn, fun z hz ↦ ?_⟩
    have hd := abs_le.1 ((Real.dist_eq _ _).symm ▸ (dist_le_pi_dist z x 0).trans hz.2)
    exact mem_Icc_intervalBox.2 ⟨by linarith [hd.1], (mem_Icc_intervalBox.1 hz.1).2⟩
  refine (hasHenstockIntervalIntegral_iff_of_lt hab).2 (hasIntegral_iff.2 fun ε hε ↦ ?_)
  have he : HasSum (fun n ↦ ε / 2 * (1 / 2 : ℝ) ^ n) ε := by
    convert (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
      (ε / 2) using 1
    ring_nf
  let g (J : Box (Fin 1)) (t : Fin 1 → ℝ) :=
    (J.upper 0 - J.lower 0) • f (t 0) - (G (J.lower 0) - G (J.upper 0))
  obtain ⟨r, hr⟩ :=
    TaggedPrepartition.exists_gauge_norm_sum_le_of_tsum_le (g := g) he.summable he.tsum_eq.le hc (by
    intro n
    have hen : 0 < ε / 2 * (1 / 2 : ℝ) ^ n := by positivity
    cases n with
    | zero => exact exists_gauge_norm_sum_le_of_tag_eq_left hab hlim hen
    | succ n =>
      have hp c (hc' : c ∈ Icc (u n) b) :
          HasHenstockIntervalIntegral f (u n) c (G (u n) - G c) := by
        simpa only [sub_eq_add_neg] using
          (hG _ ⟨(hu n).1, (hu n).2.le⟩).trans (hG c ⟨(hu n).1.trans_le hc'.1, hc'.2⟩).symm
      obtain ⟨r, hr⟩ := norm_sum_sub_le_of_hasHenstockIntervalIntegral (hu n).2 hp hen
      exact ⟨r, fun π hπ hf _ ↦ by simpa only [g, sub_sub_sub_cancel_left] using hr π hπ hf⟩)
  refine ⟨fun _ ↦ r, fun _ ↦ IntegrationParams.rCond_of_bRiemann_eq_false _ rfl, fun _ π hπ hp ↦ ?_⟩
  have htel : (∑ J ∈ π.boxes, (G (J.lower 0) - G (J.upper 0))) = G a := by
    simpa only [hasHenstockIntervalIntegral_same.1 (hG b ⟨hab, le_rfl⟩), sub_zero] using
      hp.sum_sub_eq_intervalBox G
  simpa only [dist_eq_norm, integralSum, BoxAdditiveMap.volume_apply, Fin.prod_univ_one,
    g, Finset.sum_sub_distrib, htel] using hr π (hπ.isHenstock rfl) hπ.isSubordinate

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
  · exact ha ▸ hasHenstockIntervalIntegral_of_tendsto_left hab hF (ha.symm ▸ h.congr' hEq)


end TauCeti.BoxIntegral
