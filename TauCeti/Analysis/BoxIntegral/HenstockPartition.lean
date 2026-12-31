/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Basic
public import TauCeti.Analysis.BoxIntegral.IntervalIntegral

/-!
# Gluing Henstock and McShane integrals

A gauge can prevent tags from crossing the faces of a fixed finite partition. Refinement then
preserves the Henstock condition, allowing genuinely conditional integrals on the pieces to glue.
`TauCeti.BoxIntegral.exists_gauge_norm_sum_le_of_tsum_le` combines local gauges with summable
error bounds. In one dimension, `TauCeti.BoxIntegral.hasIntegral_of_countable_cover` uses this
estimate to obtain an integral from local bounds on Riemann sums for countably many sets of tags.
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology

open BoxIntegral

namespace TauCeti.BoxIntegral

/-- Local gauge estimates on boxes `K n` with allowed tags `S n` give
a global estimate if the errors sum to at most `ε` and each `x ∈ Box.Icc I` lies in some `S n`
and has a neighborhood relative to `Box.Icc I` contained in `Box.Icc (K n)` for that same `n`. -/
theorem exists_gauge_norm_sum_le_of_tsum_le
    {ι κ : Type*} [Fintype ι] {A : Type*} [SeminormedAddCommGroup A]
    {I : Box ι} {K : κ → Box ι} {S : κ → Set (ι → ℝ)}
    {g : Box ι → (ι → ℝ) → A} {e : κ → ℝ} {ε : ℝ} (he : Summable e) (hε : ∑' n, e n ≤ ε)
    (hcover : ∀ x ∈ Box.Icc I, ∃ n, x ∈ S n ∧ ∃ δ > 0,
      Box.Icc I ∩ closedBall x δ ⊆ Box.Icc (K n))
    (hlocal : ∀ n, ∃ r : (ι → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (K n),
      π.IsHenstock → π.IsSubordinate r → (∀ J ∈ π, π.tag J ∈ S n) →
      ‖∑ J ∈ π.boxes, g J (π.tag J)‖ ≤ e n) :
    ∃ r : (ι → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition I,
      π.IsHenstock → π.IsSubordinate r → ‖∑ J ∈ π.boxes, g J (π.tag J)‖ ≤ ε := by
  classical
  choose r hr using hlocal
  choose n hn δ hδ hK using hcover
  refine ⟨fun x ↦ if hx : x ∈ Box.Icc I then
    ⟨min (δ x hx) (r (n x hx) x), lt_min (hδ x hx) (r (n x hx) x).property⟩ else ⟨1, one_pos⟩,
    fun π hH hs ↦ ?_⟩
  let l J := n (π.tag J) (π.tag_mem_Icc J)
  have hball J (hJ : J ∈ π) :
      Box.Icc J ⊆ Box.Icc (K (l J)) ∧ Box.Icc J ⊆ closedBall (π.tag J) (r (l J) (π.tag J)) := by
    have hb := hs J hJ
    simp only [dite_eq_left (π.tag_mem_Icc J), Subtype.coe_mk] at hb
    exact ⟨fun _ hz ↦ hK _ _ ⟨Box.le_iff_Icc.1 (π.le_of_mem hJ) hz,
      closedBall_subset_closedBall (min_le_left ..) (hb hz)⟩,
      hb.trans (closedBall_subset_closedBall (min_le_right ..))⟩
  have hf i : ‖∑ J ∈ (π.toPrepartition.filter fun J ↦ l J = i).boxes, g J (π.tag J)‖ ≤ e i := by
    let p := π.toPrepartition.filter fun J ↦ l J = i
    have hm J (hJ : J ∈ p) : J ∈ π ∧ l J = i := (π.toPrepartition.mem_filter).1 hJ
    have hle J (hJ : J ∈ p) : J ≤ K i :=
      Box.le_iff_Icc.2 ((hm J hJ).2 ▸ (hball J (hm J hJ).1).1)
    let p' : Prepartition (K i) := ⟨p.boxes, hle, p.pairwiseDisjoint⟩
    let q := p'.withTags (fun J hJ ↦ ⟨π.tag J, Box.le_iff_Icc.1 (hle J hJ) (hH J (hm J hJ).1)⟩)
    have htag J (hJ : J ∈ p) : q.tag J = π.tag J := Prepartition.withTags_tag_of_mem p' _ hJ
    have hboxes : q.boxes = p.boxes :=
      congrArg Prepartition.boxes (Prepartition.withTags_toPrepartition p' _)
    refine le_of_eq_of_le (congrArg norm (Finset.sum_congr hboxes.symm ?_)) (hr i q ?_ ?_ ?_)
    · intro J hJ
      rw [hboxes] at hJ
      exact congrArg (g J) (htag J (p.mem_boxes.1 hJ)).symm
    all_goals
      intro J hJ
      have hJp : J ∈ p := (Prepartition.mem_withTags_iff p' _).1 hJ
      rw [htag J hJp]
    · exact hH J (hm J hJp).1
    · exact (hm J hJp).2 ▸ (hball J (hm J hJp).1).2
    · exact (hm J hJp).2 ▸ hn (π.tag J) (π.tag_mem_Icc J)
  rw [← π.toPrepartition.sum_fiberwise l (fun J ↦ g J (π.tag J))]
  exact (norm_sum_le_of_le _ (fun i _ ↦ hf i)).trans
    ((he.sum_le_tsum _ (fun i _ ↦ (norm_nonneg _).trans (hf i))).trans hε)

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {I J K : Box ι}

/-- **Integrals from countably many local estimates.** Let countably many boxes `K n` with sets
`S n` of allowed tags be such that every point `x` of the closed box of `I` lies in some `S n` and
has a neighborhood relative to that closed box contained in the closed box of `K n`. If for every
`n` the Riemann sums of `f` over fine Henstock prepartitions of `K n` with tags in `S n` are close
to the corresponding sums of increments of `G`, then the integral of `f` over `I` is the increment
of `G` over `I`. -/
theorem hasIntegral_of_countable_cover {f G : ℝ → E} {κ : Type*} [Countable κ] {I : Box (Fin 1)}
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

/-- The closed box representing the intersection of two boxes is the intersection of their closed
boxes. -/
theorem _root_.BoxIntegral.Box.Icc_eq_inter_of_coe_eq_inf {A B C : Box ι}
    (h : (C : WithBot (Box ι)) = (A : WithBot (Box ι)) ⊓ B) :
    Box.Icc C = Box.Icc A ∩ Box.Icc B := by
  obtain ⟨hl, hu⟩ := Box.mk'_eq_coe.mp h.symm
  simp only [Box.Icc_def, Icc_inter_Icc, hl, hu]

private theorem integralSum_eq_sum_pieces {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F}
    (p : Prepartition I) (hp : p.IsPartition) (π : TaggedPrepartition I)
    (πi : ∀ J, TaggedPrepartition J)
    (hi : ∀ J ∈ p, (πi J).toPrepartition = π.toPrepartition.restrict J)
    (ht : ∀ J ∈ p, ∀ K ∈ πi J, (πi J).tag K = (π.infPrepartition p).tag K) :
    integralSum f vol π = ∑ J ∈ p.boxes, integralSum f vol (πi J) := by
  classical
  rw [← integralSum_inf_partition f vol π hp, integralSum,
    TaggedPrepartition.infPrepartition_toPrepartition, inf_comm, Prepartition.inf_def,
    Prepartition.biUnion_boxes, p.sum_biUnion_boxes]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [integralSum, ← hi J hJ]
  exact Finset.sum_congr rfl fun K hK ↦ by rw [ht J hJ K hK]

/-- In the refinement `π.infPrepartition p`, any box `K ∈ p.restrict A` inherits the tag of the
box `A ∈ π` containing it. -/
theorem _root_.BoxIntegral.TaggedPrepartition.infPrepartition_tag_of_mem
    {π : TaggedPrepartition I} {p : Prepartition I}
    {A : Box ι} (hA : A ∈ π) (hK : K ∈ p.restrict A) :
    (π.infPrepartition p).tag K = π.tag A := by
  simp [TaggedPrepartition.infPrepartition, π.toPrepartition.biUnionIndex_of_mem hA hK]

variable [Fintype ι]

/-- A finite box prepartition admits a gauge preventing tags from crossing its faces. -/
theorem _root_.BoxIntegral.Prepartition.exists_gauge_tag_mem_Icc (p : Prepartition I) :
    ∃ r : (ι → ℝ) → Ioi (0 : ℝ), ∀ x z, z ∈ closedBall x (r x) →
      ∀ J ∈ p, z ∈ Box.Icc J → x ∈ Box.Icc J := by
  have h (x : ι → ℝ) : ∃ r > 0, ∀ z ∈ closedBall x r,
      ∀ J ∈ p, z ∈ Box.Icc J → x ∈ Box.Icc J := by
    have hn : ∀ᶠ z in 𝓝 x, ∀ J ∈ p.boxes, z ∈ Box.Icc J → x ∈ Box.Icc J := by
      refine p.boxes.eventually_all.mpr fun J _ ↦ ?_
      by_cases hx : x ∈ Box.Icc J
      · exact .of_forall fun _ _ ↦ hx
      · exact (J.isCompact_Icc.isClosed.isOpen_compl.eventually_mem hx).mono
          fun _ hz h ↦ (hz h).elim
    exact nhds_basis_closedBall.mem_iff.mp hn
  choose r hr h using h
  exact ⟨fun x ↦ ⟨r x, hr x⟩, h⟩

/-- Refinement tags remain in the fixed piece when its gauge prevents face crossing. -/
theorem _root_.BoxIntegral.Prepartition.infPrepartition_tag_mem_Icc_of_gauge (p : Prepartition I)
    {π : TaggedPrepartition I}
    {r : (ι → ℝ) → Ioi (0 : ℝ)}
    (hr : ∀ x z, z ∈ closedBall x (r x) → ∀ J ∈ p,
      z ∈ Box.Icc J → x ∈ Box.Icc J)
    (hπ : π.IsSubordinate r) (hJ : J ∈ p)
    (hK : K ∈ π.toPrepartition.restrict J) :
    (π.infPrepartition p).tag K ∈ Box.Icc J := by
  obtain ⟨A, hA, hKA⟩ := (Prepartition.mem_restrict _).mp hK
  have hKp : K ∈ p.restrict A := (Prepartition.mem_restrict _).mpr
    ⟨J, hJ, by simpa only [inf_comm] using hKA⟩
  rw [π.infPrepartition_tag_of_mem hA hKp]
  have hleA : K ≤ A := (p.restrict A).le_of_mem hKp
  exact hr (π.tag A) K.upper
    (hπ A hA (Box.le_iff_Icc.mp hleA K.upper_mem_Icc)) J hJ
    (Box.le_iff_Icc.mp ((π.toPrepartition.restrict J).le_of_mem hK) K.upper_mem_Icc)

/-- A gauge preventing face crossing preserves the Henstock condition under refinement. -/
theorem _root_.BoxIntegral.Prepartition.isHenstock_infPrepartition_of_gauge (p : Prepartition I)
    {π : TaggedPrepartition I}
    {r : (ι → ℝ) → Ioi (0 : ℝ)}
    (hr : ∀ x z, z ∈ closedBall x (r x) → ∀ J ∈ p,
      z ∈ Box.Icc J → x ∈ Box.Icc J)
    (hπ : π.IsSubordinate r) (hH : π.IsHenstock) :
    (π.infPrepartition p).IsHenstock := by
  intro K hK
  obtain ⟨A, hA, hKA⟩ := π.toPrepartition.mem_biUnion.mp hK
  obtain ⟨J, hJ, hKJ⟩ := (Prepartition.mem_restrict _).mp hKA
  have hK' : K ∈ π.toPrepartition.restrict J := (Prepartition.mem_restrict _).mpr
    ⟨A, hA, by simpa only [inf_comm] using hKJ⟩
  refine (Box.Icc_eq_inter_of_coe_eq_inf hKJ).superset
    ⟨?_, p.infPrepartition_tag_mem_Icc_of_gauge hr hπ hJ hK'⟩
  rw [π.infPrepartition_tag_of_mem hA hKA]
  exact hH A hA

/-- Integrals on the members of a finite box partition glue to an integral on the entire box, for
integration parameters whose gauges may vary from point to point (`l.bRiemann = false`) and which
impose no distortion bound (`l.bDistortion = false`), that is, for the Henstock and the McShane
integrals. No absolute-integrability or primitive hypothesis is used. -/
theorem _root_.BoxIntegral.Prepartition.IsPartition.hasIntegral_sum {p : Prepartition I}
    (hp : p.IsPartition) {l : IntegrationParams} (hlR : l.bRiemann = false)
    (hlD : l.bDistortion = false) {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F} {y : Box ι → F}
    (hy : ∀ J ∈ p, HasIntegral J l f vol (y J)) :
    HasIntegral I l f vol (∑ J ∈ p.boxes, y J) := by
  classical
  -- Choose gauges for face crossing and each piece, then take their finite minimum.
  obtain ⟨r₀, hr₀⟩ := p.exists_gauge_tag_mem_Icc
  apply HasIntegral.of_mul (p.boxes.card : ℝ)
  intro ε hε
  choose r _ he using fun J (hJ : J ∈ p) ↦ hasIntegral_iff.mp (hy J hJ) ε hε
  let rJ (J : Box ι) (x : ι → ℝ) : Ioi (0 : ℝ) :=
    if hJ : J ∈ p then r J hJ 0 x else ⟨1, zero_lt_one⟩
  let R (x : ι → ℝ) : Ioi (0 : ℝ) := min (r₀ x) (p.boxes.inf' hp.nonempty_boxes (fun J ↦ rJ J x))
  have hR₀ (x) : R x ≤ r₀ x := min_le_left _ _
  have hRJ (J) (hJ : J ∈ p) (x) : R x ≤ r J hJ 0 x :=
    (min_le_right _ _).trans ((Finset.inf'_le _ hJ).trans_eq (by simp [rJ, hJ]))
  refine ⟨fun _ ↦ R, fun _ ↦ l.rCond_of_bRiemann_eq_false hlR, ?_⟩
  intro c π hπ hπp
  have hsub₀ := hπ.isSubordinate.mono' (fun K _ ↦ hR₀ (π.tag K))
  -- Refine an arbitrary test partition and restrict its tags to each fixed piece.
  let πi (J : Box ι) : TaggedPrepartition J :=
    if hJ : J ∈ p then
      (π.toPrepartition.restrict J).withTags
        (fun K hK ↦ ⟨(π.infPrepartition p).tag K,
          p.infPrepartition_tag_mem_Icc_of_gauge hr₀ hsub₀ hJ hK⟩)
    else TaggedPrepartition.single J J le_rfl J.upper J.upper_mem_Icc
  have hi (J) (hJ : J ∈ p) : (πi J).toPrepartition = π.toPrepartition.restrict J := by
    simp only [πi, dite_eq_left hJ, Prepartition.withTags_toPrepartition]
  have hrestrict J (hJ : J ∈ p) K (hK : K ∈ πi J) : K ∈ π.toPrepartition.restrict J := by
    simpa only [πi, dite_eq_left hJ, Prepartition.mem_withTags_iff] using hK
  have ht J (hJ : J ∈ p) K (hK : K ∈ πi J) : (πi J).tag K = (π.infPrepartition p).tag K := by
    simp only [πi, dite_eq_left hJ, Prepartition.withTags_tag_of_mem _ _ (hrestrict J hJ K hK)]
  have hmem J (hJ : J ∈ p) K (hK : K ∈ πi J) : K ∈ π.infPrepartition p := by
    rw [← TaggedPrepartition.mem_toPrepartition, TaggedPrepartition.infPrepartition_toPrepartition,
      inf_comm, Prepartition.inf_def]
    exact p.mem_biUnion.mpr ⟨J, hJ, hrestrict J hJ K hK⟩
  have hH (hl : l.bHenstock) :=
    p.isHenstock_infPrepartition_of_gauge hr₀ hsub₀ (hπ.isHenstock hl)
  have hS := hπ.isSubordinate.infPrepartition p
  -- Each restricted tagged partition meets the piece gauge and, if required, Henstock conditions.
  have hbound (J) (hJ : J ∈ p) : dist (integralSum f vol (πi J)) (y J) ≤ ε := by
    apply he J hJ 0 (πi J)
    · refine ⟨?_, fun hl ↦ ?_, by simp [hlD], by simp [hlD]⟩
      · intro K hK x hx
        rw [ht J hJ K hK]
        exact closedBall_subset_closedBall (hRJ J hJ _)
          (hS K (hmem J hJ K hK) hx)
      · intro K hK
        rw [ht J hJ K hK]
        exact hH hl K (hmem J hJ K hK)
    · rw [TaggedPrepartition.IsPartition, hi J hJ]
      exact hπp.restrict (p.le_of_mem hJ)
  -- Sum the piecewise error bounds to obtain the global finite-cardinality estimate.
  rw [integralSum_eq_sum_pieces p hp π πi hi ht]
  exact (dist_sum_sum_le_of_le _ hbound).trans_eq (by simp)

end TauCeti.BoxIntegral
