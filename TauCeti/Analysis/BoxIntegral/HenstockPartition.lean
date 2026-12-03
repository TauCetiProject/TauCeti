/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoxIntegral.Basic

/-!
# Gluing Henstock and McShane integrals along a finite box partition

A gauge can prevent tags from crossing the faces of a fixed finite partition. Refinement then
preserves the Henstock condition, allowing genuinely conditional integrals on the pieces to glue.
`TauCeti.BoxIntegral.exists_gauge_norm_sum_le_of_tsum_le` combines local gauges with summable
error bounds. The fixed-left-tag estimate is `exists_gauge_norm_sum_le_of_tendsto_left`.
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology

open BoxIntegral

namespace TauCeti.BoxIntegral

open scoped Classical in
/-- Equip a prepartition with tags in the ambient closed box, using its upper corner for boxes
outside the prepartition. -/
noncomputable def _root_.BoxIntegral.Prepartition.withTags {ι : Type*} {J : Box ι}
    (p : Prepartition J) (t : Box ι → ι → ℝ)
    (ht : ∀ K ∈ p, t K ∈ Box.Icc J) : TaggedPrepartition J where
  toPrepartition := p
  tag K := if K ∈ p then t K else J.upper
  tag_mem_Icc K := by
    split_ifs with hK
    · exact ht K hK
    · exact J.upper_mem_Icc

/-- Adding tags leaves the underlying prepartition unchanged. -/
@[simp] theorem _root_.BoxIntegral.Prepartition.withTags_toPrepartition
    {ι : Type*} {J : Box ι} (p : Prepartition J) (t : Box ι → ι → ℝ)
    (ht : ∀ K ∈ p, t K ∈ Box.Icc J) :
    (p.withTags t ht).toPrepartition = p := by
  rw [Prepartition.withTags]

/-- On member boxes, adding tags uses the supplied tag. -/
@[simp] theorem _root_.BoxIntegral.Prepartition.withTags_tag_of_mem
    {ι : Type*} {J : Box ι} (p : Prepartition J) (t : Box ι → ι → ℝ)
    (ht : ∀ K ∈ p, t K ∈ Box.Icc J) {K : Box ι} (hK : K ∈ p) :
    (p.withTags t ht).tag K = t K := by
  simp only [Prepartition.withTags, ite_eq_left hK]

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
    let q := Prepartition.withTags ⟨p.boxes, hle, p.pairwiseDisjoint⟩ π.tag
      (fun J hJ ↦ Box.le_iff_Icc.1 (hle J hJ) (hH J (hm J hJ).1))
    have hboxes : q.boxes = p.boxes := by simp only [q, Prepartition.withTags_toPrepartition]
    have hmem {J} : J ∈ q ↔ J ∈ p := by
      rw [← TaggedPrepartition.mem_toPrepartition, ← Prepartition.mem_boxes,
        ← Prepartition.mem_boxes, hboxes]
    have htag J (hJ : J ∈ p) : q.tag J = π.tag J := Prepartition.withTags_tag_of_mem _ _ _ hJ
    refine le_of_eq_of_le (congrArg norm (Finset.sum_congr hboxes.symm fun J hJ ↦
      congrArg (g J) (htag J (p.mem_boxes.1 hJ)).symm)) (hr i q ?_ ?_ ?_)
    · exact fun J hJ ↦ (htag J (hmem.1 hJ)).symm ▸ hH J (hm J (hmem.1 hJ)).1
    · exact fun J hJ ↦ (htag J (hmem.1 hJ)).symm ▸
        (hm J (hmem.1 hJ)).2 ▸ (hball J (hm J (hmem.1 hJ)).1).2
    · exact fun J hJ ↦ (htag J (hmem.1 hJ)).symm ▸
        (hm J (hmem.1 hJ)).2 ▸ hn (π.tag J) (π.tag_mem_Icc J)
  rw [← π.toPrepartition.sum_fiberwise l (fun J ↦ g J (π.tag J))]
  exact (norm_sum_le_of_le _ (fun i _ ↦ hf i)).trans
    ((he.sum_le_tsum _ (fun i _ ↦ (norm_nonneg _).trans (hf i))).trans hε)

/-- If `g` with its first argument fixed at the ambient interval's left endpoint tends to zero
as its second argument approaches that endpoint from the right, a sufficiently fine Henstock
prepartition tagged only at that endpoint has a small sum of `g` on its subinterval endpoints. -/
theorem exists_gauge_norm_sum_le_of_tendsto_left
    {A : Type*} [SeminormedAddCommGroup A] {I : Box (Fin 1)} {g : ℝ → ℝ → A}
    (hg : Tendsto (g (I.lower 0)) (𝓝[>] (I.lower 0)) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition I,
      π.IsHenstock → π.IsSubordinate r → (∀ J ∈ π, π.tag J 0 = I.lower 0) →
      ‖∑ J ∈ π.boxes, g (J.lower 0) (J.upper 0)‖ ≤ ε := by
  classical
  obtain ⟨d, hd, hclose⟩ := tendsto_nhdsWithin_nhds.1 hg (ε / 2) (by positivity)
  refine ⟨fun _ ↦ ⟨d / 2, half_pos hd⟩, fun π hH hs ht ↦ ?_⟩
  have hc : π.boxes.card ≤ 2 := by
    have htags J (hJ : J ∈ π.boxes) : π.tag J = fun _ ↦ I.lower 0 :=
      funext fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ ht J hJ
    simpa only [Finset.filter_true_of_mem htags, Fintype.card_fin, pow_one] using
      hH.card_filter_tag_eq_le (fun _ ↦ I.lower 0)
  refine (norm_sum_le_of_le π.boxes (n := fun _ ↦ ε / 2) fun J hJ ↦ ?_).trans ?_
  · have hj := Set.mem_Icc.mp (Box.Icc_def (I := J) ▸ hH J hJ)
    have hlo := le_antisymm ((hj.1 0).trans_eq (ht J hJ))
      ((Box.le_iff_bounds.1 (π.le_of_mem hJ)).1 0)
    have hlen : dist (J.upper 0) (I.lower 0) ≤ d / 2 := ht J hJ ▸
      (dist_le_pi_dist J.upper (π.tag J) 0).trans (mem_closedBall.mp (hs J hJ J.upper_mem_Icc))
    simpa only [hlo, dist_zero_right] using
      (hclose (hlo ▸ J.lower_lt_upper 0) (hlen.trans_lt (by linarith))).le
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc' : (π.boxes.card : ℝ) ≤ 2 := by exact_mod_cast hc
    nlinarith

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {I J K : Box ι}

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
  have htag (J) (hJ : J ∈ p) (K) (hK : K ∈ π.toPrepartition.restrict J) :=
    p.infPrepartition_tag_mem_Icc_of_gauge hr₀ hsub₀ hJ hK
  -- Refine an arbitrary test partition and restrict its tags to each fixed piece.
  let πi (J : Box ι) : TaggedPrepartition J :=
    if hJ : J ∈ p then
      (π.toPrepartition.restrict J).withTags (π.infPrepartition p).tag (htag J hJ)
    else TaggedPrepartition.single J J le_rfl J.upper J.upper_mem_Icc
  have hi (J) (hJ : J ∈ p) : (πi J).toPrepartition = π.toPrepartition.restrict J := by
    simp only [πi, dite_eq_left hJ, Prepartition.withTags_toPrepartition]
  have ht (J) (hJ : J ∈ p) (K) (hK : K ∈ πi J) :
      (πi J).tag K = (π.infPrepartition p).tag K := by
    have hK' : K ∈ π.toPrepartition.restrict J := by
      rwa [← TaggedPrepartition.mem_toPrepartition, hi J hJ] at hK
    simp only [πi, dite_eq_left hJ, Prepartition.withTags_tag_of_mem _ _ _ hK']
  have hmem (J) (hJ : J ∈ p) (K) (hK : K ∈ πi J) : K ∈ π.infPrepartition p := by
    rw [← TaggedPrepartition.mem_toPrepartition, hi J hJ] at hK
    rw [← TaggedPrepartition.mem_toPrepartition, TaggedPrepartition.infPrepartition_toPrepartition,
      inf_comm, Prepartition.inf_def]
    exact p.mem_biUnion.mpr ⟨J, hJ, hK⟩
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
