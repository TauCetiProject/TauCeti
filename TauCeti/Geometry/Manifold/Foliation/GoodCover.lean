/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Transversal
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Good covers of foliations

A good cover of a foliation consists of locally finite, extendible foliation charts in which
each plaque meets at most one plaque of any other chart. In particular, the transverse coordinate
in one chart determines the transverse coordinate in another on the entire overlap, even if the
overlap is disconnected. This lets one follow a chain of plaques along a leafwise path.

* `TauCeti.Foliation.IsGoodFoliationCover` states the conditions on a family of charts.
* `TauCeti.Foliation.exists_isGoodFoliationCover` gives a countable good cover with relatively
  compact chart domains on a Hausdorff, σ-compact, finite-dimensional manifold without boundary.
* `TauCeti.Foliation.IsGoodFoliationCover.transition` is the partial diffeomorphism between
  transverse coordinates determined by the intersection of plaques. These maps are inverse in
  opposite directions and satisfy the cocycle identity near points of triple overlaps.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008),
  Definitions 2.19–2.20 and the subsequent existence statement, arXiv:math/0504095v2, p. 11.
-/

public section

noncomputable section

open Filter Set Module
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {m : ℕ∞ω} {α : Type*} {F : Foliation I n M k}

/-- A good cover of a foliation by ball charts. The last condition says that the two partitions
into plaques induce the same partition of the overlap. -/
structure IsGoodFoliationCover (F : Foliation I n M k)
    (φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m) : Prop where
  /-- Each chart flattens the foliation. -/
  isFoliationChart : ∀ i, F.IsFoliationChart (φ i)
  /-- The target is a product of open balls for the sup norm. -/
  target_eq_ball : ∀ i, ∃ c, ∃ r > 0, (φ i).target = Metric.ball c r
  /-- Each chart extends as a foliation chart across the closure of its domain. -/
  exists_extension : ∀ i, ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m,
    F.IsFoliationChart ψ ∧ closure (φ i).source ⊆ ψ.source ∧ EqOn (φ i) ψ (φ i).source
  /-- The chart domains cover the manifold. -/
  iUnion_source : ⋃ i, (φ i).source = univ
  /-- Only finitely many domains meet some neighbourhood of each point. -/
  locallyFinite : LocallyFinite fun i ↦ (φ i).source
  /-- Transverse coordinates agree simultaneously in either chart on the overlap. -/
  snd_eq_iff : ∀ i j, ∀ x ∈ (φ i).source ∩ (φ j).source, ∀ y ∈ (φ i).source ∩ (φ j).source,
    (φ i x).2 = (φ i y).2 ↔ (φ j x).2 = (φ j y).2

/- A locally finite family of smaller domains lets us make the two-chart plaque comparison
simultaneously for every chart that can meet a sufficiently small neighbourhood of x. -/
private theorem exists_mem_nhds_forall_snd_eq_iff
    {ψ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hψ : ∀ i, F.IsFoliationChart (ψ i)) (hm : 1 ≤ m)
    {V : α → Set M} (hfin : LocallyFinite V) (hsub : ∀ i, closure (V i) ⊆ (ψ i).source)
    {i : α} {x : M} (hx : x ∈ V i) :
    ∃ W ∈ 𝓝 x, ∀ j, ∀ y ∈ W ∩ V j, ∀ z ∈ W ∩ V j,
      (ψ i y).2 = (ψ i z).2 ↔ (ψ j y).2 = (ψ j z).2 := by
  let J := {j | x ∈ closure (V j)}
  have : Finite J := (hfin.closure.point_finite x).to_subtype
  choose U hU he using fun j : J ↦ (hψ i).exists_mem_nhds_snd_eq_iff (hψ j) hm hm
    (hsub i (subset_closure hx)) (hsub j j.property)
  have hnear := hfin.closure.eventually_subset (fun _ ↦ isClosed_closure) x
  refine ⟨_ ∩ ⋂ j, U j, inter_mem hnear (iInter_mem.mpr hU), ?_⟩
  intro j y hy z hz
  let j' : J := ⟨j, hy.1.1 (subset_closure hy.2)⟩
  exact he j' y (mem_iInter.mp hy.1.2 j') z (mem_iInter.mp hz.1.2 j')

/-- A Hausdorff σ-compact manifold with boundaryless finite-dimensional model admits a
countable good cover for any foliation of class at least one. Its charts can be chosen with
compact domain closures and of any finite or smooth regularity from one up to that of the
foliation. -/
theorem exists_isGoodFoliationCover [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
    (F : Foliation I n M k) {m : ℕ∞} (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) ≤ n)
    (hP : finrank ℝ P = k) (hPQ : finrank ℝ P + finrank ℝ Q = finrank ℝ E) :
    ∃ (α : Type u) (_ : Countable α) (φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m),
      F.IsGoodFoliationCover φ ∧ ∀ i, IsCompact (closure (φ i).source) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- First separate the regions of use of each chart from the boundary of its domain.
  choose ψ _ hψ hxψ _ _ using F.exists_isFoliationChart hm hmn hP hPQ
  choose K hK hxK hKψ using fun x ↦ exists_compact_subset (ψ x).open_source (hxψ x)
  obtain ⟨V, hV, hcov, hfin, hVK⟩ := precise_refinement (fun x ↦ interior (K x))
    (fun _ ↦ isOpen_interior) (iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hxK x⟩)
  have hcl (i) : closure (V i) ⊆ K i :=
    closure_minimal ((hVK i).trans interior_subset) (hK i).isClosed
  have hsub (i) := (hcl i).trans (hKψ i)
  choose a ha using iUnion_eq_univ_iff.mp hcov
  choose W hW he using fun x ↦ exists_mem_nhds_forall_snd_eq_iff hψ
    (by exact_mod_cast hm) hfin hsub (ha x)
  -- Choose ball charts inside both the comparison neighbourhood and the assigned region.
  obtain ⟨α, c, φ, hφ, hcover, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis fun x ↦
      (F.nhds_basis_isFoliationChart_of_map_mfderiv_eq_ker_snd
        (hψ (a x)).map_mfderiv_distribution (hsub _ (subset_closure (ha x)))).restrict_subset
        (inter_mem (hW x) ((hV _).mem_nhds (ha x)))
  simp only [forall_and] at hφ
  obtain ⟨⟨hfol, hmem, hball, _, hcoe⟩, hres⟩ := hφ
  have hsmall (i) : (φ i).source ⊆ V (a (c i)) := (hres i).trans inter_subset_right
  have hcl' (i) := (closure_mono (hsmall i)).trans (hcl _)
  refine ⟨α, countable_univ_iff.mp (hlf.countable_univ fun i ↦ ⟨c i, hmem i⟩),
    φ, ⟨hfol, fun i ↦ ⟨_, hball i⟩,
      fun i ↦ ⟨_, hψ _, (hcl' i).trans (hKψ _), fun y _ ↦ congrFun (hcoe i) y⟩, hcover, hlf, ?_⟩,
    fun i ↦ (hK _).of_isClosed_subset isClosed_closure (hcl' i)⟩
  intro i j x hx y hy
  rw [hcoe i, hcoe j]
  exact he (c i) (a (c j)) x ⟨(hres i hx.1).1, hsmall j hx.2⟩
    y ⟨(hres i hy.1).1, hsmall j hy.2⟩

namespace IsGoodFoliationCover

open TopologicalSpace in
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {ι : N → M} {r : ℕ∞ω} [Countable α]
  {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) r} [FiniteDimensional ℝ G] in
/-- A countable good cover makes any transversal with finite-dimensional model space
second countable. -/
theorem secondCountableTopology_of_isTransversal (hc : F.IsGoodFoliationCover φ)
    (hι : F.IsTransversal J m ι) : SecondCountableTopology N := by
  rcases isEmpty_or_nonempty N with h | h
  · infer_instance
  obtain ⟨z⟩ := h
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι z)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
  obtain ⟨U, -, hz, X, hX⟩ := isContMDiffDistribution_iff.mp F.isContMDiffDistribution (ι z)
  have := (hX.isSubbundleFrameOn.basis hz).finiteDimensional_of_finite
  have := (Submodule.prodEquivOfIsCompl _ _ (hι.isCompl z)).finiteDimensional
  let L := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) (ι z)
  have : FiniteDimensional ℝ E := L.toLinearEquiv.finiteDimensional
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- Transport a compact neighbourhood through the chart, even if it is only continuous.
  let e := (φ i).toOpenPartialHomeomorph
  obtain ⟨K, hK, hsub, hcomp⟩ := local_compact_nhds (e.open_source.mem_nhds hi)
  have : FiniteDimensional ℝ (P × Q) := .of_totallyBounded_nhds ℝ (e.image_mem_nhds hi hK)
    (hcomp.image_of_continuousOn (e.continuousOn.mono hsub)).totallyBounded
  have (j : α) : SecondCountableTopology (φ j).source :=
    (φ j).toOpenPartialHomeomorph.secondCountableTopology_source
  have := secondCountableTopology_of_countable_cover (fun j ↦ (φ j).open_source) hc.iUnion_source
  exact hι.isSmoothEmbedding.isEmbedding.secondCountableTopology

variable {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
  (h : F.IsGoodFoliationCover φ)

include h in
private theorem exists_transitionFun (i j : α) :
    ∃ f : Q → Q, (∀ x ∈ (φ i).source ∩ (φ j).source, f (φ i x).2 = (φ j x).2) ∧
      ContMDiffOn 𝓘(ℝ, Q) 𝓘(ℝ, Q) m f ((Prod.snd ∘ φ i) '' ((φ i).source ∩ (φ j).source)) := by
  let U := (φ i).source ∩ (φ j).source
  have hfac : Function.FactorsThrough (U.domRestrict (Prod.snd ∘ φ j))
      (U.domRestrict (Prod.snd ∘ φ i)) :=
    fun x y ↦ (h.snd_eq_iff i j x x.property y y.property).mp
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).mp hfac
  have he (x : M) (hx : x ∈ U) : f (φ i x).2 = (φ j x).2 := congrFun hf.symm ⟨x, hx⟩
  refine ⟨f, he, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  -- A local section of the transverse projection keeps the horizontal coordinate fixed.
  let s : Q → P × Q := fun v ↦ ((φ i x).1, v)
  have hs : ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, P × Q) m s (φ i x).2 :=
    contMDiffAt_const.prodMk_space contMDiffAt_id
  have hxs : ((φ i).symm ∘ s) (φ i x).2 = x := (φ i).left_inv hx.1
  have htarget := (φ i).open_target.mem_nhds ((φ i).map_source hx.1)
  have hσ := ((φ i).symm.contMDiffOn.contMDiffAt htarget).comp (f := s) (φ i x).2 hs
  have hj := (φ j).contMDiffOn.contMDiffAt ((φ j).open_source.mem_nhds hx.2)
  have hd := contDiff_snd.contMDiff.contMDiffAt.comp _ (hj.comp_of_eq hσ hxs)
  refine (hd.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hU : U ∈ 𝓝 (((φ i).symm ∘ s) (φ i x).2) :=
    hxs.symm ▸ ((φ i).open_source.inter (φ j).open_source).mem_nhds hx
  filter_upwards [hσ.continuousAt hU, hs.continuousAt htarget] with v hv hvt
  have hinv : φ i ((φ i).symm (s v)) = s v := (φ i).right_inv hvt
  simpa only [Function.comp_apply, hinv] using he _ hv

/-- The transverse transition from chart `i` to chart `j` sends each plaque meeting the overlap
to the unique plaque of `j` that it meets. It has the regularity of the charts. -/
def transition (h : F.IsGoodFoliationCover φ) (i j : α) :
    PartialDiffeomorph 𝓘(ℝ, Q) 𝓘(ℝ, Q) Q Q m := by
  let f := (h.exists_transitionFun i j).choose
  let g := (h.exists_transitionFun j i).choose
  have hf := (h.exists_transitionFun i j).choose_spec
  have hg := (h.exists_transitionFun j i).choose_spec
  refine
    { toFun := f
      invFun := g
      source := (Prod.snd ∘ φ i) '' ((φ i).source ∩ (φ j).source)
      target := (Prod.snd ∘ φ j) '' ((φ j).source ∩ (φ i).source)
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := (φ i).isOpen_snd_image_source_inter (φ j).open_source
      open_target := (φ j).isOpen_snd_image_source_inter (φ i).open_source
      contMDiffOn_toFun := hf.2
      contMDiffOn_invFun := hg.2 }
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.symm, (hf.1 x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.symm, (hg.1 x hx).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (congrArg g (hf.1 x hx)).trans (hg.1 x hx.symm)
  · rintro _ ⟨x, hx, rfl⟩
    exact (congrArg f (hg.1 x hx)).trans (hf.1 x hx.symm)

/-- The domain of a transition is the transverse projection of the overlap. -/
@[simp] theorem transition_source (i j : α) :
    (h.transition i j).source = (Prod.snd ∘ φ i) '' ((φ i).source ∩ (φ j).source) := (rfl)

/-- The transverse coordinate of any point of the overlap belongs to the transition domain. -/
theorem snd_mem_transition_source {i j : α} {x : M} (hi : x ∈ (φ i).source)
    (hj : x ∈ (φ j).source) : (φ i x).2 ∈ (h.transition i j).source := by
  rw [h.transition_source]
  exact ⟨x, ⟨hi, hj⟩, rfl⟩

/-- The target of a transition is the transverse projection in the second chart. -/
@[simp] theorem transition_target (i j : α) :
    (h.transition i j).target = (Prod.snd ∘ φ j) '' ((φ j).source ∩ (φ i).source) := (rfl)

/-- Reversing the order of the charts inverts the transition. -/
@[simp] theorem transition_symm (i j : α) : (h.transition i j).symm = h.transition j i := (rfl)

/-- On the overlap, the transition intertwines the two transverse projections. -/
@[simp] theorem transition_apply {i j : α} {x : M} (hi : x ∈ (φ i).source)
    (hj : x ∈ (φ j).source) : h.transition i j (φ i x).2 = (φ j x).2 :=
  (h.exists_transitionFun i j).choose_spec.1 x ⟨hi, hj⟩

/-- The graph of a transverse transition is precisely the relation of intersecting plaques. -/
theorem mem_source_and_transition_eq_iff {i j : α} {v w : Q} :
    v ∈ (h.transition i j).source ∧ h.transition i j v = w ↔
      ((φ i).plaque v ∩ (φ j).plaque w).Nonempty := by
  rw [h.transition_source]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, PartialEquiv.mem_plaque.mpr ⟨hx.1, rfl⟩,
      PartialEquiv.mem_plaque.mpr ⟨hx.2, (h.transition_apply hx.1 hx.2).symm⟩⟩
  · rintro ⟨x, hx, hy⟩
    rw [PartialEquiv.mem_plaque] at hx hy
    exact ⟨⟨x, ⟨hx.1, hy.1⟩, hx.2⟩, hx.2 ▸ (h.transition_apply hx.1 hy.1).trans hy.2⟩

include h in
/-- In a good cover a plaque of one chart meets at most one plaque of another chart. -/
theorem subsingleton_setOf_nonempty_inter_plaque (i j : α) (v : Q) :
    {w | ((φ i).plaque v ∩ (φ j).plaque w).Nonempty}.Subsingleton := by
  intro w hw w' hw'
  exact (h.mem_source_and_transition_eq_iff.mpr hw).2.symm.trans
    (h.mem_source_and_transition_eq_iff.mpr hw').2

/-- The transverse transitions satisfy the cocycle identity as germs at the transverse
coordinate of each point of a triple overlap. -/
theorem transition_comp_eventuallyEq {i j l : α} {x : M}
    (hi : x ∈ (φ i).source) (hj : x ∈ (φ j).source) (hl : x ∈ (φ l).source) :
    h.transition j l ∘ h.transition i j =ᶠ[𝓝 (φ i x).2] h.transition i l := by
  have hopen := (φ i).isOpen_snd_image_source_inter ((φ j).open_source.inter (φ l).open_source)
  filter_upwards [hopen.mem_nhds (x := (φ i x).2) ⟨x, ⟨hi, hj, hl⟩, rfl⟩]
  rintro _ ⟨y, ⟨hyi, hyj, hyl⟩, rfl⟩
  simp [hyi, hyj, hyl]

end IsGoodFoliationCover

end TauCeti.Foliation
