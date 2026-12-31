/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Gluing
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The compact derivative topology on bundle sections

Fix open frame domains in a smooth vector bundle. `ContMDiffSection.frameTopology` is the
topology of uniform convergence on compact coordinate sets of every available derivative of
the frame coefficients. It is a topological vector space, locally convex over the reals.
The convergence criterion `ContMDiffSection.tendsto_frameTopology_iff` uses the existing
`Bundle.Trivialization.chartDerivativeSeminorm`, applied to differences of sections.

For a cover, the coefficient map `TauCeti.Manifold.sectionFrameCoordinates` is a closed
embedding into the product of weak Whitney coefficient spaces. Its image consists exactly
of tuples satisfying the actual bundle transition law, as proved in `Section.Gluing`.
Thus this topology retains the gluing equations when taking coefficient limits.
Point evaluation is continuous, and the section space is Hausdorff. When the source model is
locally compact, evaluation is jointly continuous in the section and base point.

A family of sections indexed by a manifold `P` which is jointly `C^n` on `P × M`, as a map into
the total space, is continuous into this topology
(`ContMDiffSection.continuous_frameTopology_of_contMDiff`): its frame coefficients form a jointly
`C^n` family of vector-valued maps on each frame domain, and such families are continuous for the
weak Whitney topology (`ContMDiff.continuous_manifoldWeakWhitney`). This is how the sections built
by smooth constructions with parameters, such as cutoff interpolations, become continuous paths and
homotopies of sections.

The topology is supplied explicitly, rather than installed globally, since the frame domains
are parameters. The results here concern a specified family of frame domains. Cover comparison
and continuity of open restriction are proved in `Section.FrameCover`; completeness is separate.
Neither compactness nor finite dimensionality is needed, and chart derivatives allow corners.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1, for compact derivative topologies.

The construction uses the native chart jets and frame coordinates, and the closed-image
gluing theorem `TauCeti.Manifold.isClosed_range_sectionFrameCoordinates`.
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- All source-chart derivatives of the local frame coefficients, as a linear map into
the product of compact-open continuous-map spaces. -/
-- Use the simp normal form of the target so `frameJet_apply` can rewrite this dependent coercion.
def frameJet : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜]
    ∀ (i : ι) (x : U i) (m : {m : ℕ // m ≤ n}),
      C(↥(I.target ∩ I.symm ⁻¹' (chartAt H x).target), E [×(m : ℕ)]→L[𝕜] F) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun x ↦ LinearMap.pi fun m ↦
    (ContMDiffMap.chartIteratedFDerivLinearMap x m m.property).comp
      ((e i).frameCoordinates (hU i))

/-- The frame jet is the native chart derivative of the frame-coordinate function. -/
-- Normalize the dependent coercion's chart target, as required by simp normal form.
@[simp]
theorem frameJet_apply (s : Cₛ^n⟮I; F, V⟯) (i : ι) (x : U i)
    (m : {m : ℕ // m ≤ n}) :
    DFunLike.coe (F := Cₛ^n⟮I; F, V⟯ →ₗ[𝕜]
      ∀ (i : ι) (x : U i) (m : {m : ℕ // m ≤ n}),
        C(↥(I.target ∩ I.symm ⁻¹' (chartAt H x).target), E [×(m : ℕ)]→L[𝕜] F))
      (frameJet e U hU) s i x m =
      ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) x m m.property :=
  ContMDiffMap.chartIteratedFDerivLinearMap_apply _ _ _ _

/-- The topology of compact convergence of all available coordinate derivatives in the
specified frame domains. For smooth sections, all finite derivative orders are included. -/
@[instance_reducible]
def frameTopology : TopologicalSpace Cₛ^n⟮I; F, V⟯ :=
  .induced (frameJet (I := I) e U hU) inferInstance

/-- The frame topology is the topology induced by the existing native frame jet. -/
theorem frameTopology_eq_induced_frameJet :
    frameTopology (I := I) (n := n) e U hU =
      TopologicalSpace.induced (frameJet (I := I) (n := n) e U hU) inferInstance := by
  rfl

/-- A section family is continuous exactly when all its frame-coordinate chart jets are
continuous in the compact-open topology. -/
theorem continuous_frameTopology_iff {P : Type*} [TopologicalSpace P]
    {s : P → Cₛ^n⟮I; F, V⟯} :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s ↔ ∀ (i : ι) (x : U i) (m : ℕ) (hm : m ≤ n),
      Continuous (fun p ↦
        ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) (s p)) x m hm) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  simp only [continuous_induced_rng, continuous_pi_iff, Function.comp_def,
    frameJet_apply]
  refine forall_congr' fun i ↦ forall_congr' fun x ↦ ?_
  simp only [Subtype.forall]
  -- `extChartAt` is a simp definition. Reconcile its native chart-jet target with the
  -- expanded target required for the dependent coercion in `frameJet_apply` to be simp-normal.
  convert! Iff.rfl

/-- A chosen frame-coordinate jet depends continuously on the section. -/
theorem continuous_frameJet_apply (i : ι) (x : U i) (m : ℕ) (hm : m ≤ n) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous (fun s : Cₛ^n⟮I; F, V⟯ ↦
      ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) x m hm) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  exact (continuous_frameTopology_iff (I := I) (n := n) e U hU).mp continuous_id i x m hm

/-- A frame-coordinate jet at a chosen coordinate point depends continuously on the section. -/
theorem continuous_frameJetAt (i : ι) (x : U i) (m : ℕ) (hm : m ≤ n)
    (z : (extChartAt I x).target) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous ((e i).frameJetAt (hU i) x m hm z) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  rw [funext ((e i).frameJetAt_apply (hU i) x m hm z)]
  exact (continuous_eval_const z).comp (continuous_frameJet_apply e U hU i x m hm)

/-- Addition and subtraction are continuous for the frame topology. -/
theorem isTopologicalAddGroup_frameTopology :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsTopologicalAddGroup Cₛ^n⟮I; F, V⟯ :=
  isTopologicalAddGroup_induced (frameJet (I := I) e U hU)

/-- The additive uniformity compatible with the existing compact derivative frame topology.
It is supplied explicitly because the frame system is a parameter. -/
@[expose, instance_reducible]
def frameUniformSpace : UniformSpace Cₛ^n⟮I; F, V⟯ :=
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  IsTopologicalAddGroup.rightUniformSpace _

/-- The frame uniformity retains the original compact derivative topology on sections. -/
@[simp]
theorem frameUniformSpace_toTopologicalSpace :
    (frameUniformSpace (I := I) (n := n) e U hU).toTopologicalSpace =
      frameTopology (I := I) (n := n) e U hU :=
  (rfl)

/-- The frame uniformity makes sections a uniform additive group. -/
theorem isUniformAddGroup_frameUniformSpace :
    let _ := frameUniformSpace (I := I) (n := n) e U hU
    IsUniformAddGroup Cₛ^n⟮I; F, V⟯ := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  let _ := frameUniformSpace (I := I) (n := n) e U hU
  exact isUniformAddGroup_of_addCommGroup

/-- Joint scalar multiplication is continuous for the frame topology. -/
theorem continuousSMul_frameTopology :
    let _ := frameTopology (I := I) (n := n) e U hU
    ContinuousSMul 𝕜 Cₛ^n⟮I; F, V⟯ :=
  continuousSMul_induced (frameJet (I := I) e U hU)

section Coefficients

open scoped TauCeti.ManifoldWeakWhitney

/-- Frame coefficients depend continuously on the section in the weak Whitney topology. -/
theorem continuous_frameCoordinates (i : ι) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous ((e i).frameCoordinates (I := I) (n := n) (hU i)) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  apply ContMDiffMap.continuous_manifoldWeakWhitney_iff.mpr
  intro x y m hm K hK W hW
  rw [ContMDiffMap.chartJetSet_self_target x y m hm K W]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hK hW).preimage
    (continuous_frameJet_apply e U hU i x m hm)

/-- Continuity into the frame topology can be checked on the weak Whitney spaces of
coefficient functions. -/
theorem continuous_frameTopology_iff_frameCoordinates {P : Type*} [TopologicalSpace P]
    {s : P → Cₛ^n⟮I; F, V⟯} :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s ↔ ∀ i, Continuous (fun p ↦ (e i).frameCoordinates (hU i) (s p)) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  constructor
  · intro hs i
    exact (continuous_frameCoordinates e U hU i).comp hs
  · intro hs
    apply (continuous_frameTopology_iff e U hU).mpr
    intro i x m hm
    exact (ContMDiffMap.continuous_chartIteratedFDeriv x m hm).comp (hs i)

/-- A section map is continuous for the frame topologies if, on each common frame domain, its
coordinates are a fixed smooth family of continuous linear maps applied to the source
coordinates. The family may depend on the frame index and on the base point, but not on the
section. No covering assumption on the frame domains is required. -/
theorem continuous_frameTopology_of_frameCoordinates_eq_clmApplyLinearMap
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
    [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle 𝕜 G W] [ContMDiffVectorBundle n G W I]
    (e' : ι → Trivialization G (π G W)) [∀ i, MemTrivializationAtlas (e' i)]
    (hU' : ∀ i, (U i : Set M) ⊆ (e' i).baseSet)
    {f : Cₛ^n⟮I; F, V⟯ → Cₛ^n⟮I; G, W⟯} (A : ∀ i, C^n⟮I, U i; 𝓘(𝕜, F →L[𝕜] G), F →L[𝕜] G⟯)
    (hf : ∀ i s, (e' i).frameCoordinates (hU' i) (f s) =
      ContMDiffMap.clmApplyLinearMap (A i) ((e i).frameCoordinates (hU i) s)) :
    let _ := frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (I := I) (n := n) e' U hU'
    Continuous f := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (I := I) (n := n) e' U hU'
  apply (continuous_frameTopology_iff_frameCoordinates e' U hU').mpr
  intro i
  exact ((ContMDiffMap.continuous_clmApplyLinearMap (A i)).comp
    (continuous_frameCoordinates e U hU i)).congr fun s ↦ (hf i s).symm

/-- A section map is continuous for the frame topologies if, on each common frame domain, its
coordinates are a fixed continuous linear map applied to the source coordinates. The model map
may depend on the frame index, but not on the base point or section. No covering assumption on
the frame domains is required. -/
theorem continuous_frameTopology_of_frameCoordinates_eq_clm_apply
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
    [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle 𝕜 G W] [ContMDiffVectorBundle n G W I]
    (e' : ι → Trivialization G (π G W)) [∀ i, MemTrivializationAtlas (e' i)]
    (hU' : ∀ i, (U i : Set M) ⊆ (e' i).baseSet)
    {f : Cₛ^n⟮I; F, V⟯ → Cₛ^n⟮I; G, W⟯} (L : ι → F →L[𝕜] G)
    (hf : ∀ i s (x : U i),
      (e' i).frameCoordinates (hU' i) (f s) x = L i ((e i).frameCoordinates (hU i) s x)) :
    let _ := frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (I := I) (n := n) e' U hU'
    Continuous f :=
  continuous_frameTopology_of_frameCoordinates_eq_clmApplyLinearMap e U hU e' hU'
    (fun i ↦ ContMDiffMap.const (L i)) fun i s ↦ ContMDiffMap.ext fun x ↦ by
      rw [ContMDiffMap.clmApplyLinearMap_apply]
      exact hf i s x

/-- The topology on sections is induced by their tuple of weak Whitney frame coefficients,
as well as by their coordinate jets. -/
theorem isInducing_sectionFrameCoordinates :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsInducing (TauCeti.Manifold.sectionFrameCoordinates (I := I) (n := n) e U hU) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let J : (∀ i, C^n⟮I, U i; 𝓘(𝕜, F), F⟯) →
      ∀ (i : ι) (x : U i) (m : {m : ℕ // m ≤ n}),
        C((extChartAt I x).target, E [×(m : ℕ)]→L[𝕜] F) :=
    fun f i x m ↦ ContMDiffMap.chartIteratedFDeriv (f i) x m m.property
  have hJ : Continuous J := continuous_pi fun i ↦ continuous_pi fun x ↦
    continuous_pi fun m ↦
      (ContMDiffMap.continuous_chartIteratedFDeriv x m m.property).comp (continuous_apply i)
  have hcomp : J ∘ TauCeti.Manifold.sectionFrameCoordinates (I := I) e U hU =
      frameJet e U hU := by
    funext s i x m
    dsimp only [Function.comp_apply, J]
    rw [frameJet_apply]
    -- The exported coefficient maps agree pointwise by their evaluation lemmas;
    -- neither map's definition needs to be unfolded.
    congr 1
    ext y
    simp
  have hc : Continuous (TauCeti.Manifold.sectionFrameCoordinates (I := I) (n := n) e U hU) := by
    apply continuous_pi
    intro i
    refine (continuous_frameCoordinates e U hU i).congr fun s ↦ ?_
    ext y
    simp
  apply IsInducing.of_comp hc hJ
  rw [hcomp]
  exact .induced _

/-- Eventual agreement near each compact set implies convergence of sections in the compact
derivative topology of any family of frames. -/
theorem tendsto_frameTopology_of_eventually_eventuallyEq_nhdsSet {P : Type*} {l : Filter P}
    {s : P → Cₛ^n⟮I; F, V⟯} {s₀ : Cₛ^n⟮I; F, V⟯}
    (h : ∀ K : Set M, IsCompact K → ∀ᶠ p in l, ∀ᶠ x in 𝓝ˢ K, s p x = s₀ x) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Tendsto s l (𝓝 s₀) := by
  intro _
  rw [(isInducing_sectionFrameCoordinates e U hU).tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_of_eventually_eventuallyEq_nhdsSet
    fun K hK ↦ ?_
  filter_upwards [h _ (hK.image continuous_subtypeVal)] with p hp
  filter_upwards [(continuous_subtypeVal.tendsto_nhdsSet (mapsTo_image _ K)).eventually hp]
    with x hx
  simp [hx]

/-- **Continuity into the compact derivative topology is local on the base.** A family `s` of
sections is continuous if, for every compact set `K`, it agrees near `K` with some continuous
family. No covering assumption on the frame domains is required. -/
theorem continuous_frameTopology_of_forall_isCompact {P : Type*} [TopologicalSpace P]
    {s : P → Cₛ^n⟮I; F, V⟯} (h : ∀ K : Set M, IsCompact K → ∃ t : P → Cₛ^n⟮I; F, V⟯,
      Continuous[_, frameTopology (I := I) (n := n) e U hU] t ∧
        ∀ p, ∀ᶠ x in 𝓝ˢ K, s p x = t p x) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s := by
  let _ := frameTopology (I := I) (n := n) e U hU
  apply (continuous_frameTopology_iff e U hU).mpr
  intro i x m hm
  -- The compact-open topology on the coordinate derivatives is tested on compact sets `C` of
  -- coordinates, which represent compact sets of `M`.
  refine continuous_iff_continuousAt.2 fun p₀ ↦
    (ContinuousMap.tendsto_compactOpen_iff_forall _ _).2 fun C hC ↦ Continuous.tendsto ?_ p₀
  have hK : IsCompact ((↑) '' ((extChartAt I x).symm '' ((↑) '' C : Set E)) : Set M) :=
    ((hC.image continuous_subtypeVal).image_of_continuousOn ((continuousOn_extChartAt_symm x).mono
      (image_subset_iff.2 fun z _ ↦ z.property))).image continuous_subtypeVal
  obtain ⟨t, ht, hst⟩ := h _ hK
  refine ((ContinuousMap.continuous_restrict C).comp
    ((continuous_frameTopology_iff e U hU).1 ht i x m hm)).congr fun p ↦ ?_
  ext1 z
  -- The coordinate derivative at `z` only sees the frame coefficients near the represented point.
  let a := (e i).frameCoordinates (I := I) (n := n) (hU i) (s p)
  let b := (e i).frameCoordinates (I := I) (n := n) (hU i) (t p)
  have hz : (a - b : C^n⟮I, U i; 𝓘(𝕜, F), F⟯) =ᶠ[𝓝 ((extChartAt I x).symm z.val)] 0 := by
    filter_upwards [continuous_subtypeVal.continuousAt.eventually (eventually_nhdsSet_iff_forall.1
      (hst p) _ ⟨_, ⟨_, ⟨z, z.property, rfl⟩, rfl⟩, rfl⟩)] with y hy
    simp [a, b, hy]
  have hd := ContMDiffMap.chartIteratedFDeriv_eq_zero_of_eventuallyEq_zero x m hm z.val hz
  exact (sub_eq_zero.1 ((DFunLike.congr_fun
    (ContMDiffMap.chartIteratedFDeriv_sub a b x m hm) z.val).symm.trans hd)).symm

/-- For a frame cover, sections form a closed subspace of the product of weak Whitney
coefficient spaces. The image is characterized by the bundle transition equations in
`TauCeti.Manifold.mem_range_sectionFrameCoordinates_iff`. -/
theorem isClosedEmbedding_sectionFrameCoordinates (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsClosedEmbedding (TauCeti.Manifold.sectionFrameCoordinates (I := I) (n := n) e U hU) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  exact ⟨⟨isInducing_sectionFrameCoordinates e U hU,
    TauCeti.Manifold.sectionFrameCoordinates_injective e U hU hcover⟩,
    TauCeti.Manifold.isClosed_range_sectionFrameCoordinates e U hU hcover⟩

/-- A frame cover gives a Hausdorff topology on sections. -/
theorem t2Space_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (I := I) (n := n) e U hU
    T2Space Cₛ^n⟮I; F, V⟯ := by
  let _ := frameTopology (I := I) (n := n) e U hU
  exact (isClosedEmbedding_sectionFrameCoordinates (I := I) (n := n)
    e U hU hcover).isEmbedding.t2Space

/-- Evaluation at a point lying in one of the frame domains is continuous. -/
theorem continuous_eval_const_of_mem (i : ι) {x : M} (hx : x ∈ U i) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous (fun s : Cₛ^n⟮I; F, V⟯ ↦ s x) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  have hc := (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney
    (I := I) (J := 𝓘(𝕜, F)) (n := n) (⟨x, hx⟩ : U i)).comp
      (continuous_frameCoordinates e U hU i)
  have h := ((e i).continuousLinearEquivAt 𝕜 x (hU i hx)).symm.continuous.comp hc
  exact h.congr fun s ↦ by
    simp only [Function.comp_apply, Trivialization.frameCoordinates_apply,
      Trivialization.continuousLinearEquivAt_symm_apply,
      (e i).symm_apply_apply_mk (hU i hx)]

/-- Point evaluation is continuous when the chosen frame domains cover the base. -/
theorem continuous_eval_const (hcover : ∀ x, ∃ i, x ∈ U i) (x : M) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous (fun s : Cₛ^n⟮I; F, V⟯ ↦ s x) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  obtain ⟨i, hi⟩ := hcover x
  exact continuous_eval_const_of_mem e U hU i hi

section Evaluation

variable [LocallyCompactSpace E]

/-- Evaluation of a section is continuous jointly in the section and the base point, for a
covering frame system and the compact derivative topology. -/
theorem continuous_totalSpace_eval (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous (fun p : Cₛ^n⟮I; F, V⟯ × M ↦ TotalSpace.mk' F p.2 (p.1 p.2)) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  have hlocal (i : ι) : Continuous (fun p : Cₛ^n⟮I; F, V⟯ × U i ↦
      TotalSpace.mk' F (p.2 : M) (p.1 p.2)) := by
    have hc : Continuous (fun p : Cₛ^n⟮I; F, V⟯ × U i ↦
        ((e i).frameCoordinates (hU i) p.1) p.2) :=
      ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
        (((continuous_frameCoordinates e U hU i).comp continuous_fst).prodMk continuous_snd)
    have ht := (e i).continuousOn_symm.comp_continuous
      ((continuous_subtypeVal.comp continuous_snd).prodMk hc)
      (fun p ↦ ⟨hU i p.2.property, Set.mem_univ _⟩)
    exact ht.congr fun p ↦ by
      simp only [Function.comp_apply, Trivialization.frameCoordinates_apply,
        Trivialization.symm_apply_apply_mk _ (hU i p.2.property)]
  refine continuous_iff_continuousAt.mpr fun ⟨s, x⟩ ↦ ?_
  obtain ⟨i, hi⟩ := hcover x
  apply ((IsOpenEmbedding.id.prodMap (U i).isOpen.isOpenEmbedding_subtypeVal).continuousAt_iff
    (g := fun p : Cₛ^n⟮I; F, V⟯ × M ↦ TotalSpace.mk' F p.2 (p.1 p.2))
    (x := (s, ⟨x, hi⟩))).mp
  exact (hlocal i).continuousAt

end Evaluation

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' n P]

/-- **Jointly `C^n` families of sections are continuous.** A family `s p` of `C^n` sections,
indexed by a `C^n` manifold `P`, such that `(p, x) ↦ s p x` is `C^n` on `P × M` as a map into the
total space, depends continuously on `p` for the compact derivative topology of any frame system.
No covering assumption on the frame domains, and no compactness or boundarylessness of `P` or `M`,
is required. -/
theorem continuous_frameTopology_of_contMDiff {s : P → Cₛ^n⟮I; F, V⟯}
    (hs : ContMDiff (I'.prod I) (I.prod 𝓘(𝕜, F)) n
      fun z : P × M ↦ TotalSpace.mk' F z.2 (s z.1 z.2)) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s := by
  let _ := frameTopology (I := I) (n := n) e U hU
  refine (continuous_frameTopology_iff_frameCoordinates e U hU).2 fun i ↦
    ContMDiff.continuous_manifoldWeakWhitney (I' := I') (J := 𝓘(𝕜, F)) ?_
  -- On `P × U i` the family stays in the source of `e i`, where its fibre component in `e i` is
  -- the family of frame coefficients.
  have h : ContMDiff (I'.prod I) (I.prod 𝓘(𝕜, F)) n
      fun z : P × U i ↦ TotalSpace.mk' F (z.2 : M) (s z.1 z.2) :=
    hs.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd))
  simpa only [Trivialization.frameCoordinates_apply] using
    (((e i).contMDiff_iff fun z ↦ (e i).mem_source.2 (hU i z.2.property)).1 h).2

end Family

end Coefficients

/-- Convergence of sections is exactly compact convergence of every frame-coordinate chart
derivative, expressed by the existing derivative seminorms on differences of sections. -/
theorem tendsto_frameTopology_iff {P : Type*} {l : Filter P}
    {s : P → Cₛ^n⟮I; F, V⟯} {s₀ : Cₛ^n⟮I; F, V⟯} :
    let _ := frameTopology (I := I) (n := n) e U hU
    Tendsto s l (𝓝 s₀) ↔ ∀ (i : ι) (x : U i)
      (K : Compacts (extChartAt I x).target) (m : ℕ) (hm : m ≤ n),
      Tendsto (fun p ↦ (e i).chartDerivativeSeminorm (hU i) x K m hm (s p - s₀))
        l (𝓝 0) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  simp only [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds, Function.comp_def,
    frameJet_apply]
  refine forall_congr' fun i ↦ forall_congr' fun x ↦ ?_
  simp only [Subtype.forall]
  constructor
  · intro h K m hm
    apply tendsto_order.mpr
    constructor
    · intro r hr
      exact Eventually.of_forall fun p ↦ hr.trans_le (apply_nonneg _ _)
    · intro ε hε
      have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
        (h m hm) K K.isCompact
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with p hp
      apply ((e i).chartDerivativeSeminorm_lt_iff (hU i) x K m hm _ hε).mpr
      intro z hz
      simpa only [map_sub, ContMDiffMap.chartIteratedFDeriv_sub,
        sub_apply, dist_eq_norm, norm_sub_rev] using hp z hz
  · intro h m hm
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(h ⟨K, hK⟩ m hm).eventually (gt_mem_nhds hε)] with p hp
    have hb := ((e i).chartDerivativeSeminorm_lt_iff (hU i) x ⟨K, hK⟩ m hm _ hε).mp hp
    intro z hz
    simpa only [map_sub, ContMDiffMap.chartIteratedFDeriv_sub,
      sub_apply, dist_eq_norm, norm_sub_rev] using hb z hz

/-- A compact frame-coordinate derivative seminorm is continuous in the section topology. -/
theorem continuous_chartDerivativeSeminorm (i : ι) (x : U i)
    (K : Compacts (extChartAt I x).target) (m : ℕ) (hm : m ≤ n) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous ((e i).chartDerivativeSeminorm (hU i) x K m hm) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  have hjet := (ContinuousMap.continuous_restrict (K : Set (extChartAt I x).target)).comp
    (continuous_frameJet_apply e U hU i x m hm)
  exact ((continuous_norm (E := C(K, E [×m]→L[𝕜] F))).comp hjet).congr fun s ↦
    ((e i).chartDerivativeSeminorm_apply (hU i) x K m hm s).symm

/-- Compact frame derivative tolerance balls are open in the section topology. -/
theorem isOpen_ball_chartDerivativeSeminorm (i : ι) (x : U i)
    (K : Compacts (extChartAt I x).target) (m : ℕ) (hm : m ≤ n)
    (s : Cₛ^n⟮I; F, V⟯) (r : ℝ) :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsOpen (((e i).chartDerivativeSeminorm (hU i) x K m hm).ball s r) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  exact isOpen_lt ((continuous_chartDerivativeSeminorm e U hU i x K m hm).comp
    (continuous_id.sub continuous_const)) continuous_const

/-- Compact frame `C^k` tolerance balls are open in the section topology. -/
theorem isOpen_ball_chartCkSeminorm (i : ι) (x : U i)
    (K : Compacts (extChartAt I x).target) (k : ℕ) (hk : k ≤ n)
    (s : Cₛ^n⟮I; F, V⟯) (r : ℝ) :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsOpen (((e i).chartCkSeminorm (hU i) x K k hk).ball s r) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := ContMDiffMap.manifoldWeakWhitneyTopology (I := I) (M := U i)
    (J := 𝓘(𝕜, F)) (N := F) (n := n)
  have h := (ContMDiffMap.isOpen_ball_chartCkSeminorm x K k hk
    ((e i).frameCoordinates (hU i) s) r).preimage (continuous_frameCoordinates e U hU i)
  by_cases hr : 0 < r
  · convert h using 1
    ext t
    exact ((e i).mem_ball_chartCkSeminorm_iff (hU i) x K k hk s t hr).trans
      (ContMDiffMap.mem_ball_chartCkSeminorm_iff x K k hk
        ((e i).frameCoordinates (hU i) s) ((e i).frameCoordinates (hU i) t) hr).symm
  · rw [Seminorm.ball_eq_emptyset _ (le_of_not_gt hr)]
    exact isOpen_empty

/-- Every positive compact frame `C^k` tolerance gives a section neighborhood. -/
theorem ball_chartCkSeminorm_mem_nhds (i : ι) (x : U i)
    (K : Compacts (extChartAt I x).target) (k : ℕ) (hk : k ≤ n)
    (s : Cₛ^n⟮I; F, V⟯) {r : ℝ} (hr : 0 < r) :
    let _ := frameTopology (I := I) (n := n) e U hU
    ((e i).chartCkSeminorm (hU i) x K k hk).ball s r ∈ 𝓝 s := by
  let _ := frameTopology (I := I) (n := n) e U hU
  exact (isOpen_ball_chartCkSeminorm e U hU i x K k hk s r).mem_nhds (by simpa using hr)

/-- A compact frame `C^k` seminorm is continuous in the section topology. -/
theorem continuous_chartCkSeminorm (i : ι) (x : U i)
    (K : Compacts (extChartAt I x).target) (k : ℕ) (hk : k ≤ n) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous ((e i).chartCkSeminorm (hU i) x K k hk) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  exact Seminorm.continuous_of_forall fun r hr ↦
    ball_chartCkSeminorm_mem_nhds e U hU i x K k hk 0 hr

end ContMDiffSection

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- The compact derivative topology on real bundle sections is locally convex. -/
theorem locallyConvexSpace_frameTopology :
    let _ := frameTopology (I := I) (n := n) e U hU
    LocallyConvexSpace ℝ Cₛ^n⟮I; F, V⟯ :=
  .induced (frameJet (I := I) (n := n) e U hU)

end ContMDiffSection
