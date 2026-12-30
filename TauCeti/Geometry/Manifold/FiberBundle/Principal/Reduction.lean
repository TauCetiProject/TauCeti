/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.SectionAtlas
public import TauCeti.Topology.FiberBundle.Principal.Reduction
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Smooth reductions of the structure group of a principal bundle

Let `P → B` be a `C^n` principal `G`-bundle and `H` a subgroup of `G`. A **`C^n` reduction of the
structure group** of `P` to `H` (`TauCeti.PrincipalBundle.IsContMDiffReduction`) is a set `S` of
points of `P` which the right action carries into itself by exactly the elements of `H`, and which
has a `C^n` local section near every point of the base.

Let `H` be an embedded Lie subgroup, for example a closed subgroup of a finite-dimensional real Lie
group (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`), and `n ≤ ∞`. Then a `C^n` reduction `S` is
a principal subbundle which induces `P`:

* the points of `S` form a `C^n` principal `H`-bundle, with the atlas of the local sections
  (`TauCeti.PrincipalBundle.IsContMDiffReduction.contMDiffFiberBundle`);
* a map into this bundle is `C^n` exactly when it is `C^n` as a map into `P`
  (`TauCeti.PrincipalBundle.IsContMDiffReduction.contMDiffWithinAt_totalSpace_iff`), so its smooth
  structure does not depend on the local sections, and its inclusion into `P` is `C^n`;
* the extension of its structure group along `H → G` is `P`, by `[p, g] ↦ p · g`
  (`TauCeti.PrincipalBundle.IsContMDiffReduction.extendDiffeomorph`).

Conversely, the image of a `C^n` map to `P` from a `C^n` principal `H`-bundle `Q` over the same
base, equivariant along `H → G`, is a `C^n` reduction
(`TauCeti.PrincipalBundle.isContMDiffReduction_range`).

The only reduction to `G` is all of `P`
(`TauCeti.PrincipalBundle.isContMDiffReduction_top_iff`), and the reductions to the trivial subgroup
are the images of the `C^n` global sections of `P`
(`TauCeti.PrincipalBundle.isContMDiffReduction_bot_iff`).

## Main definitions

* `TauCeti.PrincipalBundle.IsContMDiffReduction IB IG n H S`: `S` is a `C^n` reduction of the
  structure group of `P` to `H`.
* `TauCeti.PrincipalBundle.IsContMDiffReduction.fiberBundle`: the bundle of the points of `S`.
* `TauCeti.PrincipalBundle.IsContMDiffReduction.extendDiffeomorph`: the diffeomorphism from the
  extension of the reduced bundle along `H → G` onto `P`.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter I, §5 (reduction of the structure group).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.13.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Set TauCeti.ManifoldTotalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.PrincipalBundle

section Defs

variable {𝕜 B G : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners 𝕜 EB HB) [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  (IG : ModelWithCorners 𝕜 EG HG) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- A set `S` of points of a principal `G`-bundle `P` is a **`C^n` reduction of the structure
group** to the subgroup `H` when the right action carries `S` into itself by exactly the elements of
`H`, and `S` has a `C^n` local section over an open neighbourhood of every point of the base. -/
structure IsContMDiffReduction (n : ℕ∞ω) (H : Subgroup G) (S : Set (TotalSpace G P)) : Prop where
  /-- The elements of `G` carrying a point of `S` to a point of `S` are the elements of `H`. -/
  op_smul_mem_iff : ∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H
  /-- Near every point of the base, `S` has a `C^n` local section. -/
  exists_contMDiffOn_section : ∀ b₀ : B, ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ τ : ∀ b, P b,
    (∀ b ∈ U, (⟨b, τ b⟩ : TotalSpace G P) ∈ S) ∧
      ContMDiffOn IB (IB.prod IG) n (fun b ↦ homeomorph G P ⟨b, τ b⟩) U

namespace IsContMDiffReduction

variable {IB IG} {m n : ℕ∞ω} {H : Subgroup G} {S : Set (TotalSpace G P)}

/-- A `C^n` reduction is a `C^m` reduction for `m ≤ n`. -/
theorem of_le (h : IsContMDiffReduction IB IG n H S) (hmn : m ≤ n) :
    IsContMDiffReduction IB IG m H S where
  op_smul_mem_iff := h.op_smul_mem_iff
  exists_contMDiffOn_section b₀ :=
    let ⟨U, hU, hb, τ, hτS, hτ⟩ := h.exists_contMDiffOn_section b₀
    ⟨U, hU, hb, τ, hτS, hτ.of_le hmn⟩

/-- The subgroup `H` carries a reduction to `H` into itself. -/
theorem op_smul_mem (h : IsContMDiffReduction IB IG n H S) :
    ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S :=
  fun p hp g hg ↦ (h.op_smul_mem_iff p hp g).2 hg

/-- A reduction meets every fibre. -/
theorem exists_mk_mem (h : IsContMDiffReduction IB IG n H S) (b : B) :
    ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S :=
  let ⟨_, _, hb, τ, hτS, _⟩ := h.exists_contMDiffOn_section b
  ⟨τ b, hτS b hb⟩

/-- A `C^n` reduction has a continuous local section near every point of the base. -/
theorem exists_continuousOn_section (h : IsContMDiffReduction IB IG n H S) (b₀ : B) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ τ : ∀ b, P b,
      (∀ b ∈ U, (⟨b, τ b⟩ : TotalSpace G P) ∈ S) ∧
        ContinuousOn (fun b ↦ TotalSpace.mk' G b (τ b)) U :=
  let ⟨U, hU, hb, τ, hτS, hτ⟩ := h.exists_contMDiffOn_section b₀
  ⟨U, hU, hb, τ, hτS, ((homeomorph G P).comp_continuousOn_iff _ _).1 hτ.continuousOn⟩

/-- A `C^n` reduction is a locally trivial reduction. -/
theorem isLocallyTrivialReduction [PrincipalBundle G P] [IsTopologicalGroup G]
    (h : IsContMDiffReduction IB IG n H S) :
    IsLocallyTrivialReduction (TotalSpace.proj : TotalSpace G P → B) H S :=
  isLocallyTrivialReduction_of_forall_exists_section h.op_smul_mem_iff
    h.exists_continuousOn_section

end IsContMDiffReduction

variable {IB IG} {n : ℕ∞ω} {H : Subgroup G} {S : Set (TotalSpace G P)}

/-- **The only reduction to the whole group is the whole bundle.** -/
@[simp]
theorem isContMDiffReduction_top_iff [PrincipalBundle G P] [ContMDiffFiberBundle n G P IB IG] :
    IsContMDiffReduction IB IG n (⊤ : Subgroup G) S ↔ S = univ := by
  refine ⟨fun h ↦ eq_univ_of_forall fun ⟨b, p⟩ ↦ ?_, ?_⟩
  · obtain ⟨q, hq⟩ := h.exists_mk_mem b
    simpa only [TotalSpace.smul_mk, smul_division] using
      h.op_smul_mem _ hq (division G q p) (Subgroup.mem_top _)
  · rintro rfl
    have := fun b ↦ nonempty_fiber_of_nonempty G P b
    refine ⟨fun _ _ _ ↦ by simp, fun b₀ ↦ ⟨(trivializationAt G P b₀).baseSet,
      (trivializationAt G P b₀).open_baseSet, mem_baseSet_trivializationAt G P b₀,
      fun b ↦ (trivializationAt G P b₀).symm b 1, fun _ _ ↦ mem_univ _, ?_⟩⟩
    simpa only [preferredSection_def] using
      contMDiffOn_preferredSection (n := n) (G := G) (P := P) (IB := IB) (IG := IG) b₀

/-- **Reductions to the trivial subgroup are global sections.** A set of points of `P` is a `C^n`
reduction to the trivial subgroup exactly when it is the image of a `C^n` global section. -/
theorem isContMDiffReduction_bot_iff [PrincipalBundle G P] :
    IsContMDiffReduction IB IG n (⊥ : Subgroup G) S ↔
      ∃ σ : ∀ b, P b, ContMDiff IB (IB.prod IG) n (fun b ↦ homeomorph G P ⟨b, σ b⟩) ∧
        S = range fun b ↦ (⟨b, σ b⟩ : TotalSpace G P) := by
  constructor
  · intro h
    -- Each fibre of `S` is a single point.
    have huniq {b : B} {p q : P b} (hp : (⟨b, p⟩ : TotalSpace G P) ∈ S)
        (hq : (⟨b, q⟩ : TotalSpace G P) ∈ S) : p = q := by
      have hpq := (h.op_smul_mem_iff _ hp (division G p q)).1 <| by
        rwa [TotalSpace.smul_mk, smul_division]
      rw [← smul_division (G := G) p q, Subgroup.mem_bot.1 hpq, op_one, one_smul]
    choose σ hσ using h.exists_mk_mem
    refine ⟨σ, fun b₀ ↦ ?_, ext fun ⟨b, p⟩ ↦ ⟨fun hp ↦ ⟨b, by rw [huniq hp (hσ b)]⟩, ?_⟩⟩
    · obtain ⟨U, hU, hb, τ, hτS, hτ⟩ := h.exists_contMDiffOn_section b₀
      refine (hτ.contMDiffAt (hU.mem_nhds hb)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hb] with b hb
      rw [huniq (hσ b) (hτS b hb)]
    · rintro ⟨b, hb⟩
      exact hb ▸ hσ b
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨?_, fun b₀ ↦ ⟨univ, isOpen_univ, mem_univ _, σ, fun b _ ↦ mem_range_self b,
      hσ.contMDiffOn⟩⟩
    rintro _ ⟨b, rfl⟩ g
    rw [Subgroup.mem_bot, TotalSpace.smul_mk]
    refine ⟨?_, fun hg ↦ ⟨b, by rw [hg, op_one, one_smul]⟩⟩
    rintro ⟨b', hb'⟩
    obtain rfl : b' = b := congrArg TotalSpace.proj hb'
    rw [← op_smul_eq_op_smul_iff (x := σ b'), op_one, one_smul]
    exact (TotalSpace.mk_injective _ hb').symm

/-- **The image of a principal `H`-bundle is a reduction.** Let `Q` be a `C^n` principal
`H`-bundle over the base of `P`, and `φ : Q → P` a `C^n` map of fibres which is equivariant along
the inclusion of `H` into `G`. Then the image of `φ` is a `C^n` reduction to `H`. -/
theorem isContMDiffReduction_range [PrincipalBundle G P]
    {EH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] {HH : Type*} [TopologicalSpace HH]
    {IH : ModelWithCorners 𝕜 EH HH} [ChartedSpace HH H]
    {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
    [ContMDiffFiberBundle n H Q IB IH] {φ : ∀ b, Q b → P b}
    (hφ : ∀ b (q : Q b) (h : H), φ b (op h • q) = op (h : G) • φ b q)
    (hφc : ContMDiff (IB.prod IH) (IB.prod IG) n (fiberwiseMap (F := H) (F' := G) φ)) :
    IsContMDiffReduction IB IG n H
      (range fun q : TotalSpace H Q ↦ (⟨q.proj, φ q.proj q.snd⟩ : TotalSpace G P)) where
  op_smul_mem_iff := by
    rintro _ ⟨⟨b, q⟩, rfl⟩ g
    dsimp only
    rw [TotalSpace.smul_mk]
    refine ⟨?_, fun hg ↦ ⟨⟨b, op (⟨g, hg⟩ : H) • q⟩, by simp only [hφ]⟩⟩
    rintro ⟨⟨b', q'⟩, hq'⟩
    obtain rfl : b' = b := congrArg TotalSpace.proj hq'
    have hg := TotalSpace.mk_injective _ hq'
    rw [← smul_division (G := H) q q', hφ, op_smul_eq_op_smul_iff] at hg
    exact hg ▸ (division H q q').property
  exists_contMDiffOn_section b₀ := by
    have := fun b ↦ nonempty_fiber_of_nonempty H Q b
    refine ⟨(trivializationAt H Q b₀).baseSet, (trivializationAt H Q b₀).open_baseSet,
      mem_baseSet_trivializationAt H Q b₀, fun b ↦ φ b ((trivializationAt H Q b₀).symm b 1),
      fun b _ ↦ ⟨⟨b, _⟩, rfl⟩, ?_⟩
    exact (hφc.comp_contMDiffOn (contMDiffOn_preferredSection b₀)).congr fun b _ ↦ by
      rw [Function.comp_apply, preferredSection_def, fiberwiseMap_homeomorph]

end Defs

/-! ### The principal bundle of a reduction -/

namespace IsContMDiffReduction

section Bundle

variable {𝕜 B G : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  {n : ℕ∞ω} {H : Subgroup G} {S : Set (TotalSpace G P)}

/-- Local sections of a `C^n` reduction near every point of the base which are `C^n` as sections
of `P`. -/
private def sectionAtlas (h : IsContMDiffReduction IB IG n H S) :
    SectionAtlas H (ReductionFiber S) where
  baseSet b₀ := (h.exists_contMDiffOn_section b₀).choose
  isOpen_baseSet b₀ := (h.exists_contMDiffOn_section b₀).choose_spec.1
  mem_baseSet b₀ := (h.exists_contMDiffOn_section b₀).choose_spec.2.1
  sectionAt b₀ b hb := ⟨(h.exists_contMDiffOn_section b₀).choose_spec.2.2.choose b,
    (h.exists_contMDiffOn_section b₀).choose_spec.2.2.choose_spec.1 b hb⟩
  continuous_sectionAt b₀ := (isInducing_totalSpaceMk_reductionFiber_val H S).continuous_iff.2 <|
    continuousOn_iff_continuous_domRestrict.1 <|
      ((homeomorph G P).comp_continuousOn_iff _ _).1
      (h.exists_contMDiffOn_section b₀).choose_spec.2.2.choose_spec.2.continuousOn

/-- The local sections of `sectionAtlas` are `C^n` as sections of `P`. -/
private theorem contMDiffOn_extendSection_val (h : IsContMDiffReduction IB IG n H S) (b₀ : B) :
    ContMDiffOn IB (IB.prod IG) n
      (fun b ↦ homeomorph G P ⟨b, (h.sectionAtlas.extendSection b₀ b).val⟩)
      (h.sectionAtlas.baseSet b₀) :=
  (h.exists_contMDiffOn_section b₀).choose_spec.2.2.choose_spec.2.congr
    fun b (hb : b ∈ h.sectionAtlas.baseSet b₀) ↦ by
      rw [h.sectionAtlas.extendSection_of_mem hb]
      simp only [sectionAtlas]

variable [PrincipalBundle G P] [IsTopologicalGroup G]

/-- **The bundle of a `C^n` reduction**: the points of `S`, as a fibre bundle with fibre `H` whose
atlas is that of `C^n` local sections of `S`. -/
@[instance_reducible]
def fiberBundle (h : IsContMDiffReduction IB IG n H S) : FiberBundle H (ReductionFiber S) :=
  letI := reductionFiberBundle h.isLocallyTrivialReduction
  letI := reductionFiberMulAction h.op_smul_mem
  haveI := principalBundle_reductionFiber h.isLocallyTrivialReduction h.op_smul_mem
  h.sectionAtlas.fiberBundle

/-- The points of a `C^n` reduction to `H` form a principal `H`-bundle. -/
theorem principalBundle (h : IsContMDiffReduction IB IG n H S) :
    letI := h.fiberBundle
    letI := reductionFiberMulAction h.op_smul_mem
    PrincipalBundle H (ReductionFiber S) :=
  letI := reductionFiberBundle h.isLocallyTrivialReduction
  letI := reductionFiberMulAction h.op_smul_mem
  haveI := principalBundle_reductionFiber h.isLocallyTrivialReduction h.op_smul_mem
  h.sectionAtlas.principalBundle

end Bundle

section Smooth

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsTopologicalGroup G]
  {n : ℕ∞ω} {H : Subgroup G} {S : Set (TotalSpace G P)}
  [FiniteDimensional ℝ EG] [IG.Boundaryless] [LieGroup IG ∞ G] [ENat.LEInfty n]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (h : IsContMDiffReduction IB IG n H S) (d : Lie.EmbeddedLieSubgroupData IG H E')

/-- **A `C^n` reduction is a `C^n` principal bundle**, `n ≤ ∞`, for the smooth structure of `H` as
an embedded Lie subgroup of `G`. -/
theorem contMDiffFiberBundle :
    letI := d.chartedSpace
    letI := h.fiberBundle
    ContMDiffFiberBundle n H (ReductionFiber S) IB 𝓘(ℝ, E') := by
  let _ := d.chartedSpace
  have := d.lieGroup
  let _ := reductionFiberBundle h.isLocallyTrivialReduction
  let _ := reductionFiberMulAction h.op_smul_mem
  have := principalBundle_reductionFiber h.isLocallyTrivialReduction h.op_smul_mem
  exact h.sectionAtlas.contMDiffFiberBundle_of_equivariant
    (d.isSmoothEmbedding_subtypeVal.of_le ENat.LEInfty.out)
    (fun b p g ↦ coe_reductionFiberMulAction_smul h.op_smul_mem (op g) p)
    h.contMDiffOn_extendSection_val

/-- The local sections of `sectionAtlas` are `C^n` as sections of the bundle of the reduction. -/
private theorem contMDiffOn_extendSection (b₀ : B) :
    letI := d.chartedSpace
    letI := h.fiberBundle
    ContMDiffOn IB (IB.prod 𝓘(ℝ, E')) n
      (fun b ↦ homeomorph H (ReductionFiber S) ⟨b, h.sectionAtlas.extendSection b₀ b⟩)
      (h.sectionAtlas.baseSet b₀) := by
  have hS := h.contMDiffFiberBundle d
  let _ := d.chartedSpace
  let _ := reductionFiberBundle h.isLocallyTrivialReduction
  let _ := reductionFiberMulAction h.op_smul_mem
  have := principalBundle_reductionFiber h.isLocallyTrivialReduction h.op_smul_mem
  exact h.sectionAtlas.contMDiffOn_extendSection hS b₀

/-- **The inclusion of a `C^n` reduction into `P` is `C^n`.** -/
theorem contMDiff_fiberwiseMap_val :
    letI := d.chartedSpace
    letI := h.fiberBundle
    ContMDiff (IB.prod 𝓘(ℝ, E')) (IB.prod IG) n
      (fiberwiseMap (F := H) (F' := G) fun b (p : ReductionFiber S b) ↦ p.val) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  let _ := reductionFiberBundle h.isLocallyTrivialReduction
  let _ := reductionFiberMulAction h.op_smul_mem
  have := principalBundle_reductionFiber h.isLocallyTrivialReduction h.op_smul_mem
  exact h.sectionAtlas.contMDiff_fiberwiseMap_of_equivariant
    (d.isSmoothEmbedding_subtypeVal.of_le ENat.LEInfty.out)
    (fun b p g ↦ coe_reductionFiberMulAction_smul h.op_smul_mem (op g) p)
    h.contMDiffOn_extendSection_val

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {f : M → B} {p : ∀ x, ReductionFiber S (f x)} {s : Set M} {x₀ : M}

/-- **Smooth maps into a reduction.** A map into the bundle of a `C^n` reduction of `P` is `C^n`
within a set at a point exactly when it is so as a map into `P`. -/
theorem contMDiffWithinAt_totalSpace_iff :
    letI := d.chartedSpace
    letI := h.fiberBundle
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, E')) n
        (fun x ↦ homeomorph H (ReductionFiber S) ⟨f x, p x⟩) s x₀ ↔
      ContMDiffWithinAt IM (IB.prod IG) n (fun x ↦ homeomorph G P ⟨f x, (p x).val⟩) s x₀ := by
  have hval := h.contMDiff_fiberwiseMap_val d
  have hσ := h.contMDiffOn_extendSection d (f x₀)
  let _ := d.chartedSpace
  have := d.lieGroup
  let _ := h.fiberBundle
  let _ := reductionFiberMulAction h.op_smul_mem
  have := h.principalBundle
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · simpa only [Function.comp_def, fiberwiseMap_homeomorph] using
      hval.contMDiffAt.comp_contMDiffWithinAt x₀ hp
  have hf : ContMDiffWithinAt IM IB n f s x₀ := (ManifoldTotalSpace.contMDiffWithinAt_iff.1 hp).1
  have hb₀ := (h.sectionAtlas.isOpen_baseSet (f x₀)).mem_nhds (h.sectionAtlas.mem_baseSet (f x₀))
  -- The quotient of the map by a `C^n` local section of the reduction is `C^n` in `G`, so in `H`.
  have hdiv : ContMDiffWithinAt IM 𝓘(ℝ, E') n
      (fun x ↦ division H (h.sectionAtlas.extendSection (f x₀) (f x)) (p x)) s x₀ :=
    (d.isSmoothEmbedding_subtypeVal.of_le ENat.LEInfty.out).contMDiffWithinAt_iff_comp.2 <|
      ((((h.contMDiffOn_extendSection_val (f x₀)).contMDiffAt hb₀).comp_contMDiffWithinAt x₀
        hf).division hp).congr (fun x _ ↦ coe_division_reductionFiber h.op_smul_mem _ _)
          (coe_division_reductionFiber h.op_smul_mem _ _)
  simpa only [smul_division] using
    ((hσ.contMDiffAt hb₀).comp_contMDiffWithinAt x₀ hf).totalSpaceMk_smul hdiv

/-- A map into the bundle of a `C^n` reduction of `P` is `C^n` at a point exactly when it is so as a
map into `P`. -/
theorem contMDiffAt_totalSpace_iff :
    letI := d.chartedSpace
    letI := h.fiberBundle
    ContMDiffAt IM (IB.prod 𝓘(ℝ, E')) n
        (fun x ↦ homeomorph H (ReductionFiber S) ⟨f x, p x⟩) x₀ ↔
      ContMDiffAt IM (IB.prod IG) n (fun x ↦ homeomorph G P ⟨f x, (p x).val⟩) x₀ :=
  h.contMDiffWithinAt_totalSpace_iff d

/-- A map into the bundle of a `C^n` reduction of `P` is `C^n` on a set exactly when it is so as a
map into `P`. -/
theorem contMDiffOn_totalSpace_iff :
    letI := d.chartedSpace
    letI := h.fiberBundle
    ContMDiffOn IM (IB.prod 𝓘(ℝ, E')) n
        (fun x ↦ homeomorph H (ReductionFiber S) ⟨f x, p x⟩) s ↔
      ContMDiffOn IM (IB.prod IG) n (fun x ↦ homeomorph G P ⟨f x, (p x).val⟩) s :=
  forall₂_congr fun _ _ ↦ h.contMDiffWithinAt_totalSpace_iff d

/-- A map into the bundle of a `C^n` reduction of `P` is `C^n` exactly when it is so as a map into
`P`. -/
theorem contMDiff_totalSpace_iff :
    letI := d.chartedSpace
    letI := h.fiberBundle
    ContMDiff IM (IB.prod 𝓘(ℝ, E')) n
        (fun x ↦ homeomorph H (ReductionFiber S) ⟨f x, p x⟩) ↔
      ContMDiff IM (IB.prod IG) n (fun x ↦ homeomorph G P ⟨f x, (p x).val⟩) :=
  forall_congr' fun _ ↦ h.contMDiffAt_totalSpace_iff d

/-! ### A reduction induces the original bundle -/

/-- **A reduction induces the original bundle.** The extension of the bundle of a `C^n` reduction of
`P` along the inclusion of `H` into `G` is `C^n` diffeomorphic to `P`, by `[p, g] ↦ p · g`. -/
def extendDiffeomorph :
    letI := h.fiberBundle
    letI := reductionFiberMulAction h.op_smul_mem
    haveI := h.principalBundle
    ManifoldTotalSpace G (Extend (ReductionFiber S) H.subtype continuous_subtypeVal)
      ≃ₘ^n⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P :=
  letI := d.chartedSpace
  haveI := d.lieGroup
  letI := h.fiberBundle
  letI := reductionFiberMulAction h.op_smul_mem
  haveI := h.principalBundle
  Extend.diffeomorphOfEquivariant (IG := 𝓘(ℝ, E')) H.subtype continuous_subtypeVal
    (fun b (p : ReductionFiber S b) ↦ p.val)
    (fun _ p g ↦ coe_reductionFiberMulAction_smul h.op_smul_mem (op g) p)
    ((h.contMDiff_fiberwiseMap_val d).congr fun x ↦
      (congrFun (fiberwiseMap_eq (F := H) (F' := G) fun b (p : ReductionFiber S b) ↦ p.val) x).symm)

/-- The diffeomorphism from the extension of a reduction onto `P` sends `[p, g]` to `p · g`. -/
@[simp]
theorem extendDiffeomorph_mk {b : B} (p : ReductionFiber S b) (g : G) :
    letI := h.fiberBundle
    letI := reductionFiberMulAction h.op_smul_mem
    haveI := h.principalBundle
    h.extendDiffeomorph d (homeomorph G _ ⟨b, Extend.mk H.subtype continuous_subtypeVal p g⟩) =
      homeomorph G P ⟨b, op g • p.val⟩ :=
  letI := d.chartedSpace
  haveI := d.lieGroup
  letI := h.fiberBundle
  letI := reductionFiberMulAction h.op_smul_mem
  haveI := h.principalBundle
  Extend.diffeomorphOfEquivariant_mk ..

/-- The diffeomorphism from the extension of a reduction onto `P` intertwines the right actions of
`G`. -/
@[simp]
theorem extendDiffeomorph_op_smul (g : G) :
    letI := h.fiberBundle
    letI := reductionFiberMulAction h.op_smul_mem
    haveI := h.principalBundle
    letI (b : B) := Extend.instMulActionOp (P := ReductionFiber S) H.subtype
      continuous_subtypeVal b
    ∀ x : ManifoldTotalSpace G (Extend (ReductionFiber S) H.subtype continuous_subtypeVal),
      h.extendDiffeomorph d (op g • x) = op g • h.extendDiffeomorph d x :=
  letI := d.chartedSpace
  haveI := d.lieGroup
  letI := h.fiberBundle
  letI := reductionFiberMulAction h.op_smul_mem
  haveI := h.principalBundle
  Extend.diffeomorphOfEquivariant_op_smul _ _ _ _ _ g

/-- The inverse of the diffeomorphism from the extension of a reduction onto `P` sends a point `p`
of the reduction to `[p, 1]`. -/
@[simp]
theorem extendDiffeomorph_symm_coe {b : B} (p : ReductionFiber S b) :
    letI := h.fiberBundle
    letI := reductionFiberMulAction h.op_smul_mem
    haveI := h.principalBundle
    (h.extendDiffeomorph d).symm (homeomorph G P ⟨b, p.val⟩) =
      homeomorph G _ ⟨b, Extend.inl H.subtype continuous_subtypeVal p⟩ :=
  letI := d.chartedSpace
  haveI := d.lieGroup
  letI := h.fiberBundle
  letI := reductionFiberMulAction h.op_smul_mem
  haveI := h.principalBundle
  Extend.diffeomorphOfEquivariant_symm_inl (φ := fun b (p : ReductionFiber S b) ↦ p.val) ..

/-- The inverse of the diffeomorphism from the extension of a reduction onto `P` intertwines the
right actions of `G`. -/
@[simp]
theorem extendDiffeomorph_symm_op_smul (g : G) (x : ManifoldTotalSpace G P) :
    letI := h.fiberBundle
    letI := reductionFiberMulAction h.op_smul_mem
    haveI := h.principalBundle
    letI (b : B) := Extend.instMulActionOp (P := ReductionFiber S) H.subtype
      continuous_subtypeVal b
    (h.extendDiffeomorph d).symm (op g • x) = op g • (h.extendDiffeomorph d).symm x :=
  letI := d.chartedSpace
  haveI := d.lieGroup
  letI := h.fiberBundle
  letI := reductionFiberMulAction h.op_smul_mem
  haveI := h.principalBundle
  Extend.diffeomorphOfEquivariant_symm_op_smul _ _ _ _ _ g x

end Smooth

end IsContMDiffReduction

end TauCeti.PrincipalBundle
