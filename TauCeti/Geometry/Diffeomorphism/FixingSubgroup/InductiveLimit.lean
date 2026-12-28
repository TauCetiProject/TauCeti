/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.CompactSupport
public import TauCeti.Topology.Algebra.Group.Coinduced
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Algebra.GroupAction.FineTopology

/-!
# The inductive limit topology on compactly supported diffeomorphisms

Let `G` be a group of `C^n` diffeomorphisms of a manifold `M`, for instance the compactly supported
ones, or those which preserve a symplectic form and are joined to the identity by a compactly
supported isotopy. For a compact set `K ⊆ M`, the elements of `G` equal to the identity outside `K`
form the **stage** `G_K = G ∩ Diff_K(M)`, a topological group for the weak Whitney topology. This
file gives `G` the inductive limit topology of its stages, taken in the category of topological
groups (`Diffeomorph.compactSupportTopology G`): the finest group topology for which every
inclusion `G_K → G` is continuous.

The limit is taken among topological groups because the finest topology, without regard to the
group structure, is of no use here: the multiplication of the group of compactly supported
diffeomorphisms of a noncompact manifold is not continuous for it. The price is that continuity on
every stage does not imply continuity on `G` for an arbitrary map out of `G`. It does for
homomorphisms to topological groups (`Diffeomorph.continuous_compactSupportTopology_iff`), which is
the form in which the topology is used, for instance for the flux homomorphism.

The properties expected of an inductive limit topology hold.

* **Stages keep their topology.** Every stage is embedded in `G` with its weak Whitney topology
  (`Diffeomorph.isEmbedding_compactSupportStage`), and `G` is Hausdorff
  (`Diffeomorph.t2Space_compactSupportTopology`). Both follow by comparison with the weak
  Whitney group topology on all diffeomorphisms (`Diffeomorph.weakWhitneyGroupTopology`), for which
  the inclusion of `G` is continuous (`Diffeomorph.continuous_compactSupportTopology_subtypeVal`).
  If all elements of `G` are the identity outside one compact set `K`, the inductive limit topology
  is the weak Whitney topology
  (`Diffeomorph.isEmbedding_compactSupportTopology_toContMDiffMap_of_le_fixingSubgroup`); in
  particular this holds for the group `Diff_K(M)` itself
  (`Diffeomorph.compactSupportTopology_fixingSubgroup_compl`).
* **Independence of the exhaustion.** The stages of any family of compact sets which is cofinal
  among the compact sets determine the topology
  (`Diffeomorph.continuous_compactSupportTopology_iff_of_cofinal`).
  For compact `M` it is the weak Whitney topology
  (`Diffeomorph.isEmbedding_compactSupportTopology_toContMDiffMap`).
* **Compact families have common compact support.** Let `M` be σ-compact. A family of compactly
  supported elements of `G` parametrized by a compact space is continuous exactly when it is
  continuous for the weak Whitney topology *and* all its members are the identity outside one
  compact set (`Diffeomorph.continuous_compactSupportTopology_iff_exists_isCompact`). In particular
  the paths of compactly supported elements of `G` are the weak Whitney paths of common compact
  support. This is what distinguishes the topology from the weak Whitney topology, for which
  supports may escape to infinity along a path.

## Main definitions

* `Diffeomorph.compactSupportStage G K`: the inclusion of the stage of `K` into `G`.
* `Diffeomorph.compactSupportTopology G`: the inductive limit topology on `G`. It is a scoped
  instance in `TauCeti.DiffeomorphCompactSupport`.
* `Diffeomorph.compactSupportGroupTopology G`: the same topology as a `GroupTopology`, the finest
  one making the inclusions of the stages continuous
  (`Diffeomorph.compactSupportGroupTopology_le_iff`, `Diffeomorph.compactSupportTopology_le_iff`).

## Main results

* `Diffeomorph.isHomeomorph_compactSupportStage_univ`: on a compact manifold the stage at the whole
  manifold is `G` with its weak Whitney topology.
* `Diffeomorph.continuous_inclusion_compactSupportTopology`: the inclusion of a smaller group of
  diffeomorphisms is continuous for the inductive limit topologies.
* `Diffeomorph.exists_path_subgroupOf_fixingSubgroup`: a path of compactly supported diffeomorphisms
  from the identity is a path in the stage at some compact set.
* `Diffeomorph.exists_path_subgroupOf_fixingSubgroup_of_forall_mem`: a path from the identity all
  of whose points are the identity outside `K` is a path in the stage at `K`.

## References

* N. Tatsuuma, H. Shimomura and T. Hirai, *On group topologies and unitary representations of
  inductive limits of topological groups and the case of the group of diffeomorphisms*, J. Math.
  Kyoto Univ. 38 (1998), 551–578.
* A. Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997, Chapter 1.
-/

public section

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.FixingSubgroupWeakWhitney

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The inclusion into a group `G` of diffeomorphisms of its **stage** at `K`, the subgroup of the
elements of `G` which are the identity outside `K`. The stage is written as a subgroup of
`Diffeomorph.fixingSubgroup Kᶜ`, from which it takes its weak Whitney topology. -/
def compactSupportStage (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M)) (K : Set M) :
    G.subgroupOf (fixingSubgroup (I := I) (n := n) Kᶜ) →* G :=
  ((fixingSubgroup (I := I) (n := n) Kᶜ).subtype.comp (Subgroup.subtype _)).codRestrict G
    fun f ↦ f.property

/-- The inclusion of a stage does not change the diffeomorphism. -/
@[simp]
theorem coe_compactSupportStage (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M)) (K : Set M)
    (f : G.subgroupOf (fixingSubgroup (I := I) (n := n) Kᶜ)) :
    (compactSupportStage G K f : M ≃ₘ^n⟮I, I⟯ M) = f.val.val := (rfl)

/-- An element of `G` comes from the stage at `K` exactly when it is the identity outside `K`. -/
theorem mem_range_compactSupportStage {G : Subgroup (M ≃ₘ^n⟮I, I⟯ M)} {K : Set M} {f : G} :
    f ∈ (compactSupportStage G K).range ↔ (f : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ :=
  ⟨by rintro ⟨g, rfl⟩; exact g.val.property, fun hf ↦ ⟨⟨⟨f, hf⟩, f.property⟩, rfl⟩⟩

variable [IsManifold I n M]

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- For compact `M`, the stage at the whole manifold is all of `G`, and its inclusion is a
homeomorphism onto `G` with its weak Whitney topology. So statements about a single stage apply to
`G` itself. -/
theorem isHomeomorph_compactSupportStage_univ [CompactSpace M] (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M)) :
    IsHomeomorph (compactSupportStage G univ) := by
  have hG : IsEmbedding fun f : G ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
    isEmbedding_toContMDiffMap.comp .subtypeVal
  have hstage : IsEmbedding ((fun f : G ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) ∘
      compactSupportStage G univ) :=
    isEmbedding_subgroupOf_fixingSubgroup_toContMDiffMap G univᶜ
  exact isHomeomorph_iff_isEmbedding_surjective.2
    ⟨hG.of_comp_iff.1 hstage, fun f ↦ ⟨⟨⟨f, by simp⟩, f.property⟩, rfl⟩⟩

/-- The inductive limit topology on a group `G` of diffeomorphisms, bundled with the proof that it
is a group topology: the finest group topology for which the inclusions of the stages are continuous
(`Diffeomorph.compactSupportGroupTopology_le_iff`). See `Diffeomorph.compactSupportTopology`. -/
def compactSupportGroupTopology (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M)) : GroupTopology G :=
  .coinduced fun f : Σ K : Compacts M, G.subgroupOf (fixingSubgroup (I := I) (n := n) (K : Set M)ᶜ)
    ↦ compactSupportStage G f.1 f.2

/-- The **inductive limit topology** on a group `G` of diffeomorphisms: the finest group topology
for which the inclusions of the stages `G ∩ Diff_K(M)`, `K` compact, are continuous, where the
stages carry the weak Whitney topology. It is meant for groups of compactly supported
diffeomorphisms. -/
@[instance_reducible]
def compactSupportTopology (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M)) : TopologicalSpace G :=
  (compactSupportGroupTopology G).toTopologicalSpace

/-- The topology of the bundled group topology is the inductive limit topology. -/
@[simp]
theorem toTopologicalSpace_compactSupportGroupTopology (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M)) :
    (compactSupportGroupTopology G).toTopologicalSpace = compactSupportTopology G := (rfl)

scoped[TauCeti.DiffeomorphCompactSupport] attribute [instance] Diffeomorph.compactSupportTopology

open scoped TauCeti.DiffeomorphCompactSupport

variable (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M))

/-- The inductive limit topology is a group topology. -/
theorem isTopologicalGroup_compactSupportTopology : IsTopologicalGroup G :=
  (compactSupportGroupTopology G).toIsTopologicalGroup

scoped[TauCeti.DiffeomorphCompactSupport] attribute [instance]
  Diffeomorph.isTopologicalGroup_compactSupportTopology

/-- The inclusion of the stage at a compact set is continuous. -/
theorem continuous_compactSupportStage {K : Set M} (hK : IsCompact K) :
    Continuous (compactSupportStage G K) :=
  (GroupTopology.coinduced_continuous fun f : Σ K : Compacts M,
    G.subgroupOf (fixingSubgroup (I := I) (n := n) (K : Set M)ᶜ) ↦
      compactSupportStage G f.1 f.2).comp (continuous_sigmaMk (i := (⟨K, hK⟩ : Compacts M)))

variable {G}

/-- **The inductive limit topology is the finest group topology making the stages continuous.** A
group topology on `G` is coarser than the inductive limit topology exactly when the inclusion of the
stage at every compact set is continuous for it. -/
theorem compactSupportGroupTopology_le_iff {t : GroupTopology G} :
    compactSupportGroupTopology G ≤ t ↔
      ∀ K : Set M, IsCompact K → Continuous[_, t.toTopologicalSpace] (compactSupportStage G K) := by
  let := t.toTopologicalSpace
  refine GroupTopology.coinduced_le_iff.trans (continuous_sigma_iff.trans ?_)
  exact ⟨fun h K hK ↦ h ⟨K, hK⟩, fun h K ↦ h K K.isCompact⟩

/-- The unbundled form of `Diffeomorph.compactSupportGroupTopology_le_iff`: a topology `t` for which
`G` is a topological group is coarser than the inductive limit topology exactly when the inclusion
of the stage at every compact set is continuous for `t`. -/
theorem compactSupportTopology_le_iff {t : TopologicalSpace G} (ht : @IsTopologicalGroup G t _) :
    compactSupportTopology G ≤ t ↔
      ∀ K : Set M, IsCompact K → Continuous[_, t] (compactSupportStage G K) :=
  GroupTopology.toTopologicalSpace_le.trans
    (compactSupportGroupTopology_le_iff (t := ⟨t, ht⟩))

/-- **The universal property.** A homomorphism from `G` to a topological group is continuous for
the inductive limit topology exactly when its restriction to every stage is continuous for the weak
Whitney topology. -/
theorem continuous_compactSupportTopology_iff {A F : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [FunLike F G A] [MonoidHomClass F G A] (g : F) :
    Continuous g ↔ ∀ K : Set M, IsCompact K → Continuous (g ∘ compactSupportStage G K) := by
  refine (GroupTopology.continuous_coinduced_dom g).trans (continuous_sigma_iff.trans ?_)
  exact ⟨fun h K hK ↦ h ⟨K, hK⟩, fun h K ↦ h K K.isCompact⟩

/-- **Independence of the exhaustion.** Let `K i` be compact sets such that every compact set lies
in one of them, for instance the terms of a compact exhaustion. A homomorphism from `G` to a
topological group is continuous for the inductive limit topology as soon as its restrictions to
the stages of the `K i` are continuous. -/
theorem continuous_compactSupportTopology_iff_of_cofinal {ι : Type*} {K : ι → Set M}
    (hK : ∀ i, IsCompact (K i)) (hcof : ∀ L, IsCompact L → ∃ i, L ⊆ K i)
    {A F : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [FunLike F G A]
    [MonoidHomClass F G A] (g : F) :
    Continuous g ↔ ∀ i, Continuous (g ∘ compactSupportStage G (K i)) := by
  refine (continuous_compactSupportTopology_iff g).trans ⟨fun h i ↦ h _ (hK i), fun h L hL ↦ ?_⟩
  -- The stage at `L` is included in the stage at some `K i`.
  obtain ⟨i, hi⟩ := hcof L hL
  have hle := compl_subset_compl.2 hi
  refine (h i).comp (Continuous.subtype_mk
    ((isEmbedding_inclusion_fixingSubgroup (I := I) (n := n) hle).continuous.comp
      continuous_subtypeVal) fun f ↦ f.property)

/-- The inclusion of a smaller group of diffeomorphisms into a larger one is continuous for the
inductive limit topologies. -/
theorem continuous_inclusion_compactSupportTopology {G' : Subgroup (M ≃ₘ^n⟮I, I⟯ M)}
    (h : G ≤ G') : Continuous (Subgroup.inclusion h) := by
  refine (continuous_compactSupportTopology_iff _).2 fun K hK ↦ ?_
  -- On the stage at `K`, the inclusion factors through the stage of `G'` at `K`.
  have hcomp : Subgroup.inclusion h ∘ compactSupportStage G K =
      compactSupportStage G' K ∘ fun f ↦ ⟨f.val, h f.property⟩ := by
    funext f
    ext
    simp
  rw [hcomp]
  exact (continuous_compactSupportStage G' hK).comp (continuous_subtypeVal.subtype_mk _)

/-- A family of elements of `G` which are all the identity outside one compact set `K` is continuous
for the inductive limit topology if it is continuous for the weak Whitney topology. -/
theorem continuous_compactSupportTopology_of_forall_mem_fixingSubgroup {Y : Type*}
    {_ : TopologicalSpace Y} {K : Set M} (hK : IsCompact K) {u : Y → G}
    (hu : ∀ y, (u y : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ)
    (h : Continuous fun y ↦ (u y : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) : Continuous u := by
  -- The family factors through the stage at `K`.
  exact (continuous_compactSupportStage G hK).comp (f := fun y ↦ ⟨⟨u y, hu y⟩, (u y).property⟩)
    ((continuous_fixingSubgroup_iff.2 h).subtype_mk _)

variable [LocallyCompactSpace E] [T2Space M]

variable (G) in
/-- The inductive limit topology is finer than the topology which `G` inherits from the weak Whitney
group topology on all diffeomorphisms: the inclusion of `G` is continuous. -/
theorem continuous_compactSupportTopology_subtypeVal :
    Continuous[_, weakWhitneyGroupTopology.toTopologicalSpace]
      (Subtype.val : G → M ≃ₘ^n⟮I, I⟯ M) := by
  let := (weakWhitneyGroupTopology (I := I) (M := M) (n := n)).toTopologicalSpace
  have := (weakWhitneyGroupTopology (I := I) (M := M) (n := n)).toIsTopologicalGroup
  refine (continuous_compactSupportTopology_iff G.subtype).2 fun K hK ↦
    continuous_weakWhitneyGroupTopology_iff.2 ?_
  have := isTopologicalGroup_fixingSubgroup_compl (I := I) (n := n) hK
  have hc := (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := n) Kᶜ).continuous
  exact ⟨hc.comp continuous_subtypeVal, hc.comp (continuous_inv.comp continuous_subtypeVal)⟩

/-- The inductive limit topology is finer than the weak Whitney topology: the underlying `C^n` map
depends continuously on the diffeomorphism. -/
theorem continuous_compactSupportTopology_toContMDiffMap :
    Continuous fun f : G ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap := by
  let := (weakWhitneyGroupTopology (I := I) (M := M) (n := n)).toTopologicalSpace
  exact continuous_weakWhitneyGroupTopology_toContMDiffMap.comp
    (continuous_compactSupportTopology_subtypeVal G)

variable (G) in
/-- **Stages keep their topology.** For compact `K`, the stage of `G` at `K`, with its weak Whitney
topology, is embedded in `G` with the inductive limit topology. -/
theorem isEmbedding_compactSupportStage {K : Set M} (hK : IsCompact K) :
    IsEmbedding (compactSupportStage G K) := by
  have hc : IsEmbedding ((fun f : G ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) ∘
      compactSupportStage G K) :=
    isEmbedding_subgroupOf_fixingSubgroup_toContMDiffMap G Kᶜ
  exact .of_comp (continuous_compactSupportStage G hK)
    continuous_compactSupportTopology_toContMDiffMap hc

variable (G) in
/-- The inductive limit topology is Hausdorff. -/
theorem t2Space_compactSupportTopology : T2Space G :=
  .of_injective_continuous (toContMDiffMap_injective.comp Subtype.val_injective)
    continuous_compactSupportTopology_toContMDiffMap

scoped[TauCeti.DiffeomorphCompactSupport] attribute [instance]
  Diffeomorph.t2Space_compactSupportTopology

/-- A family of elements of `G` which are all the identity outside one compact set `K` is continuous
for the inductive limit topology exactly when it is continuous for the weak Whitney topology. -/
theorem continuous_compactSupportTopology_iff_of_forall_mem_fixingSubgroup {Y : Type*}
    [TopologicalSpace Y] {K : Set M} (hK : IsCompact K) {u : Y → G}
    (hu : ∀ y, (u y : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ) :
    Continuous u ↔ Continuous fun y ↦ (u y : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
  ⟨continuous_compactSupportTopology_toContMDiffMap.comp,
    continuous_compactSupportTopology_of_forall_mem_fixingSubgroup hK hu⟩

/-- If all elements of `G` are the identity outside one compact set `K`, the inductive limit
topology is the weak Whitney topology. -/
theorem isEmbedding_compactSupportTopology_toContMDiffMap_of_le_fixingSubgroup {K : Set M}
    (hK : IsCompact K) (hG : G ≤ fixingSubgroup Kᶜ) :
    IsEmbedding fun f : G ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap := by
  refine ⟨⟨le_antisymm
    (continuous_iff_le_induced.1 continuous_compactSupportTopology_toContMDiffMap)
    (continuous_id_iff_le.1 ?_)⟩, toContMDiffMap_injective.comp Subtype.val_injective⟩
  exact continuous_compactSupportTopology_of_forall_mem_fixingSubgroup hK (fun f ↦ hG f.property)
    continuous_induced_dom

/-- On the group `Diff_K(M)` of the diffeomorphisms which are the identity outside a compact set
`K`, the inductive limit topology is the weak Whitney topology. So the two scoped instances
`Diffeomorph.compactSupportTopology` and `Diffeomorph.fixingSubgroupWeakWhitneyTopology` agree on
it, although not by definition. -/
theorem compactSupportTopology_fixingSubgroup_compl {K : Set M} (hK : IsCompact K) :
    compactSupportTopology (fixingSubgroup (I := I) (n := n) Kᶜ) =
      fixingSubgroupWeakWhitneyTopology Kᶜ := by
  rw [(isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := n) Kᶜ).eq_induced]
  exact (isEmbedding_compactSupportTopology_toContMDiffMap_of_le_fixingSubgroup hK
    le_rfl).eq_induced (tX := _)

variable (G) in
/-- On a compact manifold the inductive limit topology is the weak Whitney topology. -/
theorem isEmbedding_compactSupportTopology_toContMDiffMap [CompactSpace M] :
    IsEmbedding fun f : G ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
  isEmbedding_compactSupportTopology_toContMDiffMap_of_le_fixingSubgroup isCompact_univ
    fun f _ ↦ by simp

/-! ### Compact families -/

/-- **Compact sets for the inductive limit topology have common compact support.** Let `M` be
σ-compact, and let `C` be a subset of `G` which is compact for the inductive limit topology. If
every element of `C` is the identity outside some compact set, then there is one compact set outside
which all elements of `C` are the identity. -/
theorem exists_isCompact_forall_mem_fixingSubgroup [SigmaCompactSpace M]
    {C : Set G} (hC : IsCompact C)
    (hsupp : ∀ f ∈ C, ∃ K, IsCompact K ∧ (f : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ) :
    ∃ K, IsCompact K ∧ ∀ f ∈ C, (f : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have := ProperSpace.of_locallyCompactSpace 𝕜 (E := E)
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- An element of `G` acts on `M` as the diffeomorphism it is.
  have hsmul (f : G) (x : M) : f • x = (f : M ≃ₘ^n⟮I, I⟯ M) x := by
    rw [Subgroup.smul_def, smul_def]
  have hfix (K : Set M) (f : G) :
      f ∈ _root_.fixingSubgroup G Kᶜ ↔ (f : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ := by
    simp only [_root_.mem_fixingSubgroup_iff, hsmul, smul_def]
  -- Continuous images of `C`, stated before `G` gets a second topology.
  have himage {Y : Type _} {_ : TopologicalSpace Y} {f : G → Y} (hf : Continuous f) :
      IsCompact (f '' C) := hC.image hf
  -- The inductive limit topology is finer than the fine topology of the action on `M`.
  let tf := (TauCeti.MulAction.fineGroupTopology G M).toTopologicalSpace
  have hle : compactSupportTopology G ≤ tf := by
    refine (compactSupportTopology_le_iff
      (TauCeti.MulAction.fineGroupTopology G M).toIsTopologicalGroup).2 fun K hK ↦ ?_
    have := isTopologicalGroup_fixingSubgroup_compl (I := I) (n := n) hK
    have : IsTopologicalGroup (G.subgroupOf (fixingSubgroup (I := I) (n := n) Kᶜ)) :=
      inferInstance
    refine TauCeti.MulAction.continuous_fineGroupTopology_of_forall_mem_fixingSubgroup
      (h := compactSupportStage G K) hK (fun f ↦ (hfix K _).2 f.val.property) ?_
    simp only [hsmul, coe_compactSupportStage]
    exact (continuous_fixingSubgroup_eval Kᶜ).comp (continuous_subtypeVal.prodMap continuous_id)
  -- So `C`, its image under the identity, is compact for the fine topology.
  have hC' : @IsCompact G tf C := by simpa using himage (continuous_id_of_le hle)
  obtain ⟨K, hK, hCK⟩ := TauCeti.MulAction.exists_isCompact_subset_fixingSubgroup hC'
    fun f hf ↦ by simpa only [hfix] using hsupp f hf
  exact ⟨K, hK, fun f hf ↦ (hfix K f).1 (hCK hf)⟩

/-- **Compact families for the inductive limit topology.** Let `M` be σ-compact. A family of
elements of `G`, each the identity outside some compact set, which is parametrized by a compact
space is continuous for the inductive limit topology exactly when it is continuous for the weak
Whitney topology and all its members are the identity outside one compact set. With the unit
interval as the parameter space, this describes the paths of compactly supported elements of
`G`. -/
theorem continuous_compactSupportTopology_iff_exists_isCompact [SigmaCompactSpace M]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {u : Y → G}
    (hu : ∀ y, ∃ K, IsCompact K ∧ (u y : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ) :
    Continuous u ↔ (∃ K, IsCompact K ∧ ∀ y, (u y : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ) ∧
      Continuous fun y ↦ (u y : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap := by
  refine ⟨fun h ↦ ⟨?_, continuous_compactSupportTopology_toContMDiffMap.comp h⟩, ?_⟩
  · obtain ⟨K, hK, hKu⟩ := exists_isCompact_forall_mem_fixingSubgroup (isCompact_range h)
      (forall_mem_range.2 hu)
    exact ⟨K, hK, fun y ↦ hKu _ (mem_range_self y)⟩
  · rintro ⟨⟨K, hK, hKu⟩, h⟩
    exact continuous_compactSupportTopology_of_forall_mem_fixingSubgroup hK hKu h

/-- **Paths in a stage.** Let `G` be a group of diffeomorphisms contained in a group `G'`, for
instance `G' = G`. A path from the identity in `G`, continuous for the inductive limit topology, all
of whose points are the identity outside a given set `K`, is a path in the stage of `G'` at `K`,
with its weak Whitney topology. -/
theorem exists_path_subgroupOf_fixingSubgroup_of_forall_mem {G' : Subgroup (M ≃ₘ^n⟮I, I⟯ M)}
    (hGG' : G ≤ G') {K : Set M} {g : G} (γ : Path 1 g)
    (hγK : ∀ t, (γ t : M ≃ₘ^n⟮I, I⟯ M) ∈ fixingSubgroup Kᶜ)
    {g' : G'.subgroupOf (fixingSubgroup (I := I) (n := n) Kᶜ)} (hg' : g'.val.val = g) :
    ∃ γ' : Path 1 g', ∀ t, (γ' t).val.val = γ t := by
  have hγ : Continuous fun t ↦ (γ t : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
    continuous_compactSupportTopology_toContMDiffMap.comp γ.continuous
  exact ⟨{
    toFun := fun t ↦ ⟨⟨γ t, hγK t⟩, hGG' (γ t).property⟩
    continuous_toFun := (continuous_fixingSubgroup_iff.2 hγ).subtype_mk _
    source' := by ext; simp
    target' := by ext; simp [hg'] }, fun _ ↦ rfl⟩

/-- **Paths of compactly supported diffeomorphisms run in a stage.** Let `M` be σ-compact, and let
`G` be a group of compactly supported diffeomorphisms contained in a group `G'`, for instance
`G' = G`. A path from the identity in `G`, continuous for the inductive limit topology, is a path in
the stage of `G'` at some compact set `K`, with its weak Whitney topology. -/
theorem exists_path_subgroupOf_fixingSubgroup [SigmaCompactSpace M]
    {G' : Subgroup (M ≃ₘ^n⟮I, I⟯ M)} (hG : G ≤ compactSupportSubgroup I M n) (hGG' : G ≤ G')
    {g : G} (γ : Path 1 g) :
    ∃ K, IsCompact K ∧ ∃ (g' : G'.subgroupOf (fixingSubgroup (I := I) (n := n) Kᶜ))
      (γ' : Path 1 g'), g'.val.val = g ∧ ∀ t, (γ' t).val.val = γ t := by
  obtain ⟨⟨K, hK, hγK⟩, -⟩ := (continuous_compactSupportTopology_iff_exists_isCompact
    fun t ↦ mem_compactSupportSubgroup.1 (hG (γ t).property)).1 γ.continuous
  obtain ⟨γ', hγ'⟩ := exists_path_subgroupOf_fixingSubgroup_of_forall_mem hGG' γ hγK
    (g' := ⟨⟨g, γ.target ▸ hγK 1⟩, hGG' g.property⟩) rfl
  exact ⟨K, hK, _, γ', rfl, hγ'⟩

end Diffeomorph
