/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Inversion
import TauCeti.Geometry.Diffeomorphism.Open

/-!
# Diffeomorphisms supported in a fixed compact set

On a noncompact manifold `M`, the weak and strong Whitney topologies on `Diff(M)` differ, and
`Diffeomorph.weakWhitneyTopology` is only provided for compact sources. For a fixed compact set
`K ⊆ M`, the diffeomorphisms equal to the identity outside `K`, the pointwise fixing subgroup
`Diffeomorph.fixingSubgroup Kᶜ`, are given the weak Whitney topology of `C^n⟮I, M; I, M⟯`,
induced along the forgetful map (`Diffeomorph.fixingSubgroupWeakWhitneyTopology`). This file
shows that it makes `Diffeomorph.fixingSubgroup Kᶜ` a topological group, without compactness of
`M` (`Diffeomorph.isTopologicalGroup_fixingSubgroup_compl`).

* **Multiplication.** Composition of `C^n` maps is continuous for the weak Whitney topology, so
  every pointwise fixing subgroup, of any subset, has continuous multiplication
  (`Diffeomorph.continuousMul_fixingSubgroup`).
* **Inversion.** The inverses of a family of diffeomorphisms depend continuously on the
  parameter as soon as the forward maps do and inverse evaluation is jointly continuous
  (`Diffeomorph.continuous_toContMDiffMap_symm`). For diffeomorphisms equal to the identity
  outside `K`, inverse evaluation is jointly continuous because near any point `y₀` the inverse
  images of the points of a compact neighbourhood `C` of `y₀` stay in the compact set `K ∪ C`
  (`TauCeti.continuous_equiv_symm_eval_of_isCompact`). Read on the `C^n` self-maps, inversion is
  continuous on the maps which are diffeomorphisms equal to the identity outside `K`
  (`ContMDiffMap.continuousOn_toDiffeomorph_symm_of_isCompact`).
* **Comparisons.** For subsets `s ⊆ t`, the inclusion of the diffeomorphisms fixing `t` into
  those fixing `s` is a topological embedding
  (`Diffeomorph.isEmbedding_inclusion_fixingSubgroup`); for compact sets `K ⊆ K'` this is the
  enlargement of the support from `K` to `K'`. For compact `M` the topology is the subspace
  topology of the weak Whitney topology on `Diff(M)`
  (`Diffeomorph.fixingSubgroupWeakWhitneyTopology_eq_induced`).
* **Fixed subgroup perturbations.** For `1 ≤ n`, a `C^n` self-map close to a diffeomorphism fixing
  `Kᶜ` pointwise which itself fixes `Kᶜ` pointwise comes from a diffeomorphism fixing `Kᶜ`
  pointwise (`IsCompact.eventually_exists_mem_fixingSubgroup`). A family of `C^n` self-maps
  converging to the identity which eventually fixes `Kᶜ` pointwise is eventually a family of
  diffeomorphisms (`Diffeomorph.eventually_mem_range_toContMDiffMap_of_tendsto`).

The topology is a definition, and a scoped instance in `TauCeti.FixingSubgroupWeakWhitney`, rather
than a global instance, because for compact `M` the subgroup also carries the subspace topology of
`Diffeomorph.weakWhitneyTopology`; the two agree by
`Diffeomorph.fixingSubgroupWeakWhitneyTopology_eq_induced`, but not by definition.

These groups of diffeomorphisms supported in a fixed compact set are the stages of the group of
compactly supported diffeomorphisms of a noncompact manifold, as used for the flux of compactly
supported symplectic isotopies.

## Main definitions

* `Diffeomorph.fixingSubgroupWeakWhitneyTopology s`: the weak Whitney topology on the
  diffeomorphisms fixing `s` pointwise, for an arbitrary source manifold.

## Main results

* `Diffeomorph.continuousMul_fixingSubgroup`: multiplication is continuous.
* `Diffeomorph.isTopologicalGroup_fixingSubgroup_compl`: the diffeomorphisms equal to the
  identity outside a compact set form a topological group.
* `ContMDiffMap.continuousOn_toDiffeomorph_symm_of_isCompact`: inversion of the self-maps which
  are diffeomorphisms equal to the identity outside a compact set is continuous.
* `Diffeomorph.isEmbedding_inclusion_fixingSubgroup`: enlarging the support is an embedding.
* `Diffeomorph.tendsto_fixingSubgroup_compl_toContMDiffMap`: the underlying `C^n` maps of the
  diffeomorphisms equal to the identity outside `K` converge within the maps equal to the identity
  outside `K`.
* `IsCompact.eventually_exists_mem_fixingSubgroup`: for `1 ≤ n`, a `C^n` self-map near a
  diffeomorphism fixing `Kᶜ` pointwise which itself fixes `Kᶜ` pointwise is eventually a
  diffeomorphism fixing `Kᶜ` pointwise.
* `Diffeomorph.eventually_mem_range_toContMDiffMap_of_tendsto`: a family of `C^n` self-maps
  converging to the identity which eventually fixes `Kᶜ` pointwise is eventually a family of
  diffeomorphisms.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Springer, 1976, Chapter 2, §1 (the weak and strong
  `C^r` topologies).
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace Diffeomorph

section FixingSubgroupPerturbation

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ∞ω} [IsManifold I n M]

/-- **Fixed-support diffeomorphism perturbation.** Let `K ⊆ M` be compact and `1 ≤ n`. A `C^n`
self-map close enough to a diffeomorphism fixing `Kᶜ` pointwise which itself fixes `Kᶜ` pointwise
is the underlying map of a diffeomorphism fixing `Kᶜ` pointwise. -/
theorem _root_.IsCompact.eventually_exists_mem_fixingSubgroup {K : Set M} (hK : IsCompact K)
    (hn : 1 ≤ n) (f₀ : fixingSubgroup (I := I) (n := n) Kᶜ) :
    ∀ᶠ g : C^n⟮I, M; I, M⟯ in 𝓝 (f₀ : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap,
      (∀ x ∉ K, g x = x) →
        ∃ f : fixingSubgroup (I := I) (n := n) Kᶜ,
          (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap = g := by
  filter_upwards [eventually_exists_diffeomorph_coe_eq_of_isCompact
    (f₀ : M ≃ₘ^n⟮I, I⟯ M) hn hK] with g hg hfix
  have hfg : ∀ x ∉ K, g x = (f₀ : M ≃ₘ^n⟮I, I⟯ M) x := fun x hx ↦ by
    rw [hfix x hx]
    exact (apply_eq_of_mem_fixingSubgroup f₀.property hx).symm
  obtain ⟨f, hf⟩ := hg hfg
  have hfix' : ∀ x ∉ K, f x = x := fun x hx ↦ by
    have := congrFun hf x
    rw [hfix x hx] at this
    exact this
  refine ⟨⟨f, mem_fixingSubgroup_of_forall fun x hx ↦ hfix' x hx⟩, ?_⟩
  exact ContMDiffMap.ext fun x ↦ by
    simpa only [Subtype.coe_mk, Diffeomorph.coe_toContMDiffMap] using congrFun hf x

/-- **Fixed-support perturbations converge to diffeomorphisms.** Let `K ⊆ M` be compact and
`1 ≤ n`. A family of `C^n` self-maps converging to the identity which eventually fixes `Kᶜ`
pointwise is eventually a family of diffeomorphisms fixing `Kᶜ` pointwise. -/
theorem eventually_mem_range_toContMDiffMap_of_tendsto {α : Type*} {l : Filter α}
    {F : α → C^n⟮I, M; I, M⟯}
    (hF : Tendsto F l (𝓝 (Diffeomorph.refl I M n).toContMDiffMap))
    {K : Set M} (hK : IsCompact K) (hn : 1 ≤ n)
    (hFK : ∀ᶠ a in l, ∀ x ∉ K, F a x = x) :
    ∀ᶠ a in l, F a ∈ range (toContMDiffMap : (M ≃ₘ^n⟮I, I⟯ M) → C^n⟮I, M; I, M⟯) := by
  have h := hK.eventually_exists_mem_fixingSubgroup hn
    (1 : fixingSubgroup (I := I) (n := n) Kᶜ)
  rw [Subgroup.coe_one, Diffeomorph.one_def] at h
  filter_upwards [hF.eventually h, hFK] with a ha hfix
  obtain ⟨f, hf⟩ := ha hfix
  exact ⟨(f : M ≃ₘ^n⟮I, I⟯ M), hf⟩

end FixingSubgroupPerturbation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]

/-- The **weak Whitney topology** on the diffeomorphisms fixing `s` pointwise: the topology
induced along the forgetful map to `C^n⟮I, M; I, M⟯` from its weak Whitney topology. Unlike
`Diffeomorph.weakWhitneyTopology`, it requires no compactness of `M`; it is meant for
`s = Kᶜ` with `K` compact, where it is the `C^n` topology of the diffeomorphisms supported in
`K`. -/
@[instance_reducible]
noncomputable def fixingSubgroupWeakWhitneyTopology (s : Set M) :
    TopologicalSpace (fixingSubgroup (I := I) (n := n) s) :=
  .induced (fun f ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) ContMDiffMap.manifoldWeakWhitneyTopology

scoped[TauCeti.FixingSubgroupWeakWhitney] attribute [instance]
  Diffeomorph.fixingSubgroupWeakWhitneyTopology

attribute [local instance] fixingSubgroupWeakWhitneyTopology

/-- The forgetful map from the diffeomorphisms fixing `s` to `C^n⟮I, M; I, M⟯` is an embedding
for the weak Whitney topologies. -/
theorem isEmbedding_fixingSubgroup_toContMDiffMap (s : Set M) :
    IsEmbedding fun f : fixingSubgroup (I := I) (n := n) s ↦
      (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
  (toContMDiffMap_injective.comp Subtype.val_injective).isEmbedding_induced

/-- For a group `G` of diffeomorphisms, the forgetful map from the elements of `G` fixing `s` to
`C^n⟮I, M; I, M⟯` is an embedding for the weak Whitney topologies. -/
theorem isEmbedding_subgroupOf_fixingSubgroup_toContMDiffMap (G : Subgroup (M ≃ₘ^n⟮I, I⟯ M))
    (s : Set M) :
    IsEmbedding fun f : G.subgroupOf (fixingSubgroup (I := I) (n := n) s) ↦
      f.val.val.toContMDiffMap :=
  (isEmbedding_fixingSubgroup_toContMDiffMap s).comp .subtypeVal

/-- The underlying `C^n` map of a diffeomorphism equal to the identity outside `K` depends
continuously on it, as a map equal to the identity outside `K`. -/
theorem tendsto_fixingSubgroup_compl_toContMDiffMap {K : Set M}
    (f : fixingSubgroup (I := I) (n := n) Kᶜ) :
    Tendsto (fun g : fixingSubgroup (I := I) (n := n) Kᶜ ↦
        (g : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) (𝓝 f)
      (𝓝[{k | ∀ x ∉ K, k x = x}] (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) :=
  tendsto_nhdsWithin_iff.2 ⟨(isEmbedding_fixingSubgroup_toContMDiffMap Kᶜ).continuous.tendsto f,
    .of_forall fun g _ hx ↦ apply_eq_of_mem_fixingSubgroup g.property hx⟩

/-- As a diffeomorphism equal to the identity outside `K` tends to the identity, its underlying
`C^n` map tends to the identity within the maps equal to the identity outside `K`. -/
theorem tendsto_fixingSubgroup_compl_toContMDiffMap_one {K : Set M} :
    Tendsto (fun g : fixingSubgroup (I := I) (n := n) Kᶜ ↦
        (g : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) (𝓝 1)
      (𝓝[{k | ∀ x ∉ K, k x = x}] ContMDiffMap.id) := by
  simpa only [Subgroup.coe_one, one_def, toContMDiffMap_refl] using
    tendsto_fixingSubgroup_compl_toContMDiffMap (I := I) (n := n) (K := K) 1

/-- A family of diffeomorphisms fixing `s` is continuous exactly when the underlying family of
`C^n` maps is. -/
theorem continuous_fixingSubgroup_iff {s : Set M} {Q : Type*} [TopologicalSpace Q]
    {g : Q → fixingSubgroup (I := I) (n := n) s} :
    Continuous g ↔ Continuous fun q ↦ (g q : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
  (isEmbedding_fixingSubgroup_toContMDiffMap s).continuous_iff

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- For compact `M`, the weak Whitney topology on the diffeomorphisms fixing `s` is the subspace
topology of the weak Whitney topology on all diffeomorphisms. -/
theorem fixingSubgroupWeakWhitneyTopology_eq_induced [CompactSpace M] (s : Set M) :
    fixingSubgroupWeakWhitneyTopology (I := I) (n := n) s =
      .induced Subtype.val weakWhitneyTopology := by
  rw [(isEmbedding_toContMDiffMap (I := I) (J := I) (M := M) (N := M) (n := n)).eq_induced,
    induced_compose]
  rfl

/-- For subsets `s ⊆ t`, the inclusion of the diffeomorphisms fixing `t` into those fixing `s`
is a topological embedding. For compact sets `K ⊆ K'` and `s = K'ᶜ`, `t = Kᶜ`, this is the
enlargement of the support from `K` to `K'`. -/
theorem isEmbedding_inclusion_fixingSubgroup {s t : Set M} (hst : s ⊆ t) :
    IsEmbedding (Subgroup.inclusion (fixingSubgroup_antitone (I := I) (n := n) hst)) := by
  -- The forgetful map from the diffeomorphisms fixing `t` factors through the inclusion.
  have hcomp : (fun f : fixingSubgroup (I := I) (n := n) s ↦
      (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap) ∘ Subgroup.inclusion (fixingSubgroup_antitone hst) =
      fun f : fixingSubgroup (I := I) (n := n) t ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toContMDiffMap :=
    funext fun f ↦ by simp [Subgroup.coe_inclusion]
  refine ⟨(isEmbedding_fixingSubgroup_toContMDiffMap s).isInducing.of_comp_iff.1 ?_,
    Subgroup.inclusion_injective _⟩
  rw [hcomp]
  exact (isEmbedding_fixingSubgroup_toContMDiffMap t).isInducing

variable [LocallyCompactSpace E]

/-- Evaluation of the diffeomorphisms fixing `s` is jointly continuous in the diffeomorphism and
the point. -/
theorem continuous_fixingSubgroup_eval (s : Set M) :
    Continuous fun q : fixingSubgroup (I := I) (n := n) s × M ↦ (q.1 : M ≃ₘ^n⟮I, I⟯ M) q.2 :=
  ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
    (((isEmbedding_fixingSubgroup_toContMDiffMap s).continuous.comp continuous_fst).prodMk
      continuous_snd)

/-- **Multiplication of diffeomorphisms fixing `s` is continuous** for the weak Whitney
topology, for every subset `s` and every source manifold with a locally compact model space. -/
theorem continuousMul_fixingSubgroup (s : Set M) :
    ContinuousMul (fixingSubgroup (I := I) (n := n) s) := by
  refine ⟨continuous_fixingSubgroup_iff.2 ?_⟩
  have hc := (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := n) s).continuous
  exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

scoped[TauCeti.FixingSubgroupWeakWhitney] attribute [instance]
  Diffeomorph.continuousMul_fixingSubgroup

/-- **The diffeomorphisms equal to the identity outside a compact set form a topological group**
for the weak Whitney topology. The manifold `M` need not be compact; its model space is locally
compact. -/
theorem isTopologicalGroup_fixingSubgroup_compl [T2Space M] {K : Set M} (hK : IsCompact K) :
    IsTopologicalGroup (fixingSubgroup (I := I) (n := n) Kᶜ) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hc := (isEmbedding_fixingSubgroup_toContMDiffMap (I := I) (n := n) Kᶜ).continuous
  -- Inverse evaluation is continuous since all the diffeomorphisms are the identity off `K`.
  have he : Continuous fun q : fixingSubgroup (I := I) (n := n) Kᶜ × M ↦
      (q.1 : M ≃ₘ^n⟮I, I⟯ M).symm q.2 :=
    TauCeti.continuous_equiv_symm_eval_of_isCompact
      (fun f : fixingSubgroup (I := I) (n := n) Kᶜ ↦ (f : M ≃ₘ^n⟮I, I⟯ M).toEquiv) hK
      (fun f _ hx ↦ apply_eq_of_mem_fixingSubgroup f.property hx)
      (continuous_fixingSubgroup_eval Kᶜ)
  have hinv : Continuous fun f : fixingSubgroup (I := I) (n := n) Kᶜ ↦ f⁻¹ :=
    continuous_fixingSubgroup_iff.2 (continuous_toContMDiffMap_symm hc he)
  exact { toContinuousMul := continuousMul_fixingSubgroup Kᶜ, toContinuousInv := ⟨hinv⟩ }

/-- **Inversion of self-maps supported in a compact set is continuous.** On the `C^n` self-maps of
`M` which are diffeomorphisms equal to the identity outside a compact set `K`, the inverse, read
through `ContMDiffMap.toDiffeomorph`, depends continuously on the map for the weak Whitney
topology. The manifold `M` need not be compact. -/
theorem _root_.ContMDiffMap.continuousOn_toDiffeomorph_symm_of_isCompact [T2Space M] {K : Set M}
    (hK : IsCompact K) :
    ContinuousOn (fun g : C^n⟮I, M; I, M⟯ ↦ g.toDiffeomorph.symm.toContMDiffMap)
      {g | g ∈ Set.range (toContMDiffMap : (M ≃ₘ^n⟮I, I⟯ M) → C^n⟮I, M; I, M⟯) ∧
        ∀ x ∉ K, g x = x} := by
  have := isTopologicalGroup_fixingSubgroup_compl (I := I) (n := n) hK
  -- Read the maps of the set as diffeomorphisms supported in `K`.
  let T : {g : C^n⟮I, M; I, M⟯ // g ∈ Set.range (toContMDiffMap : (M ≃ₘ^n⟮I, I⟯ M) → _) ∧
      ∀ x ∉ K, g x = x} → fixingSubgroup (I := I) (n := n) Kᶜ := fun g ↦
    ⟨g.val.toDiffeomorph, mem_fixingSubgroup_of_forall fun x hx ↦ by
      rw [ContMDiffMap.toDiffeomorph_apply g.property.1]
      exact g.property.2 x hx⟩
  have hT : Continuous T := continuous_fixingSubgroup_iff.2 <| continuous_subtypeVal.congr
    fun g ↦ (ContMDiffMap.toContMDiffMap_toDiffeomorph g.property.1).symm
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact ((isEmbedding_fixingSubgroup_toContMDiffMap Kᶜ).continuous.comp
    (continuous_inv.comp hT)).congr fun g ↦ by
    simp only [Function.comp_apply, Subgroup.coe_inv, Diffeomorph.inv_def, Set.domRestrict_apply, T]

end Diffeomorph
