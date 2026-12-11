/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.Algebra.Cluster.RootSystem.Compatibility.Duality
import Mathlib.Order.Hom.CompleteLattice
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# The compatibility relation, cluster complex, and cluster exchange graph

For a base `b` of a finite crystallographic reduced root system over a field of characteristic
zero, two almost-positive roots `α, β : b.almostPosRoots` are **compatible** (`b.Compatible α β`)
when their compatibility degree vanishes (`b.compatibilityDegree α β = 0`), a symmetric relation by
`RootPairing.Base.compatibilityDegree_eq_zero_comm`.

A **cluster** (`b.IsCluster C`) is a maximal pairwise-compatible subset of `b.almostPosRoots`. The
nonempty finite compatible sets are the faces of the **cluster complex** (`b.clusterComplex`), whose
maximal faces are the nonempty clusters. The **cluster exchange graph** (`b.clusterExchangeGraph`)
connects clusters differing in a single almost-positive root. Both are preserved by the bipartite
reflections `τ_x`.

## Convention note

In `Mathlib` and `TauCeti`, `b.cartanMatrix i j = P.pairingIn ℤ i j = ⟨α_i, α_j^∨⟩`, whereas
Fomin–Zelevinsky *Cluster algebras II* defines `a_{ij} = ⟨α_j, α_i^∨⟩ = b.cartanMatrixᵀ i j` so
that `s_i(α_j) = α_j - a_{ij} α_i` by `RootPairing.reflection_apply_root' ℤ` and
`RootPairing.Base.cartanMatrixIn_def`.

## Main definitions

* `RootPairing.Base.Compatible`: pairwise compatibility `b.compatibilityDegree α β = 0`.
* `RootPairing.Base.IsCompatibleSet`: sets of pairwise compatible almost-positive roots.
* `RootPairing.Base.IsCluster`: maximal compatible sets of almost-positive roots.
* `RootPairing.Base.clusterComplex`: the cluster complex, as an abstract simplicial complex.
* `RootPairing.Base.clusterExchangeGraph`: the simple graph on clusters whose edges are
  single-root exchanges.
* `RootPairing.Base.bipartiteAlmostPosReflectionClusterIso`: graph automorphism of
  `b.clusterExchangeGraph` induced by each bipartite reflection `τ_x`.

## Main results

* `RootPairing.Base.maximal_mem_clusterComplex_faces_iff`: the maximal faces of the cluster complex
  are the nonempty clusters.
* `RootPairing.Base.isCluster_range_almostPosNegativeSimple`: the initial negative simple cluster.
* `RootPairing.Base.isCluster_insert_almostPosSimple_diff` and
  `RootPairing.Base.existsUnique_isCluster_insert_diff_almostPosNegativeSimple`: unique exchange of
  each negative simple root `-α_i` with `+α_i`, yielding an edge in `b.clusterExchangeGraph`.

## References

* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*,
  Annals of Mathematics 158 (2003), §3 (Definition 3.4, compatible subsets and clusters).
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1.5 and §3 (the exchange graph and the root complex).
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

/-! ### Compatibility relation and compatible sets -/

section Compatibility

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- Two almost-positive roots are **compatible** when their compatibility degree vanishes. -/
def Compatible (α β : b.almostPosRoots) : Prop :=
  b.compatibilityDegree α β = 0

/-- Compatibility is the vanishing of the compatibility degree. -/
theorem compatible_def {α β : b.almostPosRoots} :
    b.Compatible α β ↔ b.compatibilityDegree α β = 0 :=
  Iff.rfl

/-- Every almost-positive root is compatible with itself. -/
@[simp]
theorem compatible_self (α : b.almostPosRoots) : b.Compatible α α :=
  b.compatibilityDegree_self α

/-- Compatibility is symmetric. -/
theorem compatible_symm {α β : b.almostPosRoots} (h : b.Compatible α β) :
    b.Compatible β α :=
  (b.compatibilityDegree_eq_zero_comm α β).mp h

/-- Compatibility does not depend on the order of the two roots. -/
theorem compatible_comm (α β : b.almostPosRoots) :
    b.Compatible α β ↔ b.Compatible β α :=
  b.compatibilityDegree_eq_zero_comm α β

/-- Each bipartite reflection `τ_x` preserves and reflects compatibility. -/
@[simp]
theorem compatible_bipartiteAlmostPosReflection [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (α β : b.almostPosRoots) :
    b.Compatible (b.bipartiteAlmostPosReflection c x α)
        (b.bipartiteAlmostPosReflection c x β) ↔ b.Compatible α β := by
  simp only [compatible_def, b.compatibilityDegree_bipartiteAlmostPosReflection]

/-- **The coefficient test for compatibility with a negative simple root**: `-α_i` is compatible
with `β` exactly when the coefficient of `α_i` in `β` is nonpositive. -/
theorem compatible_almostPosNegativeSimple_iff (i : b.support) (β : b.almostPosRoots) :
    b.Compatible (b.almostPosNegativeSimple i) β ↔ b.rootCoefficients (β : ι) i ≤ 0 := by
  rw [compatible_def, b.compatibilityDegree_almostPosNegativeSimple, Int.toNat_eq_zero]

/-- Any two negative simple roots are compatible. -/
@[simp]
theorem compatible_almostPosNegativeSimple_almostPosNegativeSimple (i j : b.support) :
    b.Compatible (b.almostPosNegativeSimple i) (b.almostPosNegativeSimple j) :=
  b.compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple i j

/-- A negative simple root `-α_i` is compatible with a simple root `α_j` exactly when `i ≠ j`. -/
@[simp]
theorem compatible_almostPosNegativeSimple_almostPosSimple_iff (i j : b.support) :
    b.Compatible (b.almostPosNegativeSimple i) (b.almostPosSimple j) ↔ i ≠ j := by
  classical
  rw [compatible_def, b.compatibilityDegree_almostPosNegativeSimple_almostPosSimple]
  split_ifs with h <;> simp [h]

/-- **Coroot-flip invariance of compatibility**: passing to the coroots preserves compatibility. -/
@[simp]
theorem compatible_flip_iff (α β : b.almostPosRoots) :
    b.flip.Compatible (b.almostPosFlipEquiv α) (b.almostPosFlipEquiv β) ↔ b.Compatible α β := by
  rw [compatible_def, b.compatibilityDegree_flip, ← compatible_def, compatible_comm]

private instance : Std.Symm b.Compatible := ⟨fun _ _ ↦ b.compatible_symm⟩
private instance : Std.Refl b.Compatible := ⟨b.compatible_self⟩

/-- A subset of `b.almostPosRoots` is **compatible** when its elements are pairwise compatible. -/
def IsCompatibleSet (S : Set b.almostPosRoots) : Prop :=
  S.Pairwise b.Compatible

/-- A set is compatible exactly when its elements are pairwise compatible. -/
theorem isCompatibleSet_iff {S : Set b.almostPosRoots} :
    b.IsCompatibleSet S ↔ S.Pairwise b.Compatible :=
  Iff.rfl

variable {b} in
/-- A subset of a compatible set is compatible. -/
theorem IsCompatibleSet.mono {S T : Set b.almostPosRoots} (hST : T ⊆ S)
    (hS : b.IsCompatibleSet S) : b.IsCompatibleSet T :=
  Set.Pairwise.mono hST hS

/-- Each bipartite reflection `τ_x` preserves and reflects compatibility of sets. -/
@[simp]
theorem isCompatibleSet_image_bipartiteAlmostPosReflection_iff [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool)
    (S : Set b.almostPosRoots) :
    b.IsCompatibleSet (b.bipartiteAlmostPosReflection c x '' S) ↔ b.IsCompatibleSet S := by
  rw [isCompatibleSet_iff, isCompatibleSet_iff,
    (b.bipartiteAlmostPosReflection c x).injective.injOn.pairwise_image]
  simp only [Set.Pairwise, Function.onFun, b.compatible_bipartiteAlmostPosReflection]

/-- The negative simple roots form a compatible set. -/
theorem isCompatibleSet_range_almostPosNegativeSimple :
    b.IsCompatibleSet (Set.range b.almostPosNegativeSimple) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact b.compatible_almostPosNegativeSimple_almostPosNegativeSimple i j

/-- A positive root compatible with every negative simple root other than `-α_i` is `α_i`: its
coefficients away from `i` vanish, so it lies on the ray of `α_i`. -/
private lemma eq_almostPosSimple_of_isPos_of_forall_ne_compatible
    {i : b.support} {β : b.almostPosRoots} (hpos : b.IsPos (β : ι))
    (hcompat : ∀ j : b.support, j ≠ i → b.Compatible (b.almostPosNegativeSimple j) β) :
    β = b.almostPosSimple i := by
  classical
  have hnonneg := b.zero_le_rootCoefficients_iff.mpr hpos
  have hzero (j : b.support) (hj : j ≠ i) : b.rootCoefficients (β : ι) j = 0 :=
    le_antisymm ((b.compatible_almostPosNegativeSimple_iff j β).mp (hcompat j hj)) (hnonneg j)
  have hsum : P.root (β : ι) = (b.rootCoefficients (β : ι) i).toNat • P.root (i : ι) := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hnonneg i), ← b.sum_rootCoefficients_smul_root,
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [hzero j hj, zero_smul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  let : HasUniqueDiv M := .of_isTorsionFree K M
  let : HasUniqueDiv N := .of_isTorsionFree K N
  have h := eq_of_nsmul_root_sub_root_mem_posRootCone P b i.property
    ((mem_posRoots P b _).mpr hpos) (n := (b.rootCoefficients (β : ι) i).toNat)
    (by rw [← hsum, sub_self]; exact zero_mem _)
  exact Subtype.ext (h.trans (b.coe_almostPosSimple i).symm)

/-- **Compatible extensions of the initial cluster with `-α_i` removed**: adding `β` to the other
negative simple roots gives a compatible set exactly when `β` is a negative simple root or `α_i`. -/
theorem isCompatibleSet_insert_diff_almostPosNegativeSimple_iff (i : b.support)
    (β : b.almostPosRoots) :
    b.IsCompatibleSet
        (insert β (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i})) ↔
      β ∈ Set.range b.almostPosNegativeSimple ∨ β = b.almostPosSimple i := by
  set S₀ := Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}
  have hS₀ : b.IsCompatibleSet S₀ :=
    b.isCompatibleSet_range_almostPosNegativeSimple.mono Set.sdiff_subset
  have hmem (j : b.support) (hj : j ≠ i) : b.almostPosNegativeSimple j ∈ S₀ :=
    ⟨⟨j, rfl⟩, fun heq ↦ hj (b.almostPosNegativeSimple_injective heq)⟩
  constructor
  · intro h
    rcases b.mem_almostPosRoots.mp β.property with hpos | ⟨k, hk⟩
    · refine Or.inr (b.eq_almostPosSimple_of_isPos_of_forall_ne_compatible hpos fun j hj ↦ ?_)
      exact h (Or.inr (hmem j hj)) (Or.inl rfl) (b.almostPosNegativeSimple_ne_of_isPos j hpos)
    · exact Or.inl ⟨k, Subtype.ext ((b.coe_almostPosNegativeSimple k).trans hk)⟩
  · rintro (hβ | rfl)
    · exact b.isCompatibleSet_range_almostPosNegativeSimple.mono
        (Set.insert_subset hβ Set.sdiff_subset)
    · refine Set.pairwise_insert_of_symm_of_refl.mpr ⟨hS₀, ?_⟩
      rintro _ ⟨⟨j, rfl⟩, hji⟩
      exact b.compatible_symm ((b.compatible_almostPosNegativeSimple_almostPosSimple_iff j i).mpr
        fun h ↦ hji (congrArg b.almostPosNegativeSimple h))

end Compatibility

/-! ### Clusters, the cluster complex, and the cluster exchange graph -/

section Clusters

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- A **cluster** of almost-positive roots is a maximal pairwise-compatible subset of
`b.almostPosRoots`. -/
def IsCluster (C : Set b.almostPosRoots) : Prop :=
  Maximal b.IsCompatibleSet C

/-- A cluster is a maximal compatible set. -/
theorem isCluster_iff {C : Set b.almostPosRoots} :
    b.IsCluster C ↔ Maximal b.IsCompatibleSet C :=
  Iff.rfl

/-- Each bipartite reflection `τ_x` preserves and reflects clusters. -/
@[simp]
theorem isCluster_image_bipartiteAlmostPosReflection_iff [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool)
    (C : Set b.almostPosRoots) :
    b.IsCluster (b.bipartiteAlmostPosReflection c x '' C) ↔ b.IsCluster C := by
  let e := (b.bipartiteAlmostPosReflection c x).toOrderIsoSet
  have h := e.toOrderEmbedding.maximal_apply_mem_iff (t := {S | b.IsCompatibleSet S}) (x := C)
    fun S _ ↦ e.surjective S
  simpa only [e, isCluster_iff, OrderIso.coe_toOrderEmbedding, Equiv.toOrderIsoSet_apply,
    Set.mem_ofPred_eq, isCompatibleSet_image_bipartiteAlmostPosReflection_iff] using h

/-- The negative simple roots form a cluster (the initial cluster). -/
theorem isCluster_range_almostPosNegativeSimple :
    b.IsCluster (Set.range b.almostPosNegativeSimple) := by
  classical
  refine maximal_subset_iff'.mpr ⟨b.isCompatibleSet_range_almostPosNegativeSimple,
    fun S hS hCS β hβ ↦ ?_⟩
  rcases b.mem_almostPosRoots.mp β.property with hpos | ⟨k, hk⟩
  · -- A positive root compatible with every `-α_i` would have the zero coefficient column.
    exfalso
    apply b.rootCoefficients_ne_zero (β : ι)
    funext i
    exact le_antisymm
      ((b.compatible_almostPosNegativeSimple_iff i β).mp
        (hS (hCS ⟨i, rfl⟩) hβ (b.almostPosNegativeSimple_ne_of_isPos i hpos)))
      (b.zero_le_rootCoefficients_iff.mpr hpos i)
  · exact ⟨k, Subtype.ext ((b.coe_almostPosNegativeSimple k).trans hk)⟩

/-- Exchanging `-α_i` for `α_i` in the initial negative simple cluster produces a cluster. -/
theorem isCluster_insert_almostPosSimple_diff (i : b.support) :
    b.IsCluster (insert (b.almostPosSimple i)
      (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i})) := by
  refine maximal_subset_iff'.mpr
    ⟨(b.isCompatibleSet_insert_diff_almostPosNegativeSimple_iff i _).mpr (Or.inr rfl),
      fun S hS hsub γ hγ ↦ ?_⟩
  have hγS : b.IsCompatibleSet
      (insert γ (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i})) :=
    hS.mono (Set.insert_subset hγ ((Set.subset_insert _ _).trans hsub))
  rcases (b.isCompatibleSet_insert_diff_almostPosNegativeSimple_iff i γ).mp hγS with
    ⟨k, rfl⟩ | rfl
  · refine Or.inr ⟨⟨k, rfl⟩, fun hki ↦ ?_⟩
    -- `-α_i` and `α_i` are not compatible, so they cannot both lie in `S`.
    rw [Set.mem_singleton_iff.mp hki] at hγ
    exact (b.compatible_almostPosNegativeSimple_almostPosSimple_iff i i).mp
      (hS hγ (hsub (Set.mem_insert _ _)) (b.almostPosNegativeSimple_ne_almostPosSimple i i)) rfl
  · exact Set.mem_insert _ _

/-- In the initial negative simple cluster, `-α_i` has a unique exchange partner, namely `α_i`. -/
theorem existsUnique_isCluster_insert_diff_almostPosNegativeSimple (i : b.support) :
    ∃! β : b.almostPosRoots, β ≠ b.almostPosNegativeSimple i ∧
      b.IsCluster (insert β
        (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i})) := by
  refine ⟨b.almostPosSimple i, ⟨(b.almostPosNegativeSimple_ne_almostPosSimple i i).symm,
      b.isCluster_insert_almostPosSimple_diff i⟩, fun β ⟨hne, hC⟩ ↦ ?_⟩
  rcases (b.isCompatibleSet_insert_diff_almostPosNegativeSimple_iff i β).mp hC.prop with hβ | hβ
  · -- Another negative simple root would leave a proper subset of the initial cluster.
    exfalso
    have hsub : insert β (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}) ⊆
        Set.range b.almostPosNegativeSimple :=
      Set.insert_subset hβ Set.sdiff_subset
    have heq := hC.eq_of_superset b.isCompatibleSet_range_almostPosNegativeSimple hsub
    have hi : b.almostPosNegativeSimple i ∈
        insert β (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}) :=
      heq ▸ ⟨i, rfl⟩
    rcases hi with hi | ⟨_, hi⟩
    · exact hne hi.symm
    · exact hi rfl
  · exact hβ

/-- The **cluster complex** of `b`: the abstract simplicial complex on `b.almostPosRoots` whose
faces are the nonempty finite compatible sets. -/
def clusterComplex : AbstractSimplicialComplex b.almostPosRoots where
  faces := {s | s.Nonempty ∧ b.IsCompatibleSet (s : Set b.almostPosRoots)}
  isRelLowerSet_faces := fun _ ⟨hne, hs⟩ ↦
    ⟨hne, fun _ hts htne ↦ ⟨htne, hs.mono (Finset.coe_subset.mpr hts)⟩⟩
  singleton_mem α := ⟨Finset.singleton_nonempty α, by
    rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _⟩

/-- The faces of the cluster complex are the nonempty finite compatible sets. -/
theorem mem_clusterComplex_faces {s : Finset b.almostPosRoots} :
    s ∈ b.clusterComplex.faces ↔ s.Nonempty ∧ b.IsCompatibleSet (s : Set b.almostPosRoots) :=
  Iff.rfl

/-- **The facets of the cluster complex are the clusters**: a finite set of almost-positive roots
is a maximal face of `b.clusterComplex` exactly when it is a nonempty cluster. -/
theorem maximal_mem_clusterComplex_faces_iff {s : Finset b.almostPosRoots} :
    Maximal (· ∈ b.clusterComplex.faces) s ↔
      s.Nonempty ∧ b.IsCluster (s : Set b.almostPosRoots) := by
  constructor
  · rintro ⟨⟨hne, hs⟩, hmax⟩
    refine ⟨hne, maximal_subset_iff.mpr ⟨hs, fun T hT hsT ↦ ?_⟩⟩
    let t := (Set.toFinite T).toFinset
    have hst : s ⊆ t := by
      intro α hα
      exact (Set.toFinite T).mem_toFinset.mpr (hsT hα)
    have hface : t ∈ b.clusterComplex.faces :=
      ⟨hne.mono hst, by rwa [Set.Finite.coe_toFinset]⟩
    exact (Set.Finite.coe_toFinset _).symm.trans
      (Finset.coe_inj.mpr (le_antisymm (hmax hface hst) hst)) |>.symm
  · rintro ⟨hne, hC⟩
    refine ⟨⟨hne, hC.prop⟩, fun t ⟨_, ht⟩ hst ↦ ?_⟩
    exact Finset.coe_subset.mp (hC.eq_of_superset ht (Finset.coe_subset.mpr hst)).le

/-- The **cluster exchange graph** on `b.almostPosRoots`: two clusters are adjacent when they
differ by exchanging a single almost-positive root. -/
def clusterExchangeGraph : SimpleGraph {C : Set b.almostPosRoots // b.IsCluster C} where
  Adj C₁ C₂ := ∃ α ∈ C₁.val, ∃ β ∈ C₂.val, α ≠ β ∧ C₁.val \ {α} = C₂.val \ {β}
  symm := ⟨fun _ _ ⟨α, hα, β, hβ, hne, heq⟩ ↦ ⟨β, hβ, α, hα, hne.symm, heq.symm⟩⟩
  loopless := ⟨fun C ⟨α, _, β, hβ, hne, heq⟩ ↦ by
    have hmem : β ∈ C.val \ {α} := ⟨hβ, hne.symm⟩
    rw [heq] at hmem
    exact hmem.2 rfl⟩

/-- Two clusters are adjacent in the cluster exchange graph exactly when removing one root from
each leaves the same set. -/
theorem clusterExchangeGraph_adj_iff {C₁ C₂ : {C : Set b.almostPosRoots // b.IsCluster C}} :
    b.clusterExchangeGraph.Adj C₁ C₂ ↔
      ∃ α ∈ C₁.val, ∃ β ∈ C₂.val, α ≠ β ∧ C₁.val \ {α} = C₂.val \ {β} :=
  Iff.rfl

/-- Removing a point commutes with taking the image under a permutation. -/
private lemma image_sdiff_singleton {α : Type*} (τ : Equiv.Perm α) (S : Set α) (a : α) :
    τ '' (S \ {a}) = τ '' S \ {τ a} := by
  rw [Set.image_sdiff τ.injective, Set.image_singleton]

/-- Each bipartite reflection `τ_x` acts as a graph automorphism of the cluster exchange graph,
sending a cluster `C` to its image `τ_x '' C`. -/
def bipartiteAlmostPosReflectionClusterIso [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    b.clusterExchangeGraph ≃g b.clusterExchangeGraph where
  toEquiv := (b.bipartiteAlmostPosReflection c x).toOrderIsoSet.toEquiv.subtypeEquiv fun C ↦ by
    rw [OrderIso.coe_toEquiv, Equiv.toOrderIsoSet_apply,
      isCluster_image_bipartiteAlmostPosReflection_iff]
  map_rel_iff' {C₁ C₂} := by
    let τ := b.bipartiteAlmostPosReflection c x
    simp only [clusterExchangeGraph_adj_iff, Equiv.subtypeEquiv_apply, OrderIso.coe_toEquiv,
      Equiv.toOrderIsoSet_apply]
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, hne, heq⟩
      refine ⟨α, hα, β, hβ, fun h ↦ hne (congrArg τ h), Set.image_injective.mpr τ.injective ?_⟩
      rwa [image_sdiff_singleton, image_sdiff_singleton]
    · rintro ⟨α, hα, β, hβ, hne, heq⟩
      exact ⟨τ α, ⟨α, hα, rfl⟩, τ β, ⟨β, hβ, rfl⟩, τ.injective.ne hne,
        by rw [← image_sdiff_singleton, ← image_sdiff_singleton, heq]⟩

/-- The automorphism `b.bipartiteAlmostPosReflectionClusterIso c x` sends a cluster to its image
under `τ_x`. -/
@[simp]
theorem coe_bipartiteAlmostPosReflectionClusterIso_apply [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool)
    (C : {C : Set b.almostPosRoots // b.IsCluster C}) :
    (b.bipartiteAlmostPosReflectionClusterIso c x C : Set b.almostPosRoots) =
      b.bipartiteAlmostPosReflection c x '' C := by
  simp [bipartiteAlmostPosReflectionClusterIso]

/-- The inverse of `b.bipartiteAlmostPosReflectionClusterIso c x` also sends a cluster to its
image under the involution `τ_x`. -/
@[simp]
theorem coe_bipartiteAlmostPosReflectionClusterIso_symm_apply [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool)
    (C : {C : Set b.almostPosRoots // b.IsCluster C}) :
    ((b.bipartiteAlmostPosReflectionClusterIso c x).symm C : Set b.almostPosRoots) =
      b.bipartiteAlmostPosReflection c x '' C := by
  simp [bipartiteAlmostPosReflectionClusterIso, OrderIso.symm_apply_eq, Set.image_image]

/-- Each initial exchange cluster is adjacent in `b.clusterExchangeGraph` to the initial
negative simple cluster. -/
theorem clusterExchangeGraph_adj_range_almostPosNegativeSimple (i : b.support) :
    b.clusterExchangeGraph.Adj
      ⟨Set.range b.almostPosNegativeSimple, b.isCluster_range_almostPosNegativeSimple⟩
      ⟨insert (b.almostPosSimple i)
          (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}),
        b.isCluster_insert_almostPosSimple_diff i⟩ := by
  have hnotMem : b.almostPosSimple i ∉
      Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i} := by
    rintro ⟨⟨k, hk⟩, -⟩
    exact b.almostPosNegativeSimple_ne_almostPosSimple k i hk
  exact ⟨b.almostPosNegativeSimple i, ⟨i, rfl⟩, b.almostPosSimple i, Set.mem_insert _ _,
    b.almostPosNegativeSimple_ne_almostPosSimple i i,
    (Set.insert_sdiff_self_of_notMem hnotMem).symm⟩

end Clusters

end RootPairing.Base
