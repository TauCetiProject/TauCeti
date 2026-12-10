/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.Algebra.Cluster.RootSystem.Compatibility.Duality
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
import TauCeti.LinearAlgebra.RootSystem.RankTwo

/-!
# The compatibility relation, cluster complex, and cluster exchange graph

For a base `b` of a finite crystallographic reduced root system over a field of characteristic
zero, two almost-positive roots `α, β : b.almostPosRoots` are **compatible** (`b.Compatible α β`)
when their compatibility degree vanishes (`b.compatibilityDegree α β = 0`), a symmetric relation by
`RootPairing.Base.compatibilityDegree_eq_zero_iff`.

A **cluster** (`b.IsCluster C`) is a maximal pairwise-compatible subset of `b.almostPosRoots`, and
the **cluster exchange graph** (`b.clusterExchangeGraph`) connects clusters differing in a single
almost-positive root. Both are preserved by the bipartite reflections `τ_x`.

## Convention note

In `Mathlib` and `TauCeti`, `b.cartanMatrix i j = P.pairingIn ℤ i j = ⟨α_i, α_j^∨⟩`, whereas
Fomin–Zelevinsky *Cluster algebras II* defines `a_{ij} = ⟨α_j, α_i^∨⟩ = b.cartanMatrixᵀ i j` so
that `s_i(α_j) = α_j - a_{ij} α_i`. This convention bridge is recorded explicitly in
`RootPairing.Base.reflection_root_eq_sub_cartanMatrix_transpose`.

## Main definitions

* `RootPairing.Base.Compatible`: pairwise compatibility `b.compatibilityDegree α β = 0`.
* `RootPairing.Base.IsCompatibleSet`: sets of pairwise compatible almost-positive roots.
* `RootPairing.Base.IsCluster`: maximal compatible sets of almost-positive roots.
* `RootPairing.Base.clusterExchangeGraph`: the simple graph on clusters whose edges are
  single-root exchanges.
* `RootPairing.Base.bipartiteAlmostPosReflectionClusterIso`: graph automorphism of
  `b.clusterExchangeGraph` induced by each bipartite reflection `τ_x`.

## Main results

* `RootPairing.Base.reflection_root_eq_sub_cartanMatrix_transpose`: explicit Cartan-transpose
  reflection formula.
* `RootPairing.Base.natCard_almostPosRoots`: cardinality of `b.almostPosRoots` as
  `b.support.card + (posRoots P b).ncard` (and `b.support.card + Nat.card ι / 2`).
* `RootPairing.Base.isCluster_range_almostPosNegativeSimple`: the initial negative simple cluster.
* `RootPairing.Base.isCluster_insert_almostPosSimple_diff` and
  `RootPairing.Base.existsUnique_isCluster_insert_diff_almostPosNegativeSimple`: unique exchange of
  each negative simple root `-α_i` with `+α_i`, yielding an edge in `b.clusterExchangeGraph`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1 and §3 (Theorem 1.8 and Theorem 3.1).
* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*,
  Annals of Mathematics 158 (2003), §3.
-/

public section

namespace RootPairing.Base

open TauCeti

/-! ### Cartan transpose convention and almost-positive root count -/

section Basics

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}

omit [CharZero K] in
/-- In Bourbaki/Mathlib conventions `b.cartanMatrix i j = P.pairingIn ℤ i j = ⟨α_i, α_j^∨⟩`, so
the simple reflection `s_i(α_j) = α_j - a_{ij} α_i` of Fomin–Zelevinsky uses the transpose
`a_{ij} = (b.cartanMatrix)ᵀ i j`. -/
theorem reflection_root_eq_sub_cartanMatrix_transpose [P.IsCrystallographic]
    (b : P.Base) (i j : b.support) :
    P.reflection (i : ι) (P.root (j : ι)) =
      P.root (j : ι) - (b.cartanMatrix.transpose i j) • P.root (i : ι) := by
  rw [P.reflection_apply_root, ← P.algebraMap_pairingIn ℤ (j : ι) (i : ι),
    ← Int.cast_smul_eq_zsmul (R := K)]
  simp only [Matrix.transpose_apply, Base.cartanMatrix, Base.cartanMatrixIn_def]
  rw [show ((P.pairingIn ℤ (j : ι) (i : ι) : ℤ) : K) =
      algebraMap ℤ K (P.pairingIn ℤ (j : ι) (i : ι)) by simp]

/-- The number of almost-positive roots equals the rank plus the number of positive roots. -/
theorem natCard_almostPosRoots [Finite ι] (b : P.Base) :
    Nat.card b.almostPosRoots = b.support.card + (posRoots P b).ncard := by
  classical
  have halmost : b.almostPosRoots =
      posRoots P b ∪ Set.range (fun i : b.support ↦ (b.almostPosNegativeSimple i : ι)) := by
    ext r
    simp only [Set.mem_union, mem_almostPosRoots, mem_posRoots, Set.mem_range,
      coe_almostPosNegativeSimple, eq_comm]
  have hdisj : Disjoint (posRoots P b)
      (Set.range (fun i : b.support ↦ (b.almostPosNegativeSimple i : ι))) := by
    rw [Set.disjoint_left]
    rintro r hr ⟨i, hi⟩
    rw [← hi] at hr
    exact b.not_isPos_almostPosNegativeSimple i ((mem_posRoots P b _).mp hr)
  have hinj : Function.Injective (fun i : b.support ↦ (b.almostPosNegativeSimple i : ι)) :=
    Subtype.coe_injective.comp b.almostPosNegativeSimple_injective
  rw [Nat.card_coe_set_eq, halmost, Set.ncard_union_eq hdisj,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe, add_comm]

/-- For a base of a root pairing on a finite index set, `|Φ_{≥ -1}| = rank + |Φ| / 2`. -/
theorem natCard_almostPosRoots_eq_card_support_add_div_two [Finite ι] (b : P.Base) :
    Nat.card b.almostPosRoots = b.support.card + Nat.card ι / 2 := by
  rw [b.natCard_almostPosRoots, ncard_posRoots_eq_natCard_div_two P b]

end Basics

/-! ### Compatibility relation and compatible sets -/

section Compatibility

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- Two almost-positive roots are **compatible** when their compatibility degree vanishes. -/
def Compatible (α β : b.almostPosRoots) : Prop :=
  b.compatibilityDegree α β = 0

theorem compatible_def {α β : b.almostPosRoots} :
    b.Compatible α β ↔ b.compatibilityDegree α β = 0 :=
  Iff.rfl

@[simp]
theorem compatible_self (α : b.almostPosRoots) : b.Compatible α α :=
  b.compatibilityDegree_self α

theorem compatible_symm {α β : b.almostPosRoots} (h : b.Compatible α β) :
    b.Compatible β α :=
  (b.compatibilityDegree_eq_zero_iff α β).mp h

theorem compatible_comm (α β : b.almostPosRoots) :
    b.Compatible α β ↔ b.Compatible β α :=
  b.compatibilityDegree_eq_zero_iff α β

@[simp]
theorem compatible_bipartiteAlmostPosReflection [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (α β : b.almostPosRoots) :
    b.Compatible (b.bipartiteAlmostPosReflection c x α)
        (b.bipartiteAlmostPosReflection c x β) ↔ b.Compatible α β := by
  simp only [compatible_def, b.compatibilityDegree_bipartiteAlmostPosReflection]

theorem compatible_almostPosNegativeSimple_iff (i : b.support) (β : b.almostPosRoots) :
    b.Compatible (b.almostPosNegativeSimple i) β ↔ b.rootCoefficients (β : ι) i ≤ 0 := by
  rw [compatible_def, b.compatibilityDegree_almostPosNegativeSimple, Int.toNat_eq_zero]

@[simp]
theorem compatible_almostPosNegativeSimple_almostPosNegativeSimple (i j : b.support) :
    b.Compatible (b.almostPosNegativeSimple i) (b.almostPosNegativeSimple j) :=
  b.compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple i j

theorem compatible_almostPosNegativeSimple_almostPosSimple_iff (i j : b.support) :
    b.Compatible (b.almostPosNegativeSimple i) (b.almostPosSimple j) ↔ i ≠ j := by
  classical
  rw [compatible_def, b.compatibilityDegree_almostPosNegativeSimple_almostPosSimple]
  split_ifs with h <;> simp [h]

theorem compatible_flip_iff (α β : b.almostPosRoots) :
    b.flip.Compatible (b.almostPosFlipEquiv α) (b.almostPosFlipEquiv β) ↔ b.Compatible α β := by
  rw [compatible_def, b.compatibilityDegree_flip, ← compatible_def, compatible_comm]

/-- A subset of `b.almostPosRoots` is **compatible** when every two elements in it are
compatible. -/
def IsCompatibleSet (S : Set b.almostPosRoots) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, b.Compatible α β

theorem isCompatibleSet_def {S : Set b.almostPosRoots} :
    b.IsCompatibleSet S ↔ ∀ α ∈ S, ∀ β ∈ S, b.Compatible α β :=
  Iff.rfl

theorem isCompatibleSet_iff_pairwise {S : Set b.almostPosRoots} :
    b.IsCompatibleSet S ↔ S.Pairwise b.Compatible :=
  ⟨fun h α hα β hβ _ ↦ h α hα β hβ, fun h α hα β hβ ↦ by
    rcases eq_or_ne α β with rfl | hne
    · exact b.compatible_self α
    · exact h hα hβ hne⟩

@[simp]
theorem isCompatibleSet_empty : b.IsCompatibleSet ∅ := fun _ h ↦ h.elim

@[simp]
theorem isCompatibleSet_singleton (α : b.almostPosRoots) : b.IsCompatibleSet {α} := by
  rintro _ rfl _ rfl
  exact b.compatible_self _

theorem isCompatibleSet_mono {S T : Set b.almostPosRoots} (hT : b.IsCompatibleSet T)
    (hST : S ⊆ T) : b.IsCompatibleSet S :=
  fun α hα β hβ ↦ hT α (hST hα) β (hST hβ)

theorem isCompatibleSet_insert_iff {α : b.almostPosRoots} {S : Set b.almostPosRoots} :
    b.IsCompatibleSet (insert α S) ↔ b.IsCompatibleSet S ∧ ∀ β ∈ S, b.Compatible α β := by
  refine ⟨fun h ↦ ⟨fun x hx y hy ↦ h x (Or.inr hx) y (Or.inr hy),
      fun β hβ ↦ h α (Or.inl rfl) β (Or.inr hβ)⟩,
    fun ⟨hS, hα⟩ ↦ ?_⟩
  rintro _ (rfl | hx) _ (rfl | hy)
  · exact b.compatible_self _
  · exact hα _ hy
  · exact b.compatible_symm (hα _ hx)
  · exact hS _ hx _ hy

@[simp]
theorem isCompatibleSet_image_bipartiteAlmostPosReflection_iff [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool)
    (S : Set b.almostPosRoots) :
    b.IsCompatibleSet (b.bipartiteAlmostPosReflection c x '' S) ↔ b.IsCompatibleSet S := by
  simp only [isCompatibleSet_def, Set.forall_mem_image, b.compatible_bipartiteAlmostPosReflection]

theorem isCompatibleSet_range_almostPosNegativeSimple :
    b.IsCompatibleSet (Set.range b.almostPosNegativeSimple) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact b.compatible_almostPosNegativeSimple_almostPosNegativeSimple i j

end Compatibility

/-! ### Clusters and the cluster exchange graph -/

section Clusters

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- A **cluster** of almost-positive roots is a maximal pairwise-compatible subset of
`b.almostPosRoots`. -/
def IsCluster (C : Set b.almostPosRoots) : Prop :=
  Maximal b.IsCompatibleSet C

theorem isCluster_iff {C : Set b.almostPosRoots} :
    b.IsCluster C ↔ b.IsCompatibleSet C ∧ ∀ S, b.IsCompatibleSet S → C ⊆ S → S = C := by
  rw [IsCluster, maximal_iff]
  refine ⟨fun ⟨hC, hmax⟩ ↦ ⟨hC, fun S hS hCS ↦ (hmax hS hCS).symm⟩,
    fun ⟨hC, heq⟩ ↦ ⟨hC, fun S hS hCS ↦ (heq S hS hCS).symm⟩⟩

theorem isCompatibleSet_of_isCluster {C : Set b.almostPosRoots} (hC : b.IsCluster C) :
    b.IsCompatibleSet C :=
  hC.prop

theorem eq_of_isCluster_of_isCompatibleSet {C S : Set b.almostPosRoots} (hC : b.IsCluster C)
    (hS : b.IsCompatibleSet S) (hCS : C ⊆ S) : S = C :=
  (b.isCluster_iff.mp hC).2 S hS hCS

private lemma isCluster_image_of_isCompatibleSet_iff {e : Equiv.Perm b.almostPosRoots}
    (he : ∀ S, b.IsCompatibleSet (e '' S) ↔ b.IsCompatibleSet S)
    {C : Set b.almostPosRoots} (hC : b.IsCluster C) :
    b.IsCluster (e '' C) := by
  refine b.isCluster_iff.mpr ⟨(he C).mpr (b.isCompatibleSet_of_isCluster hC), fun S hS hCS ↦ ?_⟩
  have h1 : b.IsCompatibleSet (e.symm '' S) :=
    (he _).mp (by rwa [Equiv.image_symm_image])
  have h2 : C ⊆ e.symm '' S := fun x hx ↦ ⟨e x, hCS ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have h3 := congrArg (e '' ·) (b.eq_of_isCluster_of_isCompatibleSet hC h1 h2)
  rwa [Equiv.image_symm_image] at h3

@[simp]
theorem isCluster_image_bipartiteAlmostPosReflection_iff [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool)
    (C : Set b.almostPosRoots) :
    b.IsCluster (b.bipartiteAlmostPosReflection c x '' C) ↔ b.IsCluster C := by
  let τ := b.bipartiteAlmostPosReflection c x
  have he : ∀ S, b.IsCompatibleSet (τ '' S) ↔ b.IsCompatibleSet S :=
    b.isCompatibleSet_image_bipartiteAlmostPosReflection_iff c x
  refine ⟨fun h ↦ ?_, b.isCluster_image_of_isCompatibleSet_iff he⟩
  have h' := b.isCluster_image_of_isCompatibleSet_iff
    (e := τ⁻¹) (fun S ↦ by simpa [Equiv.Perm.inv_def] using (he (τ.symm '' S)).symm) h
  simpa [τ, Equiv.Perm.inv_def, Set.image_image] using h'

/-- The negative simple roots form a cluster (the initial cluster). -/
theorem isCluster_range_almostPosNegativeSimple :
    b.IsCluster (Set.range b.almostPosNegativeSimple) := by
  classical
  refine b.isCluster_iff.mpr ⟨b.isCompatibleSet_range_almostPosNegativeSimple, fun S hS hCS ↦ ?_⟩
  refine Set.Subset.antisymm (fun β hβ ↦ ?_) hCS
  rcases b.mem_almostPosRoots.mp β.property with hpos | ⟨k, hk⟩
  · exfalso
    have hcoeff : ∀ i : b.support, b.rootCoefficients (β : ι) i = 0 := fun i ↦ le_antisymm
      ((b.compatible_almostPosNegativeSimple_iff i β).mp (hS _ (hCS ⟨i, rfl⟩) _ hβ))
      (b.zero_le_rootCoefficients_iff.mpr hpos i)
    have hzero : P.root (β : ι) = 0 := by
      simpa [hcoeff] using (b.sum_rootCoefficients_smul_root (β : ι)).symm
    exact P.ne_zero (β : ι) hzero
  · exact ⟨k, Subtype.ext ((b.coe_almostPosNegativeSimple k).trans hk)⟩

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] in
theorem ncard_range_almostPosNegativeSimple :
    (Set.range b.almostPosNegativeSimple).ncard = b.support.card := by
  rw [Set.ncard_range_of_injective b.almostPosNegativeSimple_injective,
    Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma eq_almostPosSimple_of_isPos_of_forall_ne_compatible
    {i : b.support} {β : b.almostPosRoots} (hpos : b.IsPos (β : ι))
    (hcompat : ∀ j : b.support, j ≠ i → b.Compatible (b.almostPosNegativeSimple j) β) :
    β = b.almostPosSimple i := by
  classical
  have hzero : ∀ j : b.support, j ≠ i → b.rootCoefficients (β : ι) j = 0 := fun j hj ↦
    le_antisymm ((b.compatible_almostPosNegativeSimple_iff j β).mp (hcompat j hj))
      (b.zero_le_rootCoefficients_iff.mpr hpos j)
  have hsum : P.root (β : ι) = (b.rootCoefficients (β : ι) i : K) • P.root (i : ι) := by
    have h := (b.sum_rootCoefficients_smul_root (β : ι)).symm
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hzero j hj, zero_smul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h
    simpa only [← Int.cast_smul_eq_zsmul (R := K)] using h
  by_contra hne
  have hβi : (β : ι) ≠ (i : ι) := fun h ↦ hne (Subtype.ext (h.trans (b.coe_almostPosSimple i).symm))
  have hneg : P.root (β : ι) ≠ -P.root (i : ι) := by
    intro h
    have hsum_neg : ∑ k : b.support, (if k = i then (-1 : ℤ) else 0) • P.root (k : ι) =
        P.root (β : ι) := by
      simp [h]
    have hc : b.rootCoefficients (β : ι) i = -1 := by
      rw [b.rootCoefficients_eq_iff.mpr hsum_neg]; simp
    have hnonneg := b.zero_le_rootCoefficients_iff.mpr hpos i
    have hcontra : (0 : ℤ) ≤ -1 := by rw [← hc]; exact hnonneg
    exact absurd hcontra (by decide)
  have hlin := RootPairing.IsReduced.linearIndependent (P := P) hβi hneg
  have hdep := Fintype.linearIndependent_iff.mp hlin ![1, -(b.rootCoefficients (β : ι) i : K)]
    (by simp [hsum]) 0
  simp at hdep

/-- Exchanging `-α_i` for `α_i` in the initial negative simple cluster produces a cluster. -/
theorem isCluster_insert_almostPosSimple_diff (i : b.support) :
    b.IsCluster (insert (b.almostPosSimple i)
      (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i})) := by
  classical
  let S₀ := Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}
  have hS₀ : b.IsCompatibleSet S₀ :=
    b.isCompatibleSet_mono b.isCompatibleSet_range_almostPosNegativeSimple Set.sdiff_subset
  have hcomp : b.IsCompatibleSet (insert (b.almostPosSimple i) S₀) := by
    refine b.isCompatibleSet_insert_iff.mpr ⟨hS₀, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hjne⟩
    exact b.compatible_symm ((b.compatible_almostPosNegativeSimple_almostPosSimple_iff j i).mpr
      fun heq ↦ hjne (by subst heq; rfl))
  refine b.isCluster_iff.mpr ⟨hcomp, fun S hS hsub ↦ Set.Subset.antisymm (fun γ hγ ↦ ?_) hsub⟩
  rcases b.mem_almostPosRoots.mp γ.property with hpos | ⟨k, hk⟩
  · refine Or.inl (b.eq_almostPosSimple_of_isPos_of_forall_ne_compatible hpos fun j hj ↦ ?_)
    have hjmem : b.almostPosNegativeSimple j ∈ S := hsub (Or.inr ⟨⟨j, rfl⟩, fun heq ↦
      hj (b.almostPosNegativeSimple_injective heq)⟩)
    exact hS _ hjmem _ hγ
  · have hγeq : γ = b.almostPosNegativeSimple k :=
      Subtype.ext (hk.symm.trans (b.coe_almostPosNegativeSimple k).symm)
    subst hγeq
    by_cases hki : k = i
    · subst hki
      exfalso
      have hinc := hS _ hγ _ (hsub (Or.inl rfl))
      exact (b.compatible_almostPosNegativeSimple_almostPosSimple_iff k k).mp hinc rfl
    · exact Or.inr ⟨⟨k, rfl⟩, fun heq ↦ hki (b.almostPosNegativeSimple_injective heq)⟩

/-- In the initial negative simple cluster, `-α_i` has a unique exchange partner, namely `α_i`. -/
theorem existsUnique_isCluster_insert_diff_almostPosNegativeSimple (i : b.support) :
    ∃! β : b.almostPosRoots, β ≠ b.almostPosNegativeSimple i ∧
      b.IsCluster (insert β
        (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i})) := by
  classical
  refine ⟨b.almostPosSimple i, ⟨fun h ↦ b.not_isPos_almostPosNegativeSimple i ?_,
      b.isCluster_insert_almostPosSimple_diff i⟩, fun β ⟨hne, hC⟩ ↦ ?_⟩
  · have hcoe := congrArg Subtype.val h
    rw [coe_almostPosSimple, coe_almostPosNegativeSimple] at hcoe
    simpa [← hcoe] using b.isPos_of_mem_support i.property
  · rcases b.mem_almostPosRoots.mp β.property with hpos | ⟨k, hk⟩
    · refine b.eq_almostPosSimple_of_isPos_of_forall_ne_compatible hpos fun j hj ↦ ?_
      have hjmem : b.almostPosNegativeSimple j ∈
          insert β (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}) :=
        Or.inr ⟨⟨j, rfl⟩, fun heq ↦ hj (b.almostPosNegativeSimple_injective heq)⟩
      exact (b.isCompatibleSet_of_isCluster hC) _ hjmem _ (Or.inl rfl)
    · exfalso
      have hβ : β = b.almostPosNegativeSimple k :=
        Subtype.ext (hk.symm.trans (b.coe_almostPosNegativeSimple k).symm)
      have hmem : β ∈ Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i} :=
        ⟨⟨k, hβ.symm⟩, fun heq ↦ hne (heq ▸ rfl)⟩
      have hsub : insert β (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}) ⊆
          Set.range b.almostPosNegativeSimple := by
        rw [Set.insert_eq_of_mem hmem]
        exact Set.sdiff_subset
      have heq := b.eq_of_isCluster_of_isCompatibleSet hC
        b.isCompatibleSet_range_almostPosNegativeSimple hsub
      have hi_mem : b.almostPosNegativeSimple i ∈
          insert β (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}) :=
        heq ▸ ⟨i, rfl⟩
      rcases hi_mem with rfl | ⟨_, hne'⟩
      · exact hne rfl
      · exact hne' rfl

/-- The **cluster exchange graph** on `b.almostPosRoots`: two clusters are adjacent when they
differ by exchanging a single almost-positive root. -/
def clusterExchangeGraph : SimpleGraph {C : Set b.almostPosRoots // b.IsCluster C} where
  Adj C₁ C₂ := ∃ α ∈ C₁.val, ∃ β ∈ C₂.val, α ≠ β ∧ C₁.val \ {α} = C₂.val \ {β}
  symm := ⟨fun _ _ ⟨α, hα, β, hβ, hne, heq⟩ ↦ ⟨β, hβ, α, hα, hne.symm, heq.symm⟩⟩
  loopless := ⟨fun C ⟨α, _, β, hβ, hne, heq⟩ ↦ by
    have hmem : β ∈ C.val \ {α} := ⟨hβ, hne.symm⟩
    rw [heq] at hmem
    exact hmem.2 rfl⟩

/-- Each bipartite reflection `τ_x` acts as a graph automorphism of the cluster exchange graph. -/
noncomputable def bipartiteAlmostPosReflectionClusterIso [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    b.clusterExchangeGraph ≃g b.clusterExchangeGraph where
  toFun C := ⟨b.bipartiteAlmostPosReflection c x '' C.val,
    (b.isCluster_image_bipartiteAlmostPosReflection_iff c x C.val).mpr C.property⟩
  invFun C := ⟨(b.bipartiteAlmostPosReflection c x).symm '' C.val, by
    let τ := b.bipartiteAlmostPosReflection c x
    have h := (b.isCluster_image_bipartiteAlmostPosReflection_iff c x (τ.symm '' C.val)).mp
    rw [Equiv.image_symm_image] at h
    exact h C.property⟩
  left_inv C := Subtype.ext (Equiv.symm_image_image _ _)
  right_inv C := Subtype.ext (Equiv.image_symm_image _ _)
  map_rel_iff' {C₁ C₂} := by
    let τ := b.bipartiteAlmostPosReflection c x
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, hne, heq⟩
      refine ⟨α, hα, β, hβ, fun h ↦ hne (congrArg τ h), ?_⟩
      change (τ '' C₁.val) \ {τ α} = (τ '' C₂.val) \ {τ β} at heq
      rw [← Set.image_singleton, ← Set.image_sdiff τ.injective,
        ← Set.image_singleton, ← Set.image_sdiff τ.injective] at heq
      exact Set.image_injective.mpr τ.injective heq
    · rintro ⟨α, hα, β, hβ, hne, heq⟩
      refine ⟨τ α, ⟨α, hα, rfl⟩, τ β, ⟨β, hβ, rfl⟩, fun h ↦ hne (τ.injective h), ?_⟩
      change (τ '' C₁.val) \ {τ α} = (τ '' C₂.val) \ {τ β}
      rw [← Set.image_singleton, ← Set.image_sdiff τ.injective,
        ← Set.image_singleton, ← Set.image_sdiff τ.injective, heq]

/-- Each initial exchange cluster is adjacent in `b.clusterExchangeGraph` to the initial
negative simple cluster. -/
theorem clusterExchangeGraph_adj_range_almostPosNegativeSimple (i : b.support) :
    b.clusterExchangeGraph.Adj
      ⟨Set.range b.almostPosNegativeSimple, b.isCluster_range_almostPosNegativeSimple⟩
      ⟨insert (b.almostPosSimple i)
          (Set.range b.almostPosNegativeSimple \ {b.almostPosNegativeSimple i}),
        b.isCluster_insert_almostPosSimple_diff i⟩ := by
  refine ⟨b.almostPosNegativeSimple i, ⟨i, rfl⟩, b.almostPosSimple i, Or.inl rfl,
    fun h ↦ b.not_isPos_almostPosNegativeSimple i ?_, ?_⟩
  · have hcoe := congrArg Subtype.val h
    rw [coe_almostPosNegativeSimple, coe_almostPosSimple] at hcoe
    simpa [hcoe] using b.isPos_of_mem_support i.property
  · ext γ
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨k, rfl⟩, hne⟩
      exact ⟨Or.inr ⟨⟨k, rfl⟩, hne⟩, fun h ↦ b.not_isPos_almostPosNegativeSimple k
        (by
          have hcoe := congrArg Subtype.val h
          rw [coe_almostPosNegativeSimple, coe_almostPosSimple] at hcoe
          simpa [hcoe] using b.isPos_of_mem_support i.property)⟩
    · rintro ⟨rfl | ⟨⟨k, rfl⟩, hne⟩, hne2⟩
      · exact absurd rfl hne2
      · exact ⟨⟨k, rfl⟩, hne⟩

end Clusters

/-! ### Rank-two checks (types `A₂`, `B₂`, `G₂`) -/

section Checks

/-- Type `A₂` has `5` almost-positive roots. -/
theorem natCard_almostPosRoots_A_two (ht : (DynkinType.A 2).Valid := by decide) :
    Nat.card ((DynkinType.A 2).rationalBase ht).almostPosRoots = 5 := by
  rw [RootPairing.Base.natCard_almostPosRoots_eq_card_support_add_div_two,
    ← Fintype.card_coe, Fintype.card_congr ((DynkinType.A 2).simpleSupportEquiv ht).symm,
    Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp [DynkinType.rank, DynkinType.numRoots]

/-- Type `B₂` has `6` almost-positive roots. -/
theorem natCard_almostPosRoots_B_two (ht : (DynkinType.B 2).Valid := by decide) :
    Nat.card ((DynkinType.B 2).rationalBase ht).almostPosRoots = 6 := by
  rw [RootPairing.Base.natCard_almostPosRoots_eq_card_support_add_div_two,
    ← Fintype.card_coe, Fintype.card_congr ((DynkinType.B 2).simpleSupportEquiv ht).symm,
    Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp [DynkinType.rank, DynkinType.numRoots]

/-- Type `G₂` has `8` almost-positive roots. -/
theorem natCard_almostPosRoots_G2 (ht : DynkinType.G2.Valid := by decide) :
    Nat.card (DynkinType.G2.rationalBase ht).almostPosRoots = 8 := by
  rw [RootPairing.Base.natCard_almostPosRoots_eq_card_support_add_div_two,
    ← Fintype.card_coe, Fintype.card_congr (DynkinType.G2.simpleSupportEquiv ht).symm,
    Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp [DynkinType.rank, DynkinType.numRoots]

private lemma rootForm_self_mul_pairing {ι K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)
    [Fintype ι] (u v : ι) :
    P.RootForm (P.root u) (P.root u) * P.pairing v u = 2 * P.RootForm (P.root v) (P.root u) := by
  have hs := congrArg (P.toLinearMap (P.root v)) (P.rootForm_self_smul_coroot u)
  simp only [map_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    P.toLinearMap_apply_apply_Polarization] at hs
  have hsym : P.RootForm (P.root u) (P.root v) = P.RootForm (P.root v) (P.root u) := by
    simpa only [RingHom.id_apply] using P.rootForm_symmetric.eq (P.root u) (P.root v)
  rw [hsym] at hs
  exact hs

/-- In `A₂`, the highest root `α₀ + α₁` has compatibility degree `1` with `-α₀`, whereas
`-α₀` and `α₁` are compatible. -/
theorem compatibilityDegree_A_two_example (ht : (DynkinType.A 2).Valid := by decide) :
    let b := (DynkinType.A 2).rationalBase ht
    let i₀ := (DynkinType.A 2).simpleSupportEquiv ht (0 : Fin 2)
    let i₁ := (DynkinType.A 2).simpleSupportEquiv ht (1 : Fin 2)
    let β : b.almostPosRoots := ⟨((DynkinType.A 2).rationalRootSystem ht).reflectionPerm
      i₁.val i₀.val,
      b.mem_almostPosRoots.mpr (Or.inl
        ((b.isPos_of_mem_support i₀.property).reflectionPerm i₁.property (fun h ↦ by
          have h' : ((0 : Fin 2) : Fin (DynkinType.A 2).rank) = (1 : Fin 2) :=
            (DynkinType.simpleSupportEquiv (DynkinType.A 2) ht).injective (Subtype.ext h)
          exact absurd (show (0 : Fin 2) = 1 from h') (by decide))))⟩
    b.compatibilityDegree (b.almostPosNegativeSimple i₀) β = 1 ∧
      b.Compatible (b.almostPosNegativeSimple i₀) (b.almostPosSimple i₁) := by
  intro b i₀ i₁ β
  let P := (DynkinType.A 2).rationalRootSystem ht
  have h01 : i₀ ≠ i₁ := fun h ↦ by
    have h' : ((0 : Fin 2) : Fin (DynkinType.A 2).rank) = (1 : Fin 2) :=
      (DynkinType.simpleSupportEquiv (DynkinType.A 2) ht).injective h
    exact absurd (show (0 : Fin 2) = 1 from h') (by decide)
  have hcartan : b.cartanMatrix i₀ i₁ = -1 := by
    have hcm := (DynkinType.A 2).cartanMatrix_rationalBase ht (0 : Fin 2) (1 : Fin 2)
    dsimp only [b, i₀, i₁]
    rw [hcm, DynkinType.cartanMatrix_A_two_eq]; decide
  have hβ : P.root β.val = P.root i₀.val + P.root i₁.val := by
    change P.root (P.reflectionPerm i₁.val i₀.val) = _
    rw [P.root_reflectionPerm, b.reflection_root_eq_sub_cartanMatrix_transpose i₁ i₀,
      Matrix.transpose_apply, hcartan, neg_smul, one_smul, sub_neg_eq_add]
  have hsum : ∑ k : b.support, (if k = i₀ ∨ k = i₁ then (1 : ℤ) else 0) • P.root k.val =
      P.root β.val := by
    have hz : ∀ k ∈ (Finset.univ.erase i₀).erase i₁,
        (if k = i₀ ∨ k = i₁ then (1 : ℤ) else 0) • P.root k.val = 0 := by
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      rw [ite_eq_right (fun h ↦ h.elim (fun heq ↦ hk.2 heq) (fun heq ↦ hk.1 heq)), zero_smul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
      Finset.sum_eq_zero hz, add_zero, ite_eq_left (Or.inl rfl),
      ite_eq_left (Or.inr rfl), one_smul, one_smul, hβ]
  have hcoe : b.rootCoefficients β.val i₀ = 1 := by
    rw [b.rootCoefficients_eq_iff.mpr hsum]
    dsimp only
    rw [ite_eq_left (Or.inl rfl)]
  refine ⟨by rw [b.compatibilityDegree_almostPosNegativeSimple, hcoe]; rfl, ?_⟩
  exact (b.compatible_almostPosNegativeSimple_almostPosSimple_iff i₀ i₁).mpr h01

private lemma rootForm_ratio_B_two (ht : (DynkinType.B 2).Valid) :
    let P := (DynkinType.B 2).rationalRootSystem ht
    let i₀ := (DynkinType.B 2).simpleSupportEquiv ht (0 : Fin 2)
    let i₁ := (DynkinType.B 2).simpleSupportEquiv ht (1 : Fin 2)
    P.RootForm (P.root i₀.val) (P.root i₀.val) =
      2 * P.RootForm (P.root i₁.val) (P.root i₁.val) := by
  intro P i₀ i₁
  let b := (DynkinType.B 2).rationalBase ht
  have h01 : b.cartanMatrix i₀ i₁ = -2 := by
    have hcm := (DynkinType.B 2).cartanMatrix_rationalBase ht (0 : Fin 2) (1 : Fin 2)
    dsimp only [b, i₀, i₁]
    rw [hcm, DynkinType.cartanMatrix_B_two_eq]; decide
  have h10 : b.cartanMatrix i₁ i₀ = -1 := by
    have hcm := (DynkinType.B 2).cartanMatrix_rationalBase ht (1 : Fin 2) (0 : Fin 2)
    dsimp only [b, i₀, i₁]
    rw [hcm, DynkinType.cartanMatrix_B_two_eq]; decide
  have h1 := rootForm_self_mul_pairing P i₀.val i₁.val
  have h2 := rootForm_self_mul_pairing P i₁.val i₀.val
  have hsym : P.RootForm (P.root i₁.val) (P.root i₀.val) =
      P.RootForm (P.root i₀.val) (P.root i₁.val) := by
    simpa only [RingHom.id_apply] using P.rootForm_symmetric.eq (P.root i₁.val) (P.root i₀.val)
  rw [← hsym] at h2
  have hp01 : P.pairing i₀.val i₁.val = -2 := by
    have h01' : P.pairingIn ℤ i₀.val i₁.val = -2 := by
      dsimp only [b, P] at h01 ⊢
      rw [Base.cartanMatrix, Base.cartanMatrixIn_def] at h01
      exact h01
    rw [← P.algebraMap_pairingIn ℤ, h01']
    norm_num
  have hp10 : P.pairing i₁.val i₀.val = -1 := by
    have h10' : P.pairingIn ℤ i₁.val i₀.val = -1 := by
      dsimp only [b, P] at h10 ⊢
      rw [Base.cartanMatrix, Base.cartanMatrixIn_def] at h10
      exact h10
    rw [← P.algebraMap_pairingIn ℤ, h10']
    norm_num
  rw [hp10] at h1
  rw [hp01] at h2
  linarith

private lemma B_two_reflection_coe1 (ht : (DynkinType.B 2).Valid) :
    let b := (DynkinType.B 2).rationalBase ht
    let P := (DynkinType.B 2).rationalRootSystem ht
    let i₀ := (DynkinType.B 2).simpleSupportEquiv ht (0 : Fin 2)
    let i₁ := (DynkinType.B 2).simpleSupportEquiv ht (1 : Fin 2)
    b.rootCoefficients (P.reflectionPerm i₁.val i₀.val) i₁ = 2 := by
  intro b P i₀ i₁
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have h' : ((0 : Fin 2) : Fin (DynkinType.B 2).rank) = (1 : Fin 2) :=
      (DynkinType.simpleSupportEquiv (DynkinType.B 2) ht).injective h
    exact absurd (show (0 : Fin 2) = 1 from h') (by decide)
  have h01 : b.cartanMatrix i₀ i₁ = -2 := by
    have hcm := (DynkinType.B 2).cartanMatrix_rationalBase ht (0 : Fin 2) (1 : Fin 2)
    dsimp only [b, i₀, i₁]
    rw [hcm, DynkinType.cartanMatrix_B_two_eq]; decide
  have hβ : P.root (P.reflectionPerm i₁.val i₀.val) = P.root i₀.val + (2 : ℤ) • P.root i₁.val := by
    rw [P.root_reflectionPerm, b.reflection_root_eq_sub_cartanMatrix_transpose i₁ i₀,
      Matrix.transpose_apply, h01, neg_smul, sub_neg_eq_add]
  have hsum : ∑ k : b.support,
      (if k = i₀ then (1 : ℤ) else if k = i₁ then 2 else 0) • P.root k.val =
      P.root (P.reflectionPerm i₁.val i₀.val) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩),
      Finset.sum_eq_zero (fun k hk ↦ ?_), add_zero, ite_eq_left rfl, one_smul,
      ite_eq_right hne.symm, ite_eq_left rfl, hβ]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [ite_eq_right hk.2, ite_eq_right hk.1, zero_smul]
  rw [b.rootCoefficients_eq_iff.mpr hsum]
  dsimp only
  rw [ite_eq_right hne.symm, ite_eq_left rfl]

/-- Non-simply-laced asymmetry check in `B₂`: taking `β = s₁(α₀) = α₀ + 2 α₁` with `α₀` long
and `α₁` short (`cartanMatrix = !![2, -2; -1, 2]`), we have `(-α₁ || β) = 2 ≠ 1 = (β || -α₁)`. -/
theorem compatibilityDegree_B_two_asymmetry (ht : (DynkinType.B 2).Valid := by decide) :
    let b := (DynkinType.B 2).rationalBase ht
    let i₀ := (DynkinType.B 2).simpleSupportEquiv ht (0 : Fin 2)
    let i₁ := (DynkinType.B 2).simpleSupportEquiv ht (1 : Fin 2)
    let β : b.almostPosRoots := ⟨((DynkinType.B 2).rationalRootSystem ht).reflectionPerm
      i₁.val i₀.val,
      b.mem_almostPosRoots.mpr (Or.inl
        ((b.isPos_of_mem_support i₀.property).reflectionPerm i₁.property (fun h ↦ by
          have h' : ((0 : Fin 2) : Fin (DynkinType.B 2).rank) = (1 : Fin 2) :=
            (DynkinType.simpleSupportEquiv (DynkinType.B 2) ht).injective (Subtype.ext h)
          exact absurd (show (0 : Fin 2) = 1 from h') (by decide))))⟩
    b.compatibilityDegree (b.almostPosNegativeSimple i₁) β = 2 ∧
      b.compatibilityDegree β (b.almostPosNegativeSimple i₁) = 1 := by
  intro b i₀ i₁ β
  let P := (DynkinType.B 2).rationalRootSystem ht
  have hdeg12 : b.compatibilityDegree (b.almostPosNegativeSimple i₁) β = 2 := by
    rw [b.compatibilityDegree_almostPosNegativeSimple, B_two_reflection_coe1 ht]; rfl
  have hnormβ : P.RootForm (P.root β.val) (P.root β.val) =
      P.RootForm (P.root i₀.val) (P.root i₀.val) := by
    change P.RootForm (P.root (P.reflectionPerm i₁.val i₀.val)) _ = _
    rw [P.root_reflectionPerm]
    exact P.rootForm_reflection_reflection_apply i₁.val (P.root i₀.val) (P.root i₀.val)
  have hnorm_neg1 : P.RootForm (P.root (b.almostPosNegativeSimple i₁).val)
      (P.root (b.almostPosNegativeSimple i₁).val) =
      P.RootForm (P.root i₁.val) (P.root i₁.val) := by
    rw [show (b.almostPosNegativeSimple i₁).val = P.reflectionPerm i₁.val i₁.val from
      b.coe_almostPosNegativeSimple i₁, P.root_reflectionPerm_self,
      map_neg (P.RootForm (-P.root i₁.val)), map_neg P.RootForm, LinearMap.neg_apply, neg_neg]
  have hdual := b.rootForm_mul_compatibilityDegree_eq β (b.almostPosNegativeSimple i₁)
  rw [hnormβ, hnorm_neg1, rootForm_ratio_B_two ht, hdeg12, mul_comm (2 : ℚ), mul_assoc] at hdual
  have hnz : P.RootForm (P.root i₁.val) (P.root i₁.val) ≠ 0 :=
    RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) i₁.val
  have hdeg21 : b.compatibilityDegree β (b.almostPosNegativeSimple i₁) = 1 := by
    have hrat := mul_left_cancel₀ hnz hdual
    have : 2 * (b.compatibilityDegree β (b.almostPosNegativeSimple i₁) : ℚ) = 2 * 1 := by
      simpa using hrat
    exact_mod_cast mul_left_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0) this
  exact ⟨hdeg12, hdeg21⟩

end Checks

end RootPairing.Base
