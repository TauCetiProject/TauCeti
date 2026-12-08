/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CocycleCount
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.AffineAction

/-!
# Selmer groups of a number field

Let `K` be a field (a number field in the case of interest) inside a field `Ω`, `G_K = Gal(Ω/K)`
with the Krull topology, and `M` a `G_K`-module with a compatible topology. A place of `Ω` is a
valuation subring `A` of `Ω`, with decomposition group `D_A` and inertia group `I_A ≤ D_A`; a
*complex conjugation* in `G_K` is an element acting as complex conjugation through some embedding
`Ω →+* ℂ`.

Fix a set `S` of finite places of `K`, a place `A_v` of `Ω` above each `v ∈ S`, a subgroup
`ℒ_v ≤ H¹(D_{A_v}, M)` for each `v ∈ S`, and a set `P` of finite places. The Selmer structure
`𝓛^P` (`TauCeti.GaloisRep.selmerStructure`) has the local conditions

* `ℒ_v` at `A_v`, for `v ∈ S`;
* all of `H¹(D_A, M)` at the places `A` above `v ∈ P ∖ S`;
* the unramified classes `ker(H¹(D_A, M) → H¹(I_A, M))` at the places `A` above the finite places
  outside `S ∪ P`;
* `0` in `H¹(⟨c⟩, M)` at each complex conjugation `c`,

and its Selmer group `H¹_{𝓛^P}(K, M)` is the group of the classes of `H¹(G_K, M)` whose
restrictions satisfy them (`TauCeti.GaloisRep.mem_selmerGroup_selmerStructure_iff`).

The *Selmer cocycles* `Z(P)` (`TauCeti.GaloisRep.selmerCocycles`) are the cocycles of `G_K` that
vanish on `I_A` for every place `A` above a finite place outside `S ∪ P`, whose restriction to
`D_{A_v}` lies in a given group `L_v` of functions for `v ∈ S`, and that vanish at every complex
conjugation. When the inertia groups above the finite places outside `S ∪ P` and the complex
conjugations fix `M`, and `L_v` contains the coboundaries and has the classes `ℒ_v`, the Selmer
cocycles are the cocycles whose class lies in `H¹_{𝓛^P}(K, M)`, and the counts of cocycles and
classes agree up to `#M / #H⁰`.

## Main definitions

* `TauCeti.GaloisRep.SelmerPlace`: the places carrying a local condition.
* `TauCeti.GaloisRep.selmerStructure`: the Selmer structure `𝓛^P`.
* `TauCeti.GaloisRep.selmerCocycles`: the Selmer cocycles `Z(P)`.

## Main results

* `TauCeti.GaloisRep.mem_selmerGroup_selmerStructure_iff`: membership in `H¹_{𝓛^P}(K, M)`.
* `TauCeti.GaloisRep.mem_selmerCocycles_iff_mem_selmerGroup`: the Selmer cocycles are the cocycles
  of Selmer classes.
* `TauCeti.GaloisRep.B1_le_selmerCocycles`: the Selmer cocycles contain the coboundaries.
* `TauCeti.GaloisRep.natCard_selmerCocycles_mul_natCard_H0`:
  `#Z(P) · #H⁰(G_K, M) = #H¹_{𝓛^P}(K, M) · #M`.
* `TauCeti.GaloisRep.natCard_inf_Z1_mul_natCard_H0`: `#(L_v ⊓ Z¹) · #H⁰(D_{A_v}, M) = #ℒ_v · #M`.

## References

* R. Greenberg, *Galois representations with open image*, Ann. Math. Québec 40 (2016), §2.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  I.5, for Selmer structures and unramified local conditions.

## Provenance

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/ClassField/GreenbergWiles/SelmerClasses.lean` and
`src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean` (Apache-2.0; descends from lsernau/grh-lean).
Restated with Tau Ceti's Selmer structures on continuous `H¹`, Mathlib's decomposition and inertia
subgroups of valuation subrings, and Tau Ceti's places of `Ω` above a prime.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.ContCohomology

namespace TauCeti.GaloisRep

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- **The places carrying a local condition** of a Selmer structure of `K` relative to a set `S`
of finite places: one place for each `v ∈ S`, the places of `Ω` above each finite place outside
`S`, and the complex conjugations in `Gal(Ω/K)`. -/
inductive SelmerPlace
  /-- A finite place of `S`, where the local condition is prescribed. -/
  | ofMem (v : S)
  /-- A place `A` of `Ω` above a finite place `v ∉ S`. -/
  | ofLiesOver (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) (A : ValuationSubring Ω)
      (hA : A.LiesOver v)
  /-- A complex conjugation `c` of `Gal(Ω/K)`. -/
  | ofConj (c : Ω ≃ₐ[K] Ω) (hc : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c)

variable {K Ω S}

/-- **The local group at a place carrying a local condition**: the decomposition group `D_{A_v}`
at `v ∈ S`, the decomposition group `D_A` at a place `A` above a finite place outside `S`, and
the group `⟨c⟩` at a complex conjugation `c`. -/
def SelmerPlace.localSubgroup (A : ∀ v : S, {B : ValuationSubring Ω // B.LiesOver v.val}) :
    SelmerPlace K Ω S → Subgroup (Ω ≃ₐ[K] Ω)
  | ofMem v => (A v).val.decompositionSubgroup K
  | ofLiesOver _ _ B _ => B.decompositionSubgroup K
  | ofConj c _ => Subgroup.zpowers c

variable (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (Ω ≃ₐ[K] Ω) M] [ContinuousSMul (Ω ≃ₐ[K] Ω) M]
  (A : ∀ v : S, {B : ValuationSubring Ω // B.LiesOver v.val})

/-- **The Selmer structure `𝓛^P` of a number field.** Its local conditions are `ℒ v` at the place
`A v` above `v ∈ S`, everything at the places above `v ∈ P ∖ S`, the unramified classes
`ker(H¹(D_B, M) → H¹(I_B, M))` at the places `B` above the finite places outside `S ∪ P`, and `0`
at the complex conjugations. -/
def selmerStructure (ℒ : ∀ v : S, AddSubgroup (H1 ((A v).val.decompositionSubgroup K) M))
    (P : Set (HeightOneSpectrum (𝓞 K))) :
    SelmerStructure (Ω ≃ₐ[K] Ω) M (fun i : SelmerPlace K Ω S ↦ i.localSubgroup A) fun _ ↦ M where
  groupHom _ := ContinuousMonoidHom.subgroupSubtype _
  coeffHom _ := AddMonoidHom.id M
  continuous_coeffHom _ := continuous_id
  coeffHom_smul _ := ContinuousMonoidHom.id_subgroupSubtype_smul M _
  localCondition
    | .ofMem v => ℒ v
    | .ofLiesOver v _ B _ => (explicitRes1 _ M (B.inertiaSubgroup K)).ker ⊔ ⨆ _ : v ∈ P, ⊤
    | .ofConj _ _ => ⊥

variable {M A} {ℒ : ∀ v : S, AddSubgroup (H1 ((A v).val.decompositionSubgroup K) M)}
  {P : Set (HeightOneSpectrum (𝓞 K))}

/-- The localisation maps of `𝓛^P` are the restrictions to the local groups. -/
theorem selmerStructure_localization (i : SelmerPlace K Ω S) :
    (selmerStructure M A ℒ P).localization i = explicitRes1 _ M (i.localSubgroup A) := by
  rw [SelmerStructure.localization_eq_explicitMap1, explicitRes1_eq_explicitMap1]
  -- The local data of `𝓛^P` are the subgroup inclusion and the identity of `M`.
  rfl

/-- **Membership in the Selmer group `H¹_{𝓛^P}(K, M)`.** A class is Selmer exactly when its
restriction to `D_{A_v}` lies in `ℒ v` for every `v ∈ S`, it is unramified at every place of `Ω`
above a finite place outside `S ∪ P`, and its restriction to the group generated by every complex
conjugation is `0`. -/
theorem mem_selmerGroup_selmerStructure_iff {x : H1 (Ω ≃ₐ[K] Ω) M} :
    x ∈ (selmerStructure M A ℒ P).selmerGroup ↔
      (∀ v : S, explicitRes1 _ M ((A v).val.decompositionSubgroup K) x ∈ ℒ v) ∧
      (∀ v ∉ S, v ∉ P → ∀ B : ValuationSubring Ω, B.LiesOver v →
        explicitRes1 _ M (B.inertiaSubgroup K) (explicitRes1 _ M (B.decompositionSubgroup K) x) =
          0) ∧
      ∀ c : Ω ≃ₐ[K] Ω, (∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) →
        explicitRes1 _ M (Subgroup.zpowers c) x = 0 := by
  rw [SelmerStructure.mem_selmerGroup_iff]
  simp only [selmerStructure_localization]
  -- At each kind of place, the local group and the local condition of `𝓛^P` unfold to the
  -- groups and conditions of the statement, so the terms below are checked by unfolding.
  refine ⟨fun h ↦ ⟨fun v ↦ h (.ofMem v), fun v hv hvP B hB ↦ ?_, fun c hc ↦ ?_⟩, ?_⟩
  · have h₁ : explicitRes1 _ M (B.decompositionSubgroup K) x ∈
        (explicitRes1 _ M (B.inertiaSubgroup K)).ker ⊔ ⨆ _ : v ∈ P, ⊤ :=
      h (.ofLiesOver v hv B hB)
    simpa [hvP] using h₁
  · have h₁ : explicitRes1 _ M (Subgroup.zpowers c) x ∈
        (⊥ : AddSubgroup (H1 (Subgroup.zpowers c) M)) :=
      h (.ofConj c hc)
    simpa using h₁
  · rintro ⟨hS, hB, hc⟩ (v | ⟨v, hv, B, hB'⟩ | ⟨c, hc'⟩)
    · exact hS v
    · -- The local group at `ofLiesOver v hv B hB'` is `D_B`, with the unramified condition.
      change explicitRes1 _ M (B.decompositionSubgroup K) x ∈
        (explicitRes1 _ M (B.inertiaSubgroup K)).ker ⊔ ⨆ _ : v ∈ P, ⊤
      by_cases hvP : v ∈ P
      · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem hvP (AddSubgroup.mem_top _))
      · simpa [hvP] using hB v hv hvP B hB'
    · -- The local group at `ofConj c hc'` is `⟨c⟩`, with the condition `0`.
      change explicitRes1 _ M (Subgroup.zpowers c) x ∈ (⊥ : AddSubgroup (H1 (Subgroup.zpowers c) M))
      simpa using hc c hc'

/-! ### Selmer cocycles -/

variable (M A) in
/-- **The Selmer cocycles `Z(P)`.** For groups `L v` of functions `D_{A_v} → M`, the continuous
cocycles `z : Gal(Ω/K) → M` whose restriction to `D_{A_v}` lies in `L v` for `v ∈ S`, that vanish
on the inertia group of every place of `Ω` above a finite place outside `S ∪ P`, and that vanish
at every complex conjugation. -/
def selmerCocycles (L : ∀ v : S, AddSubgroup ((A v).val.decompositionSubgroup K → M))
    (P : Set (HeightOneSpectrum (𝓞 K))) : AddSubgroup ((Ω ≃ₐ[K] Ω) → M) :=
  Z1 _ M ⊓ (⨅ v : S, (L v).comap (LinearMap.funLeft ℤ M Subtype.val).toAddMonoidHom) ⊓
    (⨅ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S) (_ : v ∉ P) (B : ValuationSubring Ω)
      (_ : B.LiesOver v) (σ : B.decompositionSubgroup K) (_ : σ ∈ B.inertiaSubgroup K),
      (Pi.evalAddMonoidHom (fun _ ↦ M) (σ : Ω ≃ₐ[K] Ω)).ker) ⊓
    ⨅ (c : Ω ≃ₐ[K] Ω) (_ : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c),
      (Pi.evalAddMonoidHom (fun _ ↦ M) c).ker

variable {L : ∀ v : S, AddSubgroup ((A v).val.decompositionSubgroup K → M)}

omit [ContinuousSMul (Ω ≃ₐ[K] Ω) M] in
/-- Membership in the Selmer cocycles `Z(P)`. -/
theorem mem_selmerCocycles_iff {z : (Ω ≃ₐ[K] Ω) → M} :
    z ∈ selmerCocycles M A L P ↔ z ∈ Z1 _ M ∧
      (∀ v : S, (fun g : (A v).val.decompositionSubgroup K ↦ z g) ∈ L v) ∧
      (∀ v ∉ S, v ∉ P → ∀ B : ValuationSubring Ω, B.LiesOver v →
        ∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K → z σ = 0) ∧
      ∀ c : Ω ≃ₐ[K] Ω, (∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) → z c = 0 := by
  simp only [selmerCocycles, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddSubgroup.mem_comap,
    AddMonoidHom.mem_ker, Pi.evalAddMonoidHom_apply, and_assoc]
  -- The `L v` condition is stated through `LinearMap.funLeft`, which is precomposition with the
  -- inclusion `D_{A_v} → Gal(Ω/K)`, so it holds by unfolding.
  rfl

omit [ContinuousSMul (Ω ≃ₐ[K] Ω) M] in
/-- The Selmer cocycles are cocycles. -/
theorem selmerCocycles_le_Z1 : selmerCocycles M A L P ≤ Z1 _ M :=
  fun _ hz ↦ (mem_selmerCocycles_iff.1 hz).1

variable (hI : ∀ v ∉ S, v ∉ P → ∀ B : ValuationSubring Ω, B.LiesOver v →
    ∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K → ∀ m : M, (σ : Ω ≃ₐ[K] Ω) • m = m)
  (hc : ∀ c : Ω ≃ₐ[K] Ω, (∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) → ∀ m : M, c • m = m)
  (hL : ∀ v : S, B1 _ M ≤ L v)
  (hℒ : ∀ v : S, ((L v).addSubgroupOf (Z1 _ M)).map (H1pi _ M) = ℒ v)

include hI hc hL in
/-- **The Selmer cocycles contain the coboundaries.** Let the inertia groups above the finite places
outside `S ∪ P` and the complex conjugations act trivially on `M`, and for `v ∈ S` let `L v` contain
the coboundaries of `D_{A_v}`. Then every coboundary of `Gal(Ω/K)` is a Selmer cocycle. -/
theorem B1_le_selmerCocycles : B1 _ M ≤ selmerCocycles M A L P := by
  intro b hb
  obtain ⟨a, ha⟩ := mem_B1_iff.1 hb
  refine mem_selmerCocycles_iff.2 ⟨B1_le_Z1 _ _ hb, fun v ↦ hL v (mem_B1_iff.2 ⟨a, fun g ↦ ha g⟩),
    fun v hv hvP B hB σ hσ ↦ ?_, fun c hc' ↦ ?_⟩
  · rw [← ha, hI v hv hvP B hB σ hσ a, sub_self]
  · rw [← ha, hc c hc' a, sub_self]

include hI hc hL hℒ in
/-- **Selmer cocycles are the cocycles of Selmer classes.** Let the inertia groups above the
finite places outside `S ∪ P` and the complex conjugations act trivially on `M`, and for `v ∈ S` let
`L v` contain the coboundaries of `D_{A_v}` and have the classes `ℒ v`. Then a cocycle lies in
`Z(P)` exactly when its class lies in `H¹_{𝓛^P}(K, M)`. -/
theorem mem_selmerCocycles_iff_mem_selmerGroup (z : Z1 (Ω ≃ₐ[K] Ω) M) :
    (z : (Ω ≃ₐ[K] Ω) → M) ∈ selmerCocycles M A L P ↔
      (z : H1 (Ω ≃ₐ[K] Ω) M) ∈ (selmerStructure M A ℒ P).selmerGroup := by
  rw [mem_selmerCocycles_iff, mem_selmerGroup_selmerStructure_iff]
  simp only [z.property, true_and]
  refine and_congr (forall_congr' fun v ↦ ?_) (and_congr
    (forall₂_congr fun v hv ↦ forall₂_congr fun hvP B ↦ forall_congr' fun hB ↦ ?_)
    (forall₂_congr fun c hc' ↦ ?_))
  · rw [explicitRes1_mk, ← hℒ v, H1pi_mem_map_addSubgroupOf_iff (hL v)]
    refine Iff.of_eq (congrArg (· ∈ L v) (funext fun g ↦ ?_))
    simp [cocyclesMap1_apply]
  · rw [explicitRes1_mk, Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self (B.inertiaSubgroup K)
      (fun σ m ↦ hI v hv hvP B hB σ σ.property m)]
    simp [cocyclesMap1_apply]
  · have hfix : Subgroup.zpowers c ≤ ⨅ m : M, MulAction.stabilizer _ m :=
      Subgroup.zpowers_le.2 (Subgroup.mem_iInf.2 fun m ↦ hc c hc' m)
    rw [Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self _
      (fun g m ↦ Subgroup.mem_iInf.1 (hfix g.property) m)]
    simp only [Subtype.forall]
    exact ⟨fun h g hg ↦ (mem_Z1_iff.1 z.property).2.apply_eq_zero_of_mem_zpowers hg h,
      fun h ↦ h c (Subgroup.mem_zpowers c)⟩

include hI hc hL hℒ in
/-- **Counting Selmer cocycles.** `#Z(P) · #H⁰(Gal(Ω/K), M) = #H¹_{𝓛^P}(K, M) · #M`. -/
theorem natCard_selmerCocycles_mul_natCard_H0 :
    Nat.card (selmerCocycles M A L P) * Nat.card (H0 (Ω ≃ₐ[K] Ω) M) =
      Nat.card (selmerStructure M A ℒ P).selmerGroup * Nat.card M := by
  have hcomap : (selmerCocycles M A L P).addSubgroupOf (Z1 _ M) =
      (selmerStructure M A ℒ P).selmerGroup.comap (H1pi _ M) := by
    ext z
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap]
    exact mem_selmerCocycles_iff_mem_selmerGroup hI hc hL hℒ z
  rw [natCard_mul_natCard_H0_of_B1_le_of_le_Z1 (B1_le_selmerCocycles hI hc hL)
    selmerCocycles_le_Z1, hcomap,
    AddSubgroup.map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective _)]

include hL hℒ in
/-- **Counting allowed local cocycles.** For `v ∈ S`, the cocycles of `D_{A_v}` in `L v` satisfy
`#(L v ⊓ Z¹) · #H⁰(D_{A_v}, M) = #ℒ v · #M`. -/
theorem natCard_inf_Z1_mul_natCard_H0 (v : S) :
    Nat.card (L v ⊓ Z1 _ M :) * Nat.card (H0 ((A v).val.decompositionSubgroup K) M) =
      Nat.card (ℒ v) * Nat.card M := by
  rw [ContCohomology.natCard_inf_Z1_mul_natCard_H0 (hL v), hℒ v]

end TauCeti.GaloisRep
