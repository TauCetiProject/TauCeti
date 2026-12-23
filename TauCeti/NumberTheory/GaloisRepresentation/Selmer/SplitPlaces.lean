/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Group

/-!
# The Selmer structures trivial above the level and relaxed at split places

Let `K` be a field (a number field in the case of interest) inside a field `Ω`, `G_K = Gal(Ω/K)`,
`M` a `G_K`-module, `N` a natural number and `T` a set of finite places of `K`, standing for split
places `v_i` not dividing `N`. Let `S = {v ∣ N} ∪ T` (`TauCeti.GaloisRep.levelPlaces N T`), and fix
a place `A_v` of `Ω` above each `v ∈ S`. Both Selmer structures below are obtained from
`TauCeti.GaloisRep.unramifiedSelmerStructure` relative to `S` by changing local conditions with
`SelmerStructure.strictAt` and `SelmerStructure.relaxedAt`.

* `F_ι` (`TauCeti.GaloisRep.splitSelmerStructure M N T A`) has the local conditions `0` at the
  places `A_v` with `v ∣ N` and at the complex conjugations, everything at `A_v` for `v ∈ T` not
  dividing `N`, and the unramified classes at the places above the finite places outside `S`.
* `F_ι^⊥` (`TauCeti.GaloisRep.splitDualSelmerStructure M N T A`), meant for the dual module `M^*`,
  has the local conditions everything at the places `A_v` with `v ∣ N` and at the complex
  conjugations, `0` at `A_v` for `v ∈ T` not dividing `N`, and the unramified classes at the places
  above the finite places outside `S`.

## Main definitions

* `TauCeti.GaloisRep.levelPlaces N T`: the finite places dividing `N`, together with `T`.
* `TauCeti.GaloisRep.splitSelmerStructure M N T A`: the Selmer structure `F_ι`.
* `TauCeti.GaloisRep.splitDualSelmerStructure M N T A`: the Selmer structure `F_ι^⊥`.

## Main results

* `TauCeti.GaloisRep.mem_selmerGroup_splitSelmerStructure_iff`: a class lies in `H¹_{F_ι}(K, M)`
  exactly when its restrictions to `D_{A_v}` for `v ∣ N` and to the complex conjugations vanish
  and it is unramified at every place above a finite place outside `S`.
* `TauCeti.GaloisRep.mem_selmerGroup_splitDualSelmerStructure_iff`: a class lies in
  `H¹_{F_ι^⊥}(K, M)` exactly when its restrictions to `D_{A_v}` for `v ∈ T` not dividing `N`
  vanish and it is unramified at every place above a finite place outside `S`.
* The local conditions of both structures, as `simp` lemmas.

## Provenance

These Selmer structures are not ported from a formal source. grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`) works instead with the cocycles trivialised
at the places above the level and at infinity (`New.DiscreteModule.trivialisedCocycles` in
`src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean`; compare
`TauCeti.ContCohomology.trivializedCocycles`). The local conditions follow the informal description
of `F_ι` and `F_ι^⊥`, and the structures are built from
`TauCeti.GaloisRep.unramifiedSelmerStructure`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.ContCohomology

namespace TauCeti.GaloisRep

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- **The places above the level and at the split places**: the finite places of `K` dividing
`N`, together with the set `T`. -/
def levelPlaces (N : ℕ) (T : Set (HeightOneSpectrum (𝓞 K))) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | (N : 𝓞 K) ∈ v.asIdeal} ∪ T

@[simp]
theorem mem_levelPlaces_iff {N : ℕ} {T : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} : v ∈ levelPlaces N T ↔ (N : 𝓞 K) ∈ v.asIdeal ∨ v ∈ T :=
  Iff.rfl

variable (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (Ω ≃ₐ[K] Ω) M] [ContinuousSMul (Ω ≃ₐ[K] Ω) M] {N : ℕ}
  {T : Set (HeightOneSpectrum (𝓞 K))}
  (A : ∀ v : levelPlaces N T, {B : ValuationSubring Ω // B.LiesOver v.val})

/-- The chosen places `A_v` above the finite places `v ∣ N`, as places carrying a local
condition. -/
def levelSelmerPlaces : Set (SelmerPlace K Ω (levelPlaces N T)) :=
  SelmerPlace.ofMem '' {v : levelPlaces N T | (N : 𝓞 K) ∈ v.val.asIdeal}

/-- The complex conjugations, as places carrying a local condition, for any set `S` of finite
places. -/
def conjSelmerPlaces {S : Set (HeightOneSpectrum (𝓞 K))} : Set (SelmerPlace K Ω S) :=
  {i | ∃ c hc, i = .ofConj c hc}

theorem mem_levelSelmerPlaces_iff {i : SelmerPlace K Ω (levelPlaces N T)} :
    i ∈ levelSelmerPlaces ↔ ∃ v : levelPlaces N T, (N : 𝓞 K) ∈ v.val.asIdeal ∧ i = .ofMem v := by
  simp only [levelSelmerPlaces, Set.mem_image, Set.mem_ofPred_eq, eq_comm]

theorem mem_conjSelmerPlaces_iff {S : Set (HeightOneSpectrum (𝓞 K))} {i : SelmerPlace K Ω S} :
    i ∈ conjSelmerPlaces ↔ ∃ c hc, i = .ofConj c hc :=
  Iff.rfl

variable (N T) in
/-- **The Selmer structure `F_ι`**: `0` at the places `A_v` with `v ∣ N` and at the complex
conjugations, everything at `A_v` for the other `v ∈ T`, and the unramified classes at the places
above the finite places outside `levelPlaces N T`. -/
def splitSelmerStructure :
    SelmerStructure (Ω ≃ₐ[K] Ω) M (fun i : SelmerPlace K Ω (levelPlaces N T) ↦ i.localSubgroup A)
      fun _ ↦ M :=
  (unramifiedSelmerStructure M A fun _ ↦ ⊤).strictAt levelSelmerPlaces

variable (N T) in
/-- **The Selmer structure `F_ι^⊥`**: everything at the places `A_v` with `v ∣ N` and at the
complex conjugations, `0` at `A_v` for the other `v ∈ T`, and the unramified classes at the places
above the finite places outside `levelPlaces N T`. -/
def splitDualSelmerStructure :
    SelmerStructure (Ω ≃ₐ[K] Ω) M (fun i : SelmerPlace K Ω (levelPlaces N T) ↦ i.localSubgroup A)
      fun _ ↦ M :=
  (unramifiedSelmerStructure M A fun _ ↦ ⊥).relaxedAt (levelSelmerPlaces ∪ conjSelmerPlaces)

/-- `F_ι` is `𝓛` (unramified outside `S`, everything at `S`) made strict at the places `A_v` with
`v ∣ N`. -/
theorem splitSelmerStructure_def :
    splitSelmerStructure M N T A =
      (unramifiedSelmerStructure M A fun _ ↦ ⊤).strictAt levelSelmerPlaces :=
  (rfl)

/-- `F_ι^⊥` is `𝓛` (unramified outside `S`, `0` at `S`) relaxed at the places `A_v` with `v ∣ N`
and at the complex conjugations. -/
theorem splitDualSelmerStructure_def :
    splitDualSelmerStructure M N T A =
      (unramifiedSelmerStructure M A fun _ ↦ ⊥).relaxedAt (levelSelmerPlaces ∪ conjSelmerPlaces) :=
  (rfl)

variable {M A}

/-- The place `A_v` lies in `levelSelmerPlaces` exactly when `v ∣ N`. -/
@[simp]
theorem ofMem_mem_levelSelmerPlaces_iff {v : levelPlaces N T} :
    (.ofMem v : SelmerPlace K Ω (levelPlaces N T)) ∈ levelSelmerPlaces ↔
      (N : 𝓞 K) ∈ v.val.asIdeal := by
  -- `SelmerPlace.ofMem` is injective, so `A_v` is in the image exactly when `v` is in the set
  exact Function.Injective.mem_set_image (f := SelmerPlace.ofMem) fun _ _ h ↦
    SelmerPlace.ofMem.inj h

/-! ### The local conditions of `F_ι` -/

/-- The group homomorphisms of `F_ι` are the inclusions of the local groups. -/
@[simp]
theorem splitSelmerStructure_groupHom (i : SelmerPlace K Ω (levelPlaces N T)) :
    (splitSelmerStructure M N T A).groupHom i =
      ContinuousMonoidHom.subgroupSubtype (i.localSubgroup A) := by
  rw [splitSelmerStructure_def, SelmerStructure.strictAt_groupHom,
    unramifiedSelmerStructure_groupHom]

/-- The coefficient homomorphisms of `F_ι` are the identity of `M`. -/
@[simp]
theorem splitSelmerStructure_coeffHom (i : SelmerPlace K Ω (levelPlaces N T)) :
    (splitSelmerStructure M N T A).coeffHom i = AddMonoidHom.id M := by
  rw [splitSelmerStructure_def, SelmerStructure.strictAt_coeffHom,
    unramifiedSelmerStructure_coeffHom]

/-- The localisation maps of `F_ι` are the restrictions to the local groups. -/
@[simp]
theorem splitSelmerStructure_localization (i : SelmerPlace K Ω (levelPlaces N T)) :
    (splitSelmerStructure M N T A).localization i = explicitRes1 _ M (i.localSubgroup A) := by
  rw [splitSelmerStructure, SelmerStructure.strictAt_localization,
    unramifiedSelmerStructure_localization]

/-- The local condition of `F_ι` at `A_v` for `v ∣ N` is `0`. -/
@[simp]
theorem splitSelmerStructure_localCondition_ofMem_of_mem {v : levelPlaces N T}
    (hv : (N : 𝓞 K) ∈ v.val.asIdeal) :
    (splitSelmerStructure M N T A).localCondition (.ofMem v) = ⊥ := by
  rw [splitSelmerStructure, SelmerStructure.strictAt_localCondition_of_mem _ _
    (ofMem_mem_levelSelmerPlaces_iff.2 hv)]

/-- The local condition of `F_ι` at `A_v` for `v ∈ T` not dividing `N` is everything. -/
@[simp]
theorem splitSelmerStructure_localCondition_ofMem_of_notMem {v : levelPlaces N T}
    (hv : (N : 𝓞 K) ∉ v.val.asIdeal) :
    (splitSelmerStructure M N T A).localCondition (.ofMem v) = ⊤ := by
  rw [splitSelmerStructure, SelmerStructure.strictAt_localCondition_of_notMem _ _
    (mt ofMem_mem_levelSelmerPlaces_iff.1 hv), unramifiedSelmerStructure_localCondition_ofMem]
  -- the remaining goal is the constant family of local conditions applied to `v`
  rfl

/-- The local condition of `F_ι` at a place above a finite place outside `levelPlaces N T` is the
group of unramified classes. -/
@[simp]
theorem splitSelmerStructure_localCondition_ofLiesOver (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ levelPlaces N T) (B : ValuationSubring Ω) (hB : B.LiesOver v) :
    (splitSelmerStructure M N T A).localCondition (.ofLiesOver v hv B hB) =
      (explicitRes1 _ M (B.inertiaSubgroup K)).ker := by
  rw [splitSelmerStructure, SelmerStructure.strictAt_localCondition_of_notMem _ _
      (by rintro ⟨_, _, h⟩; cases h),
    unramifiedSelmerStructure_localCondition_ofLiesOver]

/-- The local condition of `F_ι` at a complex conjugation is `0`. -/
@[simp]
theorem splitSelmerStructure_localCondition_ofConj (c : Ω ≃ₐ[K] Ω)
    (hc : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) :
    (splitSelmerStructure M N T A).localCondition (.ofConj c hc) = ⊥ := by
  rw [splitSelmerStructure, SelmerStructure.strictAt_localCondition_of_notMem _ _
      (by rintro ⟨_, _, h⟩; cases h),
    unramifiedSelmerStructure_localCondition_ofConj]

/-- **Membership in `H¹_{F_ι}(K, M)`.** A class lies in the Selmer group of `F_ι` exactly when its
restriction to `D_{A_v}` vanishes for every `v ∣ N`, it is unramified at every place of `Ω` above a
finite place outside `levelPlaces N T`, and its restriction to `⟨c⟩` vanishes for every complex
conjugation `c`. -/
theorem mem_selmerGroup_splitSelmerStructure_iff {x : H1 (Ω ≃ₐ[K] Ω) M} :
    x ∈ (splitSelmerStructure M N T A).selmerGroup ↔
      (∀ v : levelPlaces N T, (N : 𝓞 K) ∈ v.val.asIdeal →
        explicitRes1 _ M ((A v).val.decompositionSubgroup K) x = 0) ∧
      (∀ v ∉ levelPlaces N T, ∀ B : ValuationSubring Ω, B.LiesOver v →
        explicitRes1 _ M (B.inertiaSubgroup K) (explicitRes1 _ M (B.decompositionSubgroup K) x) =
          0) ∧
      ∀ c : Ω ≃ₐ[K] Ω, (∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) →
        explicitRes1 _ M (Subgroup.zpowers c) x = 0 := by
  rw [splitSelmerStructure, SelmerStructure.mem_selmerGroup_strictAt_iff,
    ← selmerStructure_empty, mem_selmerGroup_selmerStructure_iff]
  simp only [selmerStructure_localization, AddSubgroup.mem_top, implies_true,
    Set.mem_empty_iff_false, not_false_eq_true, forall_const, true_and, levelSelmerPlaces,
    Set.forall_mem_image, Set.mem_ofPred_eq, SelmerPlace.localSubgroup_ofMem]
  exact and_comm

/-! ### The local conditions of `F_ι^⊥` -/

/-- The group homomorphisms of `F_ι^⊥` are the inclusions of the local groups. -/
@[simp]
theorem splitDualSelmerStructure_groupHom (i : SelmerPlace K Ω (levelPlaces N T)) :
    (splitDualSelmerStructure M N T A).groupHom i =
      ContinuousMonoidHom.subgroupSubtype (i.localSubgroup A) := by
  rw [splitDualSelmerStructure_def, SelmerStructure.relaxedAt_groupHom,
    unramifiedSelmerStructure_groupHom]

/-- The coefficient homomorphisms of `F_ι^⊥` are the identity of `M`. -/
@[simp]
theorem splitDualSelmerStructure_coeffHom (i : SelmerPlace K Ω (levelPlaces N T)) :
    (splitDualSelmerStructure M N T A).coeffHom i = AddMonoidHom.id M := by
  rw [splitDualSelmerStructure_def, SelmerStructure.relaxedAt_coeffHom,
    unramifiedSelmerStructure_coeffHom]

/-- The localisation maps of `F_ι^⊥` are the restrictions to the local groups. -/
@[simp]
theorem splitDualSelmerStructure_localization (i : SelmerPlace K Ω (levelPlaces N T)) :
    (splitDualSelmerStructure M N T A).localization i = explicitRes1 _ M (i.localSubgroup A) := by
  rw [splitDualSelmerStructure, SelmerStructure.relaxedAt_localization,
    unramifiedSelmerStructure_localization]

/-- The local condition of `F_ι^⊥` at `A_v` for `v ∣ N` is everything. -/
@[simp]
theorem splitDualSelmerStructure_localCondition_ofMem_of_mem {v : levelPlaces N T}
    (hv : (N : 𝓞 K) ∈ v.val.asIdeal) :
    (splitDualSelmerStructure M N T A).localCondition (.ofMem v) = ⊤ := by
  rw [splitDualSelmerStructure, SelmerStructure.relaxedAt_localCondition_of_mem _ _
    (Or.inl (ofMem_mem_levelSelmerPlaces_iff.2 hv))]

/-- The local condition of `F_ι^⊥` at `A_v` for `v ∈ T` not dividing `N` is `0`. -/
@[simp]
theorem splitDualSelmerStructure_localCondition_ofMem_of_notMem {v : levelPlaces N T}
    (hv : (N : 𝓞 K) ∉ v.val.asIdeal) :
    (splitDualSelmerStructure M N T A).localCondition (.ofMem v) = ⊥ := by
  rw [splitDualSelmerStructure, SelmerStructure.relaxedAt_localCondition_of_notMem _ _
      (by rintro (h | ⟨_, _, h⟩) <;> [exact hv (ofMem_mem_levelSelmerPlaces_iff.1 h); cases h]),
    unramifiedSelmerStructure_localCondition_ofMem]
  -- the remaining goal is the constant family of local conditions applied to `v`
  rfl

/-- The local condition of `F_ι^⊥` at a place above a finite place outside `levelPlaces N T` is
the group of unramified classes. -/
@[simp]
theorem splitDualSelmerStructure_localCondition_ofLiesOver (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ levelPlaces N T) (B : ValuationSubring Ω) (hB : B.LiesOver v) :
    (splitDualSelmerStructure M N T A).localCondition (.ofLiesOver v hv B hB) =
      (explicitRes1 _ M (B.inertiaSubgroup K)).ker := by
  rw [splitDualSelmerStructure, SelmerStructure.relaxedAt_localCondition_of_notMem _ _
      (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h),
    unramifiedSelmerStructure_localCondition_ofLiesOver]

/-- The local condition of `F_ι^⊥` at a complex conjugation is everything. -/
@[simp]
theorem splitDualSelmerStructure_localCondition_ofConj (c : Ω ≃ₐ[K] Ω)
    (hc : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) :
    (splitDualSelmerStructure M N T A).localCondition (.ofConj c hc) = ⊤ := by
  rw [splitDualSelmerStructure, SelmerStructure.relaxedAt_localCondition_of_mem _ _
    (Or.inr ⟨c, hc, rfl⟩)]

/-- **Membership in `H¹_{F_ι^⊥}(K, M)`.** A class lies in the Selmer group of `F_ι^⊥` exactly when
its restriction to `D_{A_v}` vanishes for every `v ∈ T` not dividing `N` and it is unramified at
every place of `Ω` above a finite place outside `levelPlaces N T`. -/
theorem mem_selmerGroup_splitDualSelmerStructure_iff {x : H1 (Ω ≃ₐ[K] Ω) M} :
    x ∈ (splitDualSelmerStructure M N T A).selmerGroup ↔
      (∀ v : levelPlaces N T, (N : 𝓞 K) ∉ v.val.asIdeal →
        explicitRes1 _ M ((A v).val.decompositionSubgroup K) x = 0) ∧
      ∀ v ∉ levelPlaces N T, ∀ B : ValuationSubring Ω, B.LiesOver v →
        explicitRes1 _ M (B.inertiaSubgroup K) (explicitRes1 _ M (B.decompositionSubgroup K) x) =
          0 := by
  rw [SelmerStructure.mem_selmerGroup_iff]
  simp only [splitDualSelmerStructure_localization]
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun v hv B hB ↦ ?_⟩, ?_⟩
  · have h₁ := h (.ofMem v)
    rw [splitDualSelmerStructure_localCondition_ofMem_of_notMem hv] at h₁
    exact AddSubgroup.mem_bot.1 h₁
  · have h₁ := h (.ofLiesOver v hv B hB)
    rw [splitDualSelmerStructure_localCondition_ofLiesOver] at h₁
    exact AddMonoidHom.mem_ker.1 h₁
  · rintro ⟨hS, hB⟩ (v | ⟨v, hv, B, hB'⟩ | ⟨c, hc⟩)
    · by_cases hv : (N : 𝓞 K) ∈ v.val.asIdeal
      · rw [splitDualSelmerStructure_localCondition_ofMem_of_mem hv]
        exact AddSubgroup.mem_top _
      · rw [splitDualSelmerStructure_localCondition_ofMem_of_notMem hv]
        exact AddSubgroup.mem_bot.2 (hS v hv)
    · rw [splitDualSelmerStructure_localCondition_ofLiesOver]
      exact AddMonoidHom.mem_ker.2 (hB v hv B hB')
    · rw [splitDualSelmerStructure_localCondition_ofConj]
      exact AddSubgroup.mem_top _

end TauCeti.GaloisRep
