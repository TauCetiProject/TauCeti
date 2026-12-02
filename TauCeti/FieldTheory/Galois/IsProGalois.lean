/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Profinite Galois groups

This file axiomatizes an abstract profinite group `Γ` acting on a Galois field extension `Ω / K`
as its Galois group with open point stabilizers (`TauCeti.IsProGalois Γ K Ω`), unifying
`Gal(Ω/K)` (`IsProGalois.of_isGalois`) and its closed subgroups `H` acting over their fixed
fields `FixedPoints.intermediateField H` (`IsProGalois.of_isClosed`).

Every orbit map `g ↦ g • x` of a topological group with open stabilizer is locally constant
(`TauCeti.isLocallyConstant_smul_of_isOpen_stabilizer`), so any map `φ : Γ' → Γ` from a
topological group with open point stabilizers on `Ω'` that is compatible with a ring homomorphism
`j : Ω →+* Ω'` is continuous (`IsProGalois.continuous_of_smul_eq_smul`).
In particular, the canonical action homomorphism `Γ →* Gal(Ω/K)` is a topological group
isomorphism (`IsProGalois.continuousMulEquivAlgEquiv`), transferring the infinite Galois
correspondence (`IsProGalois.intermediateFieldEquivClosedSubgroup`,
`IsProGalois.fixedPoints_fixingSubgroup`, `IsProGalois.fixingSubgroup_fixedPoints`,
`IsProGalois.finrank_fixedPoints`) and giving unique closed/open embedding restriction maps
between profinite Galois groups (`IsProGalois.exists_continuousMonoidHom_restrict`,
`IsProGalois.isClosedEmbedding_of_smul_eq_smul`, `IsProGalois.isOpenEmbedding_of_smul_eq_smul`).

## Main definitions and results

* `TauCeti.IsProGalois`: class stating that a profinite group `Γ` acts on a Galois extension
  `Ω / K` as its Galois group with open stabilizers.
* `TauCeti.IsProGalois.of_isGalois`: `Gal(Ω/K)` with its Krull topology satisfies `IsProGalois`.
* `TauCeti.IsProGalois.of_isClosed`: a closed subgroup `H` of `Γ` satisfies `IsProGalois` over
  its fixed field `FixedPoints.intermediateField H`.
* `TauCeti.IsProGalois.continuous_of_smul_eq_smul`: compatibility with a ring homomorphism of
  the top fields implies continuity.
* `TauCeti.IsProGalois.continuous_toAlgAut`, `TauCeti.IsProGalois.toAlgAut_surjective`,
  `TauCeti.IsProGalois.continuousMulEquivAlgEquiv`:
  the canonical map `Γ → Gal(Ω/K)` is a topological group isomorphism.
* `TauCeti.IsProGalois.exists_apply_smul_eq_of_comp_algebraMap_eq`,
  `TauCeti.IsProGalois.exists_continuousMonoidHom_restrict`: unique equivariant restriction maps
  along field embeddings.
* `TauCeti.IsProGalois.isClosedEmbedding_of_smul_eq_smul`,
  `TauCeti.IsProGalois.range_eq_fixingSubgroup_of_smul_eq_smul`,
  `TauCeti.IsProGalois.comap_toAlgAut_fixingSubgroup_fieldRange`,
  `TauCeti.IsProGalois.index_range_eq_finrank_of_smul_eq_smul`,
  `TauCeti.IsProGalois.isOpenEmbedding_of_smul_eq_smul`: restriction to a smaller base field is a
  closed embedding onto the fixing subgroup of index `[L : K]`, and an open embedding when `L / K`
  is finite.
* `TauCeti.IsProGalois.isClosed_fixingSubgroup`, `TauCeti.IsProGalois.fixedPoints_fixingSubgroup`,
  `TauCeti.IsProGalois.fixingSubgroup_fixedPoints`,
  `TauCeti.IsProGalois.intermediateFieldEquivClosedSubgroup`,
  `TauCeti.IsProGalois.finrank_fixedPoints`, `TauCeti.IsProGalois.finiteDimensional_fixedPoints`:
  the infinite Galois correspondence and degree-index equality for `IsProGalois`.

## Provenance

Adapted from `New.IsProGalois` in `src/Lib/ClassField/Places/GaloisDefs.lean` and
`New.isLocallyConstant_smul`, `New.isClosed_setOf_smul`, `New.continuous_of_equivariant_emb`,
`New.toAlgAut_surjective`, `New.exists_apply_smul_eq_of_comp_algebraMap_eq`,
`New.exists_galois_restrict`, `New.isClosedEmbedding_of_smul_eq_smul`,
`New.range_eq_fixingSubgroup_of_smul_eq_smul`, `New.index_range_eq_finrank_of_smul_eq_smul`,
`New.isOpenEmbedding_galois_restrict`, `New.fixedFieldOf_fixingSubgroup`,
`New.fixingSubgroup_fixedFieldOf`, `New.finrank_fixedFieldOf`, and
`New.finiteDimensional_fixedFieldOf` in `src/Lib/ClassField/Places/ProfiniteGalois.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter IV, §1.
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, §2.11.
-/

public section

open Function MulSemiringAction InfiniteGalois Subgroup IntermediateField IsScalarTower Module
  MulAction Topology

namespace TauCeti

/-- A profinite group `Γ` acting on a Galois field extension `Ω / K` as its Galois group, with
open point stabilizers. -/
class IsProGalois (Γ K Ω : Type*) [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω]
    [Algebra K Ω] [MulSemiringAction Γ Ω] : Prop extends
    IsGaloisGroup Γ K Ω, IsGalois K Ω, IsTopologicalGroup Γ, CompactSpace Γ, T2Space Γ,
    TotallyDisconnectedSpace Γ where
  /-- The stabilizer of every element of `Ω` is open in `Γ`. -/
  isOpen_stabilizer (x : Ω) : IsOpen (stabilizer Γ x : Set Γ)

namespace IsProGalois

/-- The Galois group `Gal(Ω/K)` with its Krull topology satisfies `IsProGalois`. -/
instance of_isGalois {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] :
    IsProGalois Gal(Ω/K) K Ω where
  isOpen_stabilizer := stabilizer_isOpen_of_isIntegral

section Basic

variable {Γ : Type*} (K : Type*) {Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω]
  [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

/-- A closed subgroup of a profinite Galois group `Γ` satisfies `IsProGalois` over its fixed
field. -/
instance of_isClosed (H : Subgroup Γ) [hH : IsClosed (H : Set Γ)] :
    IsProGalois H (FixedPoints.intermediateField (F := K) (E := Ω) H) Ω where
  isCompact_univ := (isCompact_iff_compactSpace.mp hH.isCompact).isCompact_univ
  isOpen_stabilizer x := (G.isOpen_stabilizer x).preimage continuous_subtypeVal

include G

/-- Any map `φ : Γ' → Γ` from a topological group `Γ'` acting on `Ω'` with open point stabilizers
into a profinite Galois group `Γ` of `Ω / K` that is compatible with a ring homomorphism
`j : Ω →+* Ω'` is continuous. -/
theorem continuous_of_smul_eq_smul {Γ' Ω' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [IsTopologicalGroup Γ'] [Field Ω'] [MulSemiringAction Γ' Ω']
    (h_open' : ∀ y : Ω', IsOpen (stabilizer Γ' y : Set Γ'))
    (j : Ω →+* Ω') {φ : Γ' → Γ} (hφ : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x) :
    Continuous φ := by
  -- Equip `Ω` with the discrete uniform/topological space so `g ↦ (g • ·)` embeds `Γ` in `Ω → Ω`.
  let _ : UniformSpace Ω := ⊥
  have h_emb : IsClosedEmbedding fun (g : Γ) (x : Ω) ↦ g • x :=
    Continuous.isClosedEmbedding (continuous_pi fun x ↦
      (isLocallyConstant_smul_of_isOpen_stabilizer (G.isOpen_stabilizer x)).continuous)
      fun _ _ h_eq ↦ G.faithful.eq_of_smul_eq_smul (congrFun h_eq)
  refine h_emb.continuous_iff.mpr (continuous_pi fun x ↦ IsLocallyConstant.continuous ?_)
  have h_const : IsLocallyConstant fun g : Γ' ↦ j (φ g • x) := by
    simpa only [hφ] using isLocallyConstant_smul_of_isOpen_stabilizer (h_open' (j x))
  exact h_const.desc _ j j.injective

variable (Γ Ω) in
/-- The canonical action homomorphism `Γ → Gal(Ω/K)` is continuous. -/
theorem continuous_toAlgAut : Continuous (toAlgAut Γ K Ω) :=
  continuous_of_smul_eq_smul K G.isOpen_stabilizer (RingHom.id Ω) fun g x ↦ by
    simp [toAlgAut_apply, toAlgEquiv_apply]

variable (Γ Ω) in
/-- Every `K`-automorphism of `Ω` is given by an element of `Γ`. -/
theorem toAlgAut_surjective : Surjective (toAlgAut Γ K Ω) := by
  let S : ClosedSubgroup Gal(Ω/K) :=
    ⟨(toAlgAut Γ K Ω).range, (isCompact_range (continuous_toAlgAut Γ K Ω)).isClosed⟩
  refine fun σ ↦ (InfiniteGalois.fixingSubgroup_fixedField S).le fun ⟨x, hx⟩ ↦ ?_
  have h_fixed (g : Γ) : g • x = x :=
    (IntermediateField.mem_fixedField_iff _ _).mp hx (toAlgAut Γ K Ω g) ⟨g, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : K, algebraMap K Ω y = x := G.isInvariant.isInvariant x h_fixed
  exact σ.commutes y

variable (Γ Ω) in
/-- The canonical action homomorphism `Γ → Gal(Ω/K)` is a topological group isomorphism. -/
noncomputable def continuousMulEquivAlgEquiv : Γ ≃ₜ* Gal(Ω/K) :=
  let e : Γ ≃* Gal(Ω/K) := MulEquiv.ofBijective (toAlgAut Γ K Ω)
    ⟨fun _ _ h ↦ G.faithful.eq_of_smul_eq_smul (DFunLike.ext_iff.mp h),
      toAlgAut_surjective Γ K Ω⟩
  have h_cont : Continuous e := continuous_toAlgAut Γ K Ω
  { e with
    continuous_toFun := h_cont
    continuous_invFun := (h_cont.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_invFun }

/-- The underlying map of `continuousMulEquivAlgEquiv` is `toAlgAut`. -/
@[simp]
theorem continuousMulEquivAlgEquiv_apply (g : Γ) :
    continuousMulEquivAlgEquiv Γ K Ω g = toAlgAut Γ K Ω g :=
  MulEquiv.ofBijective_apply (toAlgAut Γ K Ω) _ g

/-- When `Γ` is finite, the underlying multiplicative equivalence of `continuousMulEquivAlgEquiv`
agrees with `IsGaloisGroup.mulEquivAlgEquiv`. -/
@[simp]
theorem continuousMulEquivAlgEquiv_toMulEquiv [Finite Γ] :
    (continuousMulEquivAlgEquiv Γ K Ω : Γ ≃* Gal(Ω/K)) = IsGaloisGroup.mulEquivAlgEquiv Γ K Ω := by
  ext g x
  exact (congrArg (fun f : Gal(Ω/K) ↦ f x) (continuousMulEquivAlgEquiv_apply K g)).trans
    (by simp [IsGaloisGroup.mulEquivAlgEquiv, toAlgAut_apply, toAlgEquiv_apply])

/-- The inverse of `continuousMulEquivAlgEquiv` sends `σ : Gal(Ω/K)` to the element of `Γ` acting
as `σ` on `Ω`. -/
@[simp]
theorem continuousMulEquivAlgEquiv_symm_smul (σ : Gal(Ω/K)) (x : Ω) :
    (continuousMulEquivAlgEquiv Γ K Ω).symm σ • x = σ x := by
  have h := congrArg (fun f : Gal(Ω/K) ↦ f x)
    ((continuousMulEquivAlgEquiv Γ K Ω).apply_symm_apply σ)
  simpa only [continuousMulEquivAlgEquiv_apply, toAlgAut_apply, toAlgEquiv_apply] using h

variable {K}

/-- Two ring homomorphisms `j, j' : Ω →+* Ω'` that agree on `K` differ by an element of `Γ`. -/
theorem exists_apply_smul_eq_of_comp_algebraMap_eq {Ω' : Type*} [Field Ω'] (j j' : Ω →+* Ω')
    (h_agree : j.comp (algebraMap K Ω) = j'.comp (algebraMap K Ω)) :
    ∃ g : Γ, ∀ x : Ω, j (g • x) = j' x := by
  algebraize [j, j.comp (algebraMap K Ω)]
  obtain ⟨σ, hσ⟩ :=
    (Normal.algHomEquivAut K Ω' Ω).symm.surjective ⟨j', RingHom.ext_iff.mp h_agree.symm⟩
  obtain ⟨g, rfl⟩ := toAlgAut_surjective Γ K Ω σ
  exact ⟨g, fun x ↦ DFunLike.congr_fun hσ x⟩

/-- Given a profinite Galois group `Γ` of `Ω / K`, a topological group `Γ'` acting on `Ω'` with
open point stabilizers, and a ring homomorphism `j : Ω →+* Ω'` whose image of `K` is fixed by
`Γ'`, there is a unique continuous homomorphism `φ : Γ' →ₜ* Γ` with `j (φ g • x) = g • j x` for
all `g` and `x`. -/
theorem exists_continuousMonoidHom_restrict {Γ' Ω' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [IsTopologicalGroup Γ'] [Field Ω'] [MulSemiringAction Γ' Ω']
    (h_open' : ∀ y : Ω', IsOpen (stabilizer Γ' y : Set Γ'))
    (j : Ω →+* Ω') (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x)) :
    ∃! φ : Γ' →ₜ* Γ, ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x := by
  have h_exists (g : Γ') : ∃ σ : Γ, ∀ x : Ω, j (σ • x) = g • j x :=
    exists_apply_smul_eq_of_comp_algebraMap_eq (K := K) j ((toRingHom Γ' Ω' g).comp j)
      (RingHom.ext (h_fix g)).symm
  choose f hf using h_exists
  have h_mul (g g' : Γ') : f (g * g') = f g * f g' :=
    G.faithful.eq_of_smul_eq_smul fun x ↦ j.injective (by simp [hf, mul_smul])
  refine ⟨⟨MonoidHom.mk' f h_mul, continuous_of_smul_eq_smul K h_open' j hf⟩, hf, fun ψ hψ ↦ ?_⟩
  have := G.faithful
  exact DFunLike.ext' (FaithfulSMul.eq_of_smul_eq_smul_of_injective j.injective hψ hf)

end Basic

/-! ### Restriction to a smaller base field -/

section Restrict

/-- The range of a compatible homomorphism `φ : Γ' →* Γ` from a profinite Galois group `Γ'` of
`Ω / L` into a group `Γ` acting faithfully on `Ω` is the subgroup of `Γ` fixing `L` pointwise. -/
theorem range_eq_fixingSubgroup_of_smul_eq_smul {Γ Γ' L Ω : Type*} [Group Γ] [Group Γ']
    [TopologicalSpace Γ'] [Field L] [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω]
    [FaithfulSMul Γ Ω] [MulSemiringAction Γ' Ω] [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)
    (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨g', rfl⟩
    rw [mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    rw [hφ]
    exact smul_algebraMap g' y
  have h_agree_L (y : L) : algebraMap L Ω y = g • algebraMap L Ω y :=
    ((mem_fixingSubgroup_iff Γ).mp hg _ ⟨y, rfl⟩).symm
  obtain ⟨g', hg'⟩ : ∃ g' : Γ', ∀ x : Ω, g' • x = g • x :=
    exists_apply_smul_eq_of_comp_algebraMap_eq (Γ := Γ') (K := L) (RingHom.id Ω)
      (toRingHom Γ Ω g) (RingHom.ext h_agree_L)
  exact ⟨g', FaithfulSMul.eq_of_smul_eq_smul fun x ↦ (hφ g' x).trans (hg' x)⟩

/-- The preimage under `toAlgAut Γ K Ω` of the Galois fixing subgroup of the image of `L` in `Ω`
is the subgroup of `Γ` fixing `Set.range (algebraMap L Ω)` pointwise. -/
theorem comap_toAlgAut_fixingSubgroup_fieldRange {Γ K L Ω : Type*} [Group Γ] [Field K] [Field L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
    [MulSemiringAction Γ Ω] [SMulCommClass Γ K Ω] :
    (IntermediateField.fixingSubgroup (toAlgHom K L Ω).fieldRange).comap (toAlgAut Γ K Ω) =
      fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
  ext g
  simp [mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff,
    AlgHom.mem_fieldRange, toAlgAut_apply, toAlgEquiv_apply]

/-- For a tower `K ⊆ L ⊆ Ω`, the range of a compatible homomorphism `φ : Γ' →* Γ` has index
`[L : K]` in `Γ` (both sides are `0` if `[L : K]` is infinite). -/
theorem index_range_eq_finrank_of_smul_eq_smul {Γ Γ' K L Ω : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group Γ'] [TopologicalSpace Γ'] [Field K] [Field L] [Field Ω] [Algebra K Ω] [Algebra L Ω]
    [Algebra K L] [IsScalarTower K L Ω] [MulSemiringAction Γ Ω] [MulSemiringAction Γ' Ω]
    [G : IsProGalois Γ K Ω] [IsProGalois Γ' L Ω] (φ : Γ' →* Γ)
    (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) : φ.range.index = finrank K L := by
  have := G.faithful
  rw [range_eq_fixingSubgroup_of_smul_eq_smul (L := L) φ hφ,
    ← comap_toAlgAut_fixingSubgroup_fieldRange (Γ := Γ) (K := K) (L := L) (Ω := Ω),
    index_comap_of_surjective _ (toAlgAut_surjective Γ K Ω)]
  rw [← finrank_eq_fixingSubgroup_index, (toAlgHom K L Ω).equivFieldRange.toLinearEquiv.finrank_eq]

variable {Γ Γ' : Type*} (K L : Type*) {Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ']
  [TopologicalSpace Γ'] [Field K] [Field L] [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [MulSemiringAction Γ Ω] [MulSemiringAction Γ' Ω] [G : IsProGalois Γ K Ω] [J : IsProGalois Γ' L Ω]

include G J in
/-- A homomorphism `φ : Γ' →* Γ` between profinite Galois groups acting compatibly on `Ω` is a
closed embedding. -/
theorem isClosedEmbedding_of_smul_eq_smul (φ : Γ' →* Γ)
    (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) : IsClosedEmbedding φ := by
  have h_inj : Injective φ := fun _ _ h_eq ↦
    J.faithful.eq_of_smul_eq_smul fun x ↦ by rw [← hφ, h_eq, hφ]
  exact (continuous_of_smul_eq_smul K J.isOpen_stabilizer (RingHom.id Ω) hφ).isClosedEmbedding h_inj

include G J in
/-- For a finite extension `L / K` inside `Ω`, a compatible homomorphism `φ : Γ' →* Γ` is an open
embedding. -/
theorem isOpenEmbedding_of_smul_eq_smul [Algebra K L] [IsScalarTower K L Ω] [Module.Finite K L]
    (φ : Γ' →* Γ) (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) : IsOpenEmbedding φ := by
  have h_closedEmb := isClosedEmbedding_of_smul_eq_smul K L φ hφ
  have : φ.range.FiniteIndex :=
    ⟨(index_range_eq_finrank_of_smul_eq_smul (K := K) (L := L) φ hφ).trans_ne finrank_pos.ne'⟩
  exact ⟨h_closedEmb.isEmbedding,
    isOpen_of_isClosed_of_finiteIndex φ.range h_closedEmb.isClosed_range⟩

end Restrict

/-! ### The infinite Galois correspondence -/

section GaloisCorrespondence

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

include G

variable (K) in
/-- The fixing subgroup of any subset `S : Set Ω` in a profinite Galois group `Γ` is closed. -/
theorem isClosed_fixingSubgroup (S : Set Ω) : IsClosed (fixingSubgroup Γ S : Set Γ) := by
  have h : (fixingSubgroup Γ S : Set Γ) = ⋂ x ∈ S, (stabilizer Γ x : Set Γ) := by
    ext g
    simp [mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  rw [h]
  exact isClosed_biInter fun x _ ↦
    Subgroup.isClosed_of_isOpen (stabilizer Γ x) (G.isOpen_stabilizer x)

/-- Galois correspondence: the fixed field of the subgroup of `Γ` fixing an intermediate field `L`
of `Ω / K` pointwise is `L`. -/
@[simp]
theorem fixedPoints_fixingSubgroup (L : IntermediateField K Ω) :
    FixedPoints.intermediateField (F := K) (E := Ω) (fixingSubgroup Γ (L : Set Ω)) = L := by
  refine .trans (IntermediateField.ext fun x ↦ ?_) (InfiniteGalois.fixedField_fixingSubgroup L)
  simp [(toAlgAut_surjective Γ K Ω).forall, mem_fixingSubgroup_iff,
    IntermediateField.mem_fixedField_iff]

/-- Galois correspondence: the subgroup of `Γ` fixing the fixed field of a closed subgroup `H`
pointwise is `H`. -/
@[simp]
theorem fixingSubgroup_fixedPoints (H : Subgroup Γ) [IsClosed (H : Set Γ)] :
    fixingSubgroup Γ (FixedPoints.intermediateField (F := K) (E := Ω) H : Set Ω) = H := by
  have := G.faithful
  have := of_isClosed K (Ω := Ω) H
  have h_eq := range_eq_fixingSubgroup_of_smul_eq_smul (Ω := Ω)
    (L := FixedPoints.intermediateField (F := K) (E := Ω) H) H.subtype
    fun _ _ ↦ (Subgroup.smul_def _ _).symm
  have h_range : Set.range (algebraMap (FixedPoints.intermediateField (F := K) (E := Ω) H) Ω) =
      (FixedPoints.intermediateField (F := K) (E := Ω) H : Set Ω) :=
    Set.ext fun x ↦ by simp
  rwa [H.range_subtype, h_range, eq_comm] at h_eq

variable (Γ K Ω) in
/-- **Infinite Galois correspondence for `IsProGalois`.** The order isomorphism between
intermediate fields of `Ω / K` and closed subgroups of `Γ` (with reverse inclusion). -/
def intermediateFieldEquivClosedSubgroup : IntermediateField K Ω ≃o (ClosedSubgroup Γ)ᵒᵈ where
  toFun L := OrderDual.toDual ⟨fixingSubgroup Γ (L : Set Ω), isClosed_fixingSubgroup K (L : Set Ω)⟩
  invFun H := FixedPoints.intermediateField (F := K) (E := Ω) (OrderDual.ofDual H).toSubgroup
  left_inv L := fixedPoints_fixingSubgroup L
  right_inv H := by
    have : IsClosed ((OrderDual.ofDual H).toSubgroup : Set Γ) := (OrderDual.ofDual H).isClosed'
    exact OrderDual.ofDual.injective <| ClosedSubgroup.toSubgroup_injective <|
      fixingSubgroup_fixedPoints (K := K) (OrderDual.ofDual H).toSubgroup
  map_rel_iff' {L₁ L₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← fixedPoints_fixingSubgroup (Γ := Γ) L₁, ← fixedPoints_fixingSubgroup (Γ := Γ) L₂]
      have hsub : fixingSubgroup Γ (L₂ : Set Ω) ≤ fixingSubgroup Γ (L₁ : Set Ω) :=
        OrderDual.toDual_le_toDual.mp h
      intro x hx
      simp only [FixedPoints.mem_intermediateField_iff] at hx ⊢
      exact fun g ↦ hx ⟨g.val, hsub g.property⟩
    · have hsub : (⟨fixingSubgroup Γ (L₂ : Set Ω), isClosed_fixingSubgroup K (L₂ : Set Ω)⟩ :
          ClosedSubgroup Γ) ≤
          ⟨fixingSubgroup Γ (L₁ : Set Ω), isClosed_fixingSubgroup K (L₁ : Set Ω)⟩ := fun g hg ↦
        (_root_.mem_fixingSubgroup_iff Γ).mpr fun x hx ↦
          (_root_.mem_fixingSubgroup_iff Γ).mp hg x (h hx)
      exact (OrderDual.toDual_le_toDual (α := ClosedSubgroup Γ)).mpr hsub

/-- The forward map of `intermediateFieldEquivClosedSubgroup` sends `L` to its fixing subgroup. -/
@[simp]
theorem intermediateFieldEquivClosedSubgroup_apply (L : IntermediateField K Ω) :
    (OrderDual.ofDual (intermediateFieldEquivClosedSubgroup Γ K Ω L)).toSubgroup =
      fixingSubgroup Γ (L : Set Ω) := (rfl)

/-- The inverse map of `intermediateFieldEquivClosedSubgroup` sends `H` to its fixed field. -/
@[simp]
theorem intermediateFieldEquivClosedSubgroup_symm_apply (H : (ClosedSubgroup Γ)ᵒᵈ) :
    (intermediateFieldEquivClosedSubgroup Γ K Ω).symm H =
      FixedPoints.intermediateField (F := K) (E := Ω) (OrderDual.ofDual H).toSubgroup := (rfl)

/-- The fixed field of a closed subgroup `H` of `Γ` has degree equal to the index of `H` (`0` if
infinite). -/
theorem finrank_fixedPoints (H : Subgroup Γ) [IsClosed (H : Set Γ)] :
    finrank K (FixedPoints.intermediateField (F := K) (E := Ω) H) = H.index := by
  have := of_isClosed K (Ω := Ω) H
  have h_idx := index_range_eq_finrank_of_smul_eq_smul (K := K) (Ω := Ω)
    (L := FixedPoints.intermediateField (F := K) (E := Ω) H) H.subtype
    fun _ _ ↦ (Subgroup.smul_def _ _).symm
  rw [H.range_subtype] at h_idx
  exact h_idx.symm

/-- The fixed field of an open subgroup `U` of `Γ` is finite-dimensional over `K`. -/
theorem finiteDimensional_fixedPoints (U : Subgroup Γ) (hU : IsOpen (U : Set Γ)) :
    FiniteDimensional K (FixedPoints.intermediateField (F := K) (E := Ω) U) := by
  have : Finite (Γ ⧸ U) := U.quotient_finite_of_isOpen hU
  have h_pos : 0 < U.index := Nat.pos_of_ne_zero U.index_ne_zero_of_finite
  have := U.isClosed_of_isOpen hU
  exact .of_finrank_pos (by rwa [finrank_fixedPoints (K := K) U])

end GaloisCorrespondence

end IsProGalois

end TauCeti
