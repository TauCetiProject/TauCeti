/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.GroupAction.Discrete
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Connected.Separation
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Profinite Galois groups acting with open stabilizers

This file develops the infinite Galois theory of an abstract profinite group `Γ` acting on a field
extension `Ω / K` with open point stabilizers, packaged as `TauCeti.IsProGalois Γ K Ω`. Both the
Krull-topology Galois group `Gal(Ω/K)` (for a Galois extension `Ω / K`) and any closed subgroup
`H ≤ Γ` over its fixed field satisfy `TauCeti.IsProGalois`.

For a `TauCeti.IsProGalois` action, `Γ` is automatically totally separated (hence Hausdorff and
totally disconnected) and `Ω / K` is Galois, since open stabilizers in a compact group have finite
orbits. The canonical homomorphism `MulSemiringAction.toAlgAut Γ K Ω : Γ →* Gal(Ω/K)` is therefore
an isomorphism of topological groups (`TauCeti.IsProGalois.toAlgAutContinuousMulEquiv`), along
which the fundamental theorem of infinite Galois theory, restriction embeddings, index-degree
formulas, and finiteness over open subgroups transfer to `Γ`.

## Main definitions and results

* `TauCeti.IsProGalois`: a compact topological group `Γ` acting as a Galois group on `Ω / K` with
  open point stabilizers, with instances `TauCeti.IsProGalois.gal` and
  `TauCeti.IsProGalois.closedSubgroup`.
* `TauCeti.IsProGalois.totallySeparatedSpace`, `TauCeti.IsProGalois.isGalois`: `Γ` is totally
  separated and `Ω / K` is Galois.
* `TauCeti.IsProGalois.continuous_toAlgAut`, `TauCeti.IsProGalois.toAlgAut_surjective`,
  `TauCeti.IsProGalois.toAlgAutContinuousMulEquiv`: `Γ ≃ₜ* Gal(Ω/K)`.
* `TauCeti.IsProGalois.exists_apply_smul_eq_of_comp_algebraMap_eq`,
  `TauCeti.IsProGalois.exists_continuousMonoidHom_of_forall_smul_algebraMap_eq`: extending field
  embeddings and lifting equivariant continuous homomorphisms between Galois actions.
* `TauCeti.IsProGalois.range_eq_fixingSubgroup_of_smul_eq_smul`,
  `TauCeti.IsProGalois.index_range_eq_finrank_of_smul_eq_smul`,
  `TauCeti.IsProGalois.isOpenEmbedding_of_smul_eq_smul`: image, index-degree equality, and
  openness for compatible restriction maps.
* `TauCeti.IsProGalois.fixedPoints_fixingSubgroup`, `TauCeti.IsProGalois.fixingSubgroup_isClosed`,
  `TauCeti.IsProGalois.fixingSubgroup_fixedPoints`, `TauCeti.IsProGalois.finrank_fixedPoints`,
  `TauCeti.IsProGalois.finiteDimensional_fixedPoints_of_isOpen`: the infinite Galois
  correspondence and finite-degree / number-field instances for open subgroups.

## Provenance

Adapted from `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0,
Copyright 2026 Anthropic, PBC), files `grh/src/Lib/ClassField/Places/GaloisDefs.lean` and
`grh/src/Lib/ClassField/Places/ProfiniteGalois.lean`, together with path, module, and import updates
from `leanprover-community/riemann-hypothesis` (commits
`47fcde57c49eedd5a6352f4c8745d30bebbe4b0b`, `dba5aded4bf78456fb1df3d46e7c73a1c0d009d6`,
`481bcab76c4f9e841bf6d88b2a21ab93098e69ee`, `5164fa12d2df4dc68508d4ab7238aa5f66c94370`, and
`b729dcfe9f0cd78aebcc448c214d1d634e7152f6`).
-/

public section

namespace TauCeti

/-- A compact topological group `Γ` acting on `Ω / K` as its Galois group with open point
stabilizers. -/
class IsProGalois (Γ K Ω : Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
    [MulSemiringAction Γ Ω] [TopologicalSpace Γ] : Prop extends
  IsGaloisGroup Γ K Ω, IsTopologicalGroup Γ, CompactSpace Γ where
  /-- The stabilizer of every element of `Ω` is open in `Γ`. -/
  isOpen_stabilizer (x : Ω) : IsOpen (MulAction.stabilizer Γ x : Set Γ)

namespace IsProGalois

section Basic

/-- The Galois group of a Galois extension `Ω / K`, with its Krull topology, acts on `Ω` as a
profinite Galois group. -/
instance gal {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] :
    IsProGalois Gal(Ω/K) K Ω :=
  ⟨stabilizer_isOpen_of_isIntegral⟩

/-- A profinite Galois group is totally separated. -/
theorem totallySeparatedSpace (Γ : Type*) {K Ω : Type*} [Group Γ] [TopologicalSpace Γ]
    [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] :
    TotallySeparatedSpace Γ :=
  have := G.faithful
  totallySeparatedSpace_of_isLocallyConstant_smul fun x ↦
    isLocallyConstant_smul (G.isOpen_stabilizer x)

/-- A profinite Galois group is totally disconnected. -/
theorem totallyDisconnectedSpace (Γ : Type*) {K Ω : Type*} [Group Γ] [TopologicalSpace Γ]
    [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] :
    TotallyDisconnectedSpace Γ :=
  (G.totallySeparatedSpace).totallyDisconnectedSpace

/-- A profinite Galois group is Hausdorff. -/
theorem t2Space (Γ : Type*) {K Ω : Type*} [Group Γ] [TopologicalSpace Γ]
    [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] :
    T2Space Γ :=
  (G.totallySeparatedSpace).t2Space

/-- A closed subgroup of a profinite Galois group acts as a profinite Galois group over its fixed
field. -/
instance closedSubgroup {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω]
    [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] (H : Subgroup Γ)
    [IsClosed (H : Set Γ)] :
    IsProGalois H (FixedPoints.intermediateField (F := K) (E := Ω) H) Ω where
  isOpen_stabilizer x := (G.isOpen_stabilizer x).preimage continuous_subtypeVal

/-- Every element of `Ω` has finite `Γ`-orbit, hence is integral over `K`, so `Ω / K` is Galois. -/
theorem isGalois {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
    [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] : IsGalois K Ω := by
  let H : Subgroup Gal(Ω/K) := (MulSemiringAction.toAlgAut Γ K Ω).range
  have hfin (x : Ω) : (MulAction.orbit H x).Finite := by
    have : Finite (Γ ⧸ MulAction.stabilizer Γ x) :=
      Subgroup.quotient_finite_of_isOpen _ (G.isOpen_stabilizer x)
    have hΓ : Finite (MulAction.orbit Γ x) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Γ x).symm
    exact (Set.finite_coe_iff.mp hΓ).subset fun _ ⟨⟨_, g, rfl⟩, hy⟩ ↦ ⟨g, hy⟩
  have hbot : IntermediateField.fixedField H = ⊥ := by
    rw [← IsGaloisGroup.fixedPoints_eq_bot Γ K Ω]
    ext x
    simp [IntermediateField.mem_fixedField_iff, FixedPoints.mem_intermediateField_iff, H]
  have : Algebra.IsAlgebraic (IntermediateField.fixedField H) Ω :=
    ⟨fun x ↦ isAlgebraic_iff_isIntegral.mpr
      (IntermediateField.isIntegral_fixedField_of_finite_orbit (hfin x))⟩
  have hgal : IsGalois (IntermediateField.fixedField H) Ω :=
    IntermediateField.isGalois_fixedField_of_isAlgebraic H
  rw [← isGalois_iff_isGalois_bot, ← hbot]
  exact hgal

end Basic

section ToAlgAut

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

/-- The canonical map `Γ → Gal(Ω/K)` is continuous for the Krull topology. -/
theorem continuous_toAlgAut : Continuous (MulSemiringAction.toAlgAut Γ K Ω) :=
  have := G.isGalois
  have := G.faithful
  continuous_of_isLocallyConstant_smul
    (fun x ↦ isLocallyConstant_smul (stabilizer_isOpen_of_isIntegral (K := K) x))
    Function.injective_id (fun _ _ ↦ rfl) fun x ↦ isLocallyConstant_smul (G.isOpen_stabilizer x)

/-- Every `K`-automorphism of `Ω` is given by an element of `Γ`. -/
theorem toAlgAut_surjective : Function.Surjective (MulSemiringAction.toAlgAut Γ K Ω) := by
  have := G.isGalois
  let S : ClosedSubgroup Gal(Ω/K) :=
    ⟨(MulSemiringAction.toAlgAut Γ K Ω).range, (isCompact_range G.continuous_toAlgAut).isClosed⟩
  refine fun σ ↦ (InfiniteGalois.fixingSubgroup_fixedField S).le fun ⟨x, hx⟩ ↦ ?_
  have h_fixed (g : Γ) : g • x = x :=
    (IntermediateField.mem_fixedField_iff _ _).mp hx (MulSemiringAction.toAlgAut Γ K Ω g) ⟨g, rfl⟩
  obtain ⟨y, rfl⟩ := G.isInvariant.isInvariant x h_fixed
  exact σ.commutes y

/-- The canonical isomorphism of topological groups `Γ ≃ₜ* Gal(Ω/K)`. -/
noncomputable def toAlgAutContinuousMulEquiv : Γ ≃ₜ* (Ω ≃ₐ[K] Ω) :=
  have := G.isGalois
  have h_bij : Function.Bijective (MulSemiringAction.toAlgAut Γ K Ω) :=
    ⟨fun _ _ h ↦ G.faithful.eq_of_smul_eq_smul (DFunLike.ext_iff.mp h), G.toAlgAut_surjective⟩
  let e := MulEquiv.ofBijective (MulSemiringAction.toAlgAut Γ K Ω) h_bij
  have : T2Space (Ω ≃ₐ[K] Ω) := krullTopology_t2
  .mk e G.continuous_toAlgAut
    (G.continuous_toAlgAut.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_invFun

@[simp]
theorem toAlgAutContinuousMulEquiv_apply (g : Γ) :
    G.toAlgAutContinuousMulEquiv g = MulSemiringAction.toAlgAut Γ K Ω g :=
  (rfl)

/-- Applying the inverse of `toAlgAutContinuousMulEquiv` to `σ : Ω ≃ₐ[K] Ω` acts on `Ω` as
`σ`. -/
@[simp]
theorem toAlgAutContinuousMulEquiv_symm_smul (σ : Ω ≃ₐ[K] Ω) (x : Ω) :
    G.toAlgAutContinuousMulEquiv.symm σ • x = σ x := by
  have h := congrArg (fun τ : Ω ≃ₐ[K] Ω ↦ τ x) (G.toAlgAutContinuousMulEquiv.apply_symm_apply σ)
  rwa [toAlgAutContinuousMulEquiv_apply] at h

end ToAlgAut

section Restriction

variable {Γ K Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]

/-- Two ring homomorphisms `j, j' : Ω →+* Ω'` that agree on `K` differ by an element of `Γ`:
`j (g • x) = j' x` for some `g` and all `x`. -/
theorem exists_apply_smul_eq_of_comp_algebraMap_eq [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    {Ω' : Type*} [Field Ω'] {j j' : Ω →+* Ω'}
    (h_agree : j.comp (algebraMap K Ω) = j'.comp (algebraMap K Ω)) :
    ∃ g : Γ, ∀ x : Ω, j (g • x) = j' x := by
  have := G.isGalois
  algebraize [j, j.comp (algebraMap K Ω)]
  obtain ⟨σ, hσ⟩ := (Normal.algHomEquivAut K Ω' Ω).symm.surjective
    ⟨j', DFunLike.congr_fun h_agree.symm⟩
  obtain ⟨g, rfl⟩ := G.toAlgAut_surjective σ
  exact ⟨g, fun x ↦ DFunLike.congr_fun hσ x⟩

/-- Let `Γ` act as a profinite Galois group on `Ω / K`, let `j : Ω →+* Ω'` be a ring homomorphism
whose image of `K` is fixed by an action of `Γ'` on `Ω'`, and assume the orbit maps
`g ↦ g • j x` are locally constant for every `x : Ω`. Then there is a continuous homomorphism
`φ : Γ' →ₜ* Γ` with `j (φ g • x) = g • j x` for all `g` and `x`. -/
theorem exists_continuousMonoidHom_of_forall_smul_algebraMap_eq [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] {Γ' Ω' : Type*} [Monoid Γ'] [TopologicalSpace Γ'] [Field Ω']
    [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')
    (h_lc : ∀ x : Ω, IsLocallyConstant fun g : Γ' ↦ g • j x)
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x)) :
    ∃ φ : Γ' →ₜ* Γ, ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x := by
  have h_exists (g : Γ') : ∃ σ : Γ, ∀ x : Ω, j (σ • x) = g • j x :=
    G.exists_apply_smul_eq_of_comp_algebraMap_eq
      (j' := (MulSemiringAction.toRingHom Γ' Ω' g).comp j) (RingHom.ext (h_fix g)).symm
  choose f hf using h_exists
  have h_mul (g g' : Γ') : f (g * g') = f g * f g' :=
    G.faithful.eq_of_smul_eq_smul fun x ↦ j.injective (by simp [hf, mul_smul])
  have h_cont : Continuous f :=
    have := G.faithful
    continuous_of_isLocallyConstant_smul (fun x ↦ isLocallyConstant_smul (G.isOpen_stabilizer x))
      j.injective hf h_lc
  exact ⟨⟨MonoidHom.mk' f h_mul, h_cont⟩, hf⟩

/-- For a faithful action of `Γ` on `Ω` and a profinite Galois group `Γ'` of `Ω / L`, the range
of a homomorphism `φ : Γ' →* Γ` compatible with the actions on `Ω` is the subgroup of `Γ` fixing
`L` pointwise. -/
theorem range_eq_fixingSubgroup_of_smul_eq_smul {Γ Γ' L Ω : Type*} [Group Γ] [Field Ω]
    [MulSemiringAction Γ Ω] [FaithfulSMul Γ Ω] [Group Γ'] [TopologicalSpace Γ'] [Field L]
    [Algebra L Ω] [MulSemiringAction Γ' Ω] [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)
    (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨g', rfl⟩ ⟨_, y, rfl⟩
    simp [hφ, smul_algebraMap]
  · have h_agree (y : L) : algebraMap L Ω y = g • algebraMap L Ω y :=
      ((mem_fixingSubgroup_iff Γ).mp hg _ ⟨y, rfl⟩).symm
    obtain ⟨g', hg'⟩ := J.exists_apply_smul_eq_of_comp_algebraMap_eq
      (j := RingHom.id Ω) (j' := MulSemiringAction.toRingHom Γ Ω g) (RingHom.ext h_agree)
    exact ⟨g', eq_of_smul_eq_smul fun x ↦ (hφ g' x).trans (hg' x)⟩

/-- For `K ⊆ L ⊆ Ω` with profinite Galois groups `Γ` of `Ω / K` and `Γ'` of `Ω / L`, the range of
a homomorphism `φ : Γ' →* Γ` compatible with the actions on `Ω` has index `[L : K]` in `Γ` (both
sides are `0` if the degree is infinite). -/
theorem index_range_eq_finrank_of_smul_eq_smul [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    {Γ' L : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Algebra K L] [Algebra L Ω]
    [IsScalarTower K L Ω] [MulSemiringAction Γ' Ω] [IsProGalois Γ' L Ω]
    (φ : Γ' →* Γ) (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range.index = Module.finrank K L := by
  have := G.isGalois
  have := G.faithful
  rw [range_eq_fixingSubgroup_of_smul_eq_smul (L := L) φ hφ]
  have hcomap : (TauCeti.embeddingSubgroup K L Ω).comap (MulSemiringAction.toAlgAut Γ K Ω) =
      fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
    ext g
    simp [TauCeti.mem_embeddingSubgroup_iff, mem_fixingSubgroup_iff]
  rw [← hcomap, Subgroup.index_comap_of_surjective _ G.toAlgAut_surjective,
    TauCeti.index_embeddingSubgroup]

/-- For `K ⊆ L ⊆ Ω` with `L / K` finite and profinite Galois groups `Γ` of `Ω / K` and `Γ'` of
`Ω / L`, a homomorphism `φ : Γ' →* Γ` compatible with the actions on `Ω` is an open embedding. -/
theorem isOpenEmbedding_of_smul_eq_smul [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    {Γ' L : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Algebra K L] [Algebra L Ω]
    [IsScalarTower K L Ω] [MulSemiringAction Γ' Ω] [J : IsProGalois Γ' L Ω]
    [Module.Finite K L] (φ : Γ' →* Γ) (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    Topology.IsOpenEmbedding φ := by
  have := G.faithful
  have := J.faithful
  have h_closedEmb : Topology.IsClosedEmbedding φ :=
    isClosedEmbedding_of_smul_eq_smul
      (fun x ↦ isLocallyConstant_smul (G.isOpen_stabilizer x))
      (fun x ↦ isLocallyConstant_smul (J.isOpen_stabilizer x)) φ hφ
  have h_finiteIndex : φ.range.FiniteIndex :=
    ⟨(index_range_eq_finrank_of_smul_eq_smul (K := K) (L := L) φ hφ).trans_ne
      Module.finrank_pos.ne'⟩
  exact ⟨h_closedEmb.isEmbedding,
    Subgroup.isOpen_of_isClosed_of_finiteIndex φ.range h_closedEmb.isClosed_range⟩

end Restriction

section GaloisCorrespondence

variable {Γ K Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]

/-- The fixed field of the subgroup of `Γ` fixing an intermediate field `E` of `Ω / K` pointwise
is `E`. -/
@[simp]
theorem fixedPoints_fixingSubgroup [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    (E : IntermediateField K Ω) :
    FixedPoints.intermediateField (fixingSubgroup Γ (E : Set Ω)) = E := by
  have := G.isGalois
  refine .trans (IntermediateField.ext fun x ↦ ?_) (InfiniteGalois.fixedField_fixingSubgroup E)
  simp [G.toAlgAut_surjective.forall, mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]

/-- The subgroup of `Γ` fixing an intermediate field `E` pointwise is closed. -/
theorem fixingSubgroup_isClosed [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    (E : IntermediateField K Ω) :
    IsClosed (fixingSubgroup Γ (E : Set Ω) : Set Γ) := by
  have h_eq : (fixingSubgroup Γ (E : Set Ω) : Set Γ) =
      ⋂ x : E, (MulAction.stabilizer Γ (x : Ω) : Set Γ) := by
    ext g
    simp [mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  rw [h_eq]
  exact isClosed_iInter fun x ↦ Subgroup.isClosed_of_isOpen _ (G.isOpen_stabilizer x)

/-- A subgroup `V` of `Γ` acting as a profinite Galois group of `Ω / L` equals the subgroup
fixing `L` pointwise. -/
theorem eq_fixingSubgroup_of_isProGalois {Γ L Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field L]
    [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω] [FaithfulSMul Γ Ω] {V : Subgroup Γ}
    [IsProGalois V L Ω] :
    V = fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
  simpa using range_eq_fixingSubgroup_of_smul_eq_smul (L := L) V.subtype fun (_ : V) (_ : Ω) ↦ rfl

/-- A subgroup `V` of `Γ` acting as a profinite Galois group of `Ω / L` has index `[L : K]` in `Γ`
(`0` if infinite). -/
theorem index_eq_finrank_of_isProGalois [TopologicalSpace Γ] [IsProGalois Γ K Ω] {L : Type*}
    [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω] {V : Subgroup Γ}
    [IsProGalois V L Ω] :
    V.index = Module.finrank K L := by
  simpa using index_range_eq_finrank_of_smul_eq_smul (K := K) (L := L) V.subtype
    fun (_ : V) (_ : Ω) ↦ rfl

/-- The subgroup of `Γ` fixing the fixed field of a closed subgroup `H` pointwise is `H`. -/
@[simp]
theorem fixingSubgroup_fixedPoints [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] (H : Subgroup Γ)
    [IsClosed (H : Set Γ)] :
    fixingSubgroup Γ ((FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) : Set Ω) =
      H := by
  have := G.faithful
  have := G.closedSubgroup H
  have h_eq : H = fixingSubgroup Γ (Set.range
      (algebraMap (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) Ω)) :=
    eq_fixingSubgroup_of_isProGalois
      (L := (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω)) (V := H)
  have h_range : Set.range
      (algebraMap (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) Ω) =
      ((FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) : Set Ω) :=
    congrArg SetLike.coe (IntermediateField.fieldRange_val _)
  rwa [h_range, eq_comm] at h_eq

/-- The fixed field of a closed subgroup `H` of `Γ` has degree `H.index` over `K` (`0` if
infinite). -/
theorem finrank_fixedPoints [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] (H : Subgroup Γ)
    [IsClosed (H : Set Γ)] :
    Module.finrank K (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) =
      H.index :=
  have := G.closedSubgroup H
  (G.index_eq_finrank_of_isProGalois
    (L := (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω)) (V := H)).symm

/-- The fixed field of an open subgroup of `Γ` is finite over `K`. -/
theorem finiteDimensional_fixedPoints_of_isOpen [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) :
    FiniteDimensional K (FixedPoints.intermediateField (F := K) U : IntermediateField K Ω) := by
  have : IsClosed (U : Set Γ) := U.isClosed_of_isOpen hU
  have h_index_pos : 0 < U.index := (U.quotient_finite_of_isOpen hU).card_pos
  exact .of_finrank_pos <| by rwa [G.finrank_fixedPoints U]

/-- The fixed field of an open subgroup of `Γ` is finite over `K`. -/
instance finiteDimensional_fixedPoints_openSubgroup [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    (U : OpenSubgroup Γ) :
    FiniteDimensional K
      (FixedPoints.intermediateField (F := K) U.toSubgroup : IntermediateField K Ω) :=
  G.finiteDimensional_fixedPoints_of_isOpen U.isOpen

/-- The fixed field of an open subgroup of `Γ`, over a number field `K`, is a number field. -/
theorem numberField_fixedPoints_of_isOpen [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    [NumberField K] {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) :
    NumberField (FixedPoints.intermediateField (F := K) U : IntermediateField K Ω) :=
  have := G.finiteDimensional_fixedPoints_of_isOpen hU
  .of_module_finite K _

/-- The fixed field of an open subgroup of `Γ`, over a number field `K`, is a number field. -/
instance numberField_fixedPoints_openSubgroup [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    [NumberField K] (U : OpenSubgroup Γ) :
    NumberField (FixedPoints.intermediateField (F := K) U.toSubgroup : IntermediateField K Ω) :=
  G.numberField_fixedPoints_of_isOpen U.isOpen

end GaloisCorrespondence

end IsProGalois

end TauCeti
