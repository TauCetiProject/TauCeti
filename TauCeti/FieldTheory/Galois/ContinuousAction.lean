/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.Topology.Algebra.GroupAction.Discrete
import Mathlib.Topology.Connected.Separation
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.GroupAction.FixedPoints
import TauCeti.Topology.Algebra.MulAction.Discrete

/-!
# Profinite Galois groups acting with open stabilizers

This file develops the infinite Galois theory of an abstract profinite group `Γ` acting faithfully
on a field extension `Ω / K` with fixed field `K` and open point stabilizers, packaged as
`TauCeti.IsProGalois Γ K Ω`. Both the Krull-topology Galois group `Gal(Ω/K)` (for a Galois
extension `Ω / K`) and any closed subgroup `H ≤ Γ` over its fixed field satisfy
`TauCeti.IsProGalois` (`TauCeti.IsProGalois.gal`, `Subgroup.isProGalois_fixedPoints`).

For a `TauCeti.IsProGalois` action, `Γ` is automatically totally separated (hence Hausdorff and
totally disconnected) and `Ω / K` is Galois, since open stabilizers in a compact group have finite
orbits and a faithful algebraic action with fixed field `K` makes `Ω / K` Galois
(`IsGaloisGroup.isGalois_of_isAlgebraic`, `TauCeti.IsProGalois.isGalois`). The canonical
homomorphism `MulSemiringAction.toAlgAut Γ K Ω : Γ →* Gal(Ω/K)` is continuous as soon as `Γ` is a
topological group whose action commutes with `K` and has open stabilizers at integral elements
(`MulSemiringAction.continuous_toAlgAut`), and for `TauCeti.IsProGalois` it is an isomorphism of
topological groups (`TauCeti.IsProGalois.toAlgAutContinuousMulEquiv`), along which the fundamental
theorem of infinite Galois theory, restriction embeddings, index-degree formulas, and the
open-subgroup / finite-extension correspondence transfer to `Γ`.

## Main definitions and results

* `TauCeti.IsProGalois`: a compact topological group `Γ` acting faithfully on `Ω / K` with fixed
  field `K` and open point stabilizers, with instances `TauCeti.IsProGalois.gal` and
  `Subgroup.isProGalois_fixedPoints`.
* `TauCeti.IsProGalois.totallySeparatedSpace`, `IsGaloisGroup.isGalois_of_isAlgebraic`,
  `TauCeti.IsProGalois.isGalois`: `Γ` is totally separated and `Ω / K` is Galois.
* `MulSemiringAction.continuous_toAlgAut`, `TauCeti.IsProGalois.continuous_toAlgAut`,
  `TauCeti.IsProGalois.toAlgAut_surjective`, `TauCeti.IsProGalois.toAlgAutContinuousMulEquiv`:
  continuity of `toAlgAut` from open stabilizers at integral elements, and `Γ ≃ₜ* Gal(Ω/K)`.
* `TauCeti.IsProGalois.exists_apply_smul_eq_of_comp_algebraMap_eq`: two embeddings `Ω →+* Ω'`
  agreeing on `K` differ by the action of an element of `Γ`.
* `RingHom.exists_continuousMonoidHom_apply_smul_eq`, `RingHom.restrictContinuousMonoidHom`,
  `RingHom.continuous_of_apply_smul_eq`: restricting a `Γ'`-action on `Ω'` to `j(Ω)` produces a
  canonical continuous monoid homomorphism `Γ' →ₜ* Γ` when the orbit maps `g ↦ g • j x` are
  locally constant and fix `j(K)`.
* `MonoidHom.range_eq_fixingSubgroup_of_smul_eq_smul`,
  `MonoidHom.index_range_eq_finrank_of_smul_eq_smul`,
  `MonoidHom.isClosedEmbedding_of_smul_eq_smul`, `MonoidHom.isOpenEmbedding_of_smul_eq_smul`:
  image, index-degree equality, closed-embedding, and finite-degree open-embedding theorems for
  compatible homomorphisms.
* `IntermediateField.fixedPoints_fixingSubgroup`, `TauCeti.IsProGalois.fixingSubgroup_isClosed`,
  `IntermediateField.fixingSubgroup_isClosed_of_isProGalois`, `Subgroup.fixingSubgroup_fixedPoints`,
  `Subgroup.finrank_fixedPoints`, `Subgroup.finiteDimensional_fixedPoints_of_finiteIndex`,
  `Subgroup.finiteDimensional_fixedPoints_of_isOpen`, `OpenSubgroup.finiteDimensional_fixedPoints`,
  `IntermediateField.isOpen_fixingSubgroup_iff_finiteDimensional`,
  `TauCeti.IsProGalois.finiteIntermediateFieldEquivOpenSubgroup`: the infinite Galois
  correspondence, finite-index / open-subgroup fixed-field finiteness, and the order isomorphism
  between finite intermediate fields and open subgroups.

## Provenance

Adapted from the formalization by Levent Alpöge (with Luke Sernau) in `lsernau/grh-lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/Lib/ClassField/Places/GaloisDefs.lean` and
`grh/src/Lib/ClassField/Places/ProfiniteGalois.lean`, together with path, module, and import updates
from `leanprover-community/riemann-hypothesis` (`47fcde57c49eedd5a6352f4c8745d30bebbe4b0b`,
`dba5aded4bf78456fb1df3d46e7c73a1c0d009d6`, `481bcab76c4f9e841bf6d88b2a21ab93098e69ee`,
`5164fa12d2df4dc68508d4ab7238aa5f66c94370`, and `b729dcfe9f0cd78aebcc448c214d1d634e7152f6`).
-/

public section

namespace TauCeti

/-- A compact topological group `Γ` acting faithfully on `Ω / K` with fixed field `K` and open
point stabilizers. -/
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

/-- A closed subgroup of a profinite Galois group acts as a profinite Galois group over its fixed
field. -/
instance _root_.Subgroup.isProGalois_fixedPoints {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ]
    [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]
    (H : Subgroup Γ) [IsClosed (H : Set Γ)] :
    IsProGalois H (FixedPoints.intermediateField (F := K) (E := Ω) H) Ω where
  isOpen_stabilizer x := by
    rw [← MulAction.stabilizer_subgroupOf]
    exact H.subgroupOf_isOpen _ (G.isOpen_stabilizer x)

private theorem fixedField_range_toAlgAut (Γ K Ω : Type*) [Group Γ] [Field K] [Field Ω]
    [Algebra K Ω] [MulSemiringAction Γ Ω] [IsGaloisGroup Γ K Ω] :
    IntermediateField.fixedField (MulSemiringAction.toAlgAut Γ K Ω).range = ⊥ := by
  rw [← IsGaloisGroup.fixedPoints_eq_bot Γ K Ω]
  ext x
  simp [IntermediateField.mem_fixedField_iff, FixedPoints.mem_intermediateField_iff]

/-- If `Γ` acts as a Galois group on an algebraic field extension `Ω / K`, then `Ω / K` is
Galois. -/
theorem _root_.IsGaloisGroup.isGalois_of_isAlgebraic (Γ K Ω : Type*) [Group Γ] [Field K] [Field Ω]
    [Algebra K Ω] [MulSemiringAction Γ Ω] [IsGaloisGroup Γ K Ω] [Algebra.IsAlgebraic K Ω] :
    IsGalois K Ω := by
  let H : Subgroup Gal(Ω/K) := (MulSemiringAction.toAlgAut Γ K Ω).range
  have hbot : IntermediateField.fixedField H = ⊥ := fixedField_range_toAlgAut Γ K Ω
  have : Algebra.IsAlgebraic (IntermediateField.fixedField H) Ω :=
    Algebra.IsAlgebraic.tower_top (K := K) _
  have hgal : IsGalois (IntermediateField.fixedField H) Ω :=
    IntermediateField.isGalois_fixedField_of_isAlgebraic H
  rw [← isGalois_iff_isGalois_bot, ← hbot]
  exact hgal

/-- If `Γ` acts on `Ω / K` as a profinite Galois group, then every element of `Ω` has finite
`Γ`-orbit (hence is integral over `K`), so `Ω / K` is Galois. -/
theorem isGalois {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
    [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] : IsGalois K Ω := by
  let H : Subgroup Gal(Ω/K) := (MulSemiringAction.toAlgAut Γ K Ω).range
  have hfin (x : Ω) : (MulAction.orbit H x).Finite := by
    refine (MulAction.finite_orbit_of_isOpen_stabilizer
      (G.isOpen_stabilizer x)).subset fun y hy ↦ ?_
    rw [MulAction.mem_orbit_iff] at hy ⊢
    obtain ⟨⟨σ, hσ⟩, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := (MonoidHom.mem_range.mp hσ)
    exact ⟨g, rfl⟩
  have hbot : IntermediateField.fixedField H = ⊥ := fixedField_range_toAlgAut Γ K Ω
  have : Algebra.IsAlgebraic K Ω := ⟨fun x ↦ by
    have hx : IsIntegral (⊥ : IntermediateField K Ω) x :=
      hbot ▸ IntermediateField.isIntegral_fixedField_of_finite_orbit (hfin x)
    exact (IsIntegral.tower_top (A := K) hx).isAlgebraic⟩
  exact IsGaloisGroup.isGalois_of_isAlgebraic Γ K Ω

end Basic

section ToAlgAut

/-- For a topological group `Γ` acting `K`-semilinearly on `Ω / K`, the canonical homomorphism
`Γ →* Gal(Ω/K)` is continuous for the Krull topology whenever every `K`-integral element of `Ω`
has an open stabilizer in `Γ`. -/
theorem _root_.MulSemiringAction.continuous_toAlgAut {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
    [SMulCommClass Γ K Ω]
    (hx : ∀ x : Ω, IsIntegral K x → IsOpen (MulAction.stabilizer Γ x : Set Γ)) :
    Continuous (MulSemiringAction.toAlgAut Γ K Ω) := by
  refine continuous_of_continuousAt_one (MulSemiringAction.toAlgAut Γ K Ω) (continuousAt_def.mpr ?_)
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, _, hE⟩ := hs
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := K) (M := E)
  have hopen : IsOpen (⋂ a ∈ t, (MulAction.stabilizer Γ (a : Ω) : Set Γ)) :=
    t.finite_toSet.isOpen_biInter fun a _ ↦ hx a ((Algebra.IsIntegral.isIntegral a).map E.val)
  refine mem_nhds_iff.mpr ⟨_, fun g hg ↦ hE ?_, hopen, Set.mem_iInter₂.mpr fun a _ ↦ one_mem _⟩
  have h_comp : (MulSemiringAction.toAlgAut Γ K Ω g).toAlgHom.comp E.val = E.val := by
    refine AlgHom.toLinearMap_injective (LinearMap.ext_on ht fun a ha ↦ ?_)
    have hstab : g ∈ MulAction.stabilizer Γ (a : Ω) := Set.mem_iInter₂.mp hg a ha
    simpa [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply] using
      MulAction.mem_stabilizer_iff.mp hstab
  intro y
  exact DFunLike.congr_fun h_comp y

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

/-- The canonical map `Γ → Gal(Ω/K)` is continuous for the Krull topology. -/
theorem continuous_toAlgAut : Continuous (MulSemiringAction.toAlgAut Γ K Ω) :=
  MulSemiringAction.continuous_toAlgAut fun x _ ↦ G.isOpen_stabilizer x

/-- Every `K`-automorphism of `Ω` is given by an element of `Γ`. -/
theorem toAlgAut_surjective : Function.Surjective (MulSemiringAction.toAlgAut Γ K Ω) := by
  have := G.isGalois
  let S : ClosedSubgroup Gal(Ω/K) :=
    ⟨(MulSemiringAction.toAlgAut Γ K Ω).range, (isCompact_range G.continuous_toAlgAut).isClosed⟩
  have h := InfiniteGalois.fixingSubgroup_fixedField S
  change (IntermediateField.fixedField (MulSemiringAction.toAlgAut Γ K Ω).range).fixingSubgroup =
      (MulSemiringAction.toAlgAut Γ K Ω).range at h
  rw [fixedField_range_toAlgAut, IntermediateField.fixingSubgroup_bot] at h
  exact MonoidHom.range_eq_top.mp h.symm

/-- The canonical isomorphism of topological groups `Γ ≃ₜ* Gal(Ω/K)`. -/
noncomputable def toAlgAutContinuousMulEquiv : Γ ≃ₜ* (Ω ≃ₐ[K] Ω) :=
  have := G.isGalois
  have := G.faithful
  have h_bij : Function.Bijective (MulSemiringAction.toAlgAut Γ K Ω) :=
    ⟨MulSemiringAction.toAlgEquiv_injective K Ω, G.toAlgAut_surjective⟩
  let e := MulEquiv.ofBijective (MulSemiringAction.toAlgAut Γ K Ω) h_bij
  have : T2Space (Ω ≃ₐ[K] Ω) := krullTopology_t2
  .mk e G.continuous_toAlgAut
    (G.continuous_toAlgAut.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_invFun

theorem toAlgAutContinuousMulEquiv_apply (g : Γ) :
    G.toAlgAutContinuousMulEquiv g = MulSemiringAction.toAlgAut Γ K Ω g :=
  (rfl)

/-- Applying `toAlgAutContinuousMulEquiv g` to `x : Ω` is `g • x`. -/
@[simp]
theorem toAlgAutContinuousMulEquiv_smul (g : Γ) (x : Ω) :
    G.toAlgAutContinuousMulEquiv g x = g • x := by
  rw [toAlgAutContinuousMulEquiv_apply, MulSemiringAction.toAlgAut_apply,
    MulSemiringAction.toAlgEquiv_apply]

end ToAlgAut

/-- Applying the inverse of `toAlgAutContinuousMulEquiv` to `σ : Ω ≃ₐ[K] Ω` acts on `Ω` as
`σ`. -/
@[simp]
theorem toAlgAutContinuousMulEquiv_symm_smul {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ]
    [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] (G : IsProGalois Γ K Ω)
    (σ : Ω ≃ₐ[K] Ω) (x : Ω) :
    G.toAlgAutContinuousMulEquiv.symm σ • x = σ x := by
  rw [← toAlgAutContinuousMulEquiv_smul (G := G), G.toAlgAutContinuousMulEquiv.apply_symm_apply]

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
  refine ⟨g, fun x ↦ ?_⟩
  simpa [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply,
    RingHom.algebraMap_toAlgebra] using DFunLike.congr_fun hσ x

/-- Let `Γ` act as a profinite Galois group on `Ω / K`, let `j : Ω →+* Ω'` be a ring homomorphism
whose image of `K` is fixed by an action of `Γ'` on `Ω'`, and assume the orbit maps
`g ↦ g • j x` are locally constant for every `x : Ω`. Restricting the `Γ'`-action to `j(Ω)`
produces a continuous monoid homomorphism `φ : Γ' →ₜ* Γ` with `j (φ g • x) = g • j x` for all `g`
and `x`. -/
theorem _root_.RingHom.exists_continuousMonoidHom_apply_smul_eq [TopologicalSpace Γ]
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

/-- The canonical continuous monoid homomorphism `Γ' →ₜ* Γ` obtained by restricting a `Γ'`-action
on `Ω'` along `j : Ω →+* Ω'` when `j(K)` is fixed and the orbit maps `g ↦ g • j x` are locally
constant. -/
noncomputable def _root_.RingHom.restrictContinuousMonoidHom [TopologicalSpace Γ]
    [IsProGalois Γ K Ω] {Γ' Ω' : Type*} [Monoid Γ'] [TopologicalSpace Γ'] [Field Ω']
    [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')
    (h_lc : ∀ x : Ω, IsLocallyConstant fun g : Γ' ↦ g • j x)
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x)) :
    Γ' →ₜ* Γ :=
  (j.exists_continuousMonoidHom_apply_smul_eq (Γ := Γ) (K := K) h_lc h_fix).choose

/-- The canonical continuous restriction homomorphism intertwines the actions along `j`. -/
@[simp]
theorem _root_.RingHom.restrictContinuousMonoidHom_smul [TopologicalSpace Γ]
    [IsProGalois Γ K Ω] {Γ' Ω' : Type*} [Monoid Γ'] [TopologicalSpace Γ'] [Field Ω']
    [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')
    (h_lc : ∀ x : Ω, IsLocallyConstant fun g : Γ' ↦ g • j x)
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x))
    (g : Γ') (x : Ω) :
    j (j.restrictContinuousMonoidHom (Γ := Γ) (K := K) h_lc h_fix g • x) = g • j x :=
  (j.exists_continuousMonoidHom_apply_smul_eq (Γ := Γ) (K := K) h_lc h_fix).choose_spec g x

/-- The canonical continuous restriction homomorphism is uniquely determined by intertwining the
actions along `j`. -/
theorem _root_.RingHom.restrictContinuousMonoidHom_eq_iff [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] {Γ' Ω' : Type*} [Monoid Γ'] [TopologicalSpace Γ'] [Field Ω']
    [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')
    (h_lc : ∀ x : Ω, IsLocallyConstant fun g : Γ' ↦ g • j x)
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x))
    {g' : Γ'} {g : Γ} :
    j.restrictContinuousMonoidHom (Γ := Γ) (K := K) h_lc h_fix g' = g ↔
      ∀ x : Ω, j (g • x) = g' • j x := by
  refine ⟨fun h x ↦ h ▸ j.restrictContinuousMonoidHom_smul h_lc h_fix g' x, fun h ↦ ?_⟩
  exact G.faithful.eq_of_smul_eq_smul fun x ↦
    j.injective ((j.restrictContinuousMonoidHom_smul h_lc h_fix g' x).trans (h x).symm)

/-- A map between profinite Galois groups that intertwines their actions along a ring homomorphism
`j : Ω →+* Ω'` is continuous. -/
theorem _root_.RingHom.continuous_of_apply_smul_eq [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    {Γ' K' Ω' : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field K'] [Field Ω'] [Algebra K' Ω']
    [MulSemiringAction Γ' Ω'] [G' : IsProGalois Γ' K' Ω'] (j : Ω →+* Ω') {φ : Γ' → Γ}
    (hφ : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x) :
    Continuous φ :=
  have := G.faithful
  continuous_of_isLocallyConstant_smul (fun x ↦ isLocallyConstant_smul (G.isOpen_stabilizer x))
    j.injective hφ fun x ↦ isLocallyConstant_smul (G'.isOpen_stabilizer (j x))

/-- For a faithful action of `Γ` on `Ω` and a profinite Galois group `Γ'` of `Ω / L`, the range
of a homomorphism `φ : Γ' →* Γ` compatible with the actions on `Ω` is the subgroup of `Γ` fixing
`L` pointwise. -/
theorem _root_.MonoidHom.range_eq_fixingSubgroup_of_smul_eq_smul {Γ Γ' L Ω : Type*} [Group Γ]
    [Field Ω] [MulSemiringAction Γ Ω] [FaithfulSMul Γ Ω] [Group Γ'] [TopologicalSpace Γ']
    [Field L] [Algebra L Ω] [MulSemiringAction Γ' Ω] [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)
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
theorem _root_.MonoidHom.index_range_eq_finrank_of_smul_eq_smul [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] {Γ' L : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Algebra K L]
    [Algebra L Ω] [IsScalarTower K L Ω] [MulSemiringAction Γ' Ω] [IsProGalois Γ' L Ω]
    (φ : Γ' →* Γ) (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range.index = Module.finrank K L := by
  have := G.isGalois
  have := G.faithful
  rw [φ.range_eq_fixingSubgroup_of_smul_eq_smul (L := L) hφ]
  have hcomap : (TauCeti.embeddingSubgroup K L Ω).comap (MulSemiringAction.toAlgAut Γ K Ω) =
      fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
    ext g
    simp [TauCeti.mem_embeddingSubgroup_iff, mem_fixingSubgroup_iff]
  rw [← hcomap, Subgroup.index_comap_of_surjective _ G.toAlgAut_surjective,
    TauCeti.index_embeddingSubgroup]

/-- For profinite Galois groups `Γ` of `Ω / K` and `Γ'` of `Ω / L`, a homomorphism `φ : Γ' →* Γ`
compatible with the actions on `Ω` is a closed embedding. -/
theorem _root_.MonoidHom.isClosedEmbedding_of_smul_eq_smul [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] {Γ' L : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field L]
    [Algebra L Ω] [MulSemiringAction Γ' Ω] [J : IsProGalois Γ' L Ω]
    (φ : Γ' →* Γ) (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    Topology.IsClosedEmbedding φ :=
  have := G.faithful
  have := J.faithful
  TauCeti.isClosedEmbedding_of_smul_eq_smul
    (fun x ↦ isLocallyConstant_smul (G.isOpen_stabilizer x))
    (fun x ↦ isLocallyConstant_smul (J.isOpen_stabilizer x)) φ hφ

/-- For `K ⊆ L ⊆ Ω` with `L / K` finite and profinite Galois groups `Γ` of `Ω / K` and `Γ'` of
`Ω / L`, a homomorphism `φ : Γ' →* Γ` compatible with the actions on `Ω` is an open embedding. -/
theorem _root_.MonoidHom.isOpenEmbedding_of_smul_eq_smul [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] {Γ' L : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Algebra K L]
    [Algebra L Ω] [IsScalarTower K L Ω] [MulSemiringAction Γ' Ω] [J : IsProGalois Γ' L Ω]
    [Module.Finite K L] (φ : Γ' →* Γ) (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    Topology.IsOpenEmbedding φ :=
  have := G.faithful
  have := J.faithful
  have : φ.range.FiniteIndex :=
    ⟨(φ.index_range_eq_finrank_of_smul_eq_smul (K := K) (L := L) hφ).trans_ne
      Module.finrank_pos.ne'⟩
  φ.isOpenEmbedding_of_isLocallyConstant_smul (X := Ω)
    (fun x ↦ isLocallyConstant_smul (G.isOpen_stabilizer x))
    (fun x ↦ isLocallyConstant_smul (J.isOpen_stabilizer x)) hφ

end Restriction

section GaloisCorrespondence

variable {Γ K Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]

/-- The fixed field of the subgroup of `Γ` fixing an intermediate field `E` of `Ω / K` pointwise
is `E`. -/
@[simp]
theorem _root_.IntermediateField.fixedPoints_fixingSubgroup [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] (E : IntermediateField K Ω) :
    FixedPoints.intermediateField (fixingSubgroup Γ (E : Set Ω)) = E := by
  have := G.isGalois
  refine .trans (IntermediateField.ext fun x ↦ ?_) (InfiniteGalois.fixedField_fixingSubgroup E)
  simp [G.toAlgAut_surjective.forall, mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]

/-- The subgroup of `Γ` fixing a set `s : Set Ω` pointwise is closed. -/
theorem fixingSubgroup_isClosed [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] (s : Set Ω) :
    IsClosed (fixingSubgroup Γ s : Set Γ) :=
  isClosed_fixingSubgroup fun x _ ↦ Subgroup.isClosed_of_isOpen _ (G.isOpen_stabilizer x)

/-- The subgroup of `Γ` fixing an intermediate field `E` pointwise is closed. -/
instance _root_.IntermediateField.fixingSubgroup_isClosed_of_isProGalois [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] (E : IntermediateField K Ω) :
    IsClosed (fixingSubgroup Γ (E : Set Ω) : Set Γ) :=
  G.fixingSubgroup_isClosed (E : Set Ω)

/-- The subgroup of `Γ` fixing the fixed field of a closed subgroup `H` pointwise is `H`. -/
@[simp]
theorem _root_.Subgroup.fixingSubgroup_fixedPoints [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    (H : Subgroup Γ) [IsClosed (H : Set Γ)] :
    fixingSubgroup Γ ((FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) : Set Ω) =
      H := by
  have := G.faithful
  have h_eq := H.subtype.range_eq_fixingSubgroup_of_smul_eq_smul (Ω := Ω)
    (L := (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω))
    fun g x ↦ by rw [Subgroup.subtype_apply, MulAction.subgroup_smul_def]
  have h_range : Set.range
      (algebraMap (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) Ω) =
      ((FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) : Set Ω) :=
    congrArg SetLike.coe (IntermediateField.fieldRange_val _)
  rwa [Subgroup.range_subtype, h_range, eq_comm] at h_eq

/-- The fixed field of a closed subgroup `H` of `Γ` has degree `H.index` over `K` (`0` if
infinite). -/
theorem _root_.Subgroup.finrank_fixedPoints [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    (H : Subgroup Γ) [IsClosed (H : Set Γ)] :
    Module.finrank K (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω) =
      H.index := by
  have h := H.subtype.index_range_eq_finrank_of_smul_eq_smul (Ω := Ω)
    (K := K) (L := (FixedPoints.intermediateField (F := K) H : IntermediateField K Ω))
    fun g x ↦ by rw [Subgroup.subtype_apply, MulAction.subgroup_smul_def]
  rwa [Subgroup.range_subtype, eq_comm] at h

/-- The fixed field of a finite-index subgroup of a Galois group `Γ` of `Ω / K` is finite over
`K`. -/
theorem _root_.Subgroup.finiteDimensional_fixedPoints_of_finiteIndex [IsGaloisGroup Γ K Ω]
    (U : Subgroup Γ) [U.FiniteIndex] :
    FiniteDimensional K (FixedPoints.intermediateField (F := K) U : IntermediateField K Ω) := by
  let H : Subgroup Gal(Ω/K) := (MulSemiringAction.toAlgAut Γ K Ω).range
  let V : Subgroup Gal(Ω/K) := U.map (MulSemiringAction.toAlgAut Γ K Ω)
  have hVH : V ≤ H := Subgroup.map_le_range _ U
  have hrel_inst : V.IsFiniteRelIndex H := by
    have : U.IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_of_finiteIndex
    have hmap := this.map (MulSemiringAction.toAlgAut Γ K Ω)
    rwa [Subgroup.map_top] at hmap
  have hrel : V.relIndex H ≠ 0 := hrel_inst.relIndex_ne_zero
  have : FiniteDimensional (IntermediateField.fixedField H)
      (IntermediateField.extendScalars (IntermediateField.fixedField_le hVH)) :=
    IntermediateField.finiteDimensional_fixedField_of_relIndex_ne_zero hVH hrel
  have hbot : IntermediateField.fixedField H = ⊥ := fixedField_range_toAlgAut Γ K Ω
  have : FiniteDimensional K (IntermediateField.fixedField H) := hbot ▸ inferInstance
  have hfin : FiniteDimensional K
      (IntermediateField.extendScalars (IntermediateField.fixedField_le hVH)) :=
    Module.Finite.trans (IntermediateField.fixedField H) _
  have hVU : IntermediateField.fixedField V = FixedPoints.intermediateField (F := K) U := by
    ext x
    simp [IntermediateField.mem_fixedField_iff, FixedPoints.mem_intermediateField_iff, V]
  exact hVU ▸ hfin

/-- The fixed field of an open subgroup of a compact Galois group `Γ` of `Ω / K` is finite over
`K`. -/
theorem _root_.Subgroup.finiteDimensional_fixedPoints_of_isOpen [TopologicalSpace Γ]
    [CompactSpace Γ] [SeparatelyContinuousMul Γ] [IsGaloisGroup Γ K Ω]
    {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) :
    FiniteDimensional K (FixedPoints.intermediateField (F := K) U : IntermediateField K Ω) :=
  have := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  U.finiteDimensional_fixedPoints_of_finiteIndex

/-- The fixed field of an open subgroup of a compact Galois group `Γ` of `Ω / K` is finite over
`K`. -/
instance _root_.OpenSubgroup.finiteDimensional_fixedPoints [TopologicalSpace Γ] [CompactSpace Γ]
    [SeparatelyContinuousMul Γ] [IsGaloisGroup Γ K Ω] (U : OpenSubgroup Γ) :
    FiniteDimensional K
      (FixedPoints.intermediateField (F := K) U.toSubgroup : IntermediateField K Ω) :=
  U.toSubgroup.finiteDimensional_fixedPoints_of_isOpen U.isOpen

/-- An intermediate field `E` of `Ω / K` has an open fixing subgroup in `Γ` if and only if `E`
is finite-dimensional over `K`. -/
theorem _root_.IntermediateField.isOpen_fixingSubgroup_iff_finiteDimensional [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] (E : IntermediateField K Ω) :
    IsOpen (fixingSubgroup Γ (E : Set Ω) : Set Γ) ↔ FiniteDimensional K E := by
  have := G.isGalois
  have hpre : (fixingSubgroup Γ (E : Set Ω) : Set Γ) =
      G.toAlgAutContinuousMulEquiv.toHomeomorph ⁻¹' (E.fixingSubgroup : Set Gal(Ω/K)) := by
    ext g
    simp [mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  rw [hpre, G.toAlgAutContinuousMulEquiv.toHomeomorph.isOpen_preimage]
  exact InfiniteGalois.isOpen_iff_finite E

/-- The Galois correspondence between finite-dimensional intermediate fields of `Ω / K` and open
subgroups of `Γ` in reverse order. -/
noncomputable def finiteIntermediateFieldEquivOpenSubgroup (Γ K Ω : Type*) [Group Γ]
    [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
    [G : IsProGalois Γ K Ω] :
    {E : IntermediateField K Ω // FiniteDimensional K E} ≃o (OpenSubgroup Γ)ᵒᵈ :=
  have := G.isGalois
  have : Algebra.IsSeparable K (⊤ : IntermediateField K Ω) :=
    AlgEquiv.Algebra.isSeparable (IntermediateField.topEquiv (F := K) (E := Ω)).symm
  let eTop : {E : IntermediateField K Ω // FiniteDimensional K E} ≃o
      {M : IntermediateField K Ω // M ≤ (⊤ : IntermediateField K Ω) ∧ FiniteDimensional K M} :=
    { toFun := fun E ↦ ⟨E.val, le_top, E.prop⟩
      invFun := fun M ↦ ⟨M.val, M.prop.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e := G.toAlgAutContinuousMulEquiv
  let eSub : {U : OpenSubgroup Gal(Ω/K) //
      (⊤ : IntermediateField K Ω).fixingSubgroup ≤ U.toSubgroup} ≃o OpenSubgroup Γ :=
    { toFun := fun U ↦ U.val.comap e e.continuous
      invFun := fun V ↦ ⟨V.comap e.symm e.symm.continuous, by
        rw [IntermediateField.fixingSubgroup_top]
        exact bot_le⟩
      left_inv := fun U ↦ Subtype.ext <| OpenSubgroup.toSubgroup_injective <| by
        ext σ
        simp
      right_inv := fun V ↦ OpenSubgroup.toSubgroup_injective <| by
        ext g
        simp
      map_rel_iff' := fun {U₁ U₂} ↦
        ⟨fun h σ hσ ↦ by simpa using h (by simpa using hσ : e.symm σ ∈ U₁.val.comap e e.continuous),
          fun h g hg ↦ h hg⟩ }
  eTop.trans <|
    (IntermediateField.finiteSubextensionEquivOpenSubgroup (⊤ : IntermediateField K Ω)).trans
      eSub.dual

@[simp]
theorem finiteIntermediateFieldEquivOpenSubgroup_apply [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]
    (E : {E : IntermediateField K Ω // FiniteDimensional K E}) :
    (OrderDual.ofDual (finiteIntermediateFieldEquivOpenSubgroup Γ K Ω E)).toSubgroup =
      fixingSubgroup Γ (E.val : Set Ω) := by
  ext g
  simp [finiteIntermediateFieldEquivOpenSubgroup, mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]

@[simp]
theorem finiteIntermediateFieldEquivOpenSubgroup_symm_apply [TopologicalSpace Γ]
    [G : IsProGalois Γ K Ω] (U : OpenSubgroup Γ) :
    ((finiteIntermediateFieldEquivOpenSubgroup Γ K Ω).symm (OrderDual.toDual U)).val =
      FixedPoints.intermediateField (F := K) U.toSubgroup := by
  have := G.isGalois
  have : Algebra.IsSeparable K (⊤ : IntermediateField K Ω) :=
    AlgEquiv.Algebra.isSeparable (IntermediateField.topEquiv (F := K) (E := Ω)).symm
  have hsep : separableClosure K Ω = ⊤ :=
    eq_top_iff.mpr (le_separableClosure K Ω ⊤)
  ext x
  simp [finiteIntermediateFieldEquivOpenSubgroup, hsep, IntermediateField.mem_fixedField_iff,
    FixedPoints.mem_intermediateField_iff, G.toAlgAutContinuousMulEquiv.symm.surjective.forall]

end GaloisCorrespondence

end IsProGalois

end TauCeti
