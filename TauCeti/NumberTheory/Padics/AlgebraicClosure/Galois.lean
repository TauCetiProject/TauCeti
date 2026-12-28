/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity

/-!
# Frobenius elements and inertia density in `Gal(PadicAlgCl p / K)`

For a finite local-field extension `K / ℚ_[p]` embedded in `PadicAlgCl p` with residue degree
`f = inertiaDegree ℚ_[p] K`, lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` yields a
Frobenius element `g ∈ Gal(PadicAlgCl p / K)` for `p ^ f` on `𝒪[PadicAlgCl p]`
(`TauCeti.PadicAlgCl.isFrob_liftNormal_maximalUnramifiedFrobenius`); here the residue field of `K`
has `p ^ f` elements (`TauCeti.natCard_residueField_eq_pow_inertiaDegree`).

We also record the norm characterization of Frobenius elements
(`TauCeti.PadicAlgCl.isFrob_iff`), the shared root-of-unity criterion
(`TauCeti.PadicAlgCl.isFrob_of_smul_rootOfUnity`),
inertia membership for automorphisms fixing `K^{ur}`
(`TauCeti.PadicAlgCl.mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one`),
and density of `{φ ^ k * i | k : ℕ, i ∈ K.fixingSubgroup ∩ I}` in `K.fixingSubgroup`
(`IntermediateField.exists_isFrob_and_fixingSubgroup_subset_closure`).

A *Weil pair* `(s, m)` (`TauCeti.GaloisRep.IsWeilPair`) is an `s ∈ Gal(PadicAlgCl p / ℚ_[p])` whose
inverse is a Frobenius element for `p ^ m`. Weil pairs multiply (`TauCeti.GaloisRep.IsWeilPair.mul`)
and exist in every degree (`TauCeti.GaloisRep.exists_isWeilPair`).

## Provenance

`exists_isFrob_and_fixingSubgroup_subset_closure` and its supporting lemmas are adapted from
`New.Period.exists_isFrob_and_dense` in `src/Lib/PadicHodge/Characters.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

`IsWeilPair` and `isWeilPair_zero_iff` are adapted from `New.Period.IsWeilPair` and
`New.Period.isWeilPair_zero_iff` in `src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open ValuativeRel

namespace TauCeti

/-- The residue field of a finite local-field extension `K / ℚ_[p]` has cardinality
`p ^ inertiaDegree ℚ_[p] K`. -/
theorem natCard_residueField_eq_pow_inertiaDegree (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] :
    Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
  rw [TauCeti.natCard_residueField ℚ_[p] K, _root_.Padic.natCard_residueField]

end TauCeti

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- Every element of a group acting isometrically on `PadicAlgCl p` lies in the decomposition
group of `𝒪[PadicAlgCl p]`. -/
theorem mem_decompositionGroup {Γ : Type*} [Group Γ] [MulSemiringAction Γ (PadicAlgCl p)]
    [IsIsometricSMul Γ (PadicAlgCl p)] (σ : Γ) :
    σ ∈ (PadicAlgCl.integerValuationSubring p).decompositionGroup Γ := by
  rw [ValuationSubring.mem_decompositionGroup_iff]
  ext x
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]

/-- An element `σ` of a group acting isometrically on `PadicAlgCl p` is a `q`-Frobenius element
for `𝒪[PadicAlgCl p]` if and only if `‖σ • x - x ^ q‖ < 1` whenever `‖x‖ ≤ 1`. -/
theorem isFrob_iff {Γ : Type*} [Group Γ] [MulSemiringAction Γ (PadicAlgCl p)]
    [IsIsometricSMul Γ (PadicAlgCl p)] {q : ℕ} {σ : Γ} :
    (PadicAlgCl.integerValuationSubring p).IsFrob Γ q σ ↔
      ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ • x - x ^ q‖ < 1 := by
  simp only [ValuationSubring.isFrob_iff, mem_decompositionGroup, true_and,
    PadicAlgCl.mem_integerValuationSubring, PadicAlgCl.mem_nonunits_integerValuationSubring]

/-- An isometric ring automorphism `σ ∈ Γ` of `PadicAlgCl p` that acts as `ζ ↦ ζ ^ q` on every
root of unity `ζ` of order dividing `(p ^ f) ^ m - 1` (for some `f ≠ 0`) is a Frobenius element
for `q` on `𝒪[PadicAlgCl p]`. Taking `q = 1` gives inertia. -/
theorem isFrob_of_smul_rootOfUnity {Γ : Type*} [Group Γ] [MulSemiringAction Γ (PadicAlgCl p)]
    [IsIsometricSMul Γ (PadicAlgCl p)] {f q : ℕ} (hf : f ≠ 0) (hq : q ≠ 0) {σ : Γ}
    (hζ : ∀ (m : ℕ) (ζ : PadicAlgCl p), m ≠ 0 → ζ ^ ((p ^ f) ^ m - 1) = 1 →
      σ • ζ = ζ ^ q) :
    (PadicAlgCl.integerValuationSubring p).IsFrob Γ q σ := by
  refine ValuationSubring.IsFrob.intro (A := PadicAlgCl.integerValuationSubring p) (Γ := Γ)
    (mem_decompositionGroup σ) fun x hx ↦ ?_
  have hx_le : ‖x‖ ≤ 1 := PadicAlgCl.mem_integerValuationSubring.mp hx
  rw [PadicAlgCl.mem_nonunits_integerValuationSubring]
  by_cases hx_lt : ‖x‖ < 1
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (by simpa only [IsIsometricSMul.norm_smul] using hx_lt) ?_)
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx_lt hq
  · obtain ⟨m, ζ, hm, hζ_one, hζ_norm, hsub_lt⟩ :=
      exists_rootOfUnity_norm_sub_lt_one hf (hx_le.antisymm (not_lt.mp hx_lt))
    have h1 : ‖σ • x - σ • ζ‖ < 1 := by
      rw [← smul_sub, IsIsometricSMul.norm_smul]
      exact hsub_lt
    have h2 : ‖ζ ^ q - x ^ q‖ < 1 :=
      (TauCeti.norm_pow_sub_pow_le_norm_sub hζ_norm.le hx_le q).trans_lt (by rwa [norm_sub_rev])
    have htri : σ • x - x ^ q = (σ • x - σ • ζ) + (ζ ^ q - x ^ q) := by
      rw [hζ m ζ hm hζ_one]; ring
    rw [htri]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- Lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` to `Gal(PadicAlgCl p / K)` yields a
Frobenius element for `p ^ inertiaDegree ℚ_[p] K` on `𝒪[PadicAlgCl p]`. -/
theorem isFrob_liftNormal_maximalUnramifiedFrobenius :
    (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ inertiaDegree ℚ_[p] K)
      ((maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)) := by
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K :=
    natCard_residueField_eq_pow_inertiaDegree p K
  refine isFrob_of_smul_rootOfUnity (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
    (pow_ne_zero _ hp.out.ne_zero) fun m ζ hm hζ ↦ ?_
  rw [← hq]
  exact liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one hm (by rwa [hq])

/-- An element of `Gal(PadicAlgCl p / K)` that fixes `maximalUnramifiedExtension K (PadicAlgCl p)`
pointwise lies in the inertia group of `𝒪[PadicAlgCl p]`. -/
theorem mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one
    {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) σ = 1) :
    σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) := by
  rw [ValuationSubring.mem_inertiaGroup_iff]
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K :=
    natCard_residueField_eq_pow_inertiaDegree p K
  refine isFrob_of_smul_rootOfUnity (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' one_ne_zero
    fun m ζ hm hζ ↦ ?_
  have hζ_mem : ζ ∈ maximalUnramifiedExtension K (PadicAlgCl p) :=
    mem_maximalUnramifiedExtension_of_pow_natCard_pow_sub_one_eq_one hm (by rwa [hq])
  have hσζ : σ ζ = ζ := by
    simpa [hσ] using (AlgEquiv.restrictNormalHom_apply
      (maximalUnramifiedExtension K (PadicAlgCl p)) σ ⟨ζ, hζ_mem⟩).symm
  simpa [AlgEquiv.smul_def] using hσζ

end LocalField

/-- For a finite extension `K / ℚ_[p]` inside `PadicAlgCl p`, there is a Frobenius element
`φ ∈ K.fixingSubgroup` for `p ^ f`, for some `f ≠ 0`, such that `K.fixingSubgroup` is contained
in the closure of `{φ ^ k * i | k : ℕ, i ∈ K.fixingSubgroup ∩ I}`. -/
theorem _root_.IntermediateField.exists_isFrob_and_fixingSubgroup_subset_closure
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    ∃ (f : ℕ) (φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      f ≠ 0 ∧ φ ∈ K.fixingSubgroup ∧
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ f) φ ∧
      (K.fixingSubgroup : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ⊆
        closure {g | ∃ (k : ℕ) (i : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
          i ∈ K.fixingSubgroup ∧
          i ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
            (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ∧
          g = φ ^ k * i} := by
  let _ := algebraicExtensionValuativeRel ℚ_[p] K
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := algebraicExtension_valuativeExtension ℚ_[p] K
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : IsGalois K (PadicAlgCl p) := ⟨⟩
  set Kur := maximalUnramifiedExtension K (PadicAlgCl p)
  set φK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
  set φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := φK.restrictScalars ℚ_[p]
  set π : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (Kur ≃ₐ[K] Kur) := AlgEquiv.restrictNormalHom Kur
  have hπφ : π φK = maximalUnramifiedFrobenius K (PadicAlgCl p) :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).restrict_liftNormal (PadicAlgCl p)
  refine ⟨inertiaDegree ℚ_[p] K, φ, (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne',
    K.restrictScalars_mem_fixingSubgroup φK,
    isFrob_liftNormal_maximalUnramifiedFrobenius.restrictScalars, fun g hg ↦ ?_⟩
  -- Pull density of `ℕ`-powers of Frobenius back along the open restriction `π`.
  have hclos_ur : π (K.fixingSubgroupEquiv ⟨g, hg⟩) ∈
      closure (Set.range (π φK ^ · : ℕ → Kur ≃ₐ[K] Kur)) := by
    rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe,
      hπφ, topologicalClosure_zpowers_maximalUnramifiedFrobenius]
    exact Subgroup.mem_top _
  have hclos_K : K.fixingSubgroupEquiv ⟨g, hg⟩ ∈
      closure (π ⁻¹' Set.range (π φK ^ · : ℕ → Kur ≃ₐ[K] Kur)) :=
    (TauCeti.isOpenMap_restrictNormalHom Kur).preimage_closure_subset_closure_preimage hclos_ur
  -- Push the closure inclusion forward along `restrictScalarsHom ℚ_[p]`.
  have hclos_img : g ∈ closure ((AlgEquiv.restrictScalarsHom ℚ_[p]) ''
      (π ⁻¹' Set.range (π φK ^ · : ℕ → Kur ≃ₐ[K] Kur))) :=
    image_closure_subset_closure_image
      (AlgEquiv.continuous_restrictScalarsHom ℚ_[p] K (PadicAlgCl p))
      ⟨K.fixingSubgroupEquiv ⟨g, hg⟩, hclos_K, K.restrictScalars_fixingSubgroupEquiv ⟨g, hg⟩⟩
  refine closure_mono ?_ hclos_img
  rintro _ ⟨x, ⟨k, hk⟩, rfl⟩
  refine ⟨k, ((φK ^ k)⁻¹ * x).restrictScalars ℚ_[p],
    K.restrictScalars_mem_fixingSubgroup _, ?_, ?_⟩
  · rw [ValuationSubring.mem_inertiaGroup_iff]
    refine ((ValuationSubring.mem_inertiaGroup_iff _ _).mp
      (mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one ?_)).restrictScalars
    simp [π, Kur, map_mul, map_inv, map_pow, ← hk]
  · calc (AlgEquiv.restrictScalarsHom ℚ_[p]) x
        = (AlgEquiv.restrictScalarsHom ℚ_[p]) (φK ^ k * ((φK ^ k)⁻¹ * x)) := by
            rw [mul_inv_cancel_left]
      _ = φ ^ k * ((φK ^ k)⁻¹ * x).restrictScalars ℚ_[p] := by
            rw [map_mul, map_pow, AlgEquiv.restrictScalarsHom_apply,
              AlgEquiv.restrictScalarsHom_apply]

end TauCeti.PadicAlgCl

namespace TauCeti.GaloisRep

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- `(s, m)` is a **Weil pair**: `s⁻¹` is a Frobenius element for `p ^ m` at the valuation ring of
`ℚ_pᵃˡᵍ`; `m = 0` means that `s` is in the inertia group. -/
def IsWeilPair (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (m : ℕ) : Prop :=
  (PadicAlgCl.integerValuationSubring p).IsFrob (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ m) s⁻¹

/-- A Weil pair is a geometric Frobenius for the indicated residue power. -/
theorem isWeilPair_iff {s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} {m : ℕ} :
    IsWeilPair p s m ↔ (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ m) s⁻¹ :=
  Iff.rfl

/-- Weil pairs of degree zero are inertia elements. -/
theorem isWeilPair_zero_iff {s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} :
    IsWeilPair p s 0 ↔ s ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  rw [isWeilPair_iff, pow_zero, ← ValuationSubring.mem_inertiaGroup_iff, Subgroup.inv_mem_iff]

/-- The degrees of Weil pairs add under multiplication. -/
theorem IsWeilPair.mul {s t : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} {m n : ℕ}
    (hs : IsWeilPair p s m) (ht : IsWeilPair p t n) : IsWeilPair p (s * t) (m + n) := by
  rw [isWeilPair_iff] at hs ht ⊢
  rw [mul_inv_rev, Nat.add_comm, pow_add]
  exact ValuationSubring.IsFrob.mul _ _ ht hs

/-- Taking a natural power multiplies the degree of the Weil pair. -/
theorem IsWeilPair.pow {s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} {m : ℕ}
    (h : IsWeilPair p s m) (n : ℕ) : IsWeilPair p (s ^ n) (n * m) := by
  rw [isWeilPair_iff] at h ⊢
  simpa only [Nat.mul_comm n m, pow_mul, inv_pow] using ValuationSubring.IsFrob.pow h n

variable (p) in
/-- There are Weil pairs of every degree: powers of the inverse of a lift of Frobenius. -/
theorem exists_isWeilPair (m : ℕ) : ∃ s, IsWeilPair p s m := by
  have hf : inertiaDegree ℚ_[p] ℚ_[p] = 1 :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le <| by
      simpa using (natCard_residueField_eq_pow_inertiaDegree p ℚ_[p]).symm.trans
        (_root_.Padic.natCard_residueField (p := p))
  have h := PadicAlgCl.isFrob_liftNormal_maximalUnramifiedFrobenius (p := p) (K := ℚ_[p])
  rw [hf, ← inv_inv (AlgEquiv.liftNormal _ _), ← isWeilPair_iff] at h
  exact ⟨_, by simpa using h.pow m⟩

end TauCeti.GaloisRep
