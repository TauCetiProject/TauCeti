/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Frobenius elements and inertia density in `Gal(PadicAlgCl p / K)`

For a finite local-field extension `K / ℚ_[p]` embedded in `PadicAlgCl p` with residue degree
`f = inertiaDegree ℚ_[p] K`, lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` yields a
Frobenius element `g ∈ Gal(PadicAlgCl p / K)` for `p ^ f` on `𝒪[PadicAlgCl p]`
(`TauCeti.PadicAlgCl.isFrob_liftNormal_maximalUnramifiedFrobenius`,
`TauCeti.PadicAlgCl.exists_isFrob_inertiaDegree`).

We also record the shared root-of-unity criterion (`TauCeti.PadicAlgCl.isFrob_of_smul_rootOfUnity`),
inertia membership for automorphisms fixing `K^{ur}`
(`TauCeti.PadicAlgCl.mem_inertiaGroup_of_fixes_maximalUnramified`), and density of
`{φ ^ k * i | k : ℕ, i ∈ K.fixingSubgroup ∩ I}` in `K.fixingSubgroup`
(`TauCeti.PadicAlgCl.exists_isFrob_and_dense_fixingSubgroup`).

## Provenance

`exists_isFrob_and_dense_fixingSubgroup` and its supporting lemmas are adapted from
`New.Period.exists_isFrob_and_dense` in `src/Lib/PadicHodge/Characters.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open ValuativeRel

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- An isometric ring automorphism `σ ∈ Γ` of `PadicAlgCl p` that acts as `ζ ↦ ζ ^ q` on every
root of unity `ζ` of order dividing `(p ^ f) ^ m - 1` (for some `f ≠ 0`) is a Frobenius element
for `q` on `𝒪[PadicAlgCl p]`. Taking `q = 1` gives inertia. -/
theorem isFrob_of_smul_rootOfUnity {Γ : Type*} [Group Γ] [MulSemiringAction Γ (PadicAlgCl p)]
    [IsIsometricSMul Γ (PadicAlgCl p)] {f q : ℕ} (hf : f ≠ 0) (hq : q ≠ 0) {σ : Γ}
    (hζ : ∀ (m : ℕ) (ζ : PadicAlgCl p), m ≠ 0 → ζ ^ ((p ^ f) ^ m - 1) = 1 →
      σ • ζ = ζ ^ q) :
    (PadicAlgCl.integerValuationSubring p).IsFrob Γ q σ := by
  refine ValuationSubring.IsFrob.intro
    (A := PadicAlgCl.integerValuationSubring p) (Γ := Γ) (by
      rw [ValuationSubring.mem_decompositionGroup_iff]
      ext x; simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]) fun x hx ↦ ?_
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

/-- Restricting scalars from `Gal(PadicAlgCl p / K)` to `Gal(PadicAlgCl p / ℚ_[p])` preserves
the Frobenius property on `𝒪[PadicAlgCl p]`. -/
theorem isFrob_restrictScalars {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {q : ℕ} {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) q σ) :
    (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) q (σ.restrictScalars ℚ_[p]) := by
  refine ValuationSubring.IsFrob.intro
    (A := PadicAlgCl.integerValuationSubring p) (Γ := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (by
      rw [ValuationSubring.mem_decompositionGroup_iff]
      ext x; simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul])
    fun x hx ↦ ValuationSubring.IsFrob.sub_pow_mem_nonunits _ _ hσ hx

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- Lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` to `Gal(PadicAlgCl p / K)` yields a
Frobenius element for `p ^ inertiaDegree ℚ_[p] K` on `𝒪[PadicAlgCl p]`. -/
theorem isFrob_liftNormal_maximalUnramifiedFrobenius :
    have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
    have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
    (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ inertiaDegree ℚ_[p] K)
      ((maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)) := by
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
    rw [TauCeti.natCard_residueField ℚ_[p] K, Padic.natCard_residueField]
  refine isFrob_of_smul_rootOfUnity (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
    (pow_ne_zero _ hp.out.ne_zero) fun m ζ hm hζ ↦ ?_
  rw [← hq]
  exact liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one hm (by rwa [hq])

/-- **Frobenius element for `p ^ f` in `G_K`.** There exists `g ∈ Gal(PadicAlgCl p / K)` that
is a Frobenius element for `p ^ inertiaDegree ℚ_[p] K` on `𝒪[PadicAlgCl p]`. -/
theorem exists_isFrob_inertiaDegree :
    ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ inertiaDegree ℚ_[p] K) g :=
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  ⟨_, isFrob_liftNormal_maximalUnramifiedFrobenius⟩

/-- An element of `Gal(PadicAlgCl p / K)` that fixes `maximalUnramifiedExtension K (PadicAlgCl p)`
pointwise lies in the inertia group of `𝒪[PadicAlgCl p]`. -/
theorem mem_inertiaGroup_of_fixes_maximalUnramified {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) σ = 1) :
    σ.restrictScalars ℚ_[p] ∈
      (PadicAlgCl.integerValuationSubring p).inertiaGroup
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  rw [ValuationSubring.mem_inertiaGroup_iff]
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
    rw [TauCeti.natCard_residueField ℚ_[p] K, Padic.natCard_residueField]
  refine isFrob_of_smul_rootOfUnity (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' one_ne_zero
    fun m ζ hm hζ ↦ ?_
  have hζ_mem : ζ ∈ maximalUnramifiedExtension K (PadicAlgCl p) := by
    refine mem_maximalUnramifiedExtension_of_pow_eq_one (K := K) (Ω := PadicAlgCl p)
      (n := Nat.card 𝓀[K] ^ m - 1) ?_ (by rw [hq]; exact hζ)
    have hcard_pos : 1 ≤ Nat.card 𝓀[K] ^ m :=
      one_le_pow₀ (by rw [hq]; exact one_le_pow₀ hp.out.one_le)
    have hprime_rc : Nat.Prime (ringChar 𝓀[K]) :=
      (CharP.char_is_prime_or_zero 𝓀[K] (ringChar 𝓀[K])).resolve_right
        (CharP.ringChar_ne_zero_of_finite 𝓀[K])
    have hrc_dvd : ringChar 𝓀[K] ∣ Nat.card 𝓀[K] ^ m := by
      let _ := Fintype.ofFinite 𝓀[K]
      obtain ⟨n, -, hcard⟩ := FiniteField.card 𝓀[K] (ringChar 𝓀[K])
      rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
      exact dvd_pow_self _ (mul_ne_zero n.ne_zero hm)
    exact fun hdvd ↦ hprime_rc.not_dvd_one ((Nat.dvd_sub_iff_right hcard_pos hrc_dvd).mp hdvd)
  have hσζ : σ ζ = ζ := by
    simpa [hσ] using (AlgEquiv.restrictNormalHom_apply
      (maximalUnramifiedExtension K (PadicAlgCl p)) σ ⟨ζ, hζ_mem⟩).symm
  simpa [AlgEquiv.smul_def] using hσζ

end LocalField

/-- Given an element `φK` lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)`, any `gK` in
`Gal(PadicAlgCl p / K)` and any open normal subgroup `H ≤ Gal(PadicAlgCl p / K)` can be matched
modulo `H` by `φK ^ k * iK` with `k : ℕ` and `iK` fixing `K^{ur}` pointwise. -/
theorem exists_nat_pow_mul_fixes_maximalUnramified_of_isOpen {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    {φK gK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hπφ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) φK =
      maximalUnramifiedFrobenius K (PadicAlgCl p))
    (H : Subgroup (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) [H.Normal]
    (hH_open : IsOpen (H : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) :
    ∃ (k : ℕ) (iK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p),
      AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) iK = 1 ∧
      gK⁻¹ * (φK ^ k * iK) ∈ H := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  have : IsGalois K (PadicAlgCl p) := ⟨⟩
  set Kur := maximalUnramifiedExtension K (PadicAlgCl p)
  let π : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (Kur ≃ₐ[K] Kur) := AlgEquiv.restrictNormalHom Kur
  have hπ_surj : Function.Surjective π :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := Kur) (PadicAlgCl p)
  have : H.FiniteIndex :=
    have := Subgroup.quotient_finite_of_isOpen H hH_open
    Subgroup.finiteIndex_of_finite_quotient
  set Uur : Subgroup (Kur ≃ₐ[K] Kur) := H.map π
  have : Uur.Normal := ‹H.Normal›.map π hπ_surj
  have : Uur.FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (H.index_map_dvd hπ_surj)⟩
  have hUur_open : IsOpen (Uur : Set (Kur ≃ₐ[K] Kur)) := Uur.isOpen_of_isClosed_of_finiteIndex
    (((H.isClosed_of_isOpen hH_open).isCompact.image
      (InfiniteGalois.restrictNormalHom_continuous Kur)).isClosed)
  have hmem_clos : π gK ∈ closure (Subgroup.zpowers (π φK) : Set (Kur ≃ₐ[K] Kur)) := by
    have hdense : (Subgroup.zpowers (π φK)).topologicalClosure = ⊤ := by
      rw [hπφ]; exact topologicalClosure_zpowers_maximalUnramifiedFrobenius
    exact (by rw [hdense]; trivial : π gK ∈ (Subgroup.zpowers (π φK)).topologicalClosure)
  obtain ⟨k, h, hh, hπh⟩ :=
    Subgroup.exists_nat_pow_inv_mul_mem_of_mem_closure_zpowers hUur_open hmem_clos
  refine ⟨k, (φK ^ k)⁻¹ * gK * h⁻¹,
    (by rw [map_mul, map_mul, map_inv, map_inv, map_pow, hπh, mul_inv_cancel] :
      π ((φK ^ k)⁻¹ * gK * h⁻¹) = 1), by simpa [mul_assoc] using H.inv_mem hh⟩

/-- For a finite extension `K / ℚ_[p]` inside `PadicAlgCl p`, there is a Frobenius element
`φ ∈ K.fixingSubgroup` for `p ^ inertiaDegree ℚ_[p] K` such that
`{φ ^ k * i | k : ℕ, i ∈ K.fixingSubgroup ∩ inertia}` is dense in `K.fixingSubgroup`. -/
theorem exists_isFrob_and_dense_fixingSubgroup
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
  have : Algebra.IsAlgebraic K (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  set φK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
  set φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := φK.restrictScalars ℚ_[p]
  have hπφ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) φK =
      maximalUnramifiedFrobenius K (PadicAlgCl p) :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).restrict_liftNormal (PadicAlgCl p)
  refine ⟨inertiaDegree ℚ_[p] K, φ, (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne',
    fun x ↦ φK.commutes x, isFrob_restrictScalars isFrob_liftNormal_maximalUnramifiedFrobenius,
    fun g hg ↦ ?_⟩
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨L, hLfin, hLt⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp
    (by simpa [mul_one] using (continuous_const_mul g).continuousAt.preimage_mem_nhds ht)
  have : FiniteDimensional ℚ_[p] L := hLfin
  obtain ⟨MK, hMKfin, hMKnorm, hLMK⟩ := IntermediateField.exists_finiteDimensional_normal_le K L
  have : FiniteDimensional K MK := hMKfin
  have : Normal K MK := hMKnorm
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : IsGalois K (PadicAlgCl p) := ⟨⟩
  have : IsGalois K MK := ⟨⟩
  let e := (IntermediateField.fixingSubgroupEquiv K).symm
  let gK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p := (IntermediateField.fixingSubgroupEquiv K) ⟨g, hg⟩
  obtain ⟨k, iK, hiK_ker, hmemH⟩ := exists_nat_pow_mul_fixes_maximalUnramified_of_isOpen
    hπφ MK.fixingSubgroup (IntermediateField.fixingSubgroup_isOpen MK)
  refine ⟨φ ^ k * iK.restrictScalars ℚ_[p], ?_, ⟨k, iK.restrictScalars ℚ_[p], fun x ↦ iK.commutes x,
    mem_inertiaGroup_of_fixes_maximalUnramified hiK_ker, rfl⟩⟩
  have hprod_eq :
      φ ^ k * iK.restrictScalars ℚ_[p] = g * (gK⁻¹ * (φK ^ k * iK)).restrictScalars ℚ_[p] := by
    have hcoe : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
        (e σ).val = σ.restrictScalars ℚ_[p] := fun σ ↦
      AlgEquiv.ext fun x ↦ congrFun (IntermediateField.coe_fixingSubgroupEquiv_symm_apply K σ) x
    have hgK : (e gK).val = g := congrArg Subtype.val ((K.fixingSubgroupEquiv).symm_apply_apply _)
    have he : (e (φK ^ k * iK)).val = (e (gK * (gK⁻¹ * (φK ^ k * iK)))).val := by
      rw [mul_inv_cancel_left]
    rw [map_mul, map_pow, Subgroup.coe_mul, SubmonoidClass.coe_pow, hcoe, hcoe,
      map_mul, Subgroup.coe_mul, hgK, hcoe] at he
    exact he
  rw [hprod_eq]
  exact hLt (fun x ↦ hmemH ⟨x.val, hLMK x⟩)

end TauCeti.PadicAlgCl
