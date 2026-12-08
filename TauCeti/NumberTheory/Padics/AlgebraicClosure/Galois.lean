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
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity

/-!
# Frobenius elements and inertia density in `Gal(PadicAlgCl p / K)`

For a finite local-field extension `K / ℚ_[p]` embedded in `PadicAlgCl p` with residue degree
`f = inertiaDegree ℚ_[p] K`, lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` yields a
Frobenius element `g ∈ Gal(PadicAlgCl p / K)` for `p ^ f` on `𝒪[PadicAlgCl p]`
(`TauCeti.PadicAlgCl.isFrob_liftNormal_maximalUnramifiedFrobenius`,
`TauCeti.PadicAlgCl.exists_isFrob_inertiaDegree`).

We also record the shared root-of-unity criterion (`TauCeti.PadicAlgCl.isFrob_of_smul_rootOfUnity`),
inertia membership for automorphisms fixing `K^{ur}`
(`TauCeti.PadicAlgCl.mem_inertiaGroup_of_fixes_maximalUnramified`), coset approximation modulo an
open subgroup (`TauCeti.PadicAlgCl.exists_nat_pow_mul_mem_coset_of_isOpen`), and density of
`{φ ^ k * i | k : ℕ, i ∈ K.fixingSubgroup ∩ I}` in `K.fixingSubgroup`
(`TauCeti.PadicAlgCl.exists_isFrob_and_fixingSubgroup_subset_closure`).

## Provenance

`exists_isFrob_and_fixingSubgroup_subset_closure` and its supporting lemmas are adapted from
`New.Period.exists_isFrob_and_dense` in `src/Lib/PadicHodge/Characters.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open ValuativeRel

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

instance instIsAlgebraic {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] K (PadicAlgCl p)] : Algebra.IsAlgebraic K (PadicAlgCl p) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K

instance instNormal {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] K (PadicAlgCl p)] : Normal K (PadicAlgCl p) :=
  Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)

/-- Every element of a group acting isometrically on `PadicAlgCl p` lies in the decomposition
group of `𝒪[PadicAlgCl p]`. -/
theorem mem_decompositionGroup {Γ : Type*} [Group Γ] [MulSemiringAction Γ (PadicAlgCl p)]
    [IsIsometricSMul Γ (PadicAlgCl p)] (σ : Γ) :
    σ ∈ (PadicAlgCl.integerValuationSubring p).decompositionGroup Γ := by
  rw [ValuationSubring.mem_decompositionGroup_iff]
  ext x
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]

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

/-- The residue field of a finite local-field extension `K / ℚ_[p]` has cardinality
`p ^ inertiaDegree ℚ_[p] K`. -/
theorem natCard_residueField_eq_pow_inertiaDegree :
    Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
  rw [TauCeti.natCard_residueField ℚ_[p] K, Padic.natCard_residueField]

variable [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- Lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)` to `Gal(PadicAlgCl p / K)` yields a
Frobenius element for `p ^ inertiaDegree ℚ_[p] K` on `𝒪[PadicAlgCl p]`. -/
theorem isFrob_liftNormal_maximalUnramifiedFrobenius :
    (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ inertiaDegree ℚ_[p] K)
      ((maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)) := by
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := natCard_residueField_eq_pow_inertiaDegree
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
  ⟨_, isFrob_liftNormal_maximalUnramifiedFrobenius⟩

/-- An element of `Gal(PadicAlgCl p / K)` that fixes `maximalUnramifiedExtension K (PadicAlgCl p)`
pointwise lies in the inertia group of `𝒪[PadicAlgCl p]`. -/
theorem mem_inertiaGroup_of_fixes_maximalUnramified {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) σ = 1) :
    σ.restrictScalars ℚ_[p] ∈
      (PadicAlgCl.integerValuationSubring p).inertiaGroup
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  rw [ValuationSubring.mem_inertiaGroup_iff]
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := natCard_residueField_eq_pow_inertiaDegree
  refine isFrob_of_smul_rootOfUnity (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' one_ne_zero
    fun m ζ hm hζ ↦ ?_
  have hζ_mem : ζ ∈ maximalUnramifiedExtension K (PadicAlgCl p) := by
    refine mem_maximalUnramifiedExtension_of_pow_eq_one (K := K) (Ω := PadicAlgCl p)
      (n := Nat.card 𝓀[K] ^ m - 1) ?_ (by rw [hq]; exact hζ)
    have hprime_rc : Nat.Prime (ringChar 𝓀[K]) :=
      (CharP.char_is_prime_or_zero 𝓀[K] (ringChar 𝓀[K])).resolve_right
        (CharP.ringChar_ne_zero_of_finite 𝓀[K])
    have hrc_eq : ringChar 𝓀[K] = p := by
      have hdvd : ringChar 𝓀[K] ∣ p ^ inertiaDegree ℚ_[p] K := by
        let _ := Fintype.ofFinite 𝓀[K]
        rw [← hq, Nat.card_eq_fintype_card]
        obtain ⟨n, -, hcard⟩ := FiniteField.card 𝓀[K] (ringChar 𝓀[K])
        rw [hcard]
        exact dvd_pow_self _ n.ne_zero
      exact ((hp.out.dvd_iff_eq hprime_rc.ne_one).mp (hprime_rc.dvd_of_dvd_pow hdvd)).symm
    rw [hrc_eq, hq, ← pow_mul]
    have hp_dvd : p ∣ p ^ (inertiaDegree ℚ_[p] K * m) :=
      dvd_pow_self p (mul_ne_zero (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' hm)
    exact fun hdvd ↦ hp.out.not_dvd_one
      ((Nat.dvd_sub_iff_right (one_le_pow₀ hp.out.one_le) hp_dvd).mp hdvd)
  have hσζ : σ ζ = ζ := by
    simpa [hσ] using (AlgEquiv.restrictNormalHom_apply
      (maximalUnramifiedExtension K (PadicAlgCl p)) σ ⟨ζ, hζ_mem⟩).symm
  simpa [AlgEquiv.smul_def] using hσζ

end LocalField

/-- Given an element `φK` lifting `maximalUnramifiedFrobenius K (PadicAlgCl p)`, any `gK` in
`Gal(PadicAlgCl p / K)` and any open subgroup `H ≤ Gal(PadicAlgCl p / K)` can be matched
modulo `H` by `φK ^ k * iK` with `k : ℕ` and `iK` fixing `K^{ur}` pointwise. -/
theorem exists_nat_pow_mul_mem_coset_of_isOpen {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    {φK gK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hπφ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) φK =
      maximalUnramifiedFrobenius K (PadicAlgCl p))
    (H : Subgroup (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
    (hH_open : IsOpen (H : Set (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))) :
    ∃ (k : ℕ) (iK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p),
      AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) iK = 1 ∧
      gK⁻¹ * (φK ^ k * iK) ∈ H := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : IsGalois K (PadicAlgCl p) := ⟨⟩
  set Kur := maximalUnramifiedExtension K (PadicAlgCl p)
  let π : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (Kur ≃ₐ[K] Kur) := AlgEquiv.restrictNormalHom Kur
  have hπ_surj : Function.Surjective π :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := Kur) (PadicAlgCl p)
  have : H.FiniteIndex :=
    have := Subgroup.quotient_finite_of_isOpen H hH_open
    Subgroup.finiteIndex_of_finite_quotient
  set Uur : Subgroup (Kur ≃ₐ[K] Kur) := H.map π
  have : Uur.FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (H.index_map_dvd hπ_surj)⟩
  have hUur_open : IsOpen (Uur : Set (Kur ≃ₐ[K] Kur)) := Uur.isOpen_of_isClosed_of_finiteIndex
    (((H.isClosed_of_isOpen hH_open).isCompact.image
      (InfiniteGalois.restrictNormalHom_continuous Kur)).isClosed)
  have hmem_clos : π gK ∈ closure (Set.range (π φK ^ · : ℕ → Kur ≃ₐ[K] Kur)) := by
    rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe,
      hπφ, topologicalClosure_zpowers_maximalUnramifiedFrobenius]
    exact Subgroup.mem_top _
  obtain ⟨_, ⟨u, hu, rfl⟩, ⟨k, hk⟩⟩ := (mem_closure_iff.mp hmem_clos) _
    ((Homeomorph.mulLeft (π gK)).isOpenMap _ hUur_open) ⟨1, Uur.one_mem, mul_one _⟩
  rcases hu with ⟨h, hh, rfl⟩
  have hπgK : AlgEquiv.restrictNormalHom Kur gK =
      AlgEquiv.restrictNormalHom Kur (φK ^ k) * (AlgEquiv.restrictNormalHom Kur h)⁻¹ := by
    simpa [π, map_pow, eq_mul_inv_iff_mul_eq] using hk.symm
  refine ⟨k, (φK ^ k)⁻¹ * gK * h, ?_, by simpa [mul_assoc] using hh⟩
  simp [Kur, map_mul, map_inv, hπgK, mul_assoc]

/-- For a finite extension `K / ℚ_[p]` inside `PadicAlgCl p`, there is a Frobenius element
`φ ∈ K.fixingSubgroup` for `p ^ inertiaDegree ℚ_[p] K` such that `K.fixingSubgroup` is contained
in the closure of `{φ ^ k * i | k : ℕ, i ∈ K.fixingSubgroup ∩ I}`. -/
theorem exists_isFrob_and_fixingSubgroup_subset_closure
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
  set φK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
  set φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := φK.restrictScalars ℚ_[p]
  have hπφ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) φK =
      maximalUnramifiedFrobenius K (PadicAlgCl p) :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).restrict_liftNormal (PadicAlgCl p)
  refine ⟨inertiaDegree ℚ_[p] K, φ, (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne',
    fun x ↦ φK.commutes x, isFrob_liftNormal_maximalUnramifiedFrobenius.restrictScalars,
    fun g hg ↦ ?_⟩
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨L, hLfin, hLt⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp
    (by simpa [mul_one] using (continuous_const_mul g).continuousAt.preimage_mem_nhds ht)
  have : FiniteDimensional ℚ_[p] L := hLfin
  obtain ⟨MK, hLMK, hMKfin, hMKnorm⟩ := IntermediateField.exists_le_finiteDimensional_normal K L
  have : FiniteDimensional K MK := hMKfin
  have : Normal K MK := hMKnorm
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : IsGalois K (PadicAlgCl p) := ⟨⟩
  have : IsGalois K MK := ⟨⟩
  let gK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p := (IntermediateField.fixingSubgroupEquiv K) ⟨g, hg⟩
  obtain ⟨k, iK, hiK_ker, hmemH⟩ := exists_nat_pow_mul_mem_coset_of_isOpen
    hπφ MK.fixingSubgroup (IntermediateField.fixingSubgroup_isOpen MK)
  refine ⟨φ ^ k * iK.restrictScalars ℚ_[p], ?_, ⟨k, iK.restrictScalars ℚ_[p], fun x ↦ iK.commutes x,
    mem_inertiaGroup_of_fixes_maximalUnramified hiK_ker, rfl⟩⟩
  have hprod_eq :
      φ ^ k * iK.restrictScalars ℚ_[p] = g * (gK⁻¹ * (φK ^ k * iK)).restrictScalars ℚ_[p] := by
    have hgK : gK.restrictScalars ℚ_[p] = g := by
      have h1 : ((IntermediateField.fixingSubgroupEquiv K).symm gK).val = g :=
        congrArg Subtype.val ((IntermediateField.fixingSubgroupEquiv K).symm_apply_apply _)
      exact (AlgEquiv.ext fun x ↦
        congrFun (IntermediateField.coe_fixingSubgroupEquiv_symm_apply K gK) x).symm.trans h1
    calc φ ^ k * iK.restrictScalars ℚ_[p]
        = (AlgEquiv.restrictScalarsHom ℚ_[p]) (φK ^ k * iK) := by simp [φ, map_mul, map_pow]
      _ = (AlgEquiv.restrictScalarsHom ℚ_[p]) (gK * (gK⁻¹ * (φK ^ k * iK))) := by
            rw [mul_inv_cancel_left]
      _ = g * (gK⁻¹ * (φK ^ k * iK)).restrictScalars ℚ_[p] := by
            rw [map_mul, AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalarsHom_apply, hgK]
  rw [hprod_eq]
  exact hLt (fun x ↦ hmemH ⟨x.val, hLMK x.prop⟩)

end TauCeti.PadicAlgCl
