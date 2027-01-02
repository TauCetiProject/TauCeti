/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
import TauCeti.Dynamics.Ergodic.Action.SingleOrbit
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Support

/-!
# Haar measure on a product `G = P K` with `K` compact

Let `G` be a Hausdorff, second countable topological group, `P` a locally compact subgroup
(automatically closed in `G`), and `K` a compact subgroup with `G = P K`. Then `G` is locally
compact. This file proves the product decomposition of Haar measure on `G`: every left Haar measure
`μG` on `G` is a positive multiple of the pushforward of `μP × μK` along multiplication
`(p, k) ↦ p * k`. Neither `G` nor `P` need be unimodular, because the modular character of `G` is
trivial on the compact subgroup `K`.

## Main results

* `Subgroup.exists_haar_eq_smul_map_prod`: `μG = c • (μP.prod μK).map (fun x ↦ (x.1 : G) * x.2)`
  for a positive `c : ℝ≥0`.
* `Subgroup.isHaarMeasure_map_prod`: this pushforward is a left Haar measure on `G`.
* `Subgroup.exists_integral_eq_smul_integral_integral_mul`: there is `c : ℝ` with `0 < c` such that
  `∫ x, f x ∂μG = c • ∫ k : ↥K, ∫ p : ↥P, f ((p : G) * k) ∂μP ∂μK` for every `μG`-integrable
  `f : G → E` into a real normed space `E`.
* `Subgroup.integral_mul_right_eq_modularCharacter_smul`: every continuous `φ : G → E` satisfying
  `φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x` satisfies
  `∫ k : ↥K, φ ((k : G) * g) ∂μK = (modularCharacter g : ℝ) • ∫ k : ↥K, φ k ∂μK` for every `g : G`.
* `Subgroup.integral_mul_right_eq_of_modularCharacter_smul`: when `G` is unimodular,
  `∫ k : ↥K, φ ((k : G) * g) ∂μK = ∫ k : ↥K, φ k ∂μK`.
* `Subgroup.exists_continuous_modularCharacter_smul_eq`: every continuous function on `K` invariant
  under `P ∩ K` extends to a continuous `δ_P`-equivariant function on `G`.
* `Subgroup.integral_modularCharacter_smul_eq_modularCharacter_smul`: in terms of functions on
  `(P ∩ K) \ K`, the measure of `K` is quasi-invariant under `G`:
  `∫_K δ_P(p(k)) F(κ(k)) dk = δ_G(g) ∫_K F(k) dk` for `k * g = p(k) κ(k)`.
* `Subgroup.exists_integral_eq_smul_integral_of_modularCharacter_smul`: for two compact subgroups
  `K` and `K'` with `G = P K = P K'`, the integrals `∫_K φ dμK` and `∫_{K'} φ dμK'` are
  proportional on all continuous `δ_P`-equivariant functions `φ : G → E`.

## Provenance

Adapted from `https://github.com/SamPease/GSpinGGP` at commit
`3884ddffda17bf87d3708fc891e2c5d16799639c` (Apache 2.0, Copyright 2026 Samantha Pease):
`GSpinGGP/Foundations/OpenProductHaar.lean` (`exists_setLIntegral_mul_eq`) and
`GSpinGGP/HarmonicAnalysis/HarishChandraXi.lean` (`integral_mul_right_eq_of_equivariant`,
`exists_integral_K_eq_mul`).
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Subgroup

section HaarProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Haar measure on `G = P K`**, for a locally compact subgroup `P` and a compact subgroup `K`:
every left Haar measure on `G` is a positive multiple of the pushforward of `μP × μK` under
`(p, k) ↦ p * k`. Neither `G` nor `P` need be unimodular. -/
theorem exists_haar_eq_smul_map_prod (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G) [μG.IsHaarMeasure]
    (μP : Measure ↥P) [μP.IsHaarMeasure] (μK : Measure ↥K) [μK.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μG = c • (μP.prod μK).map fun x ↦ (x.1 : G) * x.2 := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have : LocallyCompactSpace G := hP.locallyCompactSpace_of_mul_eq_univ hK hPK
  have := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μK
  have hπ : IsProperMap fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := hP.isProperMap_mul_of_isCompact hK
  have hπm := hπ.continuous.measurable
  set μ := (μP.prod μK).map fun x : ↥P × ↥K ↦ (x.1 : G) * x.2
  -- `P × K` acts on `G` by `(p, k) • g = p * g * k⁻¹`, transitively because `G = P K`.
  let _ := MulAction.prodOfSMulCommClass G Gᵐᵒᵖ G
  let _ : MulAction (↥P × ↥K) G :=
    MulAction.compHom G (P.subtype.prodMap ((MulEquiv.inv' G).toMonoidHom.comp K.subtype))
  have hsmul (x : ↥P × ↥K) (g : G) : x • g = x.1 * g * (x.2 : G)⁻¹ := (mul_assoc _ _ _).symm
  have : ContinuousSMul (↥P × ↥K) G := ⟨by simp only [hsmul]; fun_prop⟩
  have horbit : MulAction.orbit (↥P × ↥K) (1 : G) = univ := eq_univ_of_forall fun g ↦ by
    obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩⁻¹), by simp [hsmul]⟩
  -- `μG` is invariant because the modular character of `G` is trivial on `K`.
  have : SMulInvariantMeasure (↥P × ↥K) G μG := ⟨fun x s hs ↦ by
    have hk : MeasurePreserving (· * (x.2 : G)⁻¹) μG μG := ⟨measurable_mul_const _, by
      rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular,
        TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hK (K.inv_mem x.2.property), one_smul]⟩
    exact ((measurePreserving_mul_left μG (x.1 : G)).comp hk).measure_preimage hs.nullMeasurableSet⟩
  -- The product measure is invariant under `(p, k) ↦ (q * p, k * l⁻¹)`.
  have : SMulInvariantMeasure (↥P × ↥K) G μ := ⟨fun x s hs ↦ by
    have hx := (measurePreserving_mul_left μP x.1).prod (measurePreserving_mul_right μK x.2⁻¹)
    exact ((hπm.measurePreserving (μP.prod μK)).of_semiconj hx
      (fun y ↦ by simp [hsmul, mul_assoc]) (measurable_const_smul x)).measure_preimage
        hs.nullMeasurableSet⟩
  have : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_map_of_isProperMap _ hπ
  have : NeZero μ := ⟨(map_ne_zero_iff hπm.aemeasurable).mpr (NeZero.ne _)⟩
  obtain ⟨c, hc⟩ := MulAction.smulInvariantMeasure_eq_smul_of_measure_compl_orbit_eq_zero
    (G := ↥P × ↥K) (μ := μG) (ν := μ) (y := 1) (by simp [horbit]) (by simp [horbit])
  exact ⟨c, pos_iff_ne_zero.mpr fun h0 ↦ NeZero.ne μG (by rw [hc, h0, zero_smul]), hc⟩

/-- For a locally compact subgroup `P` and a compact subgroup `K` with `G = P K`, the pushforward of
`μP × μK` under `(p, k) ↦ p * k` is a left Haar measure on `G`. -/
theorem isHaarMeasure_map_prod (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) (μP : Measure ↥P) [μP.IsHaarMeasure]
    (μK : Measure ↥K) [μK.IsHaarMeasure] :
    ((μP.prod μK).map fun x ↦ (x.1 : G) * x.2).IsHaarMeasure := by
  have : LocallyCompactSpace G :=
    P.isClosed_of_weaklyLocallyCompactSpace.locallyCompactSpace_of_mul_eq_univ
      (isCompact_iff_compactSpace.mpr inferInstance) hPK
  obtain ⟨c, hc, hmap⟩ := P.exists_haar_eq_smul_map_prod K hPK haar μP μK
  rw [← inv_smul_eq_iff₀ hc.ne'] at hmap
  rw [← hmap]
  exact .nnreal_smul _ (inv_ne_zero hc.ne')

/-- **The integration formula for `G = P K`**: for a locally compact subgroup `P` and a compact
subgroup `K` with `G = P K`, there is `c > 0` such that
`∫_G f(x) dμG = c • ∫_K ∫_P f(p k) dμP dμK` for every `μG`-integrable `f : G → E`. -/
theorem exists_integral_eq_smul_integral_integral_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G) [μG.IsHaarMeasure]
    (μP : Measure ↥P) [μP.IsHaarMeasure] (μK : Measure ↥K) [μK.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : G → E, Integrable f μG →
      ∫ x, f x ∂μG = c • ∫ k : ↥K, ∫ p : ↥P, f ((p : G) * k) ∂μP ∂μK := by
  obtain ⟨c, hc, hmap⟩ := P.exists_haar_eq_smul_map_prod K hPK μG μP μK
  have hπ : Continuous fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := by fun_prop
  refine ⟨c, NNReal.coe_pos.mpr hc, fun f hf ↦ ?_⟩
  have hmap_int : Integrable f ((μP.prod μK).map fun x : ↥P × ↥K ↦ (x.1 : G) * x.2) := by
    rw [hmap] at hf
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp hf
  have hprod : Integrable (fun x : ↥P × ↥K ↦ f ((x.1 : G) * x.2)) (μP.prod μK) :=
    (integrable_map_measure hmap_int.aestronglyMeasurable hπ.aemeasurable).mp hmap_int
  rw [hmap, integral_smul_nnreal_measure, NNReal.smul_def,
    integral_map hπ.aemeasurable hmap_int.aestronglyMeasurable,
    integral_prod_symm (fun x : ↥P × ↥K ↦ f ((x.1 : G) * x.2)) hprod]

/-! ### Integrals of `δ_P`-equivariant functions on `K` -/

omit [T2Space G] [SecondCountableTopology G] in
private theorem integral_mul_equivariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P K : Subgroup G) [LocallyCompactSpace ↥P]
    (hPK : (P : Set G) * (K : Set G) = univ) {F : G → ℝ} (hF : ∀ x, ∀ k ∈ K, F (x * k) = F x)
    {φ : G → E} (hφP : ∀ (p : ↥P) (x : G), φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x)
    (x : G) :
    ∫ p : ↥P, F ((p : G) * x) • φ ((p : G) * x) ∂(haar : Measure ↥P) =
      (∫ p : ↥P, F p * (modularCharacter p : ℝ) ∂(haar : Measure ↥P)) • φ x := by
  obtain ⟨q, hq, k₀, hk₀, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  have h1 : ∀ p : ↥P, F ((p : G) * (q * k₀)) • φ ((p : G) * (q * k₀)) =
      (F ((p * ⟨q, hq⟩ : ↥P) : G) * (modularCharacter (p * ⟨q, hq⟩) : ℝ)) • φ k₀ := fun p ↦ by
    rw [← mul_assoc, hF _ _ hk₀, ← Subgroup.coe_mul (x := p) (y := ⟨q, hq⟩),
      hφP (p * ⟨q, hq⟩) k₀, mul_smul]
  simp_rw [h1]
  rw [integral_smul_const,
    TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular
      (μ := (haar : Measure ↥P)) (fun p : ↥P ↦ F p * (modularCharacter p : ℝ)) ⟨q, hq⟩,
    hφP ⟨q, hq⟩ k₀, smul_assoc, smul_comm]

omit [T2Space G] [SecondCountableTopology G] in
private theorem exists_integral_mul_eq_of_equivariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (P K : Subgroup G) (hP : IsClosed (P : Set G))
    [LocallyCompactSpace ↥P] [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ)
    {φ : G → E} (hφ : Continuous φ)
    (hφP : ∀ (p : ↥P) (x : G), φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x) :
    ∃ β : G → E, Continuous β ∧ HasCompactSupport β ∧
      ∀ x : G, ∫ p : ↥P, β ((p : G) * x) ∂(haar : Measure ↥P) = φ x := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have : LocallyCompactSpace G := hP.locallyCompactSpace_of_mul_eq_univ hK hPK
  have hmk := QuotientGroup.isProperMap_mk_of_isCompact hK
  obtain ⟨f, hfs, hf0, hf1⟩ := exists_continuous_nonneg_pos ((1 : G) : G ⧸ K)
  set F : G → ℝ := fun g ↦ f (g : G ⧸ K)
  have hFc : Continuous F := f.continuous.comp hmk.continuous
  have hFs : HasCompactSupport F := HasCompactSupport.comp_isProperMap hfs hmk
  have hm : 0 < ∫ p : ↥P, F p * (modularCharacter p : ℝ) ∂(haar : Measure ↥P) :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1)
      ((hFc.comp continuous_subtypeVal).mul
        (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter))
      (hFs.comp_isClosedEmbedding hP.isClosedEmbedding_subtypeVal).mul_right
      (fun p ↦ mul_nonneg (hf0 _) (NNReal.coe_nonneg _))
      (mul_ne_zero hf1 (by exact_mod_cast (modularCharacterFun_pos (1 : ↥P)).ne'))
  set m := ∫ p : ↥P, F p * (modularCharacter p : ℝ) ∂(haar : Measure ↥P)
  refine ⟨fun x ↦ m⁻¹ • (F x • φ x), continuous_const.smul (hFc.smul hφ),
    (hFs.smul_right).smul_left, fun x ↦ ?_⟩
  rw [integral_smul, integral_mul_equivariant P K hPK
    (fun x k hk ↦ congrArg f (QuotientGroup.mk_mul_of_mem x hk)) hφP,
    inv_smul_smul₀ hm.ne']

/-- **Right-translation formula on `K` for `δ_P`-equivariant functions**: when `G = P K` with `P`
locally compact and `K` compact, every continuous `φ : G → E` satisfying
`φ (p * x) = δ_P(p) • φ x` has `∫_K φ (k * g) dμK = δ_G(g) • ∫_K φ k dμK` for every Haar measure
`μK` on `K` and every `g : G`. -/
theorem integral_mul_right_eq_modularCharacter_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace G] (P K : Subgroup G) [LocallyCompactSpace ↥P]
    [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ) (μK : Measure ↥K) [μK.IsHaarMeasure]
    {φ : G → E} (hφ : Continuous φ)
    (hφP : ∀ (p : ↥P) (x : G), φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x) (g : G) :
    ∫ k : ↥K, φ ((k : G) * g) ∂μK = (modularCharacter g : ℝ) • ∫ k : ↥K, φ k ∂μK := by
  by_cases hE : CompleteSpace E
  · have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
    obtain ⟨β, hβc, hβs, hβ⟩ := exists_integral_mul_eq_of_equivariant P K hP hPK hφ hφP
    obtain ⟨c, hc, hform⟩ :=
      P.exists_integral_eq_smul_integral_integral_mul (E := E) K hPK haar haar μK
    have h1 := hform (fun x ↦ β (x * g))
      ((hβc.comp (continuous_mul_const g)).integrable_of_hasCompactSupport
        (hβs.comp_homeomorph (Homeomorph.mulRight g)))
    have h2 := hform β (hβc.integrable_of_hasCompactSupport hβs)
    simp only [mul_assoc _ _ g, hβ] at h1
    simp only [hβ] at h2
    have htr := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := (haar : Measure G))
      hβc hβs g
    rw [h1, h2, smul_comm] at htr
    exact smul_right_injective E hc.ne' htr
  · rw [integral_of_not_completeSpace hE, integral_of_not_completeSpace hE, smul_zero]

/-- **Right-translation invariance on `K` for `δ_P`-equivariant functions**: when `G` is unimodular
and `G = P K` with `P` locally compact and `K` compact, every continuous `φ : G → E` satisfying
`φ (p * x) = δ_P(p) • φ x` has `∫_K φ (k * g) dμK = ∫_K φ k dμK` for every Haar measure `μK` on
`K` and every `g : G`. -/
theorem integral_mul_right_eq_of_modularCharacter_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace G] (P K : Subgroup G) [LocallyCompactSpace ↥P]
    [CompactSpace ↥K] (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (μK : Measure ↥K) [μK.IsHaarMeasure]
    {φ : G → E} (hφ : Continuous φ)
    (hφP : ∀ (p : ↥P) (x : G), φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x) (g : G) :
    ∫ k : ↥K, φ ((k : G) * g) ∂μK = ∫ k : ↥K, φ k ∂μK := by
  rw [P.integral_mul_right_eq_modularCharacter_smul K hPK μK hφ hφP g, hG, one_apply,
    NNReal.coe_one, one_smul]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Let `G = P K` with `P` locally compact and `K` compact. Every continuous function on `K` which
is invariant under left translation by `P ∩ K` extends to a continuous `δ_P`-equivariant function
on `G`. The extension is unique, as its value at `p * k` is determined. -/
theorem exists_continuous_modularCharacter_smul_eq {E : Type*} [TopologicalSpace E] [MulAction ℝ E]
    [ContinuousSMul ℝ E] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) {F : ↥K → E} (hF : Continuous F)
    (hFP : ∀ q : ↥K, (q : G) ∈ P → ∀ k, F (q * k) = F k) :
    ∃ φ : G → E, Continuous φ ∧
      (∀ (p : ↥P) (x : G), φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x) ∧
      ∀ k : ↥K, φ k = F k := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hKP : IsCompact (K.subgroupOf P : Set ↥P) :=
    hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  let π : C(↥P × ↥K, G) := ⟨fun x ↦ (x.1 : G) * x.2, by fun_prop⟩
  have hπ_apply (x : ↥P × ↥K) : π x = x.1 * x.2 := rfl
  have hπ : IsProperMap π := hP.isProperMap_mul_of_isCompact hK
  have hsurj : Function.Surjective π := fun g ↦ by
    obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), rfl⟩
  have hquot : IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ.continuous hsurj
  have := TauCeti.continuous_modularCharacter (G := ↥P)
  let Ψ : C(↥P × ↥K, E) := ⟨fun x ↦ (modularCharacter x.1 : ℝ) • F x.2, by fun_prop⟩
  have hΨ_apply (x : ↥P × ↥K) : Ψ x = (modularCharacter x.1 : ℝ) • F x.2 := rfl
  -- `p * k = p' * k'` implies `k' = q * k` and `p = p' * q` with `q ∈ P ∩ K`, and `δ_P(q) = 1`.
  have hfac : Function.FactorsThrough Ψ π := fun ⟨p, k⟩ ⟨p', k'⟩ hxy ↦ by
    rw [hπ_apply, hπ_apply] at hxy
    have hq : ((p'⁻¹ * p : ↥P) : G) = (k' * k⁻¹ : ↥K) := by
      push_cast
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hxy, mul_inv_cancel_right]
    have hk : F k' = F k := by
      simpa using hFP (k' * k⁻¹) (hq ▸ (p'⁻¹ * p).property) k
    have hp : modularCharacter (p'⁻¹ * p) = 1 :=
      TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hKP
        (mem_subgroupOf.mpr (hq ▸ (k' * k⁻¹).property))
    have hpp : modularCharacter p = modularCharacter p' := by
      rw [← mul_inv_cancel_left p' p, map_mul, hp, mul_one]
    simp only [hΨ_apply, hk, hpp]
  let φ : C(G, E) := hquot.lift Ψ hfac
  have hφ (x : ↥P × ↥K) : φ ((x.1 : G) * x.2) = Ψ x :=
    DFunLike.congr_fun (hquot.lift_comp Ψ hfac) x
  refine ⟨φ, φ.continuous, fun p x ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨⟨q, k⟩, rfl⟩ := hsurj x
    rw [hπ_apply, ← mul_assoc, ← coe_mul, hφ (p * q, k), hφ (q, k)]
    simp [hΨ_apply, mul_smul]
  · simpa [hΨ_apply] using hφ (1, k)

/-- **The quasi-invariance of the Haar measure of `K` on functions on `P \ G`.** Let `G = P K` with
`P` locally compact and `K` compact. Right translation by `g : G` acts on `P \ G = (P ∩ K) \ K`.
Write `k * g = p(k) κ(k)` with `p(k) ∈ P` and `κ(k) ∈ K`. Then
`∫_K δ_P(p(k)) F(κ(k)) dk = δ_G(g) ∫_K F(k) dk` for every continuous function `F` on `K` which is
invariant under left translation by `P ∩ K`. -/
theorem integral_modularCharacter_smul_eq_modularCharacter_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace G] (P K : Subgroup G) [LocallyCompactSpace ↥P]
    [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ) (μK : Measure ↥K) [μK.IsHaarMeasure]
    {F : ↥K → E} (hF : Continuous F) (hFP : ∀ q : ↥K, (q : G) ∈ P → ∀ k, F (q * k) = F k)
    {g : G} {p : ↥K → ↥P} {κ : ↥K → ↥K} (hg : ∀ k : ↥K, (k : G) * g = p k * κ k) :
    ∫ k, (modularCharacter (p k) : ℝ) • F (κ k) ∂μK = (modularCharacter g : ℝ) • ∫ k, F k ∂μK := by
  obtain ⟨φ, hφ, hφP, hφK⟩ := P.exists_continuous_modularCharacter_smul_eq K hPK hF hFP
  have h := P.integral_mul_right_eq_modularCharacter_smul K hPK μK hφ hφP g
  simp_rw [hg, hφP, hφK] at h
  exact h

/-- **Proportionality of `K`- and `K'`-integrals on `δ_P`-equivariant functions**: for two compact
subgroups `K` and `K'` with `G = P K = P K'` and Haar measures `μK`, `μK'`, there is `c > 0` such
that `∫_K φ k dμK = c • ∫_{K'} φ k' dμK'` for every continuous `δ_P`-equivariant `φ : G → E`. -/
theorem exists_integral_eq_smul_integral_of_modularCharacter_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P K K' : Subgroup G) [LocallyCompactSpace ↥P]
    [CompactSpace ↥K] [CompactSpace ↥K'] (hPK : (P : Set G) * (K : Set G) = univ)
    (hPK' : (P : Set G) * (K' : Set G) = univ) (μK : Measure ↥K) [μK.IsHaarMeasure]
    (μK' : Measure ↥K') [μK'.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : G → E, Continuous φ →
      (∀ (p : ↥P) (x : G), φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x) →
      ∫ k : ↥K, φ k ∂μK = c • ∫ k' : ↥K', φ k' ∂μK' := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  have : LocallyCompactSpace G :=
    hP.locallyCompactSpace_of_mul_eq_univ (isCompact_iff_compactSpace.mpr inferInstance) hPK
  obtain ⟨cK, hcK, hK⟩ :=
    P.exists_integral_eq_smul_integral_integral_mul (E := E) K hPK haar haar μK
  obtain ⟨cK', hcK', hK'⟩ :=
    P.exists_integral_eq_smul_integral_integral_mul (E := E) K' hPK' haar haar μK'
  refine ⟨cK' / cK, div_pos hcK' hcK, fun φ hφ hφP ↦ ?_⟩
  by_cases hE : CompleteSpace E
  · obtain ⟨β, hβc, hβs, hβ⟩ := exists_integral_mul_eq_of_equivariant P K hP hPK hφ hφP
    have h1 := hK β (hβc.integrable_of_hasCompactSupport hβs)
    have h2 := hK' β (hβc.integrable_of_hasCompactSupport hβs)
    simp only [hβ] at h1 h2
    have h3 : cK • ∫ k : ↥K, φ k ∂μK = cK' • ∫ k' : ↥K', φ k' ∂μK' := h1.symm.trans h2
    rw [div_eq_inv_mul, mul_smul, ← h3, inv_smul_smul₀ hcK.ne']
  · rw [integral_of_not_completeSpace hE, integral_of_not_completeSpace hE, smul_zero]

end HaarProduct

end Subgroup
