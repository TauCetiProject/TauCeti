/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Haar measure on a product `G = P K` with `K` compact

Let `G` be a locally compact, Hausdorff, second countable topological group, `P` a locally compact
subgroup (automatically closed in `G`), and `K` a compact subgroup with `G = P K`. This file proves
the product decomposition of Haar measure on `G`: every left Haar measure `μG` on `G` is a positive
multiple of the pushforward of `μP × μK` along multiplication `(p, k) ↦ p * k`. Neither `G` nor `P`
need be unimodular, because the modular character of `G` is trivial on the compact subgroup `K`.

## Main results

* `Subgroup.exists_haar_eq_smul_map_prod`: `μG = c • (μP.prod μK).map (fun x ↦ (x.1 : G) * x.2)`
  for a positive `c : ℝ≥0`.
* `Subgroup.exists_integral_eq_smul_integral_integral_mul`: there is `c : ℝ` with `0 < c` such that
  `∫ x, f x ∂μG = c • ∫ k : ↥K, ∫ p : ↥P, f ((p : G) * k) ∂μP ∂μK` for every `μG`-integrable
  `f : G → E` into a real normed space `E`.
* `Subgroup.integral_mul_right_eq_modularCharacter_smul`: every continuous `φ : G → E` satisfying
  `φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x` satisfies
  `∫ k : ↥K, φ ((k : G) * g) ∂μK = (modularCharacter g : ℝ) • ∫ k : ↥K, φ k ∂μK` for every `g : G`.
* `Subgroup.integral_mul_right_eq_of_modularCharacter_smul`: when `G` is unimodular,
  `∫ k : ↥K, φ ((k : G) * g) ∂μK = ∫ k : ↥K, φ k ∂μK`.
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
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private def pkAct (P K : Subgroup G) (s : ↥(K ⊓ P)) (x : ↥P × ↥K) : ↥P × ↥K :=
  (x.1 * (⟨s, s.property.2⟩ : ↥P)⁻¹, ⟨s, s.property.1⟩ * x.2)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem continuous_pkAct (P K : Subgroup G) :
    Continuous fun p : ↥(K ⊓ P) × (↥P × ↥K) ↦ pkAct P K p.1 p.2 := by
  unfold pkAct
  fun_prop

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem fibre_eq_of_mul_eq (P K : Subgroup G) {ν : Measure ↥(K ⊓ P)}
    [ν.IsMulRightInvariant] (E : ↥P × ↥K → ℝ≥0∞) {x y : ↥P × ↥K}
    (h : (x.1 : G) * x.2 = y.1 * y.2) :
    ∫⁻ s, E (pkAct P K s x) ∂ν = ∫⁻ s, E (pkAct P K s y) ∂ν := by
  have h1 : (x.1 : G)⁻¹ * y.1 = x.2 * (y.2 : G)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left]
  let t : ↥(K ⊓ P) := ⟨(x.1 : G)⁻¹ * y.1, h1 ▸ K.mul_mem x.2.property (K.inv_mem y.2.property),
    P.mul_mem (P.inv_mem x.1.property) y.1.property⟩
  have h2 : ∀ s, pkAct P K (s * t) y = pkAct P K s x := fun s ↦ by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [pkAct, t, mul_assoc]
    · simp [pkAct, t, h1, mul_assoc]
  exact (lintegral_congr fun s ↦ congrArg E (h2 s)).symm.trans
    (lintegral_mul_right_eq_self (fun s ↦ E (pkAct P K s y)) t)

private def pkKernel (P K : Subgroup G) (hPK : (P : Set G) * (K : Set G) = univ)
    (ν : Measure ↥(K ⊓ P)) (g : G) : Measure (↥P × ↥K) :=
  let h := Set.mem_mul.mp (hPK ▸ mem_univ g)
  ν.map (pkAct P K · (⟨h.choose, h.choose_spec.1⟩,
    ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩))

omit [LocallyCompactSpace G] [T2Space G] in
private theorem lintegral_pkKernel (P K : Subgroup G) (hPK : (P : Set G) * (K : Set G) = univ)
    (ν : Measure ↥(K ⊓ P)) [ν.IsMulRightInvariant] {E : ↥P × ↥K → ℝ≥0∞} (hE : Measurable E)
    (x : ↥P × ↥K) :
    ∫⁻ y, E y ∂pkKernel P K hPK ν ((x.1 : G) * x.2) = ∫⁻ s, E (pkAct P K s x) ∂ν := by
  have hact : ∀ z : ↥P × ↥K, Measurable (pkAct P K · z) := fun z ↦
    ((continuous_pkAct P K).comp (continuous_id.prodMk continuous_const)).measurable
  rw [pkKernel, lintegral_map hE (hact _)]
  exact fibre_eq_of_mul_eq P K E (Set.mem_mul.mp (hPK ▸ mem_univ _)).choose_spec.2.choose_spec.2

omit [LocallyCompactSpace G] in
private theorem measurable_pkKernel (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) (ν : Measure ↥(K ⊓ P)) [ν.IsMulRightInvariant]
    [SFinite ν] : Measurable (pkKernel P K hPK ν) := by
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (↥P × ↥K)
  have hπ : Continuous fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := by fun_prop
  have hsurj : Function.Surjective fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := fun g ↦ by
    obtain ⟨p, hp, k, hk, e⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), e⟩
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hEq : (fun g ↦ pkKernel P K hPK ν g A) =
      fun g ↦ ∫⁻ y, A.indicator (1 : ↥P × ↥K → ℝ≥0∞) y ∂pkKernel P K hPK ν g := by
    ext g; rw [lintegral_indicator_one hA]
  rw [hEq]
  refine (Measurable.measurable_comp_iff_of_surjective hπ.measurable hsurj).mp ?_
  have hcomp : (fun g ↦ ∫⁻ y, A.indicator (1 : ↥P × ↥K → ℝ≥0∞) y ∂pkKernel P K hPK ν g) ∘
      (fun x : ↥P × ↥K ↦ (x.1 : G) * x.2) =
      fun x ↦ ∫⁻ s, A.indicator (1 : ↥P × ↥K → ℝ≥0∞) (pkAct P K s x) ∂ν :=
    funext (lintegral_pkKernel P K hPK ν (measurable_one.indicator hA))
  rw [hcomp]
  exact ((measurable_one.indicator hA).comp
    ((continuous_pkAct P K).comp continuous_swap).measurable).lintegral_prod_right'

private def pkInvMeasure (P K : Subgroup G) (hPK : (P : Set G) * (K : Set G) = univ)
    (μG : Measure G) (ν : Measure ↥(K ⊓ P)) : Measure (↥P × ↥K) :=
  (μG.bind (pkKernel P K hPK ν)).map ((Homeomorph.refl ↥P).prodCongr (Homeomorph.inv ↥K))

omit [LocallyCompactSpace G] in
private theorem lintegral_pkInvMeasure (P K : Subgroup G) [LocallyCompactSpace ↥P]
    [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G)
    (ν : Measure ↥(K ⊓ P)) [ν.IsMulRightInvariant] [SFinite ν] {E : ↥P × ↥K → ℝ≥0∞}
    (hE : Measurable E) :
    ∫⁻ x, E x ∂pkInvMeasure P K hPK μG ν =
      ∫⁻ g, ∫⁻ z, E (z.1, z.2⁻¹) ∂pkKernel P K hPK ν g ∂μG := by
  have hκ := measurable_pkKernel P K hPK ν
  let j : ↥P × ↥K ≃ₜ ↥P × ↥K := (Homeomorph.refl _).prodCongr (Homeomorph.inv _)
  exact (lintegral_map hE j.continuous.measurable).trans
    (Measure.lintegral_bind hκ.aemeasurable (hE.comp j.continuous.measurable).aemeasurable)

private theorem isMulLeftInvariant_pkInvMeasure (P K : Subgroup G) [LocallyCompactSpace ↥P]
    [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G) [μG.IsHaarMeasure]
    (ν : Measure ↥(K ⊓ P)) [ν.IsMulRightInvariant] [SFinite ν] :
    (pkInvMeasure P K hPK μG ν).IsMulLeftInvariant := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  let j : ↥P × ↥K ≃ₜ ↥P × ↥K := (Homeomorph.refl _).prodCongr (Homeomorph.inv _)
  refine ⟨fun y ↦ ?_⟩
  ext A hA
  have hA' : Measurable (A.indicator (1 : ↥P × ↥K → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map hA' (measurable_const_mul y),
    lintegral_pkInvMeasure P K hPK μG ν (E := fun a ↦ A.indicator 1 (y * a))
      (hA'.comp (measurable_const_mul y)),
    lintegral_pkInvMeasure P K hPK μG ν hA']
  have htr : ∀ g, ∫⁻ z, A.indicator (1 : ↥P × ↥K → ℝ≥0∞) (y * (z.1, z.2⁻¹)) ∂pkKernel P K hPK ν g =
      ∫⁻ z, A.indicator (1 : ↥P × ↥K → ℝ≥0∞) (z.1, z.2⁻¹)
        ∂pkKernel P K hPK ν (y.1 * g * (y.2⁻¹ : ↥K)) := by
    intro g
    obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    have hL := lintegral_pkKernel P K hPK ν (E := fun z ↦ A.indicator 1 (y * (z.1, z.2⁻¹)))
      (hA'.comp ((measurable_const_mul y).comp j.continuous.measurable)) (⟨p, hp⟩, ⟨k, hk⟩)
    have hR := lintegral_pkKernel P K hPK ν (E := fun z ↦ A.indicator 1 (z.1, z.2⁻¹))
      (hA'.comp j.continuous.measurable) (y.1 * ⟨p, hp⟩, ⟨k, hk⟩ * y.2⁻¹)
    dsimp only at hL
    simp only [Subgroup.coe_mul, mul_assoc] at hR
    rw [mul_assoc, mul_assoc p k, hR, hL]
    exact lintegral_congr fun s ↦ congrArg (A.indicator 1) <|
      Prod.ext (Subtype.ext (by simp [pkAct, mul_assoc]))
        (Subtype.ext (by
          simp only [pkAct, Prod.snd_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev,
            inv_inv, mul_assoc]))
  have hGR : ∀ f : G → ℝ≥0∞, ∫⁻ g, f (g * ((y.2⁻¹ : ↥K) : G)) ∂μG = ∫⁻ g, f g ∂μG := fun f ↦ by
    have hk : μG.map (· * ((y.2⁻¹ : ↥K) : G)) = μG := by
      rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular,
        TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hK y.2⁻¹.property, one_smul]
    conv_rhs => rw [← hk]
    exact (lintegral_map_equiv f (MeasurableEquiv.mulRight ((y.2⁻¹ : ↥K) : G))).symm
  simp_rw [htr, mul_assoc]
  exact (hGR fun g ↦ ∫⁻ z, A.indicator 1 (z.1, z.2⁻¹) ∂pkKernel P K hPK ν (y.1 * g)).trans
    (lintegral_mul_left_eq_self
      (fun g ↦ ∫⁻ z, A.indicator 1 (z.1, z.2⁻¹) ∂pkKernel P K hPK ν g) (y.1 : G))

omit [LocallyCompactSpace G] in
private theorem isFiniteMeasureOnCompacts_pkInvMeasure (P K : Subgroup G) [LocallyCompactSpace ↥P]
    [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G)
    [IsFiniteMeasureOnCompacts μG] (ν : Measure ↥(K ⊓ P)) [ν.IsMulRightInvariant]
    [IsProbabilityMeasure ν] : IsFiniteMeasureOnCompacts (pkInvMeasure P K hPK μG ν) := by
  let j : ↥P × ↥K ≃ₜ ↥P × ↥K := (Homeomorph.refl _).prodCongr (Homeomorph.inv _)
  have hπ : Continuous fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := by fun_prop
  refine ⟨fun C hC ↦ ?_⟩
  have hIm : IsCompact ((fun x : ↥P × ↥K ↦ (x.1 : G) * x.2) '' (j ⁻¹' C)) :=
    (j.isCompact_preimage.mpr hC).image hπ
  rw [← lintegral_indicator_one hC.measurableSet,
    lintegral_pkInvMeasure P K hPK μG ν (measurable_one.indicator hC.measurableSet)]
  refine (lintegral_mono (g := ((fun x : ↥P × ↥K ↦ (x.1 : G) * x.2) '' (j ⁻¹' C)).indicator 1)
    fun g ↦ ?_).trans_lt ?_
  · obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    have hk' := lintegral_pkKernel P K hPK ν (E := fun y ↦ C.indicator 1 (y.1, y.2⁻¹))
      ((measurable_one.indicator hC.measurableSet).comp j.continuous.measurable) (⟨p, hp⟩, ⟨k, hk⟩)
    dsimp only at hk'
    rw [hk']
    by_cases hg : p * k ∈ (fun z : ↥P × ↥K ↦ (z.1 : G) * z.2) '' (j ⁻¹' C)
    · rw [indicator_of_mem hg]
      calc ∫⁻ s, C.indicator 1 ((pkAct P K s (⟨p, hp⟩, ⟨k, hk⟩)).1,
            (pkAct P K s (⟨p, hp⟩, ⟨k, hk⟩)).2⁻¹) ∂ν
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun _ ↦ indicator_le_self' (fun _ _ ↦ zero_le) _
        _ = 1 := by simp
    · rw [indicator_of_notMem hg]
      refine le_of_eq ((lintegral_congr fun s ↦ indicator_of_notMem (fun hs ↦ hg ?_) _).trans
        lintegral_zero)
      exact ⟨pkAct P K s (⟨p, hp⟩, ⟨k, hk⟩), hs, by simp [pkAct, mul_assoc]⟩
  · rw [lintegral_indicator_one hIm.measurableSet]
    exact hIm.measure_lt_top

/-- **Haar measure on `G = P K`**, for a locally compact subgroup `P` and a compact subgroup `K`:
every left Haar measure on `G` is a positive multiple of the pushforward of `μP × μK` under
`(p, k) ↦ p * k`. Neither `G` nor `P` need be unimodular. -/
theorem exists_haar_eq_smul_map_prod (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) (μG : Measure G) [μG.IsHaarMeasure]
    (μP : Measure ↥P) [μP.IsHaarMeasure] (μK : Measure ↥K) [μK.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μG = c • (μP.prod μK).map fun x ↦ (x.1 : G) * x.2 := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have : CompactSpace ↥(K ⊓ P) := isCompact_iff_compactSpace.mp (hK.inter_right hP)
  have := isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μK
  let ν : Measure ↥(K ⊓ P) := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts ↥(K ⊓ P))
  have := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure ν
  have := isMulLeftInvariant_pkInvMeasure P K hPK μG ν
  have := isFiniteMeasureOnCompacts_pkInvMeasure P K hPK μG ν
  have hπ : Continuous fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := by fun_prop
  have hker_comp : ∀ {f : G → ℝ≥0∞}, Measurable f → ∀ g,
      ∫⁻ y, f ((y.1 : G) * y.2) ∂pkKernel P K hPK ν g = f g := fun {f} hf g ↦ by
    obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    have h1 := lintegral_pkKernel P K hPK ν (E := fun y ↦ f ((y.1 : G) * y.2))
      (hf.comp hπ.measurable) (⟨p, hp⟩, ⟨k, hk⟩)
    simpa [pkAct, mul_assoc] using h1
  have hne : pkInvMeasure P K hPK μG ν ≠ 0 := fun h0 ↦ by
    have h1 : ∫⁻ _, (1 : ℝ≥0∞) ∂pkInvMeasure P K hPK μG ν = 0 := by rw [h0, lintegral_zero_measure]
    rw [lintegral_pkInvMeasure P K hPK μG ν measurable_const] at h1
    simp only [hker_comp (f := fun _ ↦ 1) measurable_const, lintegral_one] at h1
    exact (Measure.measure_univ_pos.2 (NeZero.ne μG)).ne' h1
  have huniq := isMulLeftInvariant_eq_smul (pkInvMeasure P K hPK μG ν) (μP.prod μK)
  set c : ℝ≥0 := haarScalarFactor (pkInvMeasure P K hPK μG ν) (μP.prod μK)
  refine ⟨c, pos_iff_ne_zero.mpr fun h0 ↦ hne (by rw [huniq, h0, zero_smul]),
    ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hEj : Measurable fun x : ↥P × ↥K ↦ f ((x.1 : G) * (x.2⁻¹ : ↥K)) :=
    hf.comp (hπ.comp ((Homeomorph.refl ↥P).prodCongr (Homeomorph.inv ↥K)).continuous).measurable
  have h5 := lintegral_pkInvMeasure P K hPK μG ν hEj
  simp only [inv_inv, hker_comp hf] at h5
  rw [← h5, huniq, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hf hπ.measurable,
    lintegral_prod_symm' (fun x : ↥P × ↥K ↦ f ((x.1 : G) * (x.2⁻¹ : ↥K))) hEj,
    lintegral_prod_symm' (fun x : ↥P × ↥K ↦ f ((x.1 : G) * x.2)) (hf.comp hπ.measurable)]
  congr 1
  exact lintegral_inv_eq_self (fun k : ↥K ↦ ∫⁻ p : ↥P, f ((p : G) * k) ∂μP)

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
  conv_lhs => rw [hmap]
  rw [integral_smul_nnreal_measure, NNReal.smul_def,
    integral_map hπ.aemeasurable hmap_int.aestronglyMeasurable,
    integral_prod_symm (fun x : ↥P × ↥K ↦ f ((x.1 : G) * x.2)) hprod]

/-! ### Integrals of `δ_P`-equivariant functions on `K` -/

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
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
    hφP ⟨q, hq⟩ k₀, smul_eq_mul, mul_smul, smul_comm]

omit [T2Space G] [SecondCountableTopology G] in
private theorem exists_integral_mul_eq_of_equivariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (P K : Subgroup G) (hP : IsClosed (P : Set G))
    [LocallyCompactSpace ↥P] [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ)
    {φ : G → E} (hφ : Continuous φ)
    (hφP : ∀ (p : ↥P) (x : G), φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x) :
    ∃ β : G → E, Continuous β ∧ HasCompactSupport β ∧
      ∀ x : G, ∫ p : ↥P, β ((p : G) * x) ∂(haar : Measure ↥P) = φ x := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hmk := QuotientGroup.isProperMap_mk_of_isCompact hK
  have : LocallyCompactSpace (G ⧸ K) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  obtain ⟨f, hfs, hf0, hf1⟩ := exists_continuous_nonneg_pos ((1 : G) : G ⧸ K)
  set F : G → ℝ := fun g ↦ f (g : G ⧸ K)
  have hFc : Continuous F := f.continuous.comp hmk.continuous
  have hFs : HasCompactSupport F :=
    .of_support_subset_isCompact (hmk.isCompact_preimage hfs) fun _ hx ↦ subset_tsupport f hx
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
    [NormedSpace ℝ E] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) (μK : Measure ↥K) [μK.IsHaarMeasure]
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
    [NormedSpace ℝ E] (hG : (modularCharacter : G →* ℝ≥0) = 1) (P K : Subgroup G)
    [LocallyCompactSpace ↥P] [CompactSpace ↥K] (hPK : (P : Set G) * (K : Set G) = univ)
    (μK : Measure ↥K) [μK.IsHaarMeasure] {φ : G → E} (hφ : Continuous φ)
    (hφP : ∀ (p : ↥P) (x : G), φ ((p : G) * x) = (modularCharacter p : ℝ) • φ x) (g : G) :
    ∫ k : ↥K, φ ((k : G) * g) ∂μK = ∫ k : ↥K, φ k ∂μK := by
  rw [P.integral_mul_right_eq_modularCharacter_smul K hPK μK hφ hφP g, hG, one_apply,
    NNReal.coe_one, one_smul]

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
