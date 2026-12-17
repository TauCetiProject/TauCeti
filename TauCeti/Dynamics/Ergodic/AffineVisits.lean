/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Visits
public import TauCeti.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Simultaneous visits along a normal subgroup

A small change of variables on a normal subgroup is a left translation
followed by a continuous automorphism. Compare Haar volumes on two
compact sets to control the change of variables.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology Pointwise

namespace MeasureTheory

private theorem simultaneous_of_scaling {N : Type*} [MeasurableSpace N] {m : Measure N}
    {B K A A' : Set N} (hbk : B ⊆ K) {θ : N → N} (ht : MapsTo θ B K)
    (ht' : θ ⁻¹' B ⊆ K) {q : ℝ≥0∞} (he : ∀ S : Set N, m (θ ⁻¹' S) = q * m S)
    (h : m B * m (K ∩ A) + m K * m (K ∩ A') < m B * m B) :
    ∃ v ∈ B, v ∉ A ∧ θ v ∉ A' := by
  by_contra! hc
  have hs : B ⊆ (K ∩ A) ∪ (θ ⁻¹' (K ∩ A')) := by
    intro v hv
    by_cases ha : v ∈ A
    · exact Or.inl ⟨hbk hv, ha⟩
    exact Or.inr ⟨ht hv, hc _ hv ha⟩
  have hq : q * m B ≤ m K := (he _).symm.trans_le (measure_mono ht')
  have he' := (measure_mono hs).trans (measure_union_le (μ := m) _ _)
  rw [he] at he'
  apply h.not_ge
  calc
    m B * m B ≤ m B * (m (K ∩ A) + q * m (K ∩ A')) := by gcongr
    _ = m B * m (K ∩ A) + q * m B * m (K ∩ A') := by rw [mul_add]; ac_rfl
    _ ≤ _ := by gcongr

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] {N : Subgroup G} [N.Normal]
  [MeasurableSpace N] [BorelSpace N] [LocallyCompactSpace N]

private theorem affine_change (m : Measure N) [m.IsHaarMeasure] [m.Regular]
    {c g : G} (h : c * g⁻¹ ∈ N) :
    ∃ (θ : N → N) (q : ℝ≥0∞), (∀ v, (θ v).val = c * v.val * g⁻¹) ∧
      ∀ S : Set N, m (θ ⁻¹' S) = q * m S := by
  have hg : g ∈ Subgroup.normalizer (N : Set G) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
    exact Subgroup.mem_top _
  let D := N.normalizerConj ⟨g, hg⟩
  let a := (⟨_, h⟩ : N)
  refine ⟨fun v ↦ a * D v, (mulEquivHaarChar D : ℝ≥0∞)⁻¹, fun v ↦ ?_, fun S ↦ ?_⟩
  · simp only [a, D, Subgroup.coe_mul, Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv]
    group
  · change m (D ⁻¹' ((a * ·) ⁻¹' S)) = _
    have he := mulEquivHaarChar_smul_preimage m (X := (a * ·) ⁻¹' S) D
    rw [measure_preimage_mul, ENNReal.smul_def, smul_eq_mul] at he
    rw [← he, ENNReal.inv_mul_cancel_left (by exact_mod_cast (mulEquivHaarChar_pos D).ne')
      ENNReal.coe_ne_top]

variable [T2Space G] [MeasurableSpace X] {μ : Measure X}

omit [T2Space G] [TopologicalSpace G] [IsTopologicalGroup G] [N.Normal]
    [BorelSpace N] [LocallyCompactSpace N] in
private theorem exists_many_visits [MeasurableSMul₂ N X]
    [SMulInvariantMeasure N X μ] [SFinite μ]
    {m : Measure N} [SFinite m] {K : Set N} (hk : MeasurableSet K)
    {Q : Set X} (hq : MeasurableSet Q) {δ : ℝ≥0∞} (hd : m K * μ Qᶜ < δ * μ univ) :
    ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, m (K ∩ (· • x) ⁻¹' Qᶜ) ≤ δ := by
  let A := {x | m (K ∩ (· • x) ⁻¹' Qᶜ) ≤ δ}
  refine ⟨A, measurableSet_le (hk.measurable_visits hq.compl) measurable_const,
    fun h ↦ hd.not_ge ?_, fun _ hx ↦ hx⟩
  rw [← hk.lintegral_visits hq.compl]
  calc
    δ * μ univ = ∫⁻ _ : X, δ ∂μ := (lintegral_const _).symm
    _ ≤ _ := lintegral_mono_ae ((measure_eq_zero_iff_ae_notMem.mp h).mono
      fun _ hx ↦ (lt_of_not_ge hx).le)

private theorem mapsTo_triple_product {G : Type*} [Group G] {N : Subgroup G}
    {W : Set G} {g c : G} {θ : N → N}
    (hg : g ∈ W ∩ W⁻¹) (hc : c ∈ W ∩ W⁻¹) (ht : ∀ u, (θ u).val = c * u.val * g⁻¹) :
    MapsTo θ (Subtype.val ⁻¹' W) (Subtype.val ⁻¹' (W * W * W)) ∧
      θ ⁻¹' (Subtype.val ⁻¹' W) ⊆ Subtype.val ⁻¹' (W * W * W) := by
  constructor
  · intro u hu
    change (θ u).val ∈ W * W * W
    rw [ht]
    exact mul_mem_mul (mul_mem_mul hc.1 hu) hg.2
  · intro u hu
    have hh : c⁻¹ * (θ u).val * g = u.val := by rw [ht]; group
    change u.val ∈ W * W * W
    rw [← hh]
    exact mul_mem_mul (mul_mem_mul hc.2 hu) hg.1

/-- If the complement of `Q` has small measure, there is a measurable set `A` of positive
measure with the following property. For each small return to `A`, every nearby element
of the same coset gives a return to `Q`. -/
theorem exists_affine_pair [LocallyCompactSpace G] (hn : IsClosed (N : Set G))
    [SMulInvariantMeasure N X μ] [SFinite μ] [NeZero μ] [MeasurableSMul₂ N X]
    (m : Measure N) [m.IsHaarMeasure] [m.Regular] [SFinite m] :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∃ V ∈ 𝓝 (1 : G), ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, ∀ g ∈ V, g • x ∈ A →
        ∀ c ∈ V, c * g⁻¹ ∈ N → ∃ y ∈ Q, c • y ∈ Q := by
  obtain ⟨W, hw, hw1⟩ := exists_compact_mem_nhds (1 : G)
  let V := W ∩ W⁻¹
  let B : Set N := Subtype.val ⁻¹' W
  let K : Set N := Subtype.val ⁻¹' (W * W * W)
  have hb : IsCompact B := hn.isClosedEmbedding_subtypeVal.isCompact_preimage hw
  have hk : IsCompact K := hn.isClosedEmbedding_subtypeVal.isCompact_preimage ((hw.mul hw).mul hw)
  have hb1 : B ∈ 𝓝 (1 : N) := continuous_subtypeVal.continuousAt hw1
  have hpos := (m.measure_pos_of_mem_nhds hb1).ne'
  have hkb : B ⊆ K := by
    intro u hu
    have h := mem_of_mem_nhds hw1
    exact ⟨_, ⟨_, h, _, hu, one_mul u.val⟩, _, h, mul_one _⟩
  obtain ⟨δ, hd, hs⟩ := ENNReal.exists_pos_mul_lt (a := m B + m K)
    (ENNReal.add_ne_top.mpr ⟨hb.measure_lt_top.ne, hk.measure_lt_top.ne⟩)
    (mul_ne_zero hpos hpos)
  obtain ⟨ε, he, he'⟩ := ENNReal.exists_pos_mul_lt (a := m K) hk.measure_lt_top.ne
    (mul_ne_zero hd.ne' (measure_univ_ne_zero.mpr (NeZero.ne μ)))
  refine ⟨ε, he, V, inter_mem hw1 (inv_mem_nhds_one _ hw1), fun Q hq hq' ↦ ?_⟩
  have hle : m K * μ Qᶜ < δ * μ univ :=
    (mul_le_mul_right hq'.le (m K)).trans_lt ((mul_comm _ _).trans_lt he')
  obtain ⟨A, hA, ha, he⟩ := exists_many_visits hk.measurableSet hq hle
  refine ⟨A, hA, ha, fun x hx g hg hy c hc hcg ↦ ?_⟩
  obtain ⟨θ, q, ht, heq⟩ := affine_change m hcg
  obtain ⟨hθ, hθ'⟩ := mapsTo_triple_product hg hc ht
  have hsmall : m B * m (K ∩ (· • x) ⁻¹' Qᶜ) + m K * m (K ∩ (· • g • x) ⁻¹' Qᶜ) <
      m B * m B := by
    rw [mul_comm, mul_comm (m K)]
    apply lt_of_le_of_lt _ hs
    rw [mul_add]
    exact add_le_add (mul_le_mul_left (he _ hx) _) (mul_le_mul_left (he _ hy) _)
  obtain ⟨u, -, hu, hu'⟩ := simultaneous_of_scaling hkb hθ hθ' heq hsmall
  refine ⟨u • x, notMem_compl_iff.mp hu, ?_⟩
  have hx' : θ u • g • x = c • u • x := by
    rw [Subgroup.smul_def, Subgroup.smul_def, ht, ← mul_smul, inv_mul_cancel_right, mul_smul]
  rw [← hx']
  exact notMem_compl_iff.mp hu'

end MeasureTheory
