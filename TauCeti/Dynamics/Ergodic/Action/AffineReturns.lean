/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Action.Fiber
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj

/-!
# Simultaneous returns along a normal subgroup

Let a closed normal subgroup `N` preserve a nonzero measure. For any set `Q` with
sufficiently small complement, `exists_simultaneous_return_of_measure_compl_lt`
gives a set `A` of positive measure. If `g` near the identity gives a return to `A`,
every nearby element of the coset `N g` sends some point of `Q` into `Q`.
This gives the simultaneous returns used in the shearing argument for measure classification.

## References

G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10,
https://doi.org/10.1007/BF01231565.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology Pointwise

namespace MeasureTheory

private theorem measure_visit_pair_lt {M Y : Type*} [MeasurableSpace M] [SMul M Y]
    {m : Measure M} {B K : Set M} {x y : Y} {S : Set Y} {δ : ℝ≥0∞}
    (hs : δ * (m B + m K) < m B * m B)
    (hx : m {z ∈ K | id z • x ∈ S} ≤ δ) (hy : m {z ∈ K | id z • y ∈ S} ≤ δ) :
    m B * m (K ∩ (· • x) ⁻¹' S) + m K * m (K ∩ (· • y) ⁻¹' S) < m B * m B := by
  have he (a : Y) : K ∩ (· • a) ⁻¹' S = {z ∈ K | id z • a ∈ S} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, id_eq]
  refine lt_of_le_of_lt ?_ hs
  rw [he x, he y, mul_comm δ, add_mul]
  gcongr

private theorem exists_mem_notMem_and_notMem {N : Type*} [MeasurableSpace N] {m : Measure N}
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

omit [N.Normal] [MeasurableSpace N] [BorelSpace N] [LocallyCompactSpace N] in
private theorem affine_apply {c g : G} (h : c * g⁻¹ ∈ N)
    (hg : g ∈ Subgroup.normalizer (N : Set G)) (v : N) :
    (((⟨_, h⟩ : N) * N.normalizerConj ⟨g, hg⟩ v) : G) = c * v.val * g⁻¹ := by
  simp only [Subgroup.coe_normalizerConj_apply, Subgroup.coe_inv]
  group

variable [MeasurableSpace X] {μ : Measure X}

private theorem mapsTo_triple_product {G : Type*} [Group G] {N : Subgroup G}
    {W : Set G} {g c : G} {θ : N → N}
    (hg : g ∈ W ∩ W⁻¹) (hc : c ∈ W ∩ W⁻¹) (ht : ∀ u, (θ u).val = c * u.val * g⁻¹) :
    MapsTo θ (Subtype.val ⁻¹' W) (Subtype.val ⁻¹' (W * W * W)) ∧
      θ ⁻¹' (Subtype.val ⁻¹' W) ⊆ Subtype.val ⁻¹' (W * W * W) := by
  constructor
  · intro u hu
    rw [Set.mem_preimage, ht]
    exact mul_mem_mul (mul_mem_mul hc.1 hu) hg.2
  · intro u hu
    have hh : c⁻¹ * (θ u).val * g = u.val := by rw [ht]; group
    rw [Set.mem_preimage, ← hh]
    exact mul_mem_mul (mul_mem_mul hc.2 hu) hg.1

omit [LocallyCompactSpace N] in
/-- There are a positive threshold `ε` and a neighborhood `V` of the identity such that
for every measurable `Q` with `μ Qᶜ < ε` there is a measurable set `A` of positive measure
with the following property. If `x ∈ A`, `g ∈ V` and `g • x ∈ A`, each `c ∈ V` with
`c * g⁻¹ ∈ N` sends some point of `Q` into `Q`. -/
theorem exists_simultaneous_return_of_measure_compl_lt [LocallyCompactSpace G]
    (hn : IsClosed (N : Set G))
    [SMulInvariantMeasure N X μ] [SFinite μ] [NeZero μ] [MeasurableSMul₂ N X]
    (m : Measure N) [m.IsHaarMeasure] [m.Regular] [SFinite m] :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∃ V ∈ 𝓝 (1 : G), ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, ∀ g ∈ V, g • x ∈ A →
        ∀ c ∈ V, c * g⁻¹ ∈ N → ∃ y ∈ Q, c • y ∈ Q := by
  obtain ⟨W, hw1, hw, hWc⟩ := exists_mem_nhds_isCompact_isClosed (1 : G)
  have : LocallyCompactSpace N := hn.locallyCompactSpace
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
    apply Set.mem_preimage.mpr
    simpa only [one_mul, mul_one] using mul_mem_mul (mul_mem_mul h (Set.mem_preimage.mp hu)) h
  obtain ⟨δ, hd, hs⟩ := ENNReal.exists_pos_mul_lt (a := m B + m K)
    (ENNReal.add_ne_top.mpr ⟨hb.measure_lt_top.ne, hk.measure_lt_top.ne⟩)
    (mul_ne_zero hpos hpos)
  obtain ⟨ε, he, he'⟩ := ENNReal.exists_pos_mul_lt (a := m K) hk.measure_lt_top.ne
    (mul_ne_zero hd.ne' (measure_univ_ne_zero.mpr (NeZero.ne μ)))
  refine ⟨ε, he, V, inter_mem hw1 (inv_mem_nhds_one _ hw1), fun Q hq hq' ↦ ?_⟩
  have hle : m K * μ Qᶜ < δ * μ univ :=
    calc
      _ ≤ m K * ε := by gcongr
      _ < _ := by rwa [mul_comm]
  have hK : IsClosed K :=
    (hWc.mul_left_of_isCompact (hw.mul hw)).preimage continuous_subtypeVal
  obtain ⟨A, hA, ha, he⟩ := exists_measure_visits_le m (f := id)
    (measurable_smul hq.compl) (fun u ↦ measurePreserving_smul u μ) hq.compl hK.measurableSet
    ((mul_comm _ _).trans_lt hle)
  refine ⟨A, hA, ha, fun x hx g hg hy c hc hcg ↦ ?_⟩
  have hgN : g ∈ Subgroup.normalizer (N : Set G) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
    exact Subgroup.mem_top _
  let a : N := ⟨_, hcg⟩
  let θ := (a * ·) ∘ N.normalizerConj ⟨g, hgN⟩
  have ht : ∀ v, (θ v).val = c * v.val * g⁻¹ := affine_apply hcg hgN
  have heq := measure_preimage_mul_normalizerConj m a ⟨g, hgN⟩
  obtain ⟨hθ, hθ'⟩ := mapsTo_triple_product hg hc ht
  have hsmall := measure_visit_pair_lt hs (he _ hx) (he _ hy)
  obtain ⟨u, -, hu, hu'⟩ := exists_mem_notMem_and_notMem hkb hθ hθ' heq hsmall
  simp only [mem_preimage] at hu hu'
  refine ⟨u • x, notMem_compl_iff.mp hu, ?_⟩
  have hx' : θ u • g • x = c • u • x := by
    simp [Subgroup.smul_def, ht, mul_smul]
  rw [← hx']
  exact notMem_compl_iff.mp hu'

end MeasureTheory
