/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import TauCeti.Algebra.Order.Module.FiniteDisjointNorming
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Analysis.Normed.Order.StateSpace.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Disjoint norming functions on a compact Hausdorff space

A sequence of positive functionals on continuous real-valued functions, normalized at the
constant one function, has uniformly norming disjoint tests if it contains disjoint blocks of
arbitrarily large finite size. This is the compact-space step of Proposition 2.33 of
P. van den Bosch's thesis.

Adapted from the Apache-2.0 Lean formalization accompanying the thesis.
-/

public section

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuousMap_zero_eval (x : X) : (0 : C(X, ℝ)) x = 0 := by
  exact (ContinuousMap.evalCLM_apply ℝ x (0 : C(X, ℝ))).symm.trans
    (map_zero (ContinuousMap.evalCLM ℝ x))

section IntegralBounds

variable {ν : Measure X} [IsFiniteMeasure ν]

omit [T2Space X] in
private theorem continuousMap_integrable (f : C(X, ℝ)) : Integrable (fun x => f x) ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [T2Space X] in
private theorem measureReal_le_integral {f : C(X, ℝ)} (hf0 : ∀ x, 0 ≤ f x) {C : Set X}
    (hC : MeasurableSet C) (hf1 : ∀ x ∈ C, 1 ≤ f x) : ν.real C ≤ ∫ x, f x ∂ν := by
  rw [← integral_indicator_one hC]
  refine integral_mono ((integrable_const 1).indicator hC) (continuousMap_integrable f) fun x => ?_
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx]; exact hf1 x hx
  · rw [indicator_of_notMem hx]; exact hf0 x

omit [T2Space X] in
private theorem integral_le_measureReal {f : C(X, ℝ)} (hf1 : ∀ x, f x ≤ 1) {O : Set X}
    (hO : MeasurableSet O) (hf0 : ∀ x ∉ O, f x ≤ 0) : ∫ x, f x ∂ν ≤ ν.real O := by
  rw [← integral_indicator_one hO]
  refine integral_mono (continuousMap_integrable f) ((integrable_const 1).indicator hO) fun x => ?_
  by_cases hx : x ∈ O
  · rw [indicator_of_mem hx]; exact hf1 x
  · rw [indicator_of_notMem hx]; exact hf0 x hx

end IntegralBounds

private theorem exists_small_mass_block (ψ : ℕ → C(X, ℝ) →P[ℝ] ℝ)
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    (hrep : ∀ n f, ψ n f = ∫ x, f x ∂μ n)
    (P : ℕ → Finset ℕ) (ρ : StrongDual ℝ C(X, ℝ))
    (hρ : ∀ f, Tendsto (fun j : ℕ ↦ (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i f)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (ρ f)))
    (νρ : Measure X) [IsFiniteMeasure νρ] (hνreg : νρ.Regular)
    (hνrep : ∀ f, ρ f = ∫ x, f x ∂νρ)
    {Z : Set X} (hZ : IsClosed Z) (hZρ : νρ.real Z ≤ 1 / 8) (M L : ℕ) :
    ∃ j : ℕ, 2 * (M + L) + 2 ≤ j ∧ (∑ i ∈ P j, (μ i).real Z) < ((j : ℝ) + 1) / 4 := by
  have hZlt : νρ Z < ENNReal.ofReal (3 / 16) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top νρ Z)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by
      have : νρ.real Z = (νρ Z).toReal := rfl; linarith)
  obtain ⟨O, hZO, hOopen, hOν⟩ := Set.exists_isOpen_lt_of_lt Z _ hZlt
  have hOreal : νρ.real O < 3 / 16 := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top νρ O) ENNReal.ofReal_ne_top).2 hOν
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed hOopen.isClosed_compl hZ
    (disjoint_compl_left_iff_subset.2 hZO)
  have hρg : ρ g < 3 / 16 := by
    rw [hνrep]
    refine lt_of_le_of_lt (integral_le_measureReal (fun x => (hg01 x).2) hOopen.measurableSet
      fun x hx => le_of_eq (hg0 hx)) hOreal
  -- a block in which the average of `ψ g` is small
  have hev : ∀ᶠ j : ℕ in (hyperfilter ℕ : Filter ℕ),
      (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i g < 1 / 4 ∧ 2 * (M + L) + 2 ≤ j :=
    ((hρ g).eventually (gt_mem_nhds (by linarith))).and
      (hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop _))
  obtain ⟨j, hjavg, hjbig⟩ := hev.exists
  set S := P j
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsumZ : ∑ i ∈ S, (μ i).real Z < ((j : ℝ) + 1) / 4 := by
    have h1 : ∀ i ∈ S, (μ i).real Z ≤ ψ i g := fun i _ => by
      rw [hrep]
      exact measureReal_le_integral (fun x => (hg01 x).1) hZ.measurableSet fun x hx => (hg1 hx).ge
    have h2 := Finset.sum_le_sum h1
    rw [one_div, inv_mul_lt_iff₀ hj1] at hjavg
    linarith
  exact ⟨j, hjbig, hsumZ⟩

private theorem exists_fin_embedding_of_small_sum (S : Finset ℕ) (m : ℕ → ℝ)
    (hm : ∀ i, 0 ≤ m i) {j M L : ℕ} (hScard : S.card = j + 1)
    (hjbig : 2 * (M + L) + 2 ≤ j) (hsumZ : ∑ i ∈ S, m i < ((j : ℝ) + 1) / 4) :
    ∃ e : Fin L ↪o ℕ, (∀ t, e t ∈ S) ∧ (∀ t, m (e t) ≤ 1 / 2) ∧ ∀ t, M ≤ e t := by
  classical
  set good := S.filter fun i => m i ≤ 1 / 2 ∧ M ≤ i
  have hgood : L ≤ good.card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S) (fun i => m i ≤ 1 / 2 ∧ M ≤ i)
    have hbad : (S.filter fun i => ¬(m i ≤ 1 / 2 ∧ M ≤ i)).card ≤
        (S.filter fun i => 1 / 2 < m i).card + (Finset.range M).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases h : m i ≤ 1 / 2
      · right; push Not at hi; exact hi.2 h
      · left; exact ⟨hi.1, not_le.1 h⟩
    have hhalf : ((S.filter fun i => 1 / 2 < m i).card : ℝ) * (1 / 2) <
        ((j : ℝ) + 1) / 4 := by
      calc ((S.filter fun i => 1 / 2 < m i).card : ℝ) * (1 / 2)
          = ∑ _i ∈ S.filter fun i => 1 / 2 < m i, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ i ∈ S.filter fun i => 1 / 2 < m i, m i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
        _ ≤ ∑ i ∈ S, m i := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun i _ _ => hm i
        _ < _ := hsumZ
    rw [Finset.card_range] at hbad
    have hSc : (S.card : ℝ) = j + 1 := by rw [hScard]; push_cast; ring
    have hbad' : ((S.filter fun i => ¬(m i ≤ 1 / 2 ∧ M ≤ i)).card : ℝ) <
        ((j : ℝ) + 1) / 2 + M := by
      have := (Nat.cast_le (α := ℝ)).2 hbad
      push_cast at this
      linarith
    have hsplit' : (good.card : ℝ) + ((S.filter fun i => ¬(m i ≤ 1 / 2 ∧ M ≤ i)).card :
        ℝ) = S.card := by exact_mod_cast hsplit
    have hjbig' : (2 : ℝ) * (M + L) + 2 ≤ j := by exact_mod_cast hjbig
    have : (L : ℝ) ≤ good.card := by linarith
    exact_mod_cast this
  obtain ⟨G, hGgood, hGcard⟩ := Finset.exists_subset_card_eq hgood
  set e := G.orderEmbOfFin hGcard
  have heG : ∀ t, e t ∈ G := fun t => G.orderEmbOfFin_mem hGcard t
  have heS : ∀ t, e t ∈ S := fun t => (Finset.mem_filter.1 (hGgood (heG t))).1
  have heZ : ∀ t, m (e t) ≤ 1 / 2 := fun t => (Finset.mem_filter.1 (hGgood (heG t))).2.1
  have heM : ∀ t, M ≤ e t := fun t => (Finset.mem_filter.1 (hGgood (heG t))).2.2
  exact ⟨e, heS, heZ, heM⟩

private theorem exists_urysohn_norming_off_closed {L : ℕ} (ψ : ℕ → C(X, ℝ) →P[ℝ] ℝ)
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)] (hμreg : ∀ n, (μ n).Regular)
    (hrep : ∀ n f, ψ n f = ∫ x, f x ∂μ n) (hμ1 : ∀ n, (μ n).real univ = 1)
    (e : Fin L ↪o ℕ) {Z : Set X} (hZ : IsClosed Z) (heZ : ∀ t, (μ (e t)).real Z ≤ 1 / 2) :
    ∃ w : C(X, ℝ), (∀ x ∈ Z, w x = 0) ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      ∀ t, 7 / 16 < ψ (e t) w := by
  have hKex : ∀ t : Fin L, ∃ K ⊆ Zᶜ, IsCompact K ∧ ENNReal.ofReal (7 / 16) < μ (e t) K := by
    intro t
    let : _ := hμreg (e t)
    refine hZ.isOpen_compl.exists_lt_isCompact ?_
    have h1 : (μ (e t)).real Zᶜ = 1 - (μ (e t)).real Z := by
      rw [measureReal_compl hZ.measurableSet, hμ1]
    have h2 : (7 / 16 : ℝ) < (μ (e t)).real Zᶜ := by linarith [heZ t]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ (e t)) Zᶜ)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) h2)).2 h2
  choose K hKZ hKc hKμ using hKex
  set C := ⋃ t, K t
  have hCc : IsCompact C := isCompact_iUnion hKc
  have hCZ : Disjoint Z C := by
    rw [Set.disjoint_iUnion_right]; intro t
    exact Set.disjoint_left.2 fun x hxZ hxK => hKZ t hxK hxZ
  obtain ⟨w, hw0, hw1, hw01⟩ := exists_continuous_zero_one_of_isClosed hZ hCc.isClosed hCZ
  have hψw : ∀ t, 7 / 16 < ψ (e t) w := by
    intro t
    rw [hrep]
    have h1 := measureReal_le_integral (ν := μ (e t)) (fun x => (hw01 x).1) hCc.measurableSet
      fun x hx => (hw1 hx).ge
    have h2 : (μ (e t)).real (K t) ≤ (μ (e t)).real C :=
      measureReal_mono (Set.subset_iUnion K t)
    have h3 : (7 / 16 : ℝ) < (μ (e t)).real (K t) := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).2 (hKμ t)
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    linarith
  exact ⟨w, hw0, hw01, hψw⟩

omit [CompactSpace X] [T2Space X] in
private theorem exists_small_superlevel {L : ℕ} (hL : 0 < L)
    (v : Fin L → C(X, ℝ)) (hvdis : Pairwise (fun i j ↦ v i ⊓ v j = 0))
    (νρ : Measure X) [IsFiniteMeasure νρ] (hν1 : νρ.real univ = 1) :
    ∃ t : Fin L, νρ.real {x | 1 / 4 ≤ v t x} ≤ 1 / (L : ℝ) := by
  set D : Fin L → Set X := fun t => {x | 1 / 4 ≤ v t x}
  have hDc : ∀ t, IsClosed (D t) := fun t => isClosed_le continuous_const (v t).continuous
  have hDdis : ∀ s t, s ≠ t → Disjoint (D s) (D t) := by
    intro s t hst
    refine Set.disjoint_left.2 fun x hxs hxt => ?_
    have h := congrArg (fun f : C(X, ℝ) => f x) (hvdis hst)
    simp only [ContinuousMap.inf_apply, continuousMap_zero_eval] at h
    have : (1 / 4 : ℝ) ≤ min (v s x) (v t x) := le_min hxs hxt
    linarith
  -- some `D t` has small `ν_ρ`-measure
  have hsumD : ∑ t, νρ.real (D t) ≤ 1 := by
    have h1 : νρ (⋃ t ∈ (Finset.univ : Finset (Fin L)), D t) = ∑ t, νρ (D t) :=
      measure_biUnion_finset (fun s _ t _ hst => hDdis s t hst) fun t _ => (hDc t).measurableSet
    have h2 : ∑ t, νρ.real (D t) = (∑ t, νρ (D t)).toReal := by
      rw [ENNReal.toReal_sum fun t _ => measure_ne_top νρ _]; rfl
    rw [h2, ← h1, ← hν1]
    exact ENNReal.toReal_mono (measure_ne_top νρ univ) (measure_mono (Set.subset_univ _))
  obtain ⟨t, -, ht⟩ : ∃ t ∈ (Finset.univ : Finset (Fin L)), νρ.real (D t) ≤ 1 / (L : ℝ) := by
    refine Finset.exists_le_of_sum_le (Finset.univ_nonempty_iff.2 ⟨⟨0, hL⟩⟩) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (by exact_mod_cast hL.ne')]
    exact hsumD
  exact ⟨t, ht⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem exists_truncated_norming_function (ψ : C(X, ℝ) →P[ℝ] ℝ) (hone : ψ 1 = 1)
    {w v : C(X, ℝ)} (hv0w : v ∈ Icc 0 w) {Z : Set X}
    (hw0 : ∀ x ∈ Z, w x = 0) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hψw : 7 / 16 < ψ w) (hvψ : ψ w - 1 / 16 ≤ ψ v) :
    ∃ (h : C(X, ℝ)) (D : Set X), IsClosed D ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      1 / 8 ≤ ψ h ∧ (∀ x ∈ Z, h x = 0) ∧ (∀ x, 0 < h x → x ∈ D) ∧ Disjoint D Z ∧
      D = {x | 1 / 4 ≤ v x} := by
  let D : Set X := {x | 1 / 4 ≤ v x}
  set hh : C(X, ℝ) := (v - (1 / 4 : ℝ) • (1 : C(X, ℝ))) ⊔ 0
  have hhx : ∀ x, hh x = max (v x - 1 / 4) 0 := fun x => by
    simp [hh, ContinuousMap.sup_apply]
  have hvw : ∀ x, v x ≤ w x := fun x => hv0w.2 x
  refine ⟨hh, D, isClosed_le continuous_const v.continuous,
    fun x ↦ ⟨by rw [hhx]; exact le_max_right _ _, ?_⟩, ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, rfl⟩
  · rw [hhx]
    exact max_le (by linarith [hvw x, (hw01 x).2]) zero_le_one
  · have hle : v ≤ hh + (1 / 4 : ℝ) • (1 : C(X, ℝ)) := fun x => by
      change v x ≤ hh x + 1 / 4 * 1
      rw [hhx]; linarith [le_max_left (v x - 1 / 4) 0]
    have h1 : ψ v ≤ ψ (hh + (1 / 4 : ℝ) • 1) := ψ.monotone hle
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [hone] at h1
    linarith only [h1, hvψ, hψw]
  · rw [hhx]
    have : v x ≤ 0 := (hvw x).trans (le_of_eq (hw0 x hx))
    exact max_eq_right (by linarith)
  · change 1 / 4 ≤ v x
    rw [hhx] at hx
    by_contra h; push Not at h
    have : max (v x - 1 / 4) 0 = 0 := max_eq_right (by linarith)
    linarith
  · refine Set.disjoint_left.2 fun x hxD hxZ => ?_
    have h1 : v x ≤ 0 := (hvw x).trans (le_of_eq (hw0 x hxZ))
    have h2 : (1 / 4 : ℝ) ≤ v x := hxD
    linarith

private theorem extraction_step (ψ : ℕ → C(X, ℝ) →P[ℝ] ℝ)
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)] (hμreg : ∀ n, (μ n).Regular)
    (hrep : ∀ n f, ψ n f = ∫ x, f x ∂μ n) (hμ1 : ∀ n, (μ n).real univ = 1)
    (P : ℕ → Finset ℕ) (hPcard : ∀ j, (P j).card = j + 1)
    (hPdis : ∀ j, ∀ a ∈ P j, ∀ b ∈ P j, a ≠ b →
      ∀ w : C(X, ℝ), 0 ≤ w → ∀ r : ℝ, 0 < r →
        ∃ x ∈ Set.Icc 0 w, ψ a x + ψ b (w - x) < r)
    (ρ : StrongDual ℝ C(X, ℝ))
    (hρ : ∀ f, Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i f)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (ρ f)))
    (νρ : Measure X) [IsFiniteMeasure νρ] (hνreg : νρ.Regular) (hνrep : ∀ f, ρ f = ∫ x, f x ∂νρ)
    (hν1 : νρ.real univ = 1)
    {Z : Set X} (hZ : IsClosed Z) (hZρ : νρ.real Z ≤ 1 / 8) (M k : ℕ) :
    ∃ n, M ≤ n ∧ ∃ (h : C(X, ℝ)) (D : Set X), IsClosed D ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      1 / 8 ≤ ψ n h ∧ (∀ x ∈ Z, h x = 0) ∧ (∀ x, 0 < h x → x ∈ D) ∧ Disjoint D Z ∧
      νρ.real D ≤ (1 / 2) ^ (k + 4) := by
  let L : ℕ := 2 ^ (k + 4)
  have hL : 0 < L := by positivity
  obtain ⟨j, hjbig, hsum⟩ :=
    exists_small_mass_block ψ μ hrep P ρ hρ νρ hνreg hνrep hZ hZρ M L
  obtain ⟨e, heS, heZ, heM⟩ :=
    exists_fin_embedding_of_small_sum (P j) (fun i ↦ (μ i).real Z)
      (fun _ ↦ measureReal_nonneg) (hPcard j) hjbig hsum
  obtain ⟨w, hw0, hw01, hψw⟩ := exists_urysohn_norming_off_closed ψ μ hμreg hrep hμ1 e hZ heZ
  have hwnn : (0 : C(X, ℝ)) ≤ w := fun x ↦ (hw01 x).1
  obtain ⟨v, hv0w, hvdis, hvψ⟩ :=
    exists_disjoint_norming_of_forall_exists_complement (fun t ↦ (ψ (e t)).toPositiveLinearMap) hwnn
      (by norm_num : (0 : ℝ) < 1 / 16) fun s t hst ↦
        hPdis j _ (heS s) _ (heS t) (fun h ↦ hst (e.injective h)) w hwnn
  obtain ⟨t, ht⟩ := exists_small_superlevel hL v hvdis νρ hν1
  have hone : ψ (e t) 1 = 1 := by
    rw [hrep]
    change ∫ _x, (1 : ℝ) ∂μ (e t) = 1
    rw [integral_const, smul_eq_mul, mul_one]
    exact hμ1 _
  obtain ⟨h, D, hDc, hh01, hhψ, hhZ, hhD, hdis, hD⟩ :=
    exists_truncated_norming_function (ψ (e t)) hone (hv0w t) hw0 hw01 (hψw t) (hvψ t)
  refine ⟨e t, heM t, h, D, hDc, hh01, hhψ, hhZ, hhD, hdis, ?_⟩
  rw [hD]
  exact ht.trans_eq (by simp [L, one_div, inv_pow])

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem exists_block_average_state (ψ : ℕ → C(X, ℝ) →P[ℝ] ℝ)
    (hone : ∀ n, ψ n 1 = 1) (P : ℕ → Finset ℕ) (hPcard : ∀ j, (P j).card = j + 1) :
    ∃ ρ ∈ OrderUnit.stateSpace (1 : C(X, ℝ)), ∀ f : C(X, ℝ),
      Tendsto (fun j : ℕ ↦ (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i f)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (ρ f)) := by
  let avg (j : ℕ) : StrongDual ℝ C(X, ℝ) :=
    (1 / ((j : ℝ) + 1)) • ∑ i ∈ P j, (ψ i).toContinuousLinearMap
  have havg (j : ℕ) (f : C(X, ℝ)) :
      StrongDual.toWeakDual (avg j) f = (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i f := by
    rw [StrongDual.coe_toWeakDual]
    dsimp only [avg]
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [PositiveContinuousLinearMap.coe_toContinuousLinearMap]
  have havgMem (j : ℕ) : StrongDual.toWeakDual (avg j) ∈ OrderUnit.stateSpace (1 : C(X, ℝ)) :=
    OrderUnit.mem_stateSpace_iff_map_nonneg.2 ⟨fun f hf ↦ by
      rw [havg]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (ψ i).map_nonneg hf), by
      simp only [havg, hone, sum_const, hPcard, nsmul_eq_mul, mul_one]
      push_cast
      field_simp⟩
  have : Nonempty X := by
    by_contra h
    let : IsEmpty X := not_nonempty_iff.mp h
    have hz : (1 : C(X, ℝ)) = 0 := Subsingleton.elim _ _
    have h := hone 0
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hunit := isOrderUnitNorm_continuousMap_one (K := X)
  let U := hyperfilter ℕ
  obtain ⟨ρ, hρmem, hρlim⟩ := hunit.isCompact_stateSpace.ultrafilter_le_nhds
    (U.map (StrongDual.toWeakDual ∘ avg)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (Eventually.of_forall havgMem))
  have hρ' (f : C(X, ℝ)) : Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) * ∑ i ∈ P j, ψ i f)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (ρ f)) := by
    rw [Ultrafilter.coe_map] at hρlim
    simpa only [Function.comp_def, id_eq, havg] using
      (WeakDual.continuous_eval continuous_id f).continuousAt.tendsto.comp hρlim
  exact ⟨ρ, hρmem, hρ'⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem inf_eq_zero_of_pointwise (f g : C(X, ℝ)) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ∀ x, f x = 0 ∨ g x = 0) : f ⊓ g = 0 := by
  ext x
  rw [ContinuousMap.inf_apply, continuousMap_zero_eval]
  rcases h x with h' | h'
  · rw [h']
    exact min_eq_left (hg x)
  · rw [h']
    exact min_eq_right (hf x)

omit [CompactSpace X] [T2Space X] [BorelSpace X] in
private theorem iterate_extraction (ψ : ℕ → C(X, ℝ) →P[ℝ] ℝ) (νρ : Measure X)
    (step : ∀ (Z : Set X) (M k : ℕ), ∃ (n : ℕ) (h : C(X, ℝ)) (D : Set X),
      (IsClosed Z ∧ νρ.real Z ≤ 1 / 8) → (M ≤ n ∧ IsClosed D ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
        1 / 8 ≤ ψ n h ∧ (∀ x ∈ Z, h x = 0) ∧ (∀ x, 0 < h x → x ∈ D) ∧ Disjoint D Z ∧
        νρ.real D ≤ (1 / 2) ^ (k + 4))) :
    ∃ (σ : ℕ → ℕ) (h : ℕ → C(X, ℝ)), StrictMono σ ∧ (∀ m x, 0 ≤ h m x ∧ h m x ≤ 1) ∧
      (∀ i j, i ≠ j → h i ⊓ h j = 0) ∧ ∀ m, 1 / 8 ≤ ψ (σ m) (h m) := by
  choose nf hf Df hprop using step
  set seq : ℕ → Set X × ℕ := fun m =>
    Nat.rec ((∅ : Set X), 0) (fun m p => (p.1 ∪ Df p.1 p.2 m, nf p.1 p.2 m + 1)) m
  have hseq0 : seq 0 = (∅, 0) := rfl
  have hseqs : ∀ m, seq (m + 1) =
      ((seq m).1 ∪ Df (seq m).1 (seq m).2 m, nf (seq m).1 (seq m).2 m + 1) := fun m => rfl
  have hinv : ∀ m, IsClosed (seq m).1 ∧ νρ.real (seq m).1 ≤ 1 / 8 - (1 / 2) ^ (m + 3) := by
    intro m
    induction m with
    | zero => rw [hseq0]; simp only [isClosed_empty, measureReal_empty, true_and]; norm_num
    | succ m ih =>
      have hZ : IsClosed (seq m).1 ∧ νρ.real (seq m).1 ≤ 1 / 8 :=
        ⟨ih.1, ih.2.trans (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 3)])⟩
      have hp := hprop (seq m).1 (seq m).2 m hZ
      rw [hseqs]
      refine ⟨ih.1.union hp.2.1, ?_⟩
      have h1 := measureReal_union_le (μ := νρ) (seq m).1 (Df (seq m).1 (seq m).2 m)
      have h2 : (1 / 2 : ℝ) ^ (m + 3) = 2 * (1 / 2) ^ (m + 1 + 3) := by ring
      have h3 := hp.2.2.2.2.2.2.2
      have h4 : (1 / 2 : ℝ) ^ (m + 4) = (1 / 2) ^ (m + 1 + 3) := by ring_nf
      linarith only [ih.2, h1, h2, h3, h4]
  have hZ : ∀ m, IsClosed (seq m).1 ∧ νρ.real (seq m).1 ≤ 1 / 8 := fun m =>
    ⟨(hinv m).1, (hinv m).2.trans (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 3)])⟩
  set σ : ℕ → ℕ := fun m => nf (seq m).1 (seq m).2 m
  set H : ℕ → C(X, ℝ) := fun m => hf (seq m).1 (seq m).2 m
  set D : ℕ → Set X := fun m => Df (seq m).1 (seq m).2 m
  have hP := fun m => hprop (seq m).1 (seq m).2 m (hZ m)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun m => by
    have h1 : (seq (m + 1)).2 ≤ σ (m + 1) := (hP (m + 1)).1
    have h2 : (seq (m + 1)).2 = σ m + 1 := by rw [hseqs]
    omega
  have hZmono : Monotone fun m => (seq m).1 := monotone_nat_of_le_succ fun m => by
    change (seq m).1 ⊆ (seq (m + 1)).1
    rw [hseqs]; exact Set.subset_union_left
  have hDZ : ∀ m m', m < m' → D m ⊆ (seq m').1 := fun m m' hmm' => by
    refine subset_trans ?_ (hZmono (Nat.succ_le_of_lt hmm'))
    change Df (seq m).1 (seq m).2 m ⊆ (seq (m + 1)).1
    rw [hseqs]; exact Set.subset_union_right
  refine ⟨σ, H, hσ, fun m x => (hP m).2.2.1 x, fun i j hij => ?_, fun m => (hP m).2.2.2.1⟩
  have key : ∀ a b, a < b → ∀ x, H a x = 0 ∨ H b x = 0 := by
    intro a b hab x
    by_cases hx : 0 < H a x
    · right
      exact (hP b).2.2.2.2.1 x (hDZ a b hab ((hP a).2.2.2.2.2.1 x hx))
    · left
      exact le_antisymm (not_lt.1 hx) ((hP a).2.2.1 x).1
  apply inf_eq_zero_of_pointwise _ _ (fun x ↦ ((hP i).2.2.1 x).1) (fun x ↦ ((hP j).2.2.1 x).1)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact fun x ↦ (key j i h x).symm

/-- **Infinite disjoint extraction in `C(X)`.** A finitely disjoint sequence of positive
functionals with `ψ_n(1) = 1` has a subsequence `ψ_{σ m}` and pairwise disjoint `h_m ∈ [0, 1]`
with `ψ_{σ m}(h_m) ≥ 1/8`. -/
theorem exists_disjoint_norming_continuousMap (ψ : ℕ → C(X, ℝ) →P[ℝ] ℝ)
    (hone : ∀ n, ψ n 1 = 1)
    (hfd : ∀ N : ℕ, ∃ P : Finset ℕ, P.card = N ∧ Set.Pairwise (P : Set ℕ)
      (fun a b ↦ ∀ w : C(X, ℝ), 0 ≤ w → ∀ r : ℝ, 0 < r →
        ∃ x ∈ Set.Icc 0 w, ψ a x + ψ b (w - x) < r)) :
    ∃ (σ : ℕ → ℕ) (h : ℕ → C(X, ℝ)), StrictMono σ ∧ (∀ m x, 0 ≤ h m x ∧ h m x ≤ 1) ∧
      (∀ i j, i ≠ j → h i ⊓ h j = 0) ∧ ∀ m, 1 / 8 ≤ ψ (σ m) (h m) := by
  classical
  -- blocks
  choose P hPcard hPdis using fun j : ℕ => hfd (j + 1)
  have hrep (n : ℕ) := (ψ n).toContinuousLinearMap.toLinearMap
    |>.exists_isProbabilityMeasure_integral_eq_div (by
      change 0 < ψ n 1
      rw [hone]
      exact zero_lt_one)
      (fun _ hf ↦ (ψ n).map_nonneg hf)
  choose μ hμprob hμreg hμrep using hrep
  let : ∀ n, IsProbabilityMeasure (μ n) := hμprob
  have hrep' (n : ℕ) (f : C(X, ℝ)) : ψ n f = ∫ x, f x ∂μ n := by
    simpa [hone] using (hμrep n f).symm
  have hμ1 (n : ℕ) : (μ n).real univ = 1 := by simp
  obtain ⟨ρ, hρmem, hρ'⟩ := exists_block_average_state ψ hone P hPcard
  have hρ1 := OrderUnit.apply_eq_one_of_mem_stateSpace hρmem
  obtain ⟨νρ, hνprob, hνreg, hνrep⟩ :=
    (WeakDual.toStrongDual ρ).toLinearMap.exists_isProbabilityMeasure_integral_eq_div
      (by simp [WeakDual.toStrongDual_apply, hρ1])
      (fun _ hf ↦ OrderUnit.map_nonneg_of_mem_stateSpace hρmem hf)
  let : IsProbabilityMeasure νρ := hνprob
  have hνrep' (f : C(X, ℝ)) : ρ f = ∫ x, f x ∂νρ := by
    simpa [WeakDual.toStrongDual_apply, hρ1] using (hνrep f).symm
  have hν1 : νρ.real univ = 1 := by simp
  -- the step as a total function
  have step : ∀ (Z : Set X) (M k : ℕ), ∃ (n : ℕ) (h : C(X, ℝ)) (D : Set X),
      (IsClosed Z ∧ νρ.real Z ≤ 1 / 8) → (M ≤ n ∧ IsClosed D ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
        1 / 8 ≤ ψ n h ∧ (∀ x ∈ Z, h x = 0) ∧ (∀ x, 0 < h x → x ∈ D) ∧ Disjoint D Z ∧
        νρ.real D ≤ (1 / 2) ^ (k + 4)) := by
    intro Z M k
    by_cases hZ : IsClosed Z ∧ νρ.real Z ≤ 1 / 8
    · obtain ⟨n, hn, h, D, hD⟩ := extraction_step ψ μ hμreg hrep' hμ1 P hPcard hPdis
        (WeakDual.toStrongDual ρ) hρ' νρ hνreg hνrep' hν1 hZ.1 hZ.2 M k
      exact ⟨n, h, D, fun _ => ⟨hn, hD⟩⟩
    · exact ⟨0, 0, ∅, fun h => absurd h hZ⟩
  exact iterate_extraction ψ νρ step

end TauCeti
