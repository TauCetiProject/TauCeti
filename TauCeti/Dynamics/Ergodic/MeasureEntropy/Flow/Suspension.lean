/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Carrier
import TauCeti.Algebra.AddCircle.Fract
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.BirkhoffSum.SkewProduct
import TauCeti.Dynamics.Ergodic.CircleExtension
import TauCeti.Dynamics.Ergodic.IsomorphicModNull
import TauCeti.Dynamics.Ergodic.MeasureEntropy.CircleExtension
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Factor
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Flow.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.InducedMap
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Abramov's formula for suspension flows

Let `T` be an automorphism of a probability space `(X, μ)` and let `r` be an integrable roof over
it. The time-`t` map of the suspension flow of `T` under `r`, for its normalised invariant
probability, has entropy `|t| * h_μ(T) / ∫ r dμ`
(`TauCeti.measureEntropy_vadd_suspensionProbability`). The same holds for a roof which is only
almost everywhere positive, with the flow built over the carrier
(`TauCeti.measureEntropy_vadd_carrierSuspensionProbability`). The base need not be ergodic, no lower
bound on the roof is needed, the entropies may be infinite, and no regularity of the measurable
space `X` is used.

## Proof

Let `φ` be the time-one map of the flow and `A` the set of points `(x, s)` of the suspension space
with `s < 1`. Let `G` be the circle extension `(x, z) ↦ (T x, z - r x)` of `T` on `X × ℝ / ℤ`, and
`B` the set of its points `(x, z)` whose representative `s ∈ [0, 1)` of `z` has `s < r x`. The map
`(x, s) ↦ (x, s mod 1)` is a bijection from `A` to `B`, and it carries the map induced by `φ`
on `A` to the map induced by `G` on `B`. Indeed, the visits of `φ` to `A` and those of `G` to `B`
along the orbit of `(x, s)` are both indexed by the pairs `(m, k)` for which
`(T^m x, s + k - S_m r x)` is a point of the suspension space at height less than `1`, and two such
pairs are ordered in the same way by `m` and by `k`. Abramov's formula for induced maps, applied to
`φ` and to `G`, gives the ratio of the entropies of `φ` and `G`, and the entropy of the circle
extension `G` is that of `T` (`TauCeti.measureEntropy_circleExtension_prod`).

## Main results

* `TauCeti.measureEntropy_one_vadd_suspensionProbability`: the entropy of the time-one map is
  `h_μ(T) / ∫ r dμ`.
* `TauCeti.measureEntropy_vadd_suspensionProbability`: the entropy of the time-`t` map.
* `TauCeti.measureEntropy_one_vadd_carrierSuspensionProbability`,
  `TauCeti.measureEntropy_vadd_carrierSuspensionProbability`: the same for a roof that is positive
  almost everywhere.

## References

* L. M. Abramov, *On the entropy of a flow*, Dokl. Akad. Nauk SSSR 128 (1959), 873–875.
-/

public section

open MeasureTheory Set Filter Function ProbabilityTheory
open scoped ENNReal

namespace TauCeti

open SuspensionSpace

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {r : X → ℝ} {μ : Measure X}
  {h : IsSuspensionRoof T r}

/-! ### Visits to the two sections -/

/-- The pairs `(m, k)` for which `(T^m x, s + k - S_m r x)` is a point of the suspension space at
height less than `1`. -/
private structure IsVisit (T : X ≃ᵐ X) (r : X → ℝ) (x : X) (s : ℝ) (m k : ℕ) : Prop where
  nonneg : 0 ≤ s + k - birkhoffSum T r m x
  lt_one : s + k - birkhoffSum T r m x < 1
  lt_roof : s + k - birkhoffSum T r m x < r (T^[m] x)

/-- Two visits are ordered in the same way by the number of steps of `T` and by the time. -/
private theorem IsVisit.lt_of_lt (h : IsSuspensionRoof T r) {x : X} {s : ℝ} {m k m' k' : ℕ}
    (hv : IsVisit T r x s m k) (hv' : IsVisit T r x s m' k') (hm : m < m') : k < k' := by
  have h₁ := monotone_birkhoffSum (T := T) (fun y ↦ (h.pos y).le) x (Nat.succ_le_of_lt hm)
  have h₂ := hv.lt_roof
  have h₃ := hv'.nonneg
  simp only [Nat.succ_eq_add_one, birkhoffSum_succ_apply] at h₁
  have : (k : ℝ) < k' := by linarith
  exact_mod_cast this

private theorem IsVisit.lt_iff_lt (h : IsSuspensionRoof T r) {x : X} {s : ℝ} {m k m' k' : ℕ}
    (hv : IsVisit T r x s m k) (hv' : IsVisit T r x s m' k') : m < m' ↔ k < k' := by
  refine ⟨hv.lt_of_lt h hv', fun hk ↦ ?_⟩
  rcases lt_trichotomy m m' with hm | rfl | hm
  · exact hm
  · have h₁ := hv.nonneg
    have h₂ := hv'.lt_one
    have h₃ : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hk
    linarith
  · exact absurd (hv'.lt_of_lt h hv hm) hk.asymm

/-- The visits along the flow. -/
private theorem toProd_proj_of_isVisit {x : X} {s : ℝ} {m k : ℕ} (hv : IsVisit T r x s m k) :
    (proj h (x, s + k)).toProd = (T^[m] x, s + k - birkhoffSum T r m x) := by
  rw [proj_eq_mk (n := m) (by
    rw [birkhoffSumInt_natCast_apply, T.toEquiv_zpow_natCast_apply]
    exact ⟨hv.nonneg, hv.lt_roof⟩), toProd_mk, birkhoffSumInt_natCast_apply,
    T.toEquiv_zpow_natCast_apply, MeasurableEquiv.coe_toEquiv]

/-- The points of the suspension space at height less than `1`. -/
private def lowSection (h : IsSuspensionRoof T r) : Set (SuspensionSpace h) :=
  {q | q.toProd.2 < 1}

private theorem mem_lowSection_iff {q : SuspensionSpace h} :
    q ∈ lowSection h ↔ q.toProd.2 < 1 := Iff.rfl

/-- The projection of `(x, s)` for `s ≥ 0`, together with the bounds which say that it is a point
of the suspension space. -/
private theorem exists_toProd_proj_eq_and_bounds (h : IsSuspensionRoof T r) (x : X) {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ m : ℕ, (proj h (x, s)).toProd = (T^[m] x, s - birkhoffSum T r m x) ∧
      0 ≤ s - birkhoffSum T r m x ∧ s - birkhoffSum T r m x < r (T^[m] x) := by
  obtain ⟨m, hm⟩ := exists_toProd_proj_eq (h := h) (x := x) hs
  exact ⟨m, hm, by simpa only [hm] using (proj h (x, s)).snd_nonneg,
    by simpa only [hm] using (proj h (x, s)).snd_lt⟩

private theorem iterate_one_vadd (k : ℕ) (q : SuspensionSpace h) :
    ((1 : ℝ) +ᵥ · : SuspensionSpace h → SuspensionSpace h)^[k] q =
      proj h (q.toProd.1, q.toProd.2 + k) := by
  rw [vadd_iterate_apply, nsmul_eq_mul, mul_one, vadd_def]

private theorem iterate_mem_lowSection_iff {q : SuspensionSpace h} {k : ℕ} :
    ((1 : ℝ) +ᵥ · : SuspensionSpace h → SuspensionSpace h)^[k] q ∈ lowSection h ↔
      ∃ m, IsVisit T r q.toProd.1 q.toProd.2 m k := by
  rw [iterate_one_vadd]
  refine ⟨fun hk ↦ ?_, fun ⟨m, hv⟩ ↦ ?_⟩
  · obtain ⟨m, hm, h₁, h₂⟩ := exists_toProd_proj_eq_and_bounds h q.toProd.1
      (add_nonneg q.snd_nonneg k.cast_nonneg)
    rw [mem_lowSection_iff, hm] at hk
    exact ⟨m, h₁, hk, h₂⟩
  · rw [mem_lowSection_iff, toProd_proj_of_isVisit hv]
    exact hv.lt_one

/-- Every orbit of the time-one map meets the low section at a positive time. -/
private theorem exists_pos_iterate_mem_lowSection (q : SuspensionSpace h) :
    ∃ k, 0 < k ∧
      ((1 : ℝ) +ᵥ · : SuspensionSpace h → SuspensionSpace h)^[k] q ∈ lowSection h := by
  -- Take the first integer time after the crossing of the roof above `q`.
  have hpos : 0 < r q.toProd.1 - q.toProd.2 := sub_pos.2 q.snd_lt
  have h₁ := Nat.le_ceil (r q.toProd.1 - q.toProd.2)
  have h₂ := Nat.ceil_lt_add_one hpos.le
  refine ⟨⌈r q.toProd.1 - q.toProd.2⌉₊, Nat.ceil_pos.2 hpos, ?_⟩
  set k := ⌈r q.toProd.1 - q.toProd.2⌉₊
  obtain ⟨m, hm, -, hlt⟩ := exists_toProd_proj_eq_and_bounds h q.toProd.1
    (add_nonneg q.snd_nonneg k.cast_nonneg)
  have hm0 : 1 ≤ m := by
    rw [Nat.one_le_iff_ne_zero]
    rintro rfl
    simp only [birkhoffSum_zero, Pi.zero_apply, iterate_zero, id_eq, sub_zero] at hlt
    linarith
  have h₃ := monotone_birkhoffSum (T := T) (fun y ↦ (h.pos y).le) q.toProd.1 hm0
  simp only [birkhoffSum_one] at h₃
  rw [iterate_one_vadd, mem_lowSection_iff, hm]
  dsimp only
  linarith

/-! ### The circle extension -/

/-- The circle extension `(x, z) ↦ (T x, z - r x)` of the base. -/
private def circleExt (T : X ≃ᵐ X) (r : X → ℝ) (p : X × UnitAddCircle) : X × UnitAddCircle :=
  (T p.1, ((-r p.1 : ℝ) : UnitAddCircle) + p.2)

/-- The points `(x, z)` whose representative in `[0, 1)` is under the roof. -/
private def circleSection (r : X → ℝ) : Set (X × UnitAddCircle) :=
  {p | (AddCircle.equivIco 1 0 p.2 : ℝ) < r p.1}

/-- `circleExt T r` as an explicit map, the form in which general results on circle extensions are
stated. -/
private theorem circleExt_eq (T : X ≃ᵐ X) (r : X → ℝ) :
    circleExt T r = fun p ↦ (T p.1, ((-r p.1 : ℝ) : UnitAddCircle) + p.2) := rfl

/-- Reduction modulo `1` commutes with Birkhoff sums. -/
private theorem coe_birkhoffSum {α : Type*} (T : α → α) (g : α → ℝ) (m : ℕ) (x : α) :
    ((birkhoffSum T g m x : ℝ) : UnitAddCircle) =
      birkhoffSum T (fun x ↦ (g x : UnitAddCircle)) m x := by
  have := map_birkhoffSum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) T g m x
  simpa only [QuotientAddGroup.coe_mk', comp_def] using this

private theorem iterate_circleExt (m : ℕ) (x : X) (s : ℝ) :
    (circleExt T r)^[m] (x, (s : UnitAddCircle)) =
      (T^[m] x, ((s - birkhoffSum T r m x : ℝ) : UnitAddCircle)) := by
  have hsum : birkhoffSum T (fun x ↦ ((-r x : ℝ) : UnitAddCircle)) m x =
      ((-birkhoffSum T r m x : ℝ) : UnitAddCircle) := by
    simp only [← birkhoffSum_neg_apply, coe_birkhoffSum, Pi.neg_apply]
  rw [circleExt_eq, iterate_skewProduct T fun x ↦ ((-r x : ℝ) : UnitAddCircle), hsum,
    ← AddCircle.coe_add, neg_add_eq_sub]

/-- An integer may be added to the height, since the fibres are circles of length `1`. -/
private theorem iterate_circleExt_add_natCast (m k : ℕ) (x : X) (s : ℝ) :
    (circleExt T r)^[m] (x, (s : UnitAddCircle)) =
      (T^[m] x, ((s + k - birkhoffSum T r m x : ℝ) : UnitAddCircle)) := by
  have hk : ((k : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by simp⟩
  rw [iterate_circleExt, add_sub_right_comm, AddCircle.coe_add, hk, add_zero]

private theorem iterate_circleExt_mem_iff (h : IsSuspensionRoof T r) {x : X} {s : ℝ}
    (hs : s < 1) {m : ℕ} :
    (circleExt T r)^[m] (x, (s : UnitAddCircle)) ∈ circleSection r ↔
      ∃ k, IsVisit T r x s m k := by
  refine ⟨fun hm ↦ ?_, fun ⟨k, hv⟩ ↦ ?_⟩
  · rw [iterate_circleExt, circleSection, mem_ofPred_eq, AddCircle.coe_equivIco_one_apply_coe] at hm
    dsimp only at hm
    have hS := birkhoffSum_nonneg (T := T) (fun y ↦ (h.pos y).le) m x
    have hfl : ⌊s - birkhoffSum T r m x⌋ ≤ 0 :=
      Int.lt_add_one_iff.1 (Int.floor_lt.2 (by push_cast; linarith))
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hfl)
    have hfr : Int.fract (s - birkhoffSum T r m x) = s + k - birkhoffSum T r m x := by
      have : (k : ℝ) = -(⌊s - birkhoffSum T r m x⌋ : ℝ) := by exact_mod_cast hk.symm
      rw [Int.fract, this]
      ring
    exact ⟨k, hfr ▸ Int.fract_nonneg _, hfr ▸ Int.fract_lt_one _, hfr ▸ hm⟩
  · rw [iterate_circleExt_add_natCast m k, circleSection, mem_ofPred_eq,
      AddCircle.equivIco_coe_of_mem ⟨hv.nonneg, by simpa using hv.lt_one⟩]
    exact hv.lt_roof

/-- Every orbit of the circle extension meets the section. -/
private theorem exists_iterate_mem_circleSection (h : IsSuspensionRoof T r)
    (p : X × UnitAddCircle) : ∃ m, (circleExt T r)^[m] p ∈ circleSection r := by
  obtain ⟨x, z⟩ := p
  obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico z
  obtain ⟨m, -, h₁, h₂⟩ := exists_toProd_proj_eq_and_bounds h x hs.1
  have hS := birkhoffSum_nonneg (T := T) (fun y ↦ (h.pos y).le) m x
  exact ⟨m, (iterate_circleExt_mem_iff h hs.2).2 ⟨0, by simpa using h₁,
    by simp only [Nat.cast_zero, add_zero]; linarith [hs.2], by simpa using h₂⟩⟩

/-! ### The two induced maps -/

/-- The map `(x, s) ↦ (x, s mod 1)`. -/
private noncomputable def toCircle (q : SuspensionSpace h) : X × UnitAddCircle :=
  (q.toProd.1, (q.toProd.2 : UnitAddCircle))

/-- `toCircle` factors through the inclusion of the suspension space in `X × ℝ`. -/
private theorem toCircle_eq :
    (toCircle : SuspensionSpace h → X × UnitAddCircle) = Prod.map id (↑) ∘ toProd := rfl

/-- The map sending `(x, z)` to the projection of `(x, s)`, for the representative `s ∈ [0, 1)`
of `z`. -/
private noncomputable def ofCircle (h : IsSuspensionRoof T r) (p : X × UnitAddCircle) :
    SuspensionSpace h :=
  proj h (p.1, (AddCircle.equivIco 1 0 p.2 : ℝ))

private theorem ofCircle_toCircle {q : SuspensionSpace h} (hq : q ∈ lowSection h) :
    ofCircle h (toCircle q) = q := by
  rw [ofCircle, toCircle, AddCircle.equivIco_coe_of_mem
    ⟨q.snd_nonneg, by simpa using mem_lowSection_iff.1 hq⟩, Prod.mk.eta, proj_toProd]

private theorem toCircle_mem {q : SuspensionSpace h} (hq : q ∈ lowSection h) :
    toCircle q ∈ circleSection r := by
  rw [toCircle, circleSection, mem_ofPred_eq, AddCircle.equivIco_coe_of_mem
    ⟨q.snd_nonneg, by simpa using mem_lowSection_iff.1 hq⟩]
  exact q.snd_lt

private theorem toProd_ofCircle {p : X × UnitAddCircle} (hp : p ∈ circleSection r) :
    (ofCircle h p).toProd = (p.1, (AddCircle.equivIco 1 0 p.2 : ℝ)) := by
  have hs := (AddCircle.equivIco (1 : ℝ) 0 p.2).property
  have := toProd_proj_of_isVisit (h := h) (x := p.1) (s := (AddCircle.equivIco 1 0 p.2 : ℝ))
    (m := 0) (k := 0) ⟨by simpa using hs.1, by simpa using hs.2, by simpa [circleSection] using hp⟩
  simpa [ofCircle] using this

private theorem toCircle_ofCircle {p : X × UnitAddCircle} (hp : p ∈ circleSection r) :
    toCircle (ofCircle h p) = p := by
  rw [toCircle, toProd_ofCircle hp]
  exact Prod.ext rfl AddCircle.coe_equivIco

/-- The time-one map of the flow and the circle extension induce the same map on their
sections. -/
private theorem toCircle_inducedMap {q : SuspensionSpace h} (hq : q ∈ lowSection h) :
    toCircle (inducedMap ((1 : ℝ) +ᵥ ·) (lowSection h) q) =
      inducedMap (circleExt T r) (circleSection r) (toCircle q) := by
  classical
  have hex := exists_pos_iterate_mem_lowSection q
  obtain ⟨hk, hkA⟩ := Nat.find_spec hex
  have hmin (i : ℕ) (hi : 0 < i) (hik : i < Nat.find hex) :
      ((1 : ℝ) +ᵥ · : SuspensionSpace h → SuspensionSpace h)^[i] q ∉ lowSection h :=
    fun hmem ↦ Nat.find_min hex hik ⟨hi, hmem⟩
  set k := Nat.find hex
  obtain ⟨m, hv⟩ := iterate_mem_lowSection_iff.1 hkA
  have hv0 : IsVisit T r q.toProd.1 q.toProd.2 0 0 :=
    ⟨by simpa using q.snd_nonneg, by simpa using mem_lowSection_iff.1 hq, by simpa using q.snd_lt⟩
  have hm : 0 < m := (hv0.lt_iff_lt h hv).2 hk
  have hq1 : q.toProd.2 < 1 := mem_lowSection_iff.1 hq
  have hG : inducedMap (circleExt T r) (circleSection r) (toCircle q) =
      (circleExt T r)^[m] (toCircle q) := by
    refine inducedMap_eq_iterate_of_first_return hm
      ((iterate_circleExt_mem_iff h hq1).2 ⟨k, hv⟩) fun i hi him hmem ↦ ?_
    obtain ⟨k', hv'⟩ := (iterate_circleExt_mem_iff h hq1).1 hmem
    exact hmin k' ((hv0.lt_iff_lt h hv').1 hi) ((hv'.lt_iff_lt h hv).1 him)
      (iterate_mem_lowSection_iff.2 ⟨i, hv'⟩)
  rw [inducedMap_eq_iterate_of_first_return hk hkA hmin, hG, toCircle, toCircle,
    iterate_circleExt_add_natCast m k, iterate_one_vadd, toProd_proj_of_isVisit hv]

private theorem measurable_toCircle : Measurable (toCircle : SuspensionSpace h → _) :=
  measurable_toProd.fst.prodMk (AddCircle.measurable_mk'.comp measurable_toProd.snd)

private theorem measurable_ofCircle : Measurable (ofCircle h) :=
  measurable_proj.comp
    (measurable_fst.prodMk ((AddCircle.measurable_coe_equivIco 0).comp measurable_snd))

private theorem measurableSet_lowSection : MeasurableSet (lowSection h) :=
  measurableSet_lt measurable_toProd.snd measurable_const

private theorem measurableSet_circleSection (hr : Measurable r) :
    MeasurableSet (circleSection r) :=
  measurableSet_lt ((AddCircle.measurable_coe_equivIco 0).comp measurable_snd)
    (hr.comp measurable_fst)

/-- The identification of the two sections preserves the measures. -/
private theorem measurePreserving_toCircle [SFinite μ] (h : IsSuspensionRoof T r) :
    MeasurePreserving toCircle ((suspensionMeasure h μ).restrict (lowSection h))
      ((μ.prod AddCircle.haarAddCircle).restrict (circleSection r)) := by
  have hB := measurableSet_circleSection h.measurable
  have h1 : MeasurableSet {p : X × ℝ | p.2 < 1} := measurableSet_lt measurable_snd measurable_const
  -- The projection `ℝ → ℝ / ℤ` on `[0, 1)`, times the identity of `X`.
  have hmk : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ico 0 1))
      AddCircle.haarAddCircle := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact UnitAddCircle.measurePreserving_coe_Icc
  have hJm := (MeasurePreserving.id μ).prod hmk
  have hJ := hJm.restrict_preimage hB
  have hprod : μ.prod (volume.restrict (Ico (0 : ℝ) 1)) =
      (μ.prod volume).restrict (univ ×ˢ Ico 0 1) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hset : (Prod.map id ((↑) : ℝ → UnitAddCircle) ⁻¹' circleSection r) ∩ univ ×ˢ Ico 0 1 =
      {p : X × ℝ | p.2 < 1} ∩ {p | 0 ≤ p.2 ∧ p.2 < r p.1} := by
    ext ⟨x, s⟩
    by_cases hs : s ∈ Ico (0 : ℝ) 1
    · simp only [circleSection, mem_inter_iff, mem_preimage, mem_ofPred_eq, Prod.map_apply, id_eq,
        AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hs), mem_prod,
        mem_univ, hs, and_true, hs.1, hs.2, true_and]
    · simp only [mem_inter_iff, mem_prod, mem_univ, hs, and_false, false_iff, mem_ofPred_eq]
      exact fun hs' ↦ hs ⟨hs'.2.1, hs'.1⟩
  rw [hprod, Measure.restrict_restrict (hJm.measurable hB), hset] at hJ
  have htoProd : MeasurePreserving toProd ((suspensionMeasure h μ).restrict (lowSection h))
      ((μ.prod volume).restrict ({p : X × ℝ | p.2 < 1} ∩ {p | 0 ≤ p.2 ∧ p.2 < r p.1})) := by
    refine ⟨measurable_toProd, ?_⟩
    rw [← Measure.restrict_restrict h1, ← map_toProd_suspensionMeasure (h := h),
      Measure.restrict_map measurable_toProd h1, lowSection, preimage_ofPred_eq]
  rw [toCircle_eq]
  exact hJ.comp htoProd

/-! ### Abramov's formula -/

/-- The mass of the low section. -/
private theorem suspensionProbability_lowSection [SFinite μ] (hr : Integrable r μ) :
    suspensionProbability h μ (lowSection h) = (ENNReal.ofReal (∫ x, r x ∂μ))⁻¹ *
      μ.prod AddCircle.haarAddCircle (circleSection r) := by
  have hAB : suspensionMeasure h μ (lowSection h) =
      μ.prod AddCircle.haarAddCircle (circleSection r) := by
    simpa using (measurePreserving_toCircle (μ := μ) h).measure_preimage (s := univ)
      MeasurableSet.univ.nullMeasurableSet
  rw [suspensionProbability_eq hr, smul_apply, smul_eq_mul, hAB]

private theorem ofReal_integral_ne_zero [NeZero μ] (h : IsSuspensionRoof T r)
    (hr : Integrable r μ) : ENNReal.ofReal (∫ x, r x ∂μ) ≠ 0 := by
  rw [← suspensionMeasure_univ_eq_ofReal_integral (h := h) hr]
  exact suspensionMeasure_univ_ne_zero

/-- The identification of the two sections preserves the normalised measures. -/
private theorem measurePreserving_toCircle_cond [SFinite μ] [NeZero μ] (h : IsSuspensionRoof T r)
    (hr : Integrable r μ) :
    MeasurePreserving toCircle (suspensionProbability h μ)[|lowSection h]
      (μ.prod AddCircle.haarAddCircle)[|circleSection r] := by
  have hc0 := ofReal_integral_ne_zero h hr
  have hcond : (suspensionProbability h μ)[|lowSection h] =
      (μ.prod AddCircle.haarAddCircle (circleSection r))⁻¹ •
        (suspensionMeasure h μ).restrict (lowSection h) := by
    rw [ProbabilityTheory.cond, suspensionProbability_lowSection hr, suspensionProbability_eq hr,
      Measure.restrict_smul, smul_smul, ENNReal.mul_inv (.inl (by simp)) (.inl (by simp [hc0])),
      inv_inv, mul_right_comm (ENNReal.ofReal _),
      ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  rw [hcond, ProbabilityTheory.cond]
  exact (measurePreserving_toCircle h).smul_measure _

/-- The maps induced by the time-one map and by the circle extension on the two sections have the
same entropy. -/
private theorem measureEntropy_inducedMap_lowSection [IsProbabilityMeasure μ]
    (h : IsSuspensionRoof T r) (hT : MeasurePreserving T μ μ) (hr : Integrable r μ) :
    measureEntropy (suspensionProbability h μ)[|lowSection h]
        (inducedMap ((1 : ℝ) +ᵥ ·) (lowSection h)) =
      measureEntropy (μ.prod AddCircle.haarAddCircle)[|circleSection r]
        (inducedMap (circleExt T r) (circleSection r)) := by
  have hπ := isProbabilityMeasure_suspensionProbability (h := h) hr
  have := vaddInvariantMeasure_suspensionProbability h hT
  have hA := measurableSet_lowSection (h := h)
  have hB := measurableSet_circleSection h.measurable
  have hUA := measurePreserving_inducedMap_smul
    (measurePreserving_vadd (1 : ℝ) (suspensionProbability h μ)) hA
  have hG : MeasurePreserving (circleExt T r) (μ.prod AddCircle.haarAddCircle)
      (μ.prod AddCircle.haarAddCircle) :=
    circleExt_eq T r ▸
      measurePreserving_circleExtension hT (AddCircle.measurable_mk'.comp h.measurable.neg)
  have hUB := measurePreserving_inducedMap_smul hG hB
  have hj := measurePreserving_toCircle_cond h hr
  have hAae := ae_cond_mem (μ := suspensionProbability h μ) hA
  have hBae := ae_cond_mem (μ := μ.prod AddCircle.haarAddCircle) hB
  have hk : MeasurePreserving (ofCircle h) (μ.prod AddCircle.haarAddCircle)[|circleSection r]
      (suspensionProbability h μ)[|lowSection h] := by
    refine ⟨measurable_ofCircle, ?_⟩
    rw [← hj.map_eq, Measure.map_map measurable_ofCircle measurable_toCircle,
      Measure.map_congr (f := ofCircle h ∘ toCircle) (g := id)
        (hAae.mono fun q hq ↦ ofCircle_toCircle hq), Measure.map_id]
  let e : Mod0MeasureIso _ _ _ _ := .ofMeasurePreserving hj hk
    (hAae.mono fun _ hq ↦ ofCircle_toCircle hq) (hBae.mono fun _ hp ↦ toCircle_ofCircle hp)
  have he : e.toFun = toCircle := Mod0MeasureIso.ofMeasurePreserving_toFun ..
  exact ((isIsomorphicModNull_iff_exists_ae hUA.quasiMeasurePreserving).2
    ⟨e, he ▸ hAae.mono fun _ hq ↦ toCircle_inducedMap hq⟩).measureEntropy_eq hUA hUB.measurable

/-- **Abramov's formula for suspension flows, at time one.** Let `T` preserve the probability
measure `μ` and let `r` be an integrable roof over `T`. The time-one map of the suspension flow has
entropy `h_μ(T) / ∫ r dμ` for the normalised suspension measure. -/
theorem measureEntropy_one_vadd_suspensionProbability [IsProbabilityMeasure μ]
    (h : IsSuspensionRoof T r) (hT : MeasurePreserving T μ μ) (hr : Integrable r μ) :
    measureEntropy (suspensionProbability h μ) ((1 : ℝ) +ᵥ · : SuspensionSpace h → _) =
      measureEntropy μ T / ENNReal.ofReal (∫ x, r x ∂μ) := by
  have hπ := isProbabilityMeasure_suspensionProbability (h := h) hr
  have := vaddInvariantMeasure_suspensionProbability h hT
  set π := suspensionProbability h μ
  set A := lowSection h
  set B : Set (X × UnitAddCircle) := circleSection r
  set φ : SuspensionSpace h → SuspensionSpace h := ((1 : ℝ) +ᵥ ·)
  set ν : Measure (X × UnitAddCircle) := μ.prod AddCircle.haarAddCircle
  have hφ : MeasurePreserving φ π π := measurePreserving_vadd (1 : ℝ) π
  have hsatA : π (⋃ n, φ^[n] ⁻¹' A) = 1 := by
    rw [eq_univ_of_forall fun q ↦ mem_iUnion.2
      ((exists_pos_iterate_mem_lowSection q).imp fun _ hk ↦ hk.2), measure_univ]
  have hsatB : ν (⋃ n, (circleExt T r)^[n] ⁻¹' B) = 1 := by
    rw [eq_univ_of_forall fun p ↦ mem_iUnion.2 (exists_iterate_mem_circleSection h p),
      measure_univ]
  have hπA : π A ≠ 0 :=
    hφ.quasiMeasurePreserving.measure_ne_zero_of_iUnion_preimage_iterate (by simp [hsatA])
  have hπAB : π A = (ENNReal.ofReal (∫ x, r x ∂μ))⁻¹ * ν B := suspensionProbability_lowSection hr
  have hνB : ν B ≠ 0 := fun h0 ↦ hπA (by rw [hπAB, h0, mul_zero])
  have hf : Measurable fun x ↦ ((-r x : ℝ) : UnitAddCircle) :=
    AddCircle.measurable_mk'.comp h.measurable.neg
  have hG : MeasurePreserving (circleExt T r) ν ν :=
    circleExt_eq T r ▸ measurePreserving_circleExtension hT hf
  have hGT : measureEntropy ν (circleExt T r) = measureEntropy μ T :=
    circleExt_eq T r ▸ measureEntropy_circleExtension_prod hT hf
  -- Abramov's formula for induced maps, on both sides.
  have hind : measureEntropy π[|A] (inducedMap φ A) =
      measureEntropy ν[|B] (inducedMap (circleExt T r) B) :=
    measureEntropy_inducedMap_lowSection h hT hr
  rw [measureEntropy_inducedMap hφ measurableSet_lowSection hsatA,
    measureEntropy_inducedMap hG (measurableSet_circleSection h.measurable) hsatB, hGT] at hind
  calc measureEntropy π φ
    _ = measureEntropy π φ / π A * π A := (ENNReal.div_mul_cancel hπA (measure_ne_top π A)).symm
    _ = measureEntropy μ T / ν B * ((ENNReal.ofReal (∫ x, r x ∂μ))⁻¹ * ν B) := by rw [hind, hπAB]
    _ = (ENNReal.ofReal (∫ x, r x ∂μ))⁻¹ * (measureEntropy μ T / ν B * ν B) :=
      mul_left_comm _ _ _
    _ = (ENNReal.ofReal (∫ x, r x ∂μ))⁻¹ * measureEntropy μ T := by
      rw [ENNReal.div_mul_cancel hνB (measure_ne_top ν B)]
    _ = measureEntropy μ T / ENNReal.ofReal (∫ x, r x ∂μ) := ENNReal.div_eq_inv_mul.symm

/-- **Abramov's formula for suspension flows.** Let `T` preserve the probability measure `μ` and let
`r` be an integrable roof over `T`. The time-`t` map of the suspension flow has entropy
`|t| * h_μ(T) / ∫ r dμ` for the normalised suspension measure, for every real `t`. -/
theorem measureEntropy_vadd_suspensionProbability [IsProbabilityMeasure μ]
    (h : IsSuspensionRoof T r) (hT : MeasurePreserving T μ μ) (hr : Integrable r μ) (t : ℝ) :
    measureEntropy (suspensionProbability h μ) (t +ᵥ · : SuspensionSpace h → _) =
      ENNReal.ofReal |t| * (measureEntropy μ T / ENNReal.ofReal (∫ x, r x ∂μ)) := by
  have := isProbabilityMeasure_suspensionProbability (h := h) hr
  have := vaddInvariantMeasure_suspensionProbability h hT
  rw [measureEntropy_vadd, measureEntropy_one_vadd_suspensionProbability h hT hr]

/-! ### Roofs that are positive almost everywhere -/

/-- **Abramov's formula for suspension flows, at time one.** Let `T` preserve the probability
measure `μ` and let the measurable roof `r` be integrable and positive almost everywhere. The
time-one map of the suspension flow of `T` under `r` has entropy `h_μ(T) / ∫ r dμ`. -/
theorem measureEntropy_one_vadd_carrierSuspensionProbability [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r) (hpos : ∀ᵐ x ∂μ, 0 < r x)
    (hint : Integrable r μ) :
    measureEntropy (carrierSuspensionProbability T hr μ)
        ((1 : ℝ) +ᵥ · : CarrierSuspensionSpace T hr → _) =
      measureEntropy μ T / ENNReal.ofReal (∫ x, r x ∂μ) := by
  have hae := ae_mem_suspensionCarrier hT hr hpos
  have hs := measurableSet_suspensionCarrier T hr
  have hf := (isFactorMap_subtypeVal_suspensionCarrier hr hae).measurePreserving
  have : IsProbabilityMeasure (μ.comap (Subtype.val : suspensionCarrier T r → X)) :=
    (MeasurableEmbedding.subtypeVal hs).isProbabilityMeasure_comap (by simpa using hae)
  have hMaps : MapsTo T (suspensionCarrier T r) (suspensionCarrier T r) := fun _ ↦
    apply_mem_suspensionCarrier_iff.2
  have hres : ⇑(suspensionCarrierEquiv T r) = hMaps.restrict T _ _ :=
    funext fun x ↦ Subtype.ext (coe_suspensionCarrierEquiv x)
  have hint' : ∫ x : suspensionCarrier T r, (r ∘ Subtype.val) x ∂μ.comap Subtype.val =
      ∫ x, r x ∂μ := hf.integral_comp (.subtypeVal hs) r
  rw [carrierSuspensionProbability_def, measureEntropy_one_vadd_suspensionProbability _
    (measurePreserving_suspensionCarrierEquiv hT hr) (hf.integrable_comp_of_integrable hint),
    hint', hres, measureEntropy_restrict_of_ae_mem hT hs hae hMaps]

/-- **Abramov's formula for suspension flows.** Let `T` preserve the probability measure `μ` and let
the measurable roof `r` be integrable and positive almost everywhere. The time-`t` map of the
suspension flow of `T` under `r` has entropy `|t| * h_μ(T) / ∫ r dμ`, for every real `t`. -/
theorem measureEntropy_vadd_carrierSuspensionProbability [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r) (hpos : ∀ᵐ x ∂μ, 0 < r x)
    (hint : Integrable r μ) (t : ℝ) :
    measureEntropy (carrierSuspensionProbability T hr μ)
        (t +ᵥ · : CarrierSuspensionSpace T hr → _) =
      ENNReal.ofReal |t| * (measureEntropy μ T / ENNReal.ofReal (∫ x, r x ∂μ)) := by
  have := isProbabilityMeasure_carrierSuspensionProbability hr
    (ae_mem_suspensionCarrier hT hr hpos) hint
  have := vaddInvariantMeasure_carrierSuspensionProbability hT hr
  rw [measureEntropy_vadd, measureEntropy_one_vadd_carrierSuspensionProbability hT hr hpos hint]

end TauCeti
