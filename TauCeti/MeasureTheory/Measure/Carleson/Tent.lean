/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Basic
public import TauCeti.MeasureTheory.Measure.Carleson.Cone
public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar.UpperHalfSpace
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Support

/-!
# Tents over sets

Let `X` be a pseudometric space. As in `TauCeti.MeasureTheory.Measure.Carleson.Basic`, the ambient
space for the upper half-space `X × (0, ∞)` is `X × ℝ`. The **tent** over a set `O ⊆ X` is
`T(O) = {(y, t) | 0 < t ∧ B(y, t) ⊆ O}` (`Set.tent`): the points of the upper half-space whose
ball lies in `O`. The set `O` is arbitrary; it need not be open. The measurability of tents and the
two bounds on their measure assume that open subsets of `X` are measurable
(`OpensMeasurableSpace X`).

Tents are the regions in **Carleson's tent bound**: if open subsets of `X` are measurable, `μ` is
doubling with constant `D`, and a measure `ν` on `X × ℝ` is at most `C * μ B` on the Carleson box
over every ball `B`, then `ν (T(O)) ≤ D² * C * μ O` for every `O`. They also enter Carleson's
embedding, through the inclusion `{|F| > s} ⊆ T({N F > s})`, where `N F` is the nontangential
maximal function of `F`, and they are the regions on which the atoms of tent spaces are supported.

The Cauchy–Schwarz inequality and the tent bound for the measure `‖G‖ₑ² dμ dt / t`
(`MeasureTheory.Measure.squareFunctionMeasure`) bound the integral of `‖F‖ₑ * ‖G‖ₑ dμ dt / t` over a
part of a tent.

## Main results

* `Set.tent_iInter`, `Set.tent_inter`: tents commute with nonempty intersections.
* `Set.iUnion_tent_subset`, `Set.union_tent_subset`: a union of tents lies in the tent over the
  union.
* `Set.measurableSet_tent`: if open subsets of `X` are measurable, so is the tent over any set.
* `TauCeti.Carleson.carlesonBox_subset_tent_ball`: the Carleson box over `B(x, r)` lies in the tent
  over `B(x, 2 * r)`.
* `TauCeti.Carleson.isBounded_setOf_not_disjoint_tent_coneAt`: the vertices of the cones of a given
  aperture that meet the tent over a bounded set form a bounded set.
* `TauCeti.IsDoubling.measure_tent_le_of_forall_measure_carlesonBox_le`: the tent bound, from a
  bound on all Carleson boxes, for every doubling measure `μ` on a space whose open sets are
  measurable.
* `TauCeti.IsDoubling.measure_tent_le_carlesonNorm_mul`: the tent bound with the Carleson norm of
  `ν`, for a locally finite doubling measure `μ` that is positive on nonempty open sets, on a space
  whose open sets are measurable.
* `TauCeti.IsDoubling.setLIntegral_enorm_mul_enorm_le_of_subset_tent`,
  `TauCeti.IsDoubling.lintegral_enorm_mul_enorm_le_of_tent`: for a locally finite doubling measure,
  a bound for the integral of `‖F‖ₑ * ‖G‖ₑ dμ dt / t` over a part of a tent, and over `X × ℝ` if
  `‖F ·‖ₑ` vanishes a.e. outside a tent, where `‖F ·‖ₑ` and `‖G ·‖ₑ` are a.e. measurable.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Set

variable {X : Type*} [PseudoMetricSpace X]

/-- The **tent** over a set `O ⊆ X`: `T(O) = {(y, t) | 0 < t ∧ B(y, t) ⊆ O}`. -/
def tent (O : Set X) : Set (X × ℝ) :=
  {p : X × ℝ | 0 < p.2 ∧ ball p.1 p.2 ⊆ O}

/-- Unfolding lemma for `Set.tent`. -/
theorem tent_def (O : Set X) : tent O = {p : X × ℝ | 0 < p.2 ∧ ball p.1 p.2 ⊆ O} := (rfl)

/-- Membership characterization for `Set.tent`. -/
@[simp]
theorem mem_tent {O : Set X} {p : X × ℝ} : p ∈ tent O ↔ 0 < p.2 ∧ ball p.1 p.2 ⊆ O := Iff.rfl

/-- The tent over `O` lies in the part `O × (0, ∞)` of the upper half-space above `O`. -/
theorem tent_subset_prod (O : Set X) : tent O ⊆ O ×ˢ Ioi 0 := fun _ hp =>
  have h := mem_tent.1 hp
  mem_prod.2 ⟨h.2 (mem_ball_self h.1), mem_Ioi.2 h.1⟩

/-- The tent over the empty set is empty. -/
@[simp]
theorem tent_empty : tent (∅ : Set X) = ∅ :=
  subset_empty_iff.1 <| by simpa only [empty_prod] using tent_subset_prod (∅ : Set X)

/-- The tent over the whole space is the open upper half-space `X × (0, ∞)`. -/
@[simp]
theorem tent_univ : tent (univ : Set X) = univ ×ˢ Ioi 0 := by
  ext p
  simp

/-- Tents are monotone in the base set. -/
@[gcongr]
theorem tent_mono {O₁ O₂ : Set X} (h : O₁ ⊆ O₂) : tent O₁ ⊆ tent O₂ := fun _ hp =>
  mem_tent.2 ⟨(mem_tent.1 hp).1, (mem_tent.1 hp).2.trans h⟩

/-- The tent over the intersection of a nonempty family of sets is the intersection of the tents.
For the empty family the left side is the upper half-space and the right side is all of `X × ℝ`. -/
@[simp]
theorem tent_iInter {ι : Sort*} [Nonempty ι] (O : ι → Set X) :
    tent (⋂ i, O i) = ⋂ i, tent (O i) := by
  ext p
  simp only [mem_tent, mem_iInter, subset_iInter_iff, forall_and, forall_const]

/-- The tent over the intersection of two sets is the intersection of the two tents. -/
@[simp]
theorem tent_inter (O₁ O₂ : Set X) : tent (O₁ ∩ O₂) = tent O₁ ∩ tent O₂ := by
  ext p
  simp only [mem_tent, mem_inter_iff, subset_inter_iff]
  exact and_and_left

/-- The union of the tents over a family of sets lies in the tent over the union. The inclusion can
be strict: a ball may lie in the union without lying in one member of the family. -/
theorem iUnion_tent_subset {ι : Sort*} (O : ι → Set X) : ⋃ i, tent (O i) ⊆ tent (⋃ i, O i) :=
  iUnion_subset fun i => tent_mono (subset_iUnion O i)

/-- The union of two tents lies in the tent over the union. -/
theorem union_tent_subset (O₁ O₂ : Set X) : tent O₁ ∪ tent O₂ ⊆ tent (O₁ ∪ O₂) :=
  union_subset (tent_mono subset_union_left) (tent_mono subset_union_right)

/-- If open subsets of `X` are measurable, then the tent over any set `O`, measurable or not, is
measurable: it is the intersection of the open upper half-space with the closed set of all `(y, t)`
such that `t ≤ d(z, y)` for every `z ∉ O`. -/
@[simp, measurability]
theorem measurableSet_tent [MeasurableSpace X] [OpensMeasurableSpace X] (O : Set X) :
    MeasurableSet (tent O) := by
  have key : tent O = Prod.snd ⁻¹' Ioi 0 ∩ ⋂ z ∈ Oᶜ, {p : X × ℝ | p.2 ≤ dist z p.1} := by
    ext p
    simp only [mem_tent, mem_inter_iff, mem_preimage, mem_Ioi, mem_iInter₂, mem_compl_iff,
      mem_ofPred_eq, and_congr_right_iff]
    exact fun _ => ⟨fun h z hz => not_lt.1 fun hd => hz (h (mem_ball.2 hd)),
      fun h z hz => by_contra fun hzO => (mem_ball.1 hz).not_ge (h z hzO)⟩
  rw [key]
  exact MeasurableSet.inter (measurable_snd measurableSet_Ioi) <| IsClosed.measurableSet <|
    isClosed_biInter fun z _ => isClosed_le continuous_snd (continuous_const.dist continuous_fst)

end Set

namespace TauCeti.Carleson

variable {X : Type*} [PseudoMetricSpace X]

/-- The Carleson box over `B(x, r)` lies in the tent over the doubled ball `B(x, 2 * r)`. -/
theorem carlesonBox_subset_tent_ball (x : X) (r : ℝ) :
    carlesonBox x r ⊆ (ball x (2 * r)).tent := by
  intro p hp
  obtain ⟨hdist, hpos, hlt⟩ := mem_carlesonBox.1 hp
  refine mem_tent.2 ⟨hpos, ball_subset_ball' ?_⟩
  rw [two_mul]
  exact (add_lt_add hlt hdist).le

/-- Let `O` be bounded. Then the vertices `x` of the cones `Γ_α(x)` that meet the tent over `O` form
a bounded set, for every aperture `α`. If `O` is not the whole space, the heights of the points of
the tent are bounded, by the distances to a point outside `O`. -/
theorem isBounded_setOf_not_disjoint_tent_coneAt {O : Set X} (hO : Bornology.IsBounded O) (α : ℝ) :
    Bornology.IsBounded {x | ¬Disjoint (tent O) (coneAt α x)} := by
  rcases eq_or_ne O univ with rfl | hne
  · exact hO.subset (subset_univ _)
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem O).1 hne
  obtain ⟨R, hR⟩ := hO.subset_closedBall z
  refine (isBounded_closedBall (x := z) (r := |α| * R + R)).subset fun x hx => ?_
  obtain ⟨p, hpO, hpx⟩ := not_disjoint_iff.1 hx
  obtain ⟨hp0, hpb⟩ := mem_tent.1 hpO
  have hpz : dist p.1 z ≤ R := mem_closedBall.1 (hR (hpb (mem_ball_self hp0)))
  have hpR : p.2 ≤ R := (not_lt.1 fun h => hz (hpb (mem_ball'.2 h))).trans hpz
  have hxp : dist x p.1 < α * p.2 := mem_ball.1 (mem_coneAt_iff_mem_ball.1 hpx)
  have hαp : α * p.2 ≤ |α| * R :=
    mul_le_mul (le_abs_self α) hpR hp0.le (abs_nonneg α)
  exact mem_closedBall.2 ((dist_triangle x p.1 z).trans (by linarith))

end TauCeti.Carleson

namespace TauCeti.IsDoubling

open Carleson

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0}

/-- Tent bound without doubling. If `μ` is nonzero on every ball `B(x, r)`, `r > 0`, and the
Carleson box over each such `B(x, 4 * r)` has `ν`-measure at most `μ (B(x, r))`, then
`ν (T(O)) ≤ μ O` for every set `O`. -/
private lemma measure_tent_le_of_measure_carlesonBox_four_mul_le {ν : Measure (X × ℝ)}
    (hbox : ∀ (x : X) (r : ℝ), 0 < r → ν (carlesonBox x (4 * r)) ≤ μ (ball x r))
    (hpos : ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0) (O : Set X) : ν O.tent ≤ μ O := by
  rcases eq_or_ne (μ O) ∞ with htop | hfin
  · exact htop ▸ le_top
  -- Exhaust the tent by its parts of bounded height, on which Vitali's lemma applies.
  have hT : O.tent = ⋃ N : ℕ, {p ∈ O.tent | p.2 ≤ N} := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq, exists_and_left]
    exact ⟨fun hp => ⟨hp, exists_nat_ge p.2⟩, And.left⟩
  have hmono : Monotone fun N : ℕ => {p ∈ O.tent | p.2 ≤ N} :=
    fun _ _ hmn _ hp => ⟨hp.1, hp.2.trans (Nat.cast_le.2 hmn)⟩
  rw [hT, hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : X × ℝ => ball p.1 p.2) {p ∈ O.tent | p.2 ≤ N} Prod.snd 2 one_lt_two
    (fun _ hp => (mem_tent.1 hp.1).1.le) N (fun _ hp => hp.2)
    (fun _ hp => nonempty_ball.2 (mem_tent.1 hp.1).1)
  have hu (q : u) : 0 < q.val.2 ∧ ball q.val.1 q.val.2 ⊆ O := mem_tent.1 (huT q.property).1
  have hsum : ∑' q : u, μ (ball q.val.1 q.val.2) ≤ μ O :=
    (tsum_meas_le_meas_iUnion_of_disjoint μ (fun _ : u => isOpen_ball.measurableSet)
      fun p q hpq => hdisj p.property q.property (Subtype.coe_injective.ne hpq)).trans
      (measure_mono (iUnion_subset fun q => (hu q).2))
  have hcount : u.Countable := by
    have h := Summable.countable_support_ennreal (ne_top_of_le_ne_top hfin hsum)
    rwa [Function.support_eq_univ fun q : u => hpos _ _ (hu q).1, countable_univ_iff,
      countable_coe_iff] at h
  calc ν {p ∈ O.tent | p.2 ≤ N} ≤ ν (⋃ q ∈ u, carlesonBox q.1 (4 * q.2)) :=
        measure_mono fun p hp => by
          obtain ⟨q, hq, hne, hle⟩ := hcov p hp
          have hdist := dist_lt_add_of_nonempty_ball_inter_ball hne
          have hp0 := (mem_tent.1 hp.1).1
          exact mem_biUnion hq (mem_carlesonBox.2 ⟨by linarith, hp0, by linarith⟩)
    _ ≤ ∑' q : u, ν (carlesonBox q.val.1 (4 * q.val.2)) := measure_biUnion_le ν hcount _
    _ ≤ ∑' q : u, μ (ball q.val.1 q.val.2) := tsum_le_tsum fun q => hbox _ _ (hu q).1
    _ ≤ μ O := hsum

/-- **Carleson's tent bound**, from a bound on Carleson boxes. Let open subsets of `X` be
measurable, let `μ` be a doubling measure with constant `D`, and let `ν` be a measure on `X × ℝ`
whose value on the Carleson box over each ball `B(x, r)`, `r > 0`, is at most `C * μ (B(x, r))`.
Then `ν (T(O)) ≤ D² * C * μ O` for every set `O ⊆ X`, open or not. The measure `μ` may be zero, and
it may be infinite on balls. -/
theorem measure_tent_le_of_forall_measure_carlesonBox_le (hD : IsDoubling μ D)
    {ν : Measure (X × ℝ)} {C : ℝ≥0∞}
    (hν : ∀ (x : X) (r : ℝ), 0 < r → ν (carlesonBox x r) ≤ C * μ (ball x r)) (O : Set X) :
    ν O.tent ≤ D ^ 2 * C * μ O := by
  suffices h : ν O.tent ≤ (((D : ℝ≥0∞) ^ 2 * C) • μ) O by
    simpa only [smul_apply, smul_eq_mul] using h
  have hbox (x : X) {r : ℝ} (hr : 0 < r) (k : ℕ) : ν (carlesonBox x (2 ^ k * (4 * r))) ≤
      D ^ k * (((D : ℝ≥0∞) ^ 2 * C) • μ) (ball x r) :=
    calc ν (carlesonBox x (2 ^ k * (4 * r)))
        ≤ C * μ (ball x (2 ^ k * (4 * r))) := hν x _ (by positivity)
      _ = C * μ (ball x (2 ^ (k + 2) * r)) := by congr 3; ring
      _ ≤ C * (D ^ (k + 2) * μ (ball x r)) := by
          gcongr
          exact hD.measure_ball_two_pow_mul_le x r (k + 2)
      _ = D ^ k * (((D : ℝ≥0∞) ^ 2 * C) • μ) (ball x r) := by
          rw [smul_apply, smul_eq_mul]
          ring
  by_cases hzero : ∃ x : X, ∀ r : ℝ, ν (carlesonBox x r) = 0
  · -- The boxes over the balls around `x` cover the upper half-space, so `ν` vanishes on the tent.
    obtain ⟨x, hx⟩ := hzero
    refine (measure_mono_null (fun p hp => ?_)
      (measure_iUnion_null fun n : ℕ => hx n)).trans_le zero_le
    obtain ⟨n, hn⟩ := exists_nat_gt (max (dist p.1 x) p.2)
    exact mem_iUnion.2 ⟨n, mem_carlesonBox.2
      ⟨(le_max_left _ _).trans_lt hn, (mem_tent.1 hp).1, (le_max_right _ _).trans_lt hn⟩⟩
  refine measure_tent_le_of_measure_carlesonBox_four_mul_le
    (fun x r hr => by simpa only [pow_zero, one_mul] using hbox x hr 0) (fun x r hr h0 => ?_) O
  -- If `D ^ 2 * C * μ (ball x r) = 0`, then `ν` vanishes on all boxes over balls around `x`.
  refine hzero ⟨x, fun R => ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / r) one_lt_two
  have hR : R ≤ 2 ^ k * (4 * r) := by
    have h1 := (div_lt_iff₀ hr).1 hk
    have h2 : 0 < 2 ^ k * r := by positivity
    linarith
  exact measure_mono_null (carlesonBox_mono hR)
    (nonpos_iff_eq_zero.1 ((hbox x hr k).trans_eq (by rw [h0, mul_zero])))

/-- **Carleson's tent bound.** Let open subsets of `X` be measurable, and let `μ` be a locally
finite doubling measure with constant `D` that is positive on nonempty open sets. Then
`ν (T(O)) ≤ D² ‖ν‖_C μ(O)` for every measure `ν` on `X × ℝ` and every set `O ⊆ X`, where `‖ν‖_C` is
the Carleson norm of `ν` with respect to `μ`. -/
theorem measure_tent_le_carlesonNorm_mul [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) (ν : Measure (X × ℝ)) (O : Set X) :
    ν O.tent ≤ D ^ 2 * ν.carlesonNorm μ * μ O :=
  hD.measure_tent_le_of_forall_measure_carlesonBox_le (fun x _ hr =>
    ν.measure_carlesonBox_le_carlesonNorm_mul μ (measure_ball_pos μ x hr).ne'
      (hD.measure_ball_ne_top x _)) O

variable {E E' : Type*} [ENorm E] [ENorm E'] {F : X × ℝ → E} {G : X × ℝ → E'}
  [IsLocallyFiniteMeasure μ]

/-- **The Cauchy–Schwarz inequality on a part of a tent.** Let open subsets of `X` be measurable,
and let `μ` be a locally finite doubling measure with constant `D`. Let `R` be a subset of the tent
over `U`, and let `‖F ·‖ₑ` and `‖G ·‖ₑ` be a.e. measurable for the restriction of
`μ.upperHalfSpaceMeasure` to `R`. Then the integral of `‖F ·‖ₑ * ‖G ·‖ₑ` over `R` is at most
`(∫_R ‖F‖ₑ²)^(1/2) * (D * ‖ν_G‖_C^(1/2) * μ(U)^(1/2))`, where `‖ν_G‖_C` is the Carleson norm of the
measure `μ.squareFunctionMeasure G` with density `‖G ·‖ₑ²`. Neither `R` nor `U` needs to be
measurable. -/
theorem setLIntegral_enorm_mul_enorm_le_of_subset_tent (hD : IsDoubling μ D) {R : Set (X × ℝ)}
    {U : Set X} (hRU : R ⊆ tent U)
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (μ.upperHalfSpaceMeasure.restrict R))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (μ.upperHalfSpaceMeasure.restrict R)) :
    ∫⁻ p in R, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      (∫⁻ p in R, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) *
        (D * (μ.squareFunctionMeasure G).carlesonNorm μ ^ (1 / 2 : ℝ) * μ U ^ (1 / 2 : ℝ)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : μ.IsOpenPosMeasure := hD.isOpenPosMeasure hμ
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hG2 : ∫⁻ p in R, ‖G p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤
      D ^ 2 * (μ.squareFunctionMeasure G).carlesonNorm μ * μ U := by
    refine (lintegral_mono_set hRU).trans ?_
    rw [← Measure.squareFunctionMeasure_apply μ G (measurableSet_tent U).nullMeasurableSet]
    exact hD.measure_tent_le_carlesonNorm_mul _ U
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.upperHalfSpaceMeasure.restrict R)
    Real.HolderConjugate.two_two hF hG
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hcs
  refine hcs.trans (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow hG2 h0).trans_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0, ENNReal.mul_rpow_of_nonneg _ _ h0,
    ENNReal.sq_rpow_one_half]

/-- **The pairing with a function supported in a tent.** Let open subsets of `X` be measurable, and
let `μ` be a locally finite doubling measure with constant `D`. Let `‖F ·‖ₑ` and `‖G ·‖ₑ` be a.e.
measurable for `μ.upperHalfSpaceMeasure`, and let `‖F ·‖ₑ` vanish a.e. outside the tent over `O`.
Then the integral of `‖F ·‖ₑ * ‖G ·‖ₑ` is at most
`(∫ ‖F‖ₑ²)^(1/2) * (D * ‖ν_G‖_C^(1/2) * μ(O)^(1/2))`, where `‖ν_G‖_C` is the Carleson norm of the
measure `μ.squareFunctionMeasure G` with density `‖G ·‖ₑ²`. The set `O` need not be measurable. -/
theorem lintegral_enorm_mul_enorm_le_of_tent (hD : IsDoubling μ D)
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) {O : Set X}
    (hsupp : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p ∉ tent O → ‖F p‖ₑ = 0) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure ≤
      (∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure) ^ (1 / 2 : ℝ) *
        (D * (μ.squareFunctionMeasure G).carlesonNorm μ ^ (1 / 2 : ℝ) * μ O ^ (1 / 2 : ℝ)) := by
  calc ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure
      = ∫⁻ p in tent O, ‖F p‖ₑ * ‖G p‖ₑ ∂μ.upperHalfSpaceMeasure :=
        (setLIntegral_eq_lintegral_of_ae_compl_eq_zero
          (hsupp.mono fun p hp h => by rw [hp h, zero_mul])).symm
    _ ≤ _ := hD.setLIntegral_enorm_mul_enorm_le_of_subset_tent Subset.rfl hF.restrict hG.restrict
    _ ≤ _ := mul_le_mul'
        (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)) le_rfl

end TauCeti.IsDoubling
