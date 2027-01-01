/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Measure.Haar.Quotient
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact

/-!
# Integrating over the norm fibres of the idele class group

The idele class norm splits the class group into its compact norm-one subgroup and the
positive real numbers. Transporting probability Haar measure on the compact factor and a
Haar measure on the positive reals gives a Haar measure on the class group. It is independent
of the infinite place used for the splitting. This gives the iterated integral over the norm
that is used in Tate's zeta integrals (J. Tate, *Fourier analysis in number fields and Hecke's
zeta-functions*, §4). A unitary character nontrivial on the norm-one group kills the constant
part of a fibre average, so only the fluctuation on that fibre contributes.

For an arbitrary Haar measure on the class group,
`MeasureTheory.Measure.integrable_min_ideleClassNorm_rpow` shows that `min (‖c‖ ^ a) (‖c‖ ^ b)` is
integrable for `a < 0 < b`: the class group is covered by the compact shells
`q ^ k ≤ ‖c‖ ≤ q ^ (k + 1)`, `k ∈ ℤ`, which are translates of each other.

The logarithm of the norm pushes a Haar measure on the class group forward to a multiple of
Lebesgue measure (`MeasureTheory.Measure.map_log_ideleClassNorm`). The factor
`MeasureTheory.Measure.ideleClassNormOneVolume` is the volume of the norm-one classes, which appears
in the residues of global zeta integrals and of Eisenstein series. The norm-one classes themselves
are a null set, so inversion exchanges the integrals over `‖c‖ < 1` and `‖c‖ ≥ 1`
(`MeasureTheory.Measure.setIntegral_comp_inv_setOf_ideleClassNorm_lt_one`).

A Haar measure on the ideles, restricted to a fundamental domain for the principal ideles, also
induces a Haar measure on the class group
(`MeasureTheory.IsFundamentalDomain.isHaarMeasure_map_ideleClassGroup_mk`).
-/

public noncomputable section

open MeasureTheory Measure NumberField
open scoped ENNReal NNReal NumberField

namespace TauCeti.GlobalNumberFields

open IdeleClassGroup

section FundamentalDomain

variable {K : Type*} [Field K] [NumberField K] [MeasurableSpace (IdeleGroup (𝓞 K) K)]
  [BorelSpace (IdeleGroup (𝓞 K) K)]

/-- The pushforward to the idele class group of a Haar measure on the ideles, restricted to a
fundamental domain for the principal ideles, is a Haar measure. -/
theorem _root_.MeasureTheory.IsFundamentalDomain.isHaarMeasure_map_ideleClassGroup_mk
    {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure]
    [BorelSpace (IdeleClassGroup (𝓞 K) K)] {D : Set (IdeleGroup (𝓞 K) K)}
    (hD : IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K) D μ) :
    ((μ.restrict D).map
      (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K)).IsHaarMeasure :=
  (isFundamentalDomain_op_iff.2 hD).isHaarMeasure_quotientMeasure

end FundamentalDomain

variable {K : Type*} [Field K] [NumberField K]
  [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]

variable (K) in
/-- The measure on idele classes obtained by multiplying probability Haar measure on the
norm-one group by `ν` on the norm coordinate. For Haar `ν` this is a Haar measure, normalized
relative to `ν`. The construction does not depend on the choice of norm section. -/
def ideleClassHaar (ν : Measure ℝ≥0ˣ) : Measure (IdeleClassGroup (𝓞 K) K) :=
  ((haarProb (normOne K)).prod ν).map
    (normOneProdEquiv (Classical.arbitrary (InfinitePlace K))).symm

variable (K) in
/-- The defining pushforward of the product measure by the chosen norm splitting. -/
theorem ideleClassHaar_def (ν : Measure ℝ≥0ˣ) :
    ideleClassHaar K ν = ((haarProb (normOne K)).prod ν).map
      (normOneProdEquiv (Classical.arbitrary (InfinitePlace K))).symm := by
  rw [ideleClassHaar]

/-- Changing the infinite place translates the compact coordinate in each fibre and so does
not change the product measure on idele classes. -/
theorem _root_.MeasureTheory.Measure.ideleClassHaar_eq_map_prod (ν : Measure ℝ≥0ˣ)
    (w : InfinitePlace K) :
    ideleClassHaar K ν = ((haarProb (normOne K)).prod ν).map (normOneProdEquiv w).symm := by
  by_cases hν : ¬ SFinite ν
  · simp [ideleClassHaar_def, Measure.prod_eq_zero_of_not_sfinite hν]
  have : SFinite ν := not_not.mp hν
  let v : InfinitePlace K := Classical.arbitrary _
  let a (t : ℝ≥0ˣ) : normOne K :=
    ⟨ideleClassNormSection K v t * (ideleClassNormSection K w t)⁻¹, mem_normOne_iff.mpr (by simp)⟩
  have ha : Continuous a :=
    ((ideleClassNormSection K v).continuous.mul
      ((ideleClassNormSection K w).continuous.inv)).subtype_mk _
  have hshift : MeasurePreserving (fun p : normOne K × ℝ≥0ˣ ↦ (p.1 * a p.2, p.2))
      ((haarProb (normOne K)).prod ν) ((haarProb (normOne K)).prod ν) := by
    have h := (MeasurePreserving.id ν).skew_product
      (g := fun t (u : normOne K) ↦ u * a t)
      (continuous_snd.mul (ha.comp continuous_fst)).measurable
      (Filter.Eventually.of_forall fun t ↦
        (measurePreserving_mul_right (haarProb (normOne K)) (a t)).map_eq)
    exact measurePreserving_swap.comp (h.comp measurePreserving_swap)
  have hcomp : (normOneProdEquiv v).symm =
      (normOneProdEquiv w).symm ∘ (fun p : normOne K × ℝ≥0ˣ ↦ (p.1 * a p.2, p.2)) := by
    funext p
    simp only [Function.comp_apply, normOneProdEquiv_symm_apply, Subgroup.coe_mul, a]
    let x : IdeleClassGroup (𝓞 K) K := p.1
    let y := ideleClassNormSection K v p.2
    let z := ideleClassNormSection K w p.2
    exact ((mul_assoc x (y * z⁻¹) z).trans (congrArg (x * ·) (inv_mul_cancel_right y z))).symm
  have hm : Measurable (normOneProdEquiv w).symm := (normOneProdEquiv w).symm.continuous.measurable
  rw [ideleClassHaar_def, hcomp, ← map_map hm hshift.measurable, hshift.map_eq]

/-- A Haar measure in the norm coordinate gives a Haar measure on the idele class group. -/
instance _root_.MeasureTheory.Measure.isHaarMeasure_ideleClassHaar (ν : Measure ℝ≥0ˣ)
    [ν.IsHaarMeasure] :
    (ideleClassHaar K ν).IsHaarMeasure := by
  rw [ideleClassHaar_def]
  exact ContinuousMulEquiv.isHaarMeasure_map _ _

/-- The norm splitting sends the normalized class-group measure to the product of the
compact probability measure and the measure on the norm coordinate. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_normOneProdEquiv (ν : Measure ℝ≥0ˣ)
    (w : InfinitePlace K) :
    MeasurePreserving (normOneProdEquiv w) (ideleClassHaar K ν)
      ((haarProb (normOne K)).prod ν) := by
  have hm : Measurable (normOneProdEquiv w) := (normOneProdEquiv w).continuous.measurable
  have hm' : Measurable (normOneProdEquiv w).symm := (normOneProdEquiv w).symm.continuous.measurable
  exact ⟨hm, by rw [ν.ideleClassHaar_eq_map_prod w, map_map hm hm',
    ContinuousMulEquiv.self_comp_symm, map_id]⟩

/-- With probability normalization on the compact factor, the norm has pushforward `ν`. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_ideleClassNorm (ν : Measure ℝ≥0ˣ)
    [SFinite ν] :
    MeasurePreserving (ideleClassNorm (K := K)) (ideleClassHaar K ν) ν := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  simpa only [Function.comp_def, normOneProdEquiv_snd] using
    measurePreserving_snd.comp (ν.measurePreserving_normOneProdEquiv w)

/-- **Integrability of a function decaying at both ends of the idele class group.** For any Haar
measure on `C_K` and reals `a < 0 < b`, the function `c ↦ min (‖c‖ ^ a) (‖c‖ ^ b)` is integrable. A
measurable function which is `O(‖c‖ ^ a)` and `O(‖c‖ ^ b)` is thus integrable. -/
theorem _root_.MeasureTheory.Measure.integrable_min_ideleClassNorm_rpow
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Integrable (fun c : IdeleClassGroup (𝓞 K) K ↦
      min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ a) (((ideleClassNorm c : ℝ≥0) : ℝ) ^ b)) ν := by
  set q : ℝ := 2 ^ Module.finrank ℚ K
  have hq : 1 < q := one_lt_pow₀ one_lt_two Module.finrank_pos.ne'
  have hq0 : 0 < q := one_pos.trans hq
  -- the shell `q ^ k ≤ ‖c‖ ≤ q ^ (k + 1)` is compact, and the translate of the shell `k = 0` by the
  -- class of `2_∞ ^ k`, whose norm is `q ^ k`
  let s (k : ℤ) : TopologicalSpace.Compacts (IdeleClassGroup (𝓞 K) K) :=
    ⟨_, isCompact_setOf_ideleClassNorm_mem_Icc (x := q ^ k) (by positivity) (q ^ (k + 1))⟩
  have hs {k : ℤ} {c : IdeleClassGroup (𝓞 K) K} :
      c ∈ (s k : Set _) ↔ ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Icc (q ^ k) (q ^ (k + 1)) := by
    rw [TopologicalSpace.Compacts.coe_mk, Set.mem_ofPred_eq]
  have hcont := continuous_coe_ideleClassNorm (K := K)
  let f : C(IdeleClassGroup (𝓞 K) K, ℝ) :=
    ⟨fun c ↦ min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ a) (((ideleClassNorm c : ℝ≥0) : ℝ) ^ b),
      (hcont.rpow_const fun c ↦ .inl (coe_ideleClassNorm_pos c).ne').min
        (hcont.rpow_const fun c ↦ .inl (coe_ideleClassNorm_pos c).ne')⟩
  have hν (k : ℤ) : ν.real (s k) = ν.real (s 0) := by
    have h : (s k : Set (IdeleClassGroup (𝓞 K) K)) =
        (((twoInf K ^ k : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K)⁻¹ * ·) ⁻¹' s 0 := by
      ext c
      simp only [Set.mem_preimage, hs, zpow_zero, zero_add, zpow_one]
      exact (ideleClassNorm_inv_twoInf_zpow_mul_mem_Icc_iff k c).symm
    rw [h, measureReal_def, measureReal_def, measure_preimage_mul]
  have hnorm (k : ℤ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ t : ℝ, 0 < t → q ^ k ≤ t → t ≤ q ^ (k + 1) →
      min (t ^ a) (t ^ b) ≤ C) : ‖ContinuousMap.restrict (s k) f‖ ≤ C := by
    refine (ContinuousMap.norm_le _ hC).2 fun ⟨c, hc⟩ ↦ ?_
    have hc0 := coe_ideleClassNorm_pos c
    rw [ContinuousMap.restrict_apply, ContinuousMap.coe_mk,
      Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
    exact h _ hc0 (hs.1 hc).1 (hs.1 hc).2
  refine integrable_of_summable_norm_restrict (f := f) (s := s) ?_ ?_
  · simp only [hν]
    refine Summable.mul_right _ (.of_nat_of_neg_add_one ?_ ?_)
    · refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hnorm n (C := (q ^ a) ^ n)
        (by positivity) fun t _ ht _ ↦ (min_le_left _ _).trans ?_)
        (summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg hq ha))
      rw [Real.rpow_pow_comm hq0.le, ← zpow_natCast]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) ht ha.le
    · refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hnorm _ (C := (q ^ (-b)) ^ n)
        (by positivity) fun t ht0 _ ht ↦ (min_le_right _ _).trans ?_)
        (summable_geometric_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.2 hb)))
      rw [Real.rpow_neg hq0.le, ← Real.inv_rpow hq0.le, Real.rpow_pow_comm (by positivity)]
      refine Real.rpow_le_rpow ht0.le (ht.trans_eq ?_) hb.le
      rw [show -((n : ℤ) + 1) + 1 = -n by ring, zpow_neg, zpow_natCast, inv_pow]
  · refine Set.eq_univ_of_forall fun c ↦ Set.mem_iUnion.2 ?_
    obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow (coe_ideleClassNorm_pos c) hq
    exact ⟨k, hs.2 ⟨hk, hk'.le⟩⟩

/-! ### The classes of norm less than one -/

/-- The set of idele classes of norm at least one is measurable. -/
theorem measurableSet_setOf_one_le_ideleClassNorm :
    MeasurableSet {c : IdeleClassGroup (𝓞 K) K | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)} :=
  measurableSet_le measurable_const continuous_coe_ideleClassNorm.measurable

/-- The set of idele classes of norm less than one is measurable. -/
theorem measurableSet_setOf_ideleClassNorm_lt_one :
    MeasurableSet {c : IdeleClassGroup (𝓞 K) K | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1} :=
  measurableSet_lt continuous_coe_ideleClassNorm.measurable measurable_const

/-! ### The volume of the norm-one classes -/

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- **The volume of the norm-one idele classes** for a Haar measure `ν` on the idele class group,
relative to the measure `dt / t` on the norms: the measure of the shell `1 ≤ ‖c‖ ≤ e`, on which
`log ‖c‖` runs through an interval of length `1`. If `ν` is the product of a measure on the
norm-one classes and `dt / t`, it is the volume `vol (K^× \ 𝔸¹)` for that measure, by
`MeasureTheory.Measure.ideleClassNormOneVolume_map_normOneProdEquiv_symm`. -/
def _root_.MeasureTheory.Measure.ideleClassNormOneVolume
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) : ℝ :=
  ν.real {c | Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Icc 0 1}

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
theorem _root_.MeasureTheory.Measure.ideleClassNormOneVolume_def
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) :
    ν.ideleClassNormOneVolume =
      ν.real {c | Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Icc 0 1} := by
  rw [ideleClassNormOneVolume]

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The volume of the norm-one idele classes scales with the measure. -/
@[simp]
theorem _root_.MeasureTheory.Measure.ideleClassNormOneVolume_ennreal_smul (r : ℝ≥0∞)
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) :
    (r • ν).ideleClassNormOneVolume = r.toReal * ν.ideleClassNormOneVolume := by
  simp only [ideleClassNormOneVolume_def, measureReal_ennreal_smul_apply]

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The volume of the norm-one idele classes scales with the measure, for a factor in `ℝ≥0`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.ideleClassNormOneVolume_nnreal_smul (r : ℝ≥0)
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) :
    (r • ν).ideleClassNormOneVolume = r * ν.ideleClassNormOneVolume := by
  simp only [ideleClassNormOneVolume_def, measureReal_nnreal_smul_apply]

/-- **The volume of the norm-one classes for a product measure.** If a measure on the idele class
group is the product of a measure `μ` on the norm-one classes and a measure `ν` on the norms, then
`ideleClassNormOneVolume` is the total mass of `μ` times the `ν`-measure of the interval `[1, e]`.
-/
theorem _root_.MeasureTheory.Measure.ideleClassNormOneVolume_map_normOneProdEquiv_symm
    (μ : Measure (normOne K)) (ν : Measure ℝ≥0ˣ) [SFinite ν] (w : InfinitePlace K) :
    ((μ.prod ν).map (normOneProdEquiv w).symm).ideleClassNormOneVolume =
      μ.real Set.univ * ν.real {t | Real.log ((t : ℝ≥0) : ℝ) ∈ Set.Icc 0 1} := by
  have hpre : (normOneProdEquiv w).symm ⁻¹'
      {c | Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Icc 0 1} =
        Set.univ ×ˢ {t : ℝ≥0ˣ | Real.log ((t : ℝ≥0) : ℝ) ∈ Set.Icc 0 1} := by
    ext p
    simp [mem_normOne_iff.1 p.1.property]
  have hs : MeasurableSet {c : IdeleClassGroup (𝓞 K) K |
      Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) ∈ Set.Icc 0 1} :=
    measurableSet_Icc.preimage continuous_log_ideleClassNorm.measurable
  have he : Measurable (normOneProdEquiv w).symm := (normOneProdEquiv w).symm.continuous.measurable
  rw [ideleClassNormOneVolume_def, map_measureReal_apply he hs, hpre, measureReal_prod_prod]

/-- **The distribution of `log ‖c‖`.** A Haar measure `ν` on the idele class group is pushed forward
by `c ↦ log ‖c‖` to `ν.ideleClassNormOneVolume` times Lebesgue measure. -/
theorem _root_.MeasureTheory.Measure.map_log_ideleClassNorm
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] :
    ν.map (fun c ↦ Real.log ((ideleClassNorm c : ℝ≥0) : ℝ)) =
      ENNReal.ofReal ν.ideleClassNormOneVolume • volume := by
  set N : IdeleClassGroup (𝓞 K) K → ℝ := fun c ↦ ((ideleClassNorm c : ℝ≥0) : ℝ)
  have hN : Measurable N := continuous_coe_ideleClassNorm.measurable
  have hfin : ν (N ⁻¹' Set.Icc 1 (Real.exp 1)) ≠ ∞ :=
    (isCompact_setOf_ideleClassNorm_mem_Icc one_pos (Real.exp 1)).measure_lt_top.ne
  -- the image of `ν` under the norm is a multiple of `dt / t`
  have h : ν.map N = ν (N ⁻¹' Set.Icc 1 (Real.exp 1)) • multHaar := by
    rw [← map_apply hN measurableSet_Icc]
    refine eq_smul_multHaar ?_ (fun t ht ↦ ?_) (by rwa [map_apply hN measurableSet_Icc])
    · rw [map_apply hN measurableSet_Iic, Set.preimage_eq_empty, measure_empty]
      exact Set.disjoint_left.2 fun _ ht ⟨c, hc⟩ ↦
        (coe_ideleClassNorm_pos c).not_ge (hc.trans_le ht)
    · obtain ⟨c, hc⟩ := ideleClassNorm_surjective (K := K)
        (Units.mk0 t.toNNReal (Real.toNNReal_pos.2 ht).ne')
      have hcomp : (t * ·) ∘ N = N ∘ (c * ·) := by
        ext d
        simp [N, hc, ht.le]
      rw [map_map (measurable_const_mul t) hN, hcomp, ← map_map hN (measurable_const_mul c),
        map_mul_left_eq_self]
  have hpre : N ⁻¹' Set.Icc 1 (Real.exp 1) = {c | Real.log (N c) ∈ Set.Icc 0 1} := by
    ext c
    have hc : 0 < N c := coe_ideleClassNorm_pos c
    simp [Real.log_nonneg_iff hc, Real.log_le_iff_le_exp hc]
  rw [hpre] at h hfin
  calc ν.map (fun c ↦ Real.log (N c))
    _ = (ν.map N).map Real.log := by rw [map_map Real.measurable_log hN, Function.comp_def]
    _ = ν {c | Real.log (N c) ∈ Set.Icc 0 1} • volume := by
      rw [h, Measure.map_smul _ Real.measurable_log.aemeasurable, map_multHaar_log]
    _ = ENNReal.ofReal ν.ideleClassNormOneVolume • volume := by
      rw [ideleClassNormOneVolume_def, ofReal_measureReal hfin]

/-- The volume of the norm-one idele classes is positive. -/
theorem _root_.MeasureTheory.Measure.ideleClassNormOneVolume_pos
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] :
    0 < ν.ideleClassNormOneVolume := by
  refine (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 fun h ↦ ?_))
  have := ν.map_log_ideleClassNorm
  rw [h, zero_smul, Measure.map_eq_zero_iff continuous_log_ideleClassNorm.measurable.aemeasurable]
    at this
  exact NeZero.ne ν this

/-- The norm-one idele classes are a null set of the idele class group. -/
@[simp]
theorem _root_.MeasureTheory.Measure.measure_ideleClassGroupNormOne
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] : ν (normOne K) = 0 := by
  have h := congrArg (fun μ : Measure ℝ ↦ μ {0}) (ν.map_log_ideleClassNorm)
  simp only [map_apply continuous_log_ideleClassNorm.measurable (measurableSet_singleton _),
    smul_apply, Real.volume_singleton, smul_zero] at h
  refine measure_mono_null (fun c hc ↦ ?_) h
  simp [mem_normOne_iff.1 hc]

/-- **Inversion carries the integral over `‖c‖ < 1` to that over `‖c‖ ≥ 1`**, for a Haar measure on
the idele class group: the classes of norm one are a null set. -/
theorem _root_.MeasureTheory.Measure.setIntegral_comp_inv_setOf_ideleClassNorm_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] (F : IdeleClassGroup (𝓞 K) K → E) :
    ∫ c in {c | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1}, F c⁻¹ ∂ν =
      ∫ c in {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}, F c ∂ν := by
  have : ν.Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hpre : {c : IdeleClassGroup (𝓞 K) K | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1} =
      Inv.inv ⁻¹' {c | 1 < ((ideleClassNorm c : ℝ≥0) : ℝ)} := by
    ext c
    simp
  rw [hpre, (Measure.measurePreserving_inv ν).setIntegral_preimage_emb
    (MeasurableEquiv.inv (IdeleClassGroup (𝓞 K) K)).measurableEmbedding]
  refine setIntegral_congr_set ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ν.measure_ideleClassGroupNormOne] with c hc
  have hc1 : (1 : ℝ) ≠ ((ideleClassNorm c : ℝ≥0) : ℝ) := fun h ↦
    hc (mem_normOne_iff.2 (Units.ext (NNReal.coe_injective h.symm)))
  exact ⟨fun h ↦ le_of_lt h, fun h ↦ lt_of_le_of_ne h hc1⟩

/-- For `ideleClassHaar K ν`, the product of the probability Haar measure on the norm-one classes
and a measure `ν` on the norms, `ideleClassNormOneVolume` is the `ν`-measure of the interval
`[1, e]`. It is `1` for `ν = dt / t`. -/
theorem _root_.MeasureTheory.Measure.ideleClassNormOneVolume_ideleClassHaar (ν : Measure ℝ≥0ˣ)
    [SFinite ν] :
    (ideleClassHaar K ν).ideleClassNormOneVolume =
      ν.real {t | Real.log ((t : ℝ≥0) : ℝ) ∈ Set.Icc 0 1} := by
  rw [ideleClassHaar_def, ideleClassNormOneVolume_map_normOneProdEquiv_symm, probReal_univ, one_mul]

/-- An integrable function of the idele class is integrated by first averaging on each norm
fibre and then integrating in the norm coordinate. -/
theorem _root_.MeasureTheory.Measure.integral_ideleClassHaar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure ℝ≥0ˣ) [SFinite ν] (w : InfinitePlace K)
    {f : IdeleClassGroup (𝓞 K) K → E} (hf : Integrable f (ideleClassHaar K ν)) :
    ∫ c, f c ∂ideleClassHaar K ν =
      ∫ t, ∫ u : normOne K, f (u * ideleClassNormSection K w t) ∂haarProb (normOne K) ∂ν := by
  let e := (normOneProdEquiv w).toHomeomorph.toMeasurableEquiv
  have h := (ν.measurePreserving_normOneProdEquiv w).symm e
  have he (p : normOne K × ℝ≥0ˣ) : e.symm p = p.1 * ideleClassNormSection K w p.2 :=
    normOneProdEquiv_symm_apply w p
  rw [← h.integral_comp e.symm.measurableEmbedding]
  simpa only [Function.comp_apply, he] using
    integral_prod_symm (f ∘ e.symm) ((h.integrable_comp_emb e.symm.measurableEmbedding).mpr hf)

/-- A unitary character nontrivial on the compact norm-one group cancels the constant part of
an average over any coset of that group. Thus a bound on the deviation of `f` from a constant on
that fibre is also a bound on its character-weighted average. -/
theorem _root_.ContinuousMonoidHom.norm_integral_normOne_mul_le_of_bound
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle)
    (hχ : ∃ v : normOne K, χ v ≠ 1) (c : IdeleClassGroup (𝓞 K) K)
    {f : IdeleClassGroup (𝓞 K) K → ℂ} {a : ℂ} {B : ℝ}
    (hB : ∀ᵐ u : normOne K ∂haarProb (normOne K), ‖f (u * c) - a‖ ≤ B) :
    ‖∫ u : normOne K, (χ (u * c) : ℂ) * f (u * c) ∂haarProb (normOne K)‖ ≤ B := by
  let ψ (u : normOne K) : ℂ := χ (u * c)
  by_cases hprod : Integrable (fun u ↦ ψ u * f (u * c)) (haarProb (normOne K))
  case neg =>
    obtain ⟨u, hu⟩ := hB.exists
    have hzero : (∫ u : normOne K, (χ (u * c) : ℂ) * f (u * c) ∂haarProb (normOne K)) = 0 :=
      integral_undef hprod
    rw [hzero, norm_zero]
    exact (norm_nonneg _).trans hu
  have hψ : Continuous ψ := continuous_subtypeVal.comp
    (χ.continuous.comp ((Homeomorph.mulRight c).continuous.comp continuous_subtypeVal))
  have hψnorm (u : normOne K) : ‖ψ u‖ = 1 := Circle.norm_coe _
  have hi : Integrable ψ (haarProb (normOne K)) := hψ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace ψ)
  obtain ⟨v, hv⟩ := hχ
  have hz : ∫ u, ψ u ∂haarProb (normOne K) = 0 := by
    apply integral_eq_zero_of_mul_left_eq_smul (g := v) (c := (χ v : ℂ))
    · exact fun h ↦ hv (Subtype.ext h)
    · intro u
      simp only [ψ, Subgroup.coe_mul, mul_assoc, map_mul, Circle.coe_mul, smul_eq_mul]
  have hconst := hi.mul_const a
  have hcancel : (∫ u, ψ u * (f (u * c) - a) ∂haarProb (normOne K)) =
      ∫ u, ψ u * f (u * c) ∂haarProb (normOne K) := by
    simp only [mul_sub]
    rw [integral_sub hprod hconst, integral_mul_const, hz, zero_mul, sub_zero]
  rw [← hcancel]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := haarProb (normOne K))
      (hB.mono fun u hu ↦ by rwa [norm_mul, hψnorm, one_mul])

end TauCeti.GlobalNumberFields
