/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.NumberTheory.Equidistribution.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.SpecificLimits.Cesaro.ResidueClass
import TauCeti.Analysis.SpecificLimits.Cesaro.Fourier
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier.AddCircle
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.LiftIco
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Weyl's equidistribution criteria on circles and tori

Irrationality on `UnitAddTorus d` (`TauCeti.TorusIrrational`,
`TauCeti.torusIrrational_iff_mFourier`, and `UnitAddTorus.torusIrrational_of_isEmpty`) and
Fourier-analytic equidistribution criteria on `AddCircle T` (`T > 0`) and `UnitAddTorus d`:
`TauCeti.asympEquidistributed_addCircle_iff`, `TauCeti.weyl_criterion_addCircle`,
`TauCeti.asympEquidistributed_unitAddTorus_iff`, `TauCeti.weyl_criterion`,
`TauCeti.not_asympEquidistributed_volume_of_mFourier_const`,
`TauCeti.asympEquidistributed_volume_iff_forall_pairing`,
`TauCeti.totallyAsympEquidistributed_volume_iff_rational_twist`, and
`TauCeti.uniformDistribution_mod_one_tfae`.

## References

* T. Tao, *Higher Order Fourier Analysis*, GSM 142, AMS, 2012, §1.1.1 (Prop. 1.1.2, Cor. 1.1.3).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace TauCeti

section TorusIrrational

variable {d : Type*} [Fintype d]

/-- A point `α : UnitAddTorus d` is irrational if no nonzero integer frequency vector annihilates
it under the pairing `k ↦ ∑ i, k i • α i`. -/
def TorusIrrational (α : UnitAddTorus d) : Prop := ∀ k : d → ℤ, k ≠ 0 → ∑ i, k i • α i ≠ 0

/-- Unfolding characterization of `TorusIrrational`. -/
theorem torusIrrational_def {α : UnitAddTorus d} :
    TorusIrrational α ↔ ∀ k : d → ℤ, k ≠ 0 → ∑ i, k i • α i ≠ 0 := Iff.rfl

/-- On a one-dimensional torus, `TorusIrrational` coincides with having infinite additive order. -/
theorem torusIrrational_unique_iff [Unique d] {α : UnitAddTorus d} :
    TorusIrrational α ↔ addOrderOf (α default) = 0 := by
  rw [torusIrrational_def, addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_zsmul_eq_zero]
  simp only [Fintype.sum_unique, not_exists, not_and]
  refine ⟨fun h n hn ↦ h (fun _ ↦ n) (fun hk ↦ hn (congrFun hk default)),
    fun h k hk ↦ h (k default) (fun h0 ↦ hk (funext fun i ↦ Unique.eq_default i ▸ h0))⟩

/-- Scaling a torus point by a nonzero integer preserves and reflects irrationality. -/
@[simp] theorem torusIrrational_zsmul_iff {α : UnitAddTorus d} {m : ℤ} (hm : m ≠ 0) :
    TorusIrrational (m • α) ↔ TorusIrrational α := by
  refine ⟨fun h k hk hsum ↦ h k hk ?_, fun h k hk hsum ↦ h (m • k) (smul_ne_zero hm hk) ?_⟩
  · rw [← UnitAddTorus.pairing_apply, map_zsmul, UnitAddTorus.pairing_apply, hsum, smul_zero]
  · rw [← UnitAddTorus.pairing_apply, map_zsmul, AddMonoidHom.zsmul_apply, ← map_zsmul,
      UnitAddTorus.pairing_apply]; exact hsum

/-- A nonzero integer multiple of an irrational torus point is irrational. -/
theorem TorusIrrational.zsmul {α : UnitAddTorus d} (hα : TorusIrrational α) {m : ℤ} (hm : m ≠ 0) :
    TorusIrrational (m • α) := (torusIrrational_zsmul_iff hm).mpr hα

/-- Scaling a torus point by a nonzero natural number preserves and reflects irrationality. -/
@[simp] theorem torusIrrational_nsmul_iff {α : UnitAddTorus d} {m : ℕ} (hm : m ≠ 0) :
    TorusIrrational (m • α) ↔ TorusIrrational α := by
  simpa [natCast_zsmul] using
    torusIrrational_zsmul_iff (α := α) (m := (m : ℤ)) (Int.natCast_ne_zero.mpr hm)

/-- A nonzero natural-number multiple of an irrational torus point is irrational. -/
theorem TorusIrrational.nsmul {α : UnitAddTorus d} (hα : TorusIrrational α) {m : ℕ} (hm : m ≠ 0) :
    TorusIrrational (m • α) := (torusIrrational_nsmul_iff hm).mpr hα

/-- A torus point `α` is irrational iff every nontrivial Fourier character takes a value other
than `1` at `α`. -/
theorem torusIrrational_iff_mFourier {α : _root_.UnitAddTorus d} :
    TorusIrrational α ↔ ∀ k : d → ℤ, k ≠ 0 → _root_.UnitAddTorus.mFourier k α ≠ 1 := by
  rw [torusIrrational_def]
  refine forall₂_congr fun k _ ↦ not_congr ?_
  rw [_root_.UnitAddTorus.mFourier_eq_fourier_sum, fourier_one, Circle.coe_eq_one,
    ← AddCircle.toCircle_zero (T := 1),
    (AddCircle.injective_toCircle (T := 1) one_ne_zero).eq_iff]

end TorusIrrational

/-- **Weyl's criterion on `AddCircle T`** (`T > 0`): equidistribution for `μ` iff all Fourier
character averages converge to their `μ`-integrals. -/
theorem asympEquidistributed_addCircle_iff {T : ℝ} [Fact (0 < T)] {x : ℕ → AddCircle T}
    {μ : ProbabilityMeasure (AddCircle T)} :
    AsympEquidistributed x μ ↔ ∀ k : ℤ, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ range (n + 1), fourier k (x i))
        atTop (𝓝 (∫ y, fourier k y ∂(μ : Measure (AddCircle T)))) := by
  rw [asympEquidistributed_def, ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto]
  simp_rw [TauCeti.Probability.integral_empiricalMeasure_rclike
    (fourier _).continuous.stronglyMeasurable]

/-- **Weyl's criterion on `AddCircle T` for Haar** (`T > 0`): equidistribution iff the normalized
Fourier averages tend to `0` for every nonzero circle frequency `k ≠ 0`. -/
theorem weyl_criterion_addCircle {T : ℝ} [Fact (0 < T)] {x : ℕ → AddCircle T} :
    AsympEquidistributed x AddCircle.haarAddCircle.toProbabilityMeasure ↔ ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ range (n + 1), fourier k (x i))
        atTop (𝓝 0) := by
  rw [asympEquidistributed_def, ProbabilityMeasure.tendsto_haarAddCircle_iff]
  simp_rw [TauCeti.Probability.integral_empiricalMeasure_rclike
    (fourier _).continuous.stronglyMeasurable]

section UnitAddTorus

variable {d : Type*} [Fintype d]

/-- **Weyl's criterion on `UnitAddTorus d`**: equidistribution for `μ` iff all `mFourier` averages
converge to their `μ`-integrals. -/
theorem asympEquidistributed_unitAddTorus_iff {x : ℕ → UnitAddTorus d}
    {μ : ProbabilityMeasure (UnitAddTorus d)} :
    AsympEquidistributed x μ ↔ ∀ k : d → ℤ, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
      ∑ i ∈ range (n + 1), UnitAddTorus.mFourier k (x i)) atTop
        (𝓝 (∫ y, UnitAddTorus.mFourier k y ∂(μ : Measure (UnitAddTorus d)))) := by
  rw [asympEquidistributed_def, ProbabilityMeasure.tendsto_iff_forall_integral_mFourier_tendsto]
  simp_rw [TauCeti.Probability.integral_empiricalMeasure_rclike
    (UnitAddTorus.mFourier _).continuous.stronglyMeasurable]

/-- **Weyl's criterion on `UnitAddTorus d` for Haar**: equidistribution iff the normalized
`mFourier` averages tend to `0` for every nonzero torus frequency `k ≠ 0`. -/
theorem weyl_criterion {x : ℕ → UnitAddTorus d} :
    AsympEquidistributed x (volume : Measure (UnitAddTorus d)).toProbabilityMeasure ↔
      ∀ k : d → ℤ, k ≠ 0 → Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ range (n + 1), UnitAddTorus.mFourier k (x i)) atTop (𝓝 0) := by
  rw [asympEquidistributed_def, ProbabilityMeasure.tendsto_volume_unitAddTorus_iff]
  simp_rw [TauCeti.Probability.integral_empiricalMeasure_rclike
    (UnitAddTorus.mFourier _).continuous.stronglyMeasurable]

/-- If a nontrivial Fourier character `mFourier k` takes a constant nonzero value along `x`,
then `x` is not Haar-equidistributed on `UnitAddTorus d`. -/
theorem not_asympEquidistributed_volume_of_mFourier_const {x : ℕ → UnitAddTorus d} {k : d → ℤ}
    (hk : k ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hconst : ∀ n : ℕ, UnitAddTorus.mFourier k (x n) = c) :
    ¬ AsympEquidistributed x (volume : Measure (UnitAddTorus d)).toProbabilityMeasure := by
  intro hx
  have hlim : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 0) :=
    ((weyl_criterion.mp hx) k hk).congr fun n ↦ by
      simp only [hconst, sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℂ) ≠ 0),
        one_mul]
  exact hc (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Equidistribution via 1D projections**: `x` is Haar-equidistributed on `UnitAddTorus d` iff
for every nonzero integer frequency `k ≠ 0`, the pairing `n ↦ ∑ i, k i • x n i` is
equidistributed for Haar probability on `UnitAddCircle`. -/
theorem asympEquidistributed_volume_iff_forall_pairing {x : ℕ → UnitAddTorus d} :
    AsympEquidistributed x (volume : Measure (UnitAddTorus d)).toProbabilityMeasure ↔
      ∀ k : d → ℤ, k ≠ 0 → AsympEquidistributed (fun n ↦ ∑ i, k i • x n i)
        AddCircle.haarAddCircle.toProbabilityMeasure := by
  rw [weyl_criterion]
  refine ⟨fun hx k hk ↦ weyl_criterion_addCircle.mpr fun m hm ↦ ?_, fun h k hk ↦ ?_⟩
  · simpa only [UnitAddTorus.mFourier_zsmul] using hx (m • k) (smul_ne_zero hm hk)
  · simpa only [← UnitAddTorus.mFourier_eq_fourier_sum] using
      (weyl_criterion_addCircle.mp (h k hk)) 1 one_ne_zero

/-- **Total equidistribution by rational twists**: `x` is totally Haar-equidistributed iff for
every nonzero torus frequency `k ≠ 0` and every rational twist `a / b` (`b > 0`), the normalized
twisted `mFourier` averages tend to `0`. -/
theorem totallyAsympEquidistributed_volume_iff_rational_twist {x : ℕ → UnitAddTorus d} :
    TotallyAsympEquidistributed x (volume : Measure (UnitAddTorus d)).toProbabilityMeasure ↔
      ∀ k : d → ℤ, k ≠ 0 → ∀ b : ℕ, 0 < b → ∀ a : ℤ,
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ range (n + 1),
          UnitAddTorus.mFourier k (x i) * fourier a (((i : ℝ) / b : ℝ) : UnitAddCircle))
          atTop (𝓝 0) := by
  rw [totallyAsympEquidistributed_def]; constructor
  · intro hx k hk b hb a; have : NeZero b := ⟨hb.ne'⟩
    have hmod (r : ℕ) : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ •
        ∑ i ∈ range (n + 1), UnitAddTorus.mFourier k (x (b * i + r)) *
          fourier a ((((b * i + r : ℕ) : ℝ) / b : ℝ) : UnitAddCircle)) atTop (𝓝 (0 : ℂ)) := by
      have hlim := ((weyl_criterion.mp (hx b r hb)) k hk).mul_const
        (ZMod.stdAddChar ((r : ZMod b) * (a : ZMod b)))
      rw [zero_mul] at hlim; refine hlim.congr fun n ↦ ?_
      simp_rw [fourier_natCast_div_eq_stdAddChar, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, zero_add, ← sum_mul, Complex.real_smul, Nat.cast_one]
      push_cast; ring
    simpa [Complex.real_smul] using tendsto_cesaro_of_forall_mod (f := fun i ↦
      UnitAddTorus.mFourier k (x i) * fourier a (((i : ℝ) / b : ℝ) : UnitAddCircle))
      hb (L := fun _ ↦ 0) fun r _ ↦ hmod r
  · intro h q r hq; have : NeZero q := ⟨hq.ne'⟩
    rw [← (funext fun n ↦ by rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod] :
        (fun n ↦ x (q * (n + r / q) + r % q)) = fun n ↦ x (q * n + r)),
      asympEquidistributed_comp_add_iff (x := fun n ↦ x (q * n + r % q)) (r / q), weyl_criterion]
    intro k hk; simpa [Complex.real_smul] using tendsto_cesaro_mul_add_of_ite_mod hq
      (Nat.mod_lt r hq) (tendsto_cesaro_ite_mod_of_fourier (Nat.mod_lt r hq)
        fun a ↦ h k hk q hq (a.val : ℤ))

end UnitAddTorus

/-- Haar equidistribution implies that the fractional-part visit frequency in `[a, b) ⊆ [0, 1]`
tends to `b - a`. -/
private theorem tendsto_fract_Ico_of_asympEquidistributed {u : ℕ → ℝ}
    (hu : AsympEquidistributed (fun n ↦ (u n : UnitAddCircle))
      AddCircle.haarAddCircle.toProbabilityMeasure)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun n : ℕ ↦ (((range (n + 1)).filter (fun i ↦ Int.fract (u i) ∈ Ico a b)).card : ℝ) /
        ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (b - a)) := by
  classical
  set E : Set UnitAddCircle := (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) ⁻¹' Ico a b
  have hm : Measurable (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hmeas : (AddCircle.haarAddCircle : Measure UnitAddCircle).real E = b - a := by
    rw [Measure.real, (by simp [AddCircle.volume_eq_smul_haarAddCircle] :
        (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume),
      ← Measure.map_apply hm measurableSet_Ico, AddCircle.map_coe_equivIco_volume 0,
      Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico ha (by linarith))]
    simp [sub_nonneg.mpr hab]
  have hfreq := hu.tendsto_frequency (E := E) (hm measurableSet_Ico) (measure_mono_null
    (AddCircle.frontier_preimage_equivIco_Ico_subset ha (b := b) (by linarith)) (by
      rw [Measure.coe_toProbabilityMeasure, Set.insert_eq]
      exact measure_union_null (measure_singleton _) (measure_singleton _)))
  rw [Measure.coe_toProbabilityMeasure, hmeas] at hfreq
  exact hfreq.congr fun n ↦ congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / ((n + 1 : ℕ) : ℝ))
    (filter_congr fun i _ ↦ by simp [E, AddCircle.coe_equivIco_mk_apply])

/-- Convergence of the fractional-part visit frequency on every `[a, b) ⊆ [0, 1]` to `b - a`
implies asymptotic equidistribution of `Int.fract ∘ u` for `volume.restrict (Ico 0 1)`. -/
private theorem asympEquidistributed_fract_of_forall_Ico {u : ℕ → ℝ}
    (hfreq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → Tendsto (fun n : ℕ ↦
      (((range (n + 1)).filter (fun i ↦ Int.fract (u i) ∈ Ico a b)).card : ℝ) /
        ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (b - a)))
    {ν : ProbabilityMeasure ℝ} (hν_eq : (ν : Measure ℝ) = volume.restrict (Ico (0 : ℝ) 1)) :
    AsympEquidistributed (fun i ↦ Int.fract (u i)) ν := by
  classical
  rw [asympEquidistributed_def]
  let μ := TauCeti.Probability.empiricalMeasure (fun i ↦ Int.fract (u i))
  refine (isPiSystem_Ico (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem
    (by rintro _ ⟨a, b, -, rfl⟩; exact measurableSet_Ico) (fun U hU x hx ↦ by
      obtain ⟨a, b, ⟨hax, hxb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
      exact ⟨Ico ((a + x) / 2) b, ⟨(a + x) / 2, b, show (a + x) / 2 < b by linarith, rfl⟩,
        Ico_mem_nhds (by linarith) hxb, fun y hy ↦ hsub ⟨by linarith [hy.1], hy.2⟩⟩) ?_
  rintro _ ⟨c, d, -, rfl⟩; simp only [id_eq]; rw [← NNReal.tendsto_coe]
  have hμ (n : ℕ) : (μ n (Ico c d) : ℝ) = (((range (n + 1)).filter
      (fun i ↦ Int.fract (u i) ∈ Ico (max c 0) (min d 1))).card : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real_def,
      TauCeti.Probability.empiricalMeasure_real_eq_frequency measurableSet_Ico n]
    refine congrArg (fun s : Finset ℕ ↦ (s.card : ℝ) / ((n + 1 : ℕ) : ℝ))
      (filter_congr fun i _ ↦ ?_)
    simp only [Set.mem_Ico]; have h01 := Int.fract_nonneg (u i); have h1 := Int.fract_lt_one (u i)
    exact ⟨fun h ↦ ⟨max_le h.1 h01, lt_min h.2 h1⟩,
      fun h ↦ ⟨(le_max_left c 0).trans h.1, h.2.trans_le (min_le_left d 1)⟩⟩
  have hν : (ν (Ico c d) : ℝ) = (volume (Ico (max c 0) (min d 1))).toReal := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real_def, hν_eq,
      Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ico]
  rcases le_or_gt (max c 0) (min d 1) with hle | hlt
  · rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)] at hν
    simpa only [μ, hμ, hν] using hfreq _ _ (le_max_right _ _) hle (min_le_right _ _)
  · have hemp : Ico (max c 0) (min d 1) = ∅ := Ico_eq_empty_of_le hlt.le
    simp only [hemp, measure_empty, ENNReal.toReal_zero, mem_empty_iff_false, filter_false,
      Finset.card_empty, Nat.cast_zero, zero_div] at hμ hν
    simpa only [μ, hμ, hν] using tendsto_const_nhds

/-- Convergence of the fractional-part visit frequency on every `[a, b) ⊆ [0, 1]` to `b - a`
gives Haar equidistribution on `UnitAddCircle`. -/
private theorem asympEquidistributed_of_forall_fract_Ico {u : ℕ → ℝ}
    (hfreq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → Tendsto (fun n : ℕ ↦
      (((range (n + 1)).filter (fun i ↦ Int.fract (u i) ∈ Ico a b)).card : ℝ) /
        ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (b - a))) :
    AsympEquidistributed (fun n ↦ (u n : UnitAddCircle))
      AddCircle.haarAddCircle.toProbabilityMeasure := by
  have hν_prob : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  let ν : ProbabilityMeasure ℝ := (volume.restrict (Ico (0 : ℝ) 1)).toProbabilityMeasure
  have hν_eq : (ν : Measure ℝ) = volume.restrict (Ico (0 : ℝ) 1) :=
    Measure.coe_toProbabilityMeasure _
  have hmap : ν.map ((↑) : ℝ → UnitAddCircle) = AddCircle.haarAddCircle.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.toMeasure_map, hν_eq, Measure.coe_toProbabilityMeasure]
      simpa [AddCircle.volume_eq_smul_haarAddCircle] using
        AddCircle.map_coe_restrict_Ico_volume (T := 1) 0)
  simpa only [Function.comp_def, AddCircle.coe_fract, hmap]
    using (asympEquidistributed_fract_of_forall_Ico hfreq hν_eq).map
      (f := ((↑) : ℝ → UnitAddCircle)) continuous_quotient_mk' AddCircle.measurable_mk'

/-- **Uniform distribution modulo `1`**: equivalence of Haar equidistribution on `UnitAddCircle`,
fractional-part visit frequencies in every `[a, b) ⊆ [0, 1]` tending to `b - a`, and normalized
Fourier averages tending to `0` for every nonzero circle frequency `k ≠ 0`. -/
theorem uniformDistribution_mod_one_tfae (u : ℕ → ℝ) :
    List.TFAE [
      AsympEquidistributed (fun n ↦ (u n : UnitAddCircle))
        AddCircle.haarAddCircle.toProbabilityMeasure,
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → Tendsto (fun n : ℕ ↦
        (((range (n + 1)).filter (fun i ↦ Int.fract (u i) ∈ Ico a b)).card : ℝ) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (b - a)),
      ∀ k : ℤ, k ≠ 0 → Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ i ∈ range (n + 1), fourier k (u i : UnitAddCircle)) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := fun hu _ _ ha hab hb ↦ tendsto_fract_Ico_of_asympEquidistributed hu ha hab hb
  tfae_have 2 → 1 := asympEquidistributed_of_forall_fract_Ico
  tfae_have 1 → 3 := fun hu _ hk ↦ weyl_criterion_addCircle.mp hu _ hk
  tfae_have 3 → 1 := weyl_criterion_addCircle.mpr
  tfae_finish

end TauCeti

namespace UnitAddTorus

/-- On an empty coordinate type, every torus point is vacuously irrational. -/
theorem torusIrrational_of_isEmpty {d : Type*} [Fintype d] [IsEmpty d] (α : UnitAddTorus d) :
    TauCeti.TorusIrrational α :=
  fun k hk ↦ (hk (Subsingleton.elim k 0)).elim

end UnitAddTorus
