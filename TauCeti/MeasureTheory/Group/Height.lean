/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Topology.Algebra.Group.Height
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Heights with an integrable negative power

Let `H` be a height on a topological group `G` and `μ` a measure on `G`. We say that `H` has an
integrable negative power if `∫ H x ^ (-r) ∂μ` is finite for some `r`. For the Haar measure of a
real reductive group this is a polynomial bound for the volume of the sets `{H ≤ T}`. It makes the
functions of rapid decay with respect to `H` integrable against every power of `H`.

## Main definitions

* `TauCeti.GroupHeight.HasIntegrableInvPow H μ`: some negative power of `H` is `μ`-integrable.

## Main results

* `TauCeti.GroupHeight.hasIntegrableInvPow_iff_exists_rpow`: natural and real exponents give the
  same condition.
* `TauCeti.GroupHeight.hasIntegrableInvPow_one_iff`: the constant height has an integrable negative
  power exactly when the measure is finite.
* `TauCeti.GroupHeight.HasIntegrableInvPow.isLocallyFiniteMeasure`,
  `TauCeti.GroupHeight.HasIntegrableInvPow.sigmaFinite`: the measure is then locally finite and
  `σ`-finite.
* `TauCeti.GroupHeight.HasIntegrableInvPow.of_hasModerateGrowth`: the condition depends on the
  height only up to polynomial equivalence.
* `TauCeti.GroupHeight.exists_rpow_mul_le`: `H (x * y) ^ N ≤ C * (H x ^ N * H y ^ M)` for every real
  exponent `N`, with `M` depending on `N`.
* `TauCeti.GroupHeight.HasIntegrableInvPow.exists_integrableOn_univ_prod`: for a height on a product
  `G × G'`, a negative power is integrable on `G × S` with `S` compact, if this holds on `G`.
-/

public section

open MeasureTheory

namespace TauCeti.GroupHeight

variable {G : Type*} [TopologicalSpace G] [Group G] [MeasurableSpace G] {H H' : GroupHeight G}
  {μ : Measure G}

variable (H μ) in
/-- The height `H` **has an integrable negative power** with respect to the measure `μ`: the
function `H ^ (-N)` is integrable for some natural number `N`. -/
def HasIntegrableInvPow : Prop :=
  ∃ N : ℕ, Integrable (fun x ↦ (H x ^ N)⁻¹) μ

theorem hasIntegrableInvPow_def :
    H.HasIntegrableInvPow μ ↔ ∃ N : ℕ, Integrable (fun x ↦ (H x ^ N)⁻¹) μ :=
  Iff.rfl

/-- Every height has an integrable negative power with respect to a finite measure, for instance
the Haar measure of a compact group. -/
theorem HasIntegrableInvPow.of_isFiniteMeasure [IsFiniteMeasure μ] : H.HasIntegrableInvPow μ :=
  ⟨0, by simp⟩

/-- The constant height has an integrable negative power exactly when the measure is finite. So the
condition fails for the constant height and the Haar measure of a noncompact group. -/
@[simp]
theorem hasIntegrableInvPow_one_iff :
    (1 : GroupHeight G).HasIntegrableInvPow μ ↔ IsFiniteMeasure μ := by
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun _ ↦ .of_isFiniteMeasure⟩
  simp only [one_apply, one_pow, inv_one] at hN
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 hN

variable [OpensMeasurableSpace G]

/-- If one negative power of a height is integrable, so are all larger ones. -/
theorem integrable_inv_pow_of_le {N N' : ℕ} (h : Integrable (fun x ↦ (H x ^ N)⁻¹) μ)
    (hN : N ≤ N') : Integrable (fun x ↦ (H x ^ N')⁻¹) μ :=
  h.mono' (H.continuous.measurable.pow_const N').inv.aestronglyMeasurable <| .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (H.nonneg x) _))]
    exact inv_pow_le_inv_pow_of_le (H.one_le x) hN

/-- **Real exponents.** A height has an integrable negative power exactly when `H ^ (-r)` is
integrable for some real number `r`. -/
theorem hasIntegrableInvPow_iff_exists_rpow :
    H.HasIntegrableInvPow μ ↔ ∃ r : ℝ, Integrable (fun x ↦ H x ^ (-r)) μ := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, hN.congr (.of_forall fun x ↦ by
      simp only [Real.rpow_neg (H.nonneg x), Real.rpow_natCast])⟩
  · rintro ⟨r, hr⟩
    refine ⟨⌈r⌉₊, hr.mono' (H.continuous.measurable.pow_const _).inv.aestronglyMeasurable <|
      .of_forall fun x ↦ ?_⟩
    rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (H.nonneg x) _)), ← Real.rpow_natCast,
      ← Real.rpow_neg (H.nonneg x)]
    exact Real.rpow_le_rpow_of_exponent_le (H.one_le x) (neg_le_neg (Nat.le_ceil r))

omit [OpensMeasurableSpace G] in
/-- If a height has an integrable negative power, the measure is locally finite. -/
theorem HasIntegrableInvPow.isLocallyFiniteMeasure (h : H.HasIntegrableInvPow μ) :
    IsLocallyFiniteMeasure μ := by
  obtain ⟨N, hN⟩ := h
  exact Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    ((H.continuous.pow N).inv₀ fun x ↦ (pow_pos (H.pos x) N).ne')
    (fun x ↦ inv_pos.2 (pow_pos (H.pos x) N)) hN

omit [OpensMeasurableSpace G] in
/-- If a height has an integrable negative power, the measure is `σ`-finite. -/
theorem HasIntegrableInvPow.sigmaFinite (h : H.HasIntegrableInvPow μ) : SigmaFinite μ := by
  obtain ⟨N, hN⟩ := h
  exact Measure.sigmaFinite_of_integrable_exp (f := fun x ↦ Real.log (H x ^ N)⁻¹) <| by
    simpa only [Real.exp_log (inv_pos.2 (pow_pos (H.pos _) N))] using hN

/-- **Independence of the height.** If `H` is polynomially dominated by `H'` and has an integrable
negative power, then so has `H'`. -/
theorem HasIntegrableInvPow.of_hasModerateGrowth (h : H.HasIntegrableInvPow μ)
    (hH : HasModerateGrowth ⇑H' ⇑H) : H'.HasIntegrableInvPow μ := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨C, M, hle⟩ := (HasModerateGrowth.iff_nat H'.one_le).1 hH
  replace hle (x : G) : H x ≤ C * H' x ^ M := (Real.le_norm_self _).trans (hle x)
  refine ⟨M * N, (hN.const_mul (C ^ N)).mono'
    (H'.continuous.measurable.pow_const _).inv.aestronglyMeasurable (.of_forall fun x ↦ ?_)⟩
  have hpow : H x ^ N ≤ C ^ N * H' x ^ (M * N) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (H.nonneg x) (hle x) N
  have hx := pow_pos (H.pos x) N
  have hx' := pow_pos (H'.pos x) (M * N)
  rw [Real.norm_of_nonneg (inv_nonneg.2 hx'.le)]
  field_simp
  linarith

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
variable (H) in
/-- **Real powers of a height at a product.** For every real exponent `N`, also a negative one, the
function `H (x * y) ^ N` is bounded by `H x ^ N`, with the same exponent, times a power of `H y`. -/
theorem exists_rpow_mul_le (N : ℝ) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ ∀ x y, H (x * y) ^ N ≤ C * (H x ^ N * H y ^ M) := by
  obtain ⟨C, hC, hmul⟩ := H.exists_mul_le
  obtain ⟨C', k, hC', hinv⟩ := H.exists_inv_le
  have hle {t : ℝ} {n : ℕ} (h : t ≤ n) (y : G) : H y ^ t ≤ H y ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (H.one_le y) h
  rcases le_total 0 N with hN | hN
  · refine ⟨C ^ N, ⌈N⌉₊, by positivity, fun x y ↦ ?_⟩
    refine (Real.rpow_le_rpow (H.nonneg _) (hmul x y) hN).trans ?_
    rw [Real.mul_rpow hC.le (mul_nonneg (H.nonneg x) (H.nonneg y)),
      Real.mul_rpow (H.nonneg x) (H.nonneg y)]
    have := Real.rpow_nonneg (H.nonneg x) N
    gcongr
    exact hle (Nat.le_ceil N) y
  · -- For a negative exponent use `H x ≤ C * H (x * y) * H y⁻¹`.
    have hx (x y : G) : H x ≤ C * C' * H y ^ k * H (x * y) := calc
      H x ≤ C * (H (x * y) * H y⁻¹) := by simpa using hmul (x * y) y⁻¹
      _ ≤ C * (H (x * y) * (C' * H y ^ k)) := by
        have := H.nonneg (x * y)
        gcongr
        exact hinv y
      _ = _ := by ring
    refine ⟨(C * C') ^ (-N), ⌈k * -N⌉₊, by positivity, fun x y ↦ ?_⟩
    have hxy := H.pos (x * y)
    have hy := H.pos y
    have h := Real.rpow_le_rpow_of_nonpos (H.pos x) (hx x y) hN
    rw [Real.mul_rpow (by positivity) hxy.le, Real.mul_rpow (by positivity) (by positivity)] at h
    calc H (x * y) ^ N
        = (C * C') ^ (-N) *
            (((C * C') ^ N * (H y ^ k) ^ N * H (x * y) ^ N) * (H y ^ k) ^ (-N)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          field_simp
      _ ≤ (C * C') ^ (-N) * (H x ^ N * H y ^ ⌈k * -N⌉₊) := by
        have := Real.rpow_nonneg (H.nonneg x) N
        gcongr
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
        exact hle (Nat.le_ceil _) y

/-- **Integrability on a product with a compact factor.** If the restriction of a height `K` on
`G × G'` to `G` has an integrable negative power, then some negative power of `K` is integrable on
`G × S` for every compact measurable set `S`. The exponent does not depend on `S`. -/
theorem HasIntegrableInvPow.exists_integrableOn_univ_prod [SecondCountableTopology G]
    {G' : Type*} [TopologicalSpace G'] [Group G'] [MeasurableSpace G'] [OpensMeasurableSpace G']
    {ν : Measure G'} [SFinite ν] [IsFiniteMeasureOnCompacts ν] {K : GroupHeight (G × G')}
    (hK : K.restrictFst.HasIntegrableInvPow μ) :
    ∃ N : ℕ, ∀ S : Set G', IsCompact S → MeasurableSet S →
      IntegrableOn (fun p ↦ (K p ^ N)⁻¹) (Set.univ ×ˢ S) (μ.prod ν) := by
  have := hK.sigmaFinite
  obtain ⟨N, hN⟩ := hK
  refine ⟨N, fun S hS hSm ↦ ?_⟩
  obtain ⟨C, -, h⟩ := K.exists_forall_mem_le_restrictFst hS
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  refine ((hN.comp_fst (ν.restrict S)).const_mul (C ^ N)).mono'
    (K.continuous.measurable.pow_const N).inv.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hSm)]
    with p hp
  have hp' := pow_pos (K.pos p) N
  rw [Real.norm_of_nonneg (inv_nonneg.2 hp'.le), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hp' (pow_pos (K.restrictFst.pos _) N), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (K.restrictFst.nonneg _) (h p.1 p.2 hp).2 N

end TauCeti.GroupHeight
