/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Probability.Independence.Integration

/-!
# Bounded biorthogonal tests for integrable coordinates

Pairwise independent centered integrable scalar coordinates with positive mean modulus admit
bounded biorthogonal tests even when the coordinates themselves are unbounded. Divide each
coordinate's phase by its mean modulus, with value zero at zero. Its pairing with that
coordinate is one, and independence makes the
other pairings vanish. Each test has the smallest possible essential supremum among all tests
whose pairing with its coordinate is one.

These tests recover coefficients of finite random sums at the `L¹` endpoint without requiring
a second moment. The construction works over the real or complex field and for arbitrary
index sets. `TauCeti.BiorthogonalAt` records the conjugate-exponent integrability and moment
identities needed for coefficient duality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33.

The norm-minimality argument uses `TauCeti.enorm_integral_smul_le`.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The phase normalized by the mean modulus of a scalar law, with value zero at zero.
For a law of positive mean modulus this is the bounded test for its coordinate at exponent one. -/
def endpointRepresentative (ν : Measure 𝕜) (z : 𝕜) : 𝕜 :=
  z / ((‖z‖ * ∫ w, ‖w‖ ∂ν : ℝ) : 𝕜)

/-- The normalized phase is the scalar divided by its modulus times the mean modulus. -/
theorem endpointRepresentative_apply (ν : Measure 𝕜) (z : 𝕜) :
    ν.endpointRepresentative z = z / ((‖z‖ * ∫ w, ‖w‖ ∂ν : ℝ) : 𝕜) := (rfl)

/-- The normalized phase vanishes at zero. -/
@[simp] theorem endpointRepresentative_zero (ν : Measure 𝕜) :
    ν.endpointRepresentative 0 = 0 := by
  simp [endpointRepresentative]

/-- The normalized phase is measurable, including at the origin. -/
@[fun_prop] theorem measurable_endpointRepresentative (ν : Measure 𝕜) :
    Measurable ν.endpointRepresentative := by
  unfold endpointRepresentative
  fun_prop

/-- The normalized phase is bounded by the reciprocal mean modulus. -/
theorem norm_endpointRepresentative_le (ν : Measure 𝕜) (z : 𝕜) :
    ‖ν.endpointRepresentative z‖ ≤ (∫ w, ‖w‖ ∂ν)⁻¹ := by
  have hm : 0 ≤ ∫ w : 𝕜, ‖w‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
  by_cases hz : z = 0
  · simp [hz, inv_nonneg.mpr hm]
  rw [endpointRepresentative, norm_div, RCLike.norm_ofReal,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) hm)]
  exact le_of_eq (by field_simp [norm_ne_zero_iff.mpr hz])

/-- Pairing a scalar with its normalized phase gives its normalized modulus. -/
theorem mul_conj_endpointRepresentative (ν : Measure 𝕜) (z : 𝕜) :
    z * conj (ν.endpointRepresentative z) =
      ((‖z‖ / ∫ w, ‖w‖ ∂ν : ℝ) : 𝕜) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [endpointRepresentative, map_div₀, RCLike.conj_ofReal, ← mul_div_assoc,
    RCLike.mul_conj]
  push_cast
  field_simp [RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

end MeasureTheory.Measure

namespace TauCeti

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]

open Classical in
/-- Scalar coordinates and their biorthogonal tests at conjugate exponents on one measure
space. The pairing is linear in the coordinate and conjugate-linear in the test. -/
structure BiorthogonalAt (a b : ι → Ω → 𝕜) (p : ℝ≥0∞) (μ : Measure Ω) : Prop where
  /-- Integrability of the coordinates. -/
  memLp_left : ∀ i, MemLp (a i) p μ
  /-- Integrability of the tests at the conjugate exponent. -/
  memLp_right : ∀ j, MemLp (b j) p.conjExponent μ
  /-- The tests recover the individual scalar coefficients. -/
  integral_mul_conj : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) =
    if i = j then 1 else 0

end TauCeti

namespace AEMeasurable

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  {μ : Measure Ω} {a : Ω → 𝕜}

/-- An almost everywhere measurable coordinate has an essentially bounded normalized phase. -/
theorem memLp_endpointRepresentative (ha : AEMeasurable a μ) :
    MemLp (fun ω ↦ (μ.map a).endpointRepresentative (a ω)) ∞ μ := by
  exact memLp_top_of_bound
    ((μ.map a).measurable_endpointRepresentative.comp_aemeasurable ha).aestronglyMeasurable _
    (.of_forall fun ω ↦ (μ.map a).norm_endpointRepresentative_le (a ω))

end AEMeasurable

namespace MeasureTheory.Integrable

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  {μ : Measure Ω} {a : Ω → 𝕜}

/-- A nonzero integrable coordinate pairs to one with its normalized phase. -/
theorem integral_mul_conj_endpointRepresentative (ha : Integrable a μ)
    (hp : 0 < ∫ ω, ‖a ω‖ ∂μ) :
    ∫ ω, a ω * conj ((μ.map a).endpointRepresentative (a ω)) ∂μ = 1 := by
  have hmap : ∫ z, ‖z‖ ∂μ.map a = ∫ ω, ‖a ω‖ ∂μ :=
    integral_map ha.aemeasurable (by fun_prop)
  simp_rw [Measure.mul_conj_endpointRepresentative, hmap]
  rw [integral_ofReal, integral_div, div_self hp.ne', RCLike.ofReal_one]

/-- The essential supremum of the normalized phase is exactly the reciprocal mean modulus. -/
theorem eLpNorm_endpointRepresentative (ha : Integrable a μ)
    (hp : 0 < ∫ ω, ‖a ω‖ ∂μ) :
    eLpNorm (fun ω ↦ (μ.map a).endpointRepresentative (a ω)) ∞ μ =
      (eLpNorm a 1 μ)⁻¹ := by
  have hmap : ∫ z, ‖z‖ ∂μ.map a = ∫ ω, ‖a ω‖ ∂μ :=
    integral_map ha.aemeasurable (by fun_prop)
  have hnorm : eLpNorm a 1 μ = ENNReal.ofReal (∫ ω, ‖a ω‖ ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm ha.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm ha]
  have h0 : eLpNorm a 1 μ ≠ 0 := by rw [hnorm]; exact ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  apply le_antisymm
  · rw [eLpNorm_exponent_top ha.aemeasurable.memLp_endpointRepresentative.aestronglyMeasurable]
    have hb := eLpNormEssSup_le_of_ae_bound (μ := μ)
      (.of_forall fun ω ↦ (μ.map a).norm_endpointRepresentative_le (a ω))
    simpa [hmap, hnorm, ENNReal.ofReal_inv_of_pos hp] using hb
  · apply (ENNReal.inv_le_iff_le_mul (fun _ ↦ h0)
      (fun h ↦ ((memLp_one_iff_integrable.mpr ha).eLpNorm_ne_top h).elim)).2
    have hb := TauCeti.enorm_integral_smul_le (μ := μ) (p := (1 : ℝ≥0∞)) (q := ∞)
      (a := a) (f := fun ω ↦ conj ((μ.map a).endpointRepresentative (a ω)))
    have hconj : eLpNorm (fun ω ↦ conj ((μ.map a).endpointRepresentative (a ω))) ∞ μ =
        eLpNorm (fun ω ↦ (μ.map a).endpointRepresentative (a ω)) ∞ μ :=
      eLpNorm_conj _ _ _
    rw [hconj] at hb
    simpa only [smul_eq_mul, ha.integral_mul_conj_endpointRepresentative hp,
      eNorm_one] using hb

/-- Among all scalar tests with pairing one, the normalized phase has minimal essential
supremum. The competing test need not be assumed bounded or measurable. -/
theorem eLpNorm_endpointRepresentative_le (ha : Integrable a μ) {b : Ω → 𝕜}
    (hab : ∫ ω, a ω * conj (b ω) ∂μ = 1) :
    eLpNorm (fun ω ↦ (μ.map a).endpointRepresentative (a ω)) ∞ μ ≤ eLpNorm b ∞ μ := by
  have hb := TauCeti.enorm_integral_smul_le (μ := μ) (p := (1 : ℝ≥0∞)) (q := ∞)
    (a := a) (f := fun ω ↦ conj (b ω))
  have hconj : eLpNorm (fun ω ↦ conj (b ω)) ∞ μ = eLpNorm b ∞ μ := eLpNorm_conj _ _ _
  rw [hconj] at hb
  have hbound : 1 ≤ eLpNorm a 1 μ * eLpNorm b ∞ μ := by
    simpa only [smul_eq_mul, hab, eNorm_one] using hb
  have h0 : eLpNorm a 1 μ ≠ 0 := by
    intro h
    simp [h] at hbound
  have hp : 0 < ∫ ω, ‖a ω‖ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm ha.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ha] at h0
    exact (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h0))
  rw [ha.eLpNorm_endpointRepresentative hp]
  exact (ENNReal.inv_le_iff_le_mul (fun _ ↦ h0)
    (fun h ↦ ((memLp_one_iff_integrable.mpr ha).eLpNorm_ne_top h).elim)).2 hbound

end MeasureTheory.Integrable

namespace TauCeti

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  {μ : Measure Ω} {a : ι → Ω → 𝕜}

/-- Normalized phases give bounded biorthogonal tests for pairwise independent, centered,
nonzero integrable coordinates. Each coordinate-test norm product is exactly one.
No common law, finite index set, or second moment is required. -/
theorem endpoint_biorthogonal (hi : Pairwise fun i j ↦ IndepFun (a i) (a j) μ)
    (ha : ∀ i, Integrable (a i) μ) (hc : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (hp : ∀ i, 0 < ∫ ω, ‖a i ω‖ ∂μ) :
    let b := fun i ω ↦ (μ.map (a i)).endpointRepresentative (a i ω)
    BiorthogonalAt a b 1 μ ∧ ∀ i, eLpNorm (a i) 1 μ * eLpNorm (b i) ∞ μ = 1 := by
  classical
  dsimp only
  refine ⟨⟨fun i ↦ memLp_one_iff_integrable.mpr (ha i), ?_, ?_⟩, ?_⟩
  · simpa only [ENNReal.conjExponent, tsub_self, ENNReal.inv_zero, add_top] using
      fun i ↦ (ha i).aemeasurable.memLp_endpointRepresentative
  · intro i j
    split_ifs with hij
    · subst j
      exact (ha i).integral_mul_conj_endpointRepresentative (hp i)
    · exact (hi hij).integral_mul_comp_eq_zero (ha i).aemeasurable (ha j).aemeasurable
        (hc i) ((continuous_star.measurable.comp
          (μ.map (a j)).measurable_endpointRepresentative).aestronglyMeasurable)
  · intro i
    rw [(ha i).eLpNorm_endpointRepresentative (hp i)]
    apply ENNReal.mul_inv_cancel _ (memLp_one_iff_integrable.mpr (ha i)).eLpNorm_ne_top
    rw [eLpNorm_one_eq_lintegral_eNorm (ha i).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (ha i)]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hp i))

end TauCeti
