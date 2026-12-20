/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Basic.Real.ConjExponents
import TauCeti.MeasureTheory.Function.L1Space.Integrable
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

More generally, bounded biorthogonal tests exist exactly for linearly independent families.
Coordinates with biorthogonal tests are linearly independent in `Lᵖ`
(`TauCeti.BiorthogonalAt.linearIndependent`). Conversely, on a σ-finite measure space, finitely
many linearly independent `Lᵖ` classes admit essentially bounded tests
(`TauCeti.linearIndependent_iff_exists_bounded_biorthogonalAt`). The pairings of the coordinates
with functions in every `Lq` fill the whole coefficient space: a linear functional vanishing on
them gives a linear combination of the coordinates whose integral over every set of finite
measure vanishes, so the combination is zero. No independence of the coordinates is assumed in
this part.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33. The characterization of
  linear independence extends the biorthogonal tests constructed in that proof.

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
  (∫ w, ‖w‖ ∂ν)⁻¹ • NormedSpace.normalize z

/-- The normalized phase is the scalar divided by its modulus times the mean modulus. -/
theorem endpointRepresentative_apply (ν : Measure 𝕜) (z : 𝕜) :
    ν.endpointRepresentative z = z / ((‖z‖ * ∫ w, ‖w‖ ∂ν : ℝ) : 𝕜) := by
  simp [endpointRepresentative, NormedSpace.normalize, RCLike.real_smul_eq_coe_mul,
    div_eq_mul_inv]
  ring

/-- The normalized phase vanishes at zero. -/
@[simp] theorem endpointRepresentative_zero (ν : Measure 𝕜) :
    ν.endpointRepresentative 0 = 0 := by
  simp [endpointRepresentative]

/-- The normalized phase is measurable, including at the origin. -/
@[fun_prop] theorem measurable_endpointRepresentative (ν : Measure 𝕜) :
    Measurable ν.endpointRepresentative := by
  unfold endpointRepresentative NormedSpace.normalize
  fun_prop

/-- The normalized phase is bounded by the reciprocal mean modulus. -/
theorem norm_endpointRepresentative_le (ν : Measure 𝕜) (z : 𝕜) :
    ‖ν.endpointRepresentative z‖ ≤ (∫ w, ‖w‖ ∂ν)⁻¹ := by
  have hm : 0 ≤ ∫ w : 𝕜, ‖w‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
  rw [endpointRepresentative, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm)]
  by_cases hz : z = 0
  · simp [hz, inv_nonneg.mpr hm]
  · simp [NormedSpace.norm_normalize hz]

/-- Pairing a scalar with its normalized phase gives its normalized modulus. -/
theorem mul_conj_endpointRepresentative (ν : Measure 𝕜) (z : 𝕜) :
    z * conj (ν.endpointRepresentative z) =
      ((‖z‖ / ∫ w, ‖w‖ ∂ν : ℝ) : 𝕜) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [endpointRepresentative_apply, map_div₀, RCLike.conj_ofReal, ← mul_div_assoc,
    RCLike.mul_conj]
  push_cast
  field_simp [RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

end MeasureTheory.Measure

namespace TauCeti

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]

/-- Scalar coordinates and their biorthogonal tests at conjugate exponents on one measure
space. The pairing is linear in the coordinate and conjugate-linear in the test. -/
structure BiorthogonalAt (a b : ι → Ω → 𝕜) (p : ℝ≥0∞) (μ : Measure Ω) : Prop where
  /-- Integrability of the coordinates. -/
  memLp_left : ∀ i, MemLp (a i) p μ
  /-- Integrability of the tests at the conjugate exponent. -/
  memLp_right : ∀ j, MemLp (b j) p.conjExponent μ
  /-- Each test pairs to one with its coordinate. -/
  integral_mul_conj_self : ∀ i, (∫ ω, a i ω * conj (b i ω) ∂μ) = 1
  /-- Each test annihilates the other coordinates. -/
  integral_mul_conj_of_ne : ∀ ⦃i j⦄, i ≠ j → (∫ ω, a i ω * conj (b j ω) ∂μ) = 0

/-- The pairing of coordinate `i` with test `j` is the Kronecker delta. -/
theorem BiorthogonalAt.integral_mul_conj {a b : ι → Ω → 𝕜} {p : ℝ≥0∞} {μ : Measure Ω}
    (h : BiorthogonalAt a b p μ) [DecidableEq ι] (i j : ι) :
    (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst j
    exact h.integral_mul_conj_self i
  · exact h.integral_mul_conj_of_ne hij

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
  simp_rw [Measure.mul_conj_endpointRepresentative,
    integral_map ha.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : 𝕜 ↦ ‖z‖) (μ.map a))]
  rw [integral_ofReal, integral_div, div_self hp.ne', RCLike.ofReal_one]

/-- The essential supremum of the normalized phase is exactly the reciprocal mean modulus. -/
theorem eLpNorm_endpointRepresentative (ha : Integrable a μ)
    (hp : 0 < ∫ ω, ‖a ω‖ ∂μ) :
    eLpNorm (fun ω ↦ (μ.map a).endpointRepresentative (a ω)) ∞ μ =
      (eLpNorm a 1 μ)⁻¹ := by
  have hnorm := ha.eLpNorm_one_eq_ofReal_integral_norm
  apply le_antisymm
  · rw [eLpNorm_exponent_top ha.aemeasurable.memLp_endpointRepresentative.aestronglyMeasurable]
    have hb := eLpNormEssSup_le_of_ae_bound (μ := μ)
      (.of_forall fun ω ↦ (μ.map a).norm_endpointRepresentative_le (a ω))
    rw [integral_map ha.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : 𝕜 ↦ ‖z‖) (μ.map a))] at hb
    simpa only [hnorm, ENNReal.ofReal_inv_of_pos hp] using hb
  · exact TauCeti.inv_eLpNorm_le_of_integral_mul_conj_eq_one
      (ha.integral_mul_conj_endpointRepresentative hp)

/-- Among all scalar tests with pairing one, the normalized phase has minimal essential
supremum. The competing test need not be assumed bounded or measurable. -/
theorem eLpNorm_endpointRepresentative_le (ha : Integrable a μ) {b : Ω → 𝕜}
    (hab : ∫ ω, a ω * conj (b ω) ∂μ = 1) :
    eLpNorm (fun ω ↦ (μ.map a).endpointRepresentative (a ω)) ∞ μ ≤ eLpNorm b ∞ μ := by
  have h0 := TauCeti.eLpNorm_ne_zero_of_integral_mul_conj_eq_one
    (p := (1 : ℝ≥0∞)) (q := ∞) hab
  have hp := ha.eLpNorm_one_ne_zero_iff.mp h0
  rw [ha.eLpNorm_endpointRepresentative hp]
  exact TauCeti.inv_eLpNorm_le_of_integral_mul_conj_eq_one hab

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
  dsimp only
  refine ⟨⟨fun i ↦ memLp_one_iff_integrable.mpr (ha i), ?_, ?_, ?_⟩, ?_⟩
  · simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := 1) (q := ∞)] using
      fun i ↦ (ha i).aemeasurable.memLp_endpointRepresentative
  · exact fun i ↦ (ha i).integral_mul_conj_endpointRepresentative (hp i)
  · intro i j hij
    exact (hi hij).integral_mul_comp_eq_zero (ha i).aemeasurable (ha j).aemeasurable
      (hc i) ((RCLike.continuous_conj.measurable.comp
        (μ.map (a j)).measurable_endpointRepresentative).aestronglyMeasurable)
  · intro i
    rw [(ha i).eLpNorm_endpointRepresentative (hp i)]
    apply ENNReal.mul_inv_cancel _ (memLp_one_iff_integrable.mpr (ha i)).eLpNorm_ne_top
    exact (ha i).eLpNorm_one_ne_zero_iff.mpr (hp i)

end TauCeti

namespace TauCeti

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinates admitting biorthogonal tests are linearly independent in `Lᵖ`: pairing with the
`j`-th test recovers the `j`-th coefficient of every finite linear combination. The index set
may be infinite, and the measure is arbitrary. -/
theorem BiorthogonalAt.linearIndependent {a b : ι → Ω → 𝕜} (h : BiorthogonalAt a b p μ) :
    LinearIndependent 𝕜 fun i ↦ (h.memLp_left i).toLp (a i) := by
  classical
  let P := (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ p p.conjExponent
  let Φ : Lp 𝕜 p μ →ₗ[𝕜] ι → 𝕜 :=
    LinearMap.pi fun j ↦ (P.flip ((h.memLp_right j).star.toLp _)).toLinearMap
  refine LinearIndependent.of_comp Φ ?_
  convert Pi.linearIndependent_single_one ι 𝕜 with i
  ext j
  rw [Pi.single_apply, eq_comm (a := j), ← h.integral_mul_conj i j]
  simp only [Function.comp_apply, Φ, LinearMap.pi_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.flip_apply, P, ContinuousLinearMap.lpPairing_mul_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp_left i).coeFn_toLp, (h.memLp_right j).star.coeFn_toLp] with ω h₁ h₂
  simp [h₁, h₂, RCLike.star_def]

/-- A linear combination of linearly independent `Lᵖ` coordinates whose products with the
indicator of every set of finite measure integrate to zero has zero coefficients. -/
private theorem eq_zero_of_forall_sum_mul_integral_mul_indicator_eq_zero [Fintype ι]
    [SigmaFinite μ] {a : ι → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ)
    (hli : LinearIndependent 𝕜 fun i ↦ (ha i).toLp (a i)) {c : ι → 𝕜}
    (hc : ∀ s, MeasurableSet s → μ s < ∞ →
      ∑ i, c i * ∫ ω, a i ω * s.indicator (fun _ ↦ (1 : 𝕜)) ω ∂μ = 0) :
    c = 0 := by
  refine funext <| Fintype.linearIndependent_iff.1 hli c ?_
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ Fact.out hs.ne) fun s hs hμs ↦ ?_
  have hs₁ : MemLp (s.indicator fun _ ↦ (1 : 𝕜)) p.conjExponent μ :=
    memLp_indicator_const _ hs.nullMeasurableSet 1 (.inr hμs.ne)
  -- Pairing with the indicator of `s` is a continuous linear functional on `Lᵖ`.
  let ℓ := ((ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ p p.conjExponent).flip (hs₁.toLp _)
  have hℓ : ∀ F : Lp 𝕜 p μ, ℓ F = ∫ ω, F ω * s.indicator (fun _ ↦ (1 : 𝕜)) ω ∂μ := by
    intro F
    simp only [ℓ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hs₁.coeFn_toLp] with ω hω
    rw [hω]
  have hset : ∀ F : Lp 𝕜 p μ, ∫ ω in s, F ω ∂μ = ℓ F := by
    intro F
    rw [hℓ, ← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [hset, map_sum, ← hc s hs hμs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hℓ, smul_eq_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(ha i).coeFn_toLp] with ω hω
  rw [hω]

/-- On a σ-finite measure space, a finite family of linearly independent `Lᵖ` classes admits
essentially bounded biorthogonal tests at the conjugate exponent. -/
theorem exists_bounded_biorthogonalAt_of_linearIndependent [Finite ι] [SigmaFinite μ]
    {a : ι → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ)
    (hli : LinearIndependent 𝕜 fun i ↦ (ha i).toLp (a i)) :
    ∃ b : ι → Ω → 𝕜, (∀ j, MemLp (b j) ∞ μ) ∧ BiorthogonalAt a b p μ := by
  classical
  cases nonempty_fintype ι
  -- The tests: scalar functions lying in every `Lq`.
  let V : Submodule 𝕜 (Ω → 𝕜) :=
    { carrier := {h | ∀ q, MemLp h q μ}
      add_mem' := fun hf hg q ↦ (hf q).add (hg q)
      zero_mem' := fun _ ↦ MemLp.zero
      smul_mem' := fun c _ hh q ↦ (hh q).const_smul c }
  have hint : ∀ i (h : V), Integrable (fun ω ↦ a i ω * (h : Ω → 𝕜) ω) μ :=
    fun i h ↦ (ha i).integrable_mul (h.property p.conjExponent)
  -- The coefficient map sending a test to its pairings with the coordinates.
  let T : V →ₗ[𝕜] ι → 𝕜 :=
    { toFun := fun h i ↦ ∫ ω, a i ω * (h : Ω → 𝕜) ω ∂μ
      map_add' := fun h g ↦ funext fun i ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, integral_add (hint i h) (hint i g)]
      map_smul' := fun c h ↦ funext fun i ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm (a i _), integral_const_mul] }
  -- A functional vanishing on the range of `T` vanishes, so `T` is onto.
  have hT : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨f, hf₀, hf⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    have hfT : ∀ h, f (T h) = 0 := fun h ↦ by
      simpa [hf] using Submodule.mem_map_of_mem (f := f) (LinearMap.mem_range_self T h)
    have hc := eq_zero_of_forall_sum_mul_integral_mul_indicator_eq_zero ha hli
      (c := fun i ↦ f fun j ↦ if i = j then 1 else 0) fun s hs hμs ↦ by
        have := hfT ⟨_, fun q ↦ memLp_indicator_const q hs.nullMeasurableSet (1 : 𝕜)
          (.inr hμs.ne)⟩
        rw [LinearMap.pi_apply_eq_sum_univ] at this
        simpa [T, mul_comm] using this
    refine hf₀ (LinearMap.ext fun x ↦ ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [congrFun hc]
  choose h hh using fun j ↦ LinearMap.range_eq_top.1 hT (Pi.single j 1)
  refine ⟨fun j ω ↦ conj ((h j : Ω → 𝕜) ω), fun j ↦ ((h j).property ∞).star,
    ⟨ha, fun j ↦ ((h j).property _).star, fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · simpa [T] using congrFun (hh i) i
  · simpa [T, Pi.single_apply, hij] using congrFun (hh j) i

/-- On a σ-finite measure space, a finite family of `Lᵖ` classes is linearly independent exactly
when it admits essentially bounded biorthogonal tests at the conjugate exponent. -/
theorem linearIndependent_iff_exists_bounded_biorthogonalAt [Finite ι] [SigmaFinite μ]
    {a : ι → Ω → 𝕜} (ha : ∀ i, MemLp (a i) p μ) :
    LinearIndependent 𝕜 (fun i ↦ (ha i).toLp (a i)) ↔
      ∃ b : ι → Ω → 𝕜, (∀ j, MemLp (b j) ∞ μ) ∧ BiorthogonalAt a b p μ :=
  ⟨exists_bounded_biorthogonalAt_of_linearIndependent ha, fun ⟨_, _, h⟩ ↦ h.linearIndependent⟩

end TauCeti
