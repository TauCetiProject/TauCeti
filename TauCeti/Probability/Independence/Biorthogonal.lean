/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Probability.Independence.Integration

/-!
# Biorthogonal tests for independent coordinates

Pairwise independent centered integrable scalar coordinates with positive mean modulus admit
bounded biorthogonal tests even when the coordinates themselves are unbounded. Divide each
coordinate's phase by its mean modulus, with value zero at zero. Its pairing with that
coordinate is one, and independence makes the
other pairings vanish. Each test has the smallest possible essential supremum among all tests
whose pairing with its coordinate is one. These tests satisfy `TauCeti.BiorthogonalAt` at
exponent one, and recover coefficients of finite random sums at the `L¹` endpoint without
requiring a second moment.

With a second moment the coordinates need no separate tests: pairwise independent centered
coordinates of second absolute moment one are their own biorthogonal tests at every exponent `p`
for which they lie in both `Lᵖ` and the conjugate space
(`Pairwise.biorthogonalAt_self`). For coordinates with a common law these
are moment conditions on the law alone (`Pairwise.biorthogonalAt_self_of_hasLaw`). The coordinates
of a finite product of such laws are an example (`TauCeti.biorthogonalAt_eval_pi`).

Under the same moment conditions, products of independent coordinates over distinct finite sets
`A i` of indices are also their own tests
(`ProbabilityTheory.iIndepFun.biorthogonalAt_finsetProd`). For coordinates of modulus one, such as
random signs or uniform complex phases, this holds at every exponent, and all finite sets of random
signs give the Walsh functions. These products need not be pairwise independent, and here the
coordinates are assumed jointly independent.

The first two constructions work over the real or complex field and for arbitrary index sets, and
assume only pairwise independence of the coordinates. The structure `TauCeti.BiorthogonalAt`,
recording the conjugate-exponent integrability and moment identities needed for coefficient
duality, its Kronecker-delta lemma `TauCeti.BiorthogonalAt.integral_mul_conj`, and the
characterization of linear independence in `Lᵖ` are all in
`TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic`.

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

section SelfBiorthogonal

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {p : ℝ≥0∞}

/-- Pairwise independent centered coordinates of second absolute moment one are their own
biorthogonal tests at every exponent `p` for which they lie in `Lᵖ` and in the conjugate
space. The coordinates may have different laws, and neither the index set nor the measure need
be finite. -/
theorem _root_.Pairwise.biorthogonalAt_self
    (hi : Pairwise fun i j ↦ IndepFun (a i) (a j) μ)
    (hp : ∀ i, MemLp (a i) p μ) (hq : ∀ i, MemLp (a i) p.conjExponent μ)
    (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0) (hsecond : ∀ i, ∫ ω, ‖a i ω‖ ^ 2 ∂μ = 1) :
    BiorthogonalAt a a p μ := by
  classical
  have h := integral_mul_star_eq_ite_of_pairwise_indepFun hi
    (fun i ↦ (hp i).aestronglyMeasurable.aemeasurable) hmean hsecond
  refine ⟨hp, hq, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [RCLike.star_def, ite_true] using h i i
  · simpa only [RCLike.star_def, ite_eq_right hij] using h i j

/-- Pairwise independent coordinates with a common centered law of second absolute moment one
are their own biorthogonal tests at every exponent `p` for which the law has moments of orders
`p` and the conjugate exponent. -/
theorem _root_.Pairwise.biorthogonalAt_self_of_hasLaw {ν : Measure 𝕜}
    (hi : Pairwise fun i j ↦ IndepFun (a i) (a j) μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hp : MemLp id p ν) (hq : MemLp id p.conjExponent ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    BiorthogonalAt a a p μ :=
  hi.biorthogonalAt_self (fun i ↦ (ha i).memLp hp)
    (fun i ↦ (ha i).memLp hq) (fun i ↦ (ha i).integral_eq.trans hmean)
    (fun i ↦ ((ha i).integral_comp (f := fun z : 𝕜 ↦ ‖z‖ ^ 2) (by fun_prop)).trans hsecond)

/-- The coordinates of a finite product of centered probability laws `ν i` of second absolute moment
one are their own biorthogonal tests at every exponent `p` for which all the laws have moments of
orders `p` and the conjugate exponent. The laws may be different. -/
theorem biorthogonalAt_eval_pi [Fintype ι] {ν : ι → Measure 𝕜} [∀ i, IsProbabilityMeasure (ν i)]
    (hp : ∀ i, MemLp id p (ν i)) (hq : ∀ i, MemLp id p.conjExponent (ν i))
    (hmean : ∀ i, ∫ z, z ∂ν i = 0) (hsecond : ∀ i, ∫ z, ‖z‖ ^ 2 ∂ν i = 1) :
    BiorthogonalAt (fun i (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) p (Measure.pi ν) := by
  have hi : iIndepFun (fun i (z : ι → 𝕜) ↦ z i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id
  have hl (i : ι) : HasLaw (fun z : ι → 𝕜 ↦ z i) (ν i) (Measure.pi ν) :=
    (measurePreserving_eval ν i).hasLaw
  exact Pairwise.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij)
    (fun i ↦ (hl i).memLp (hp i)) (fun i ↦ (hl i).memLp (hq i))
    (fun i ↦ (hl i).integral_eq.trans (hmean i))
    (fun i ↦ ((hl i).integral_comp (f := fun z : 𝕜 ↦ ‖z‖ ^ 2) (by fun_prop)).trans (hsecond i))

/-- Products of independent centered coordinates of second absolute moment one over distinct finite
sets of indices are biorthogonal to themselves at every exponent `p` for which the coordinates lie
in `Lᵖ` and in the conjugate space. The coordinates may have different laws. -/
theorem _root_.ProbabilityTheory.iIndepFun.biorthogonalAt_finsetProd {κ : Type*}
    {z : κ → Ω → 𝕜} {A : ι → Finset κ} (hi : iIndepFun z μ) (hp : ∀ q, MemLp (z q) p μ)
    (hq : ∀ q, MemLp (z q) p.conjExponent μ) (hmean : ∀ q, ∫ ω, z q ω ∂μ = 0)
    (hsecond : ∀ q, ∫ ω, ‖z q ω‖ ^ 2 ∂μ = 1) (hA : Function.Injective A) :
    BiorthogonalAt (fun i ω ↦ ∏ q ∈ A i, z q ω) (fun i ω ↦ ∏ q ∈ A i, z q ω) p μ := by
  classical
  have hz (q : κ) : AEMeasurable (z q) μ := (hp q).aestronglyMeasurable.aemeasurable
  refine ⟨fun i ↦ hi.memLp_finsetProd _ fun q _ ↦ hp q,
    fun i ↦ hi.memLp_finsetProd _ fun q _ ↦ hq q, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · -- The integrand is the product of the independent variables `‖z q‖ ^ 2`.
    have hsq : iIndepFun (fun (q : A i) ω ↦ ‖z q ω‖ ^ 2) μ :=
      (hi.precomp Subtype.val_injective).comp (fun _ c ↦ ‖c‖ ^ 2) fun _ ↦ by fun_prop
    have h := hsq.integral_fun_prod_eq_prod_integral fun q ↦
      ((hz q).norm.pow_const 2).aestronglyMeasurable
    have hprod (ω : Ω) : (∏ q ∈ A i, z q ω) * conj (∏ q ∈ A i, z q ω) =
        ((∏ q : A i, ‖z q ω‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.mul_conj, norm_prod, ← Finset.prod_coe_sort (A i), ← RCLike.ofReal_pow,
        Finset.prod_pow]
    simp only [hprod]
    rw [integral_ofReal, h]
    simp [hsecond]
  · -- Some coordinate is a factor of only one of the two products, and it is centered.
    let e : A i ⊕ A j → κ := Sum.elim (↑) (↑)
    let g : A i ⊕ A j → 𝕜 → 𝕜 := Sum.elim (fun _ ↦ id) fun _ ↦ conj
    have hg (s) : @Measurable 𝕜 𝕜 _ RCLike.measurableSpace (g s) := by
      refine @Continuous.measurable _ _ _ _ _ _ RCLike.measurableSpace _ _ ?_
      rcases s with _ | _
      exacts [continuous_id, RCLike.continuous_conj]
    have hprod (ω : Ω) : (∏ q ∈ A i, z q ω) * conj (∏ q ∈ A j, z q ω) =
        ∏ s, g s (z (e s) ω) := by
      rw [Fintype.prod_sum_type, map_prod, ← Finset.prod_coe_sort (A i),
        ← Finset.prod_coe_sort (A j)]
      rfl
    simp only [hprod]
    obtain ⟨q, hq⟩ : ∃ q, ¬(q ∈ A i ↔ q ∈ A j) := by
      by_contra! h
      exact hij (hA (Finset.ext h))
    by_cases hqi : q ∈ A i
    · refine hi.integral_fun_prod_comp_eq_zero hz hg (t := .inl ⟨q, hqi⟩) ?_ (hmean q)
      rintro (s | s) hs
      · exact congrArg _ (Subtype.ext hs)
      · have hs' : (s : κ) = q := hs
        exact absurd ⟨fun _ ↦ hs' ▸ s.property, fun _ ↦ hqi⟩ hq
    · have hqj : q ∈ A j := by tauto
      refine hi.integral_fun_prod_comp_eq_zero hz hg (t := .inr ⟨q, hqj⟩) ?_ ?_
      · rintro (s | s) hs
        · have hs' : (s : κ) = q := hs
          exact absurd (hs' ▸ s.property) hqi
        · exact congrArg _ (Subtype.ext hs)
      · exact integral_conj.trans ((congrArg conj (hmean q)).trans (map_zero _))

end SelfBiorthogonal

end TauCeti
