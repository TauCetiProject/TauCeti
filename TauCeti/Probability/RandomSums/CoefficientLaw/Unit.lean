/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.RingEquiv
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Probability.RandomSums.Norm.Realification

/-!
# Unit laws over a general scalar field are signs or phases

An `RCLike` field is isomorphic to `ℝ` or to `ℂ`, and an isomorphism preserving real parts carries
unit laws to unit laws (`MeasureTheory.Measure.IsUnitLaw.map_ringEquiv`). By uniqueness of the
unit probability law the image is the Rademacher law or the uniform phase law. Hence each
seminormed space over the field is a real or a complex space with the same norm, in which the
random norms for a unit probability law are those for signs or for phases
(`MeasureTheory.Measure.IsUnitLaw.exists_lawNorm_eq_rademacherMeasure_or_phaseLaw`). This transfers
estimates known for both of these laws to unit probability laws over every `RCLike` field.

As an application, the random norms for a unit probability law and for real signs bound each other
up to the factor `π / 2` at every moment from one to infinity
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_pi_div_two_mul_rademacherMeasure` and
`MeasureTheory.Measure.IsUnitLaw.lawNorm_rademacherMeasure_le_pi_div_two_mul`). Over `ℂ` this is the
comparison of phases with signs, and over `ℝ` the two norms are equal.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open TauCeti TauCeti.Probability
open scoped ENNReal Real

namespace MeasureTheory.Measure

universe w

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

/-- **Reduction to signs and phases.** For a unit probability law `ν` over an `RCLike` field, each
seminormed space over the field carries a real normed space structure in which the `ν`-random
norms of finite tuples are those for the Rademacher law, or a complex one in which they are those
for the uniform phase law. The tuples may be indexed by any finite type. The norm of the space and
the moment exponents are unchanged. -/
theorem IsUnitLaw.exists_lawNorm_eq_rademacherMeasure_or_phaseLaw [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (∃ _ : NormedSpace ℝ E, ∀ (ι : Type w) [Fintype ι] (s : ℝ≥0∞) (x : ι → E),
      lawNorm ν s x = lawNorm rademacherMeasure s x) ∨
    ∃ _ : NormedSpace ℂ E, ∀ (ι : Type w) [Fintype ι] (s : ℝ≥0∞) (x : ι → E),
      lawNorm ν s x = lawNorm phaseLaw s x := by
  have key {𝕜' : Type} [RCLike 𝕜'] [MeasurableSpace 𝕜'] [BorelSpace 𝕜'] (e : 𝕜 ≃+* 𝕜')
      (hre : ∀ z, RCLike.re (e z) = RCLike.re z) {μ : Measure 𝕜'} [IsProbabilityMeasure μ]
      (hμ : IsUnitLaw μ) : ∃ _ : NormedSpace 𝕜' E, ∀ (ι : Type w) [Fintype ι] (s : ℝ≥0∞)
        (x : ι → E), lawNorm ν s x = lawNorm μ s x := by
    have hn (z : 𝕜) : ‖e z‖ = ‖z‖ := e.toRingHom.norm_map_of_re hre z
    have he : Measurable e := (AddMonoidHomClass.isometry_of_norm e hn).continuous.measurable
    have : IsProbabilityMeasure (ν.map e) :=
      (isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
    obtain ⟨_, hsmul⟩ := e.exists_normedSpace_forall_smul_eq hn E
    refine ⟨‹_›, fun ι _ s x ↦ ?_⟩
    have hp : MeasurePreserving e ν μ := ⟨he, (hν.map_ringEquiv e hre).unique hμ⟩
    exact (hp.lawNorm_eq_of_smul hsmul s x).symm
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · exact .inl (key (RCLike.realRingEquiv hI) (by simp) isUnitLaw_rademacherMeasure)
  · exact .inr (key (RCLike.complexRingEquiv hI) (by simp) isUnitLaw_phaseLaw)

section PiDivTwo

private theorem one_le_ofReal_pi_div_two : 1 ≤ ENNReal.ofReal (π / 2) :=
  ENNReal.one_le_ofReal.2 Real.one_le_pi_div_two

variable {ι : Type w} {E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] {s : ℝ≥0∞} [IsProbabilityMeasure ν]

/-- **Unit laws against signs.** Over `𝕜 = ℝ` or `ℂ`, the random norm with a unit probability law is
at most `π / 2` times the real-sign norm, for moments at least one. -/
theorem IsUnitLaw.lawNorm_le_pi_div_two_mul_rademacherMeasure (hν : IsUnitLaw ν) (hs : 1 ≤ s)
    (x : ι → E) :
    lawNorm ν s x ≤ ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x := by
  have huniq := Subsingleton.elim ‹NormedSpace ℝ E›
  rcases IsUnitLaw.exists_lawNorm_eq_rademacherMeasure_or_phaseLaw.{w} hν E with
    ⟨i, h⟩ | ⟨_, h⟩
  · obtain rfl := huniq i
    exact (h ι s x).trans_le (le_mul_of_one_le_left' one_le_ofReal_pi_div_two)
  · obtain rfl := huniq NormedSpace.complexToReal
    exact (h ι s x).trans_le (lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs x)

/-- **Signs against unit laws.** Over `𝕜 = ℝ` or `ℂ`, the real-sign norm is at most `π / 2` times
the random norm with a unit probability law, for moments at least one. -/
theorem IsUnitLaw.lawNorm_rademacherMeasure_le_pi_div_two_mul (hν : IsUnitLaw ν) (hs : 1 ≤ s)
    (x : ι → E) :
    lawNorm rademacherMeasure s x ≤ ENNReal.ofReal (π / 2) * lawNorm ν s x := by
  have huniq := Subsingleton.elim ‹NormedSpace ℝ E›
  rcases IsUnitLaw.exists_lawNorm_eq_rademacherMeasure_or_phaseLaw.{w} hν E with
    ⟨i, h⟩ | ⟨_, h⟩
  · obtain rfl := huniq i
    exact (h ι s x).ge.trans (le_mul_of_one_le_left' one_le_ofReal_pi_div_two)
  · obtain rfl := huniq NormedSpace.complexToReal
    exact (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs x).trans_eq
      (congrArg (_ * ·) (h ι s x).symm)

end PiDivTwo

end MeasureTheory.Measure
