/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry

/-!
# Standard coefficient laws of random sums

Random sums over `𝕜 = ℝ` or `ℂ` are mostly built from two kinds of scalar coefficients:
*unit laws*, namely independent real signs over `ℝ` and uniform phases over `ℂ`, and
*standard Gaussian laws*, the real standard normal law over `ℝ` and the circular complex
Gaussian law with second absolute moment one over `ℂ`. This file gives field-uniform
descriptions of both, so that statements about random sums can be made once over an
`RCLike` field.

* `MeasureTheory.Measure.IsUnitLaw ν`: `ν` is concentrated on the scalars of norm one and
  invariant under multiplication by each of them.
* `MeasureTheory.Measure.IsStandardGaussianLaw ν`: each real projection `z ↦ re (a * z)` of
  `ν` is a centred real Gaussian law with variance `‖a‖ ^ 2` over `ℝ` and `‖a‖ ^ 2 / 2` over
  `ℂ`.
* `MeasureTheory.Measure.isUnitLaw_phaseLaw`: the uniform law on the complex unit circle,
  `TauCeti.Probability.phaseLaw` from `TauCeti.Probability.Distributions.Steinhaus.PhaseLaw`,
  is a unit law.

Both predicates determine the law: any two probability measures with `IsUnitLaw` agree
(`MeasureTheory.Measure.IsUnitLaw.unique`), and so do any two laws with
`IsStandardGaussianLaw` (`MeasureTheory.Measure.IsStandardGaussianLaw.unique`). The concrete
witnesses are `TauCeti.Probability.rademacherMeasure` and `TauCeti.Probability.phaseLaw` for the
unit laws, and `ProbabilityTheory.gaussianReal 0 1` and
`TauCeti.Probability.properComplexGaussianScalar` for the Gaussian laws, which gives the
characterizations `MeasureTheory.Measure.isUnitLaw_iff_eq_rademacherMeasure`,
`MeasureTheory.Measure.isUnitLaw_iff_eq_phaseLaw`,
`MeasureTheory.Measure.isStandardGaussianLaw_iff_eq_gaussianReal` and
`MeasureTheory.Measure.isStandardGaussianLaw_iff_eq_properComplexGaussianScalar`.

Every positive moment of a unit probability law is one
(`MeasureTheory.Measure.IsUnitLaw.eLpNorm_id`); a unit law of finite mass has finite moments at
every exponent (`MeasureTheory.Measure.IsUnitLaw.memLp_id`), and every unit law is centred
(`MeasureTheory.Measure.IsUnitLaw.integral_id`). A standard Gaussian law has finite moments of all
finite orders (`MeasureTheory.Measure.IsStandardGaussianLaw.memLp_id`) and second absolute moment
one (`MeasureTheory.Measure.IsStandardGaussianLaw.integral_norm_sq`), is centred
(`MeasureTheory.Measure.IsStandardGaussianLaw.integral_id`) and, like a unit law, is invariant
under every scalar of norm one (`MeasureTheory.Measure.IsStandardGaussianLaw.symmetricLaw`).
More generally, a linear combination `∑ j, a j * z j` of independent standard Gaussian coefficients
has the law of one coefficient scaled by the Euclidean norm of `a`
(`MeasureTheory.Measure.IsStandardGaussianLaw.map_pi_sum_mul`). A
unit probability law has second absolute moment one as well
(`MeasureTheory.Measure.IsUnitLaw.integral_norm_sq`). Together with
`MeasureTheory.MemLp.lawNorm_ne_top` these make the random norms finite at every exponent for
unit laws and at every finite exponent for standard Gaussian laws.

Finally, `MeasureTheory.Measure.lawNorm_phaseLaw` identifies the random norm with independent
phase coefficients with the torus model `TauCeti.steinhausMoment`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–14.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

open TauCeti TauCeti.Probability

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]

/-! ### Unit laws -/

section UnitLaw

/-- A *unit law* on `𝕜` is concentrated on the scalars of norm one and invariant under
multiplication by each of them: over `ℝ` a symmetric law on `{-1, 1}`, over `ℂ` a
rotation-invariant law on the unit circle. Probability mass one is not part of the predicate;
a unit probability law is unique (`MeasureTheory.Measure.IsUnitLaw.unique`). -/
structure IsUnitLaw (ν : Measure 𝕜) : Prop where
  /-- A unit law is concentrated on the scalars of norm one. -/
  ae_norm_eq_one : ∀ᵐ z ∂ν, ‖z‖ = 1
  /-- A unit law is invariant under multiplication by every scalar of norm one. -/
  symmetricLaw : SymmetricLaw 𝕜 (id : 𝕜 → 𝕜) ν

/-- Multiplication by a fixed scalar of norm one preserves a unit law. -/
theorem IsUnitLaw.map_const_mul {ν : Measure 𝕜} (hν : IsUnitLaw ν) {a : 𝕜} (ha : ‖a‖ = 1) :
    ν.map (a * ·) = ν := by
  simpa using (symmetricLaw_iff.1 hν.symmetricLaw a ha).map_eq

variable [BorelSpace 𝕜]

/-- A unit law is essentially bounded by one. -/
theorem IsUnitLaw.memLp_id_top {ν : Measure 𝕜} (hν : IsUnitLaw ν) : MemLp id ∞ ν :=
  memLp_top_of_bound aestronglyMeasurable_id 1 (hν.ae_norm_eq_one.mono fun _ hz ↦ hz.le)

/-- Every positive moment of a unit probability law equals one. -/
theorem IsUnitLaw.eLpNorm_id {ν : Measure 𝕜} [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    {p : ℝ≥0∞} (hp : p ≠ 0) : eLpNorm id p ν = 1 := by
  rw [eLpNorm_congr_norm_ae aestronglyMeasurable_id (aestronglyMeasurable_const (b := (1 : ℝ)))
    (hν.ae_norm_eq_one.mono fun z hz ↦ by simpa using hz)]
  simp [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero ν)]

/-- A unit law of finite total mass has finite moments at every exponent, including
infinity. -/
theorem IsUnitLaw.memLp_id {ν : Measure 𝕜} [IsFiniteMeasure ν] (hν : IsUnitLaw ν)
    (p : ℝ≥0∞) : MemLp id p ν :=
  hν.memLp_id_top.mono_exponent le_top

/-- A unit law is centred, even without probability normalization. -/
theorem IsUnitLaw.integral_id {ν : Measure 𝕜} (hν : IsUnitLaw ν) : ∫ z, z ∂ν = 0 := by
  -- Multiplication by `-1` preserves the law, so the integral equals its negative.
  have h : ∫ z, z ∂(ν.map (-1 * ·)) = ∫ z, z ∂ν := by rw [hν.map_const_mul (by simp)]
  rw [integral_map (measurable_const_mul _).aemeasurable (by fun_prop)] at h
  simp only [neg_one_mul] at h
  rw [integral_neg] at h
  exact _root_.neg_eq_self.mp h

omit [BorelSpace 𝕜] in
/-- A unit probability law has second absolute moment one. -/
theorem IsUnitLaw.integral_norm_sq {ν : Measure 𝕜} [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) :
    ∫ z, ‖z‖ ^ 2 ∂ν = 1 := by
  rw [integral_congr_ae (hν.ae_norm_eq_one.mono fun z hz ↦ by simp [hz] :
    (fun z : 𝕜 ↦ ‖z‖ ^ 2) =ᵐ[ν] fun _ ↦ (1 : ℝ))]
  simp

/-- A unit law is characterized by its concentration on unit scalars and its invariance under
multiplication by them. -/
theorem isUnitLaw_iff {ν : Measure 𝕜} :
    IsUnitLaw ν ↔ (∀ᵐ z ∂ν, ‖z‖ = 1) ∧ ∀ a : 𝕜, ‖a‖ = 1 → ν.map (a * ·) = ν := by
  refine ⟨fun h ↦ ⟨h.ae_norm_eq_one, fun a ha ↦ h.map_const_mul ha⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, symmetricLaw_iff.2 fun a ha ↦ ?_⟩⟩
  refine ⟨(measurable_const_mul a).aemeasurable, aemeasurable_id, ?_⟩
  simpa [smul_eq_mul] using h₂ a ha

/-- There is only one unit probability law on `𝕜`. -/
theorem IsUnitLaw.unique {μ ν : Measure 𝕜} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsUnitLaw μ) (hν : IsUnitLaw ν) : μ = ν := by
  -- Both laws are the image of the product measure under multiplication.
  have hleft := hν.symmetricLaw.map_prod_smul hμ.ae_norm_eq_one
  have hright := hμ.symmetricLaw.map_prod_smul hν.ae_norm_eq_one
  rw [← prod_swap, map_map
    (by fun_prop : Measurable (fun p : 𝕜 × 𝕜 ↦ p.1 • p.2)) measurable_swap] at hright
  calc
    μ = (μ.prod ν).map (fun p ↦ p.1 • p.2) := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hright.symm
    _ = ν := hleft

/-- The Rademacher law, the symmetric law on `{-1, 1}`, is a unit law. -/
@[simp]
theorem isUnitLaw_rademacherMeasure : IsUnitLaw rademacherMeasure where
  ae_norm_eq_one := (show HasLaw id rademacherMeasure rademacherMeasure from
    ⟨aemeasurable_id, Measure.map_id⟩).ae_norm_eq_one_of_rademacherMeasure
  symmetricLaw := symmetricLaw_real_iff.2 ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩

/-- The uniform phase law is a unit law. -/
@[simp]
theorem isUnitLaw_phaseLaw : IsUnitLaw phaseLaw :=
  isUnitLaw_iff.2 ⟨ae_norm_eq_one_phaseLaw, fun _ ha ↦ phaseLaw_map_const_mul ha⟩

/-- A real probability law is a unit law exactly when it is the Rademacher law. -/
theorem isUnitLaw_iff_eq_rademacherMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    IsUnitLaw ν ↔ ν = rademacherMeasure :=
  ⟨fun h ↦ h.unique isUnitLaw_rademacherMeasure, fun h ↦ h ▸ isUnitLaw_rademacherMeasure⟩

/-- A complex probability law is a unit law exactly when it is the uniform phase law. -/
theorem isUnitLaw_iff_eq_phaseLaw {ν : Measure ℂ} [IsProbabilityMeasure ν] :
    IsUnitLaw ν ↔ ν = phaseLaw :=
  ⟨fun h ↦ h.unique isUnitLaw_phaseLaw, fun h ↦ h ▸ isUnitLaw_phaseLaw⟩

end UnitLaw

/-! ### Standard Gaussian laws -/

/-- A *standard Gaussian law* on `𝕜` is specified by its real projections: for every `a : 𝕜`,
the law of `z ↦ re (a * z)` is centred Gaussian with variance `‖a‖ ^ 2` over `ℝ` and
`‖a‖ ^ 2 / 2` over `ℂ`. The denominator `1 + ‖I‖` equals `1` over `ℝ` and `2` over `ℂ`, so in
both cases the law has second absolute moment one. Over `ℂ` this is the circular law of
`(g + i g') / √2` for independent real standard Gaussians `g` and `g'`. -/
def IsStandardGaussianLaw (ν : Measure 𝕜) : Prop :=
  ∀ a : 𝕜, ν.map (fun z ↦ RCLike.re (a * z)) =
    gaussianReal 0 (‖a‖₊ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖₊))

/-- The defining property of `MeasureTheory.Measure.IsStandardGaussianLaw`. -/
theorem isStandardGaussianLaw_iff {ν : Measure 𝕜} :
    IsStandardGaussianLaw ν ↔ ∀ a : 𝕜, ν.map (fun z ↦ RCLike.re (a * z)) =
      gaussianReal 0 (‖a‖₊ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖₊)) := Iff.rfl

/-- A standard Gaussian law is a probability measure. -/
theorem IsStandardGaussianLaw.isProbabilityMeasure {ν : Measure 𝕜}
    (hν : IsStandardGaussianLaw ν) : IsProbabilityMeasure ν := by
  -- The projection along zero is a Dirac mass.
  exact ⟨by simpa using congrArg (fun m : Measure ℝ ↦ m Set.univ) (hν 0)⟩

variable [BorelSpace 𝕜]

/-- Two finite laws on `𝕜` agree when all their real projections `z ↦ re (b * z)` agree. This is
the Cramér–Wold device `MeasureTheory.Measure.ext_of_map_dual` on `𝕜`, since every real-linear
functional on `𝕜` is such a projection; over `ℂ` it is `MeasureTheory.Measure.ext_of_map_re_mul`. -/
private theorem ext_of_map_rclike_re_mul {μ ν : Measure 𝕜} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ b : 𝕜, μ.map (fun z ↦ RCLike.re (b * z)) = ν.map (fun z ↦ RCLike.re (b * z))) :
    μ = ν := by
  refine ext_of_map_dual fun L ↦ ?_
  -- `L` is the real part of its `𝕜`-linear extension `z ↦ z * a`, a real projection.
  have hL : ⇑L = fun z ↦ RCLike.re (StrongDual.extendRCLike L 1 * z) := by
    funext z
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one,
      StrongDual.re_extendRCLike_apply]
  rw [hL, h]

/-- There is only one standard Gaussian law on `𝕜`. -/
theorem IsStandardGaussianLaw.unique {μ ν : Measure 𝕜} (hμ : IsStandardGaussianLaw μ)
    (hν : IsStandardGaussianLaw ν) : μ = ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  exact ext_of_map_rclike_re_mul fun b ↦ by rw [hμ, hν]

/-- Multiplication by a fixed scalar of norm one preserves a standard Gaussian law. -/
theorem IsStandardGaussianLaw.map_const_mul {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν)
    {a : 𝕜} (ha : ‖a‖ = 1) : ν.map (a * ·) = ν := by
  refine IsStandardGaussianLaw.unique (fun b ↦ ?_) hν
  -- Each real projection of the rotated law is the projection of `ν` along `b * a`.
  have ha' : ‖a‖₊ = 1 := by ext; simpa using ha
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, mul_assoc, ha'] using hν (b * a)

/-- A standard Gaussian law is field-symmetric: every scalar of norm one preserves it. -/
theorem IsStandardGaussianLaw.symmetricLaw {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν) :
    SymmetricLaw 𝕜 (id : 𝕜 → 𝕜) ν := symmetricLaw_iff.2 fun a ha ↦
  ⟨by fun_prop, aemeasurable_id, by simpa [smul_eq_mul] using hν.map_const_mul ha⟩

/-- **Rotation invariance of standard Gaussian sums.** For independent coefficients with a
standard Gaussian law `ν`, the linear combination `∑ j, a j * z j` has the law of a single
coefficient multiplied by the Euclidean norm of `a`. This is the field-uniform form of
`TauCeti.Probability.map_dotProduct_pi_gaussianReal` over `ℝ` and
`TauCeti.Probability.map_sum_mul_pi_properComplexGaussianScalar` over `ℂ`. -/
theorem IsStandardGaussianLaw.map_pi_sum_mul {κ : Type*} [Fintype κ]
    {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν) (a : κ → 𝕜) :
    (Measure.pi fun _ : κ ↦ ν).map (fun z ↦ ∑ j, a j * z j) =
      ν.map (fun w ↦ (‖WithLp.toLp 2 a‖ : 𝕜) * w) := by
  have := hν.isProbabilityMeasure
  -- It suffices to compare the real projections along every `b`.
  refine ext_of_map_rclike_re_mul fun b ↦ ?_
  set c : 𝕜 := (‖WithLp.toLp 2 a‖ : 𝕜)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  have hR : ν.map ((fun z ↦ RCLike.re (b * z)) ∘ fun w ↦ c * w) =
      gaussianReal 0 (‖b * c‖₊ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖₊)) := by
    simpa [Function.comp_def, mul_assoc] using isStandardGaussianLaw_iff.1 hν (b * c)
  -- The real projection of the sum is the sum of the independent real Gaussian projections
  -- `re (b * a j * z j)` of the coordinates.
  have hcoord : (Measure.pi fun _ : κ ↦ ν).map (fun z j ↦ RCLike.re (b * a j * z j)) =
      Measure.pi fun j ↦ gaussianReal 0 (‖b * a j‖₊ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖₊)) := by
    rw [Measure.pi_map_pi (f := fun j w ↦ RCLike.re (b * a j * w)) fun _ ↦ by fun_prop]
    exact congrArg Measure.pi (funext fun j ↦ isStandardGaussianLaw_iff.1 hν (b * a j))
  have hsum : (fun z : κ → 𝕜 ↦ RCLike.re (b * ∑ j, a j * z j)) =
      (fun w : κ → ℝ ↦ (fun _ ↦ (1 : ℝ)) ⬝ᵥ w) ∘ fun z j ↦ RCLike.re (b * a j * z j) := by
    funext z
    simp [Finset.mul_sum, dotProduct, mul_assoc]
  rw [Function.comp_def, hsum, ← Measure.map_map (by fun_prop) (by fun_prop), hcoord,
    map_dotProduct_pi_gaussianReal, hR]
  -- The variances add up to the squared Euclidean norm of `b • a`.
  congr 1
  · simp
  · simp only [nnNorm_one, one_pow, mul_one]
    rw [← Finset.sum_div]
    congr 1
    ext
    have hc : ‖c‖ = ‖WithLp.toLp 2 a‖ := by simp [c]
    push_cast
    rw [norm_mul, mul_pow, hc, EuclideanSpace.norm_sq_eq]
    simp [norm_mul, mul_pow, Finset.mul_sum]

/-- Every real projection of a standard Gaussian law has finite moments of all finite
orders. -/
theorem IsStandardGaussianLaw.memLp_re_mul {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν)
    (a : 𝕜) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun z ↦ RCLike.re (a * z)) p ν := by
  have h := memLp_id_gaussianReal' (μ := 0)
    (v := ‖a‖₊ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖₊)) p hp
  rw [← hν a] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 h

/-- A standard Gaussian law has finite moments of all finite orders. -/
theorem IsStandardGaussianLaw.memLp_id {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp id p ν := by
  refine memLp_re_im_iff.1 ⟨by simpa using hν.memLp_re_mul 1 hp, ?_⟩
  -- The imaginary part is, up to sign, the real projection along `I`.
  have h := (hν.memLp_re_mul RCLike.I hp).neg
  simp only [RCLike.I_mul_re] at h
  simpa [Pi.neg_def] using h

/-- A standard Gaussian law has second absolute moment one. -/
theorem IsStandardGaussianLaw.integral_norm_sq {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν) :
    ∫ z, ‖z‖ ^ 2 ∂ν = 1 := by
  -- The second moment of each real projection is its Gaussian variance.
  have hproj (a : 𝕜) :
      ∫ z, RCLike.re (a * z) ^ 2 ∂ν = ‖a‖ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖) := by
    have hm : AEMeasurable (fun z : 𝕜 ↦ RCLike.re (a * z)) ν := by fun_prop
    have hvar := variance_of_integral_eq_zero (X := id) aemeasurable_id
      (by simp [integral_id_gaussianReal] : ∫ x, id x ∂gaussianReal 0
        (‖a‖₊ ^ 2 / (1 + ‖(RCLike.I : 𝕜)‖₊)) = 0)
    rw [variance_id_gaussianReal] at hvar
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hm (by fun_prop), hν a]
    simpa using hvar.symm
  have hsq (z : 𝕜) : ‖z‖ ^ 2 = RCLike.re (1 * z) ^ 2 + RCLike.re (RCLike.I * z) ^ 2 := by
    rw [RCLike.norm_sq_eq_def, one_mul, RCLike.I_mul_re]
    ring
  simp_rw [hsq]
  rw [integral_add (hν.memLp_re_mul 1 ENNReal.ofNat_ne_top).integrable_sq
    (hν.memLp_re_mul RCLike.I ENNReal.ofNat_ne_top).integrable_sq, hproj, hproj, ← add_div]
  rcases eq_or_ne (RCLike.I : 𝕜) 0 with h | h
  · simp [h]
  · rw [RCLike.norm_I_of_ne_zero h]
    norm_num

/-- A standard Gaussian law is centred. -/
theorem IsStandardGaussianLaw.integral_id {ν : Measure 𝕜} (hν : IsStandardGaussianLaw ν) :
    ∫ z, z ∂ν = 0 := by
  -- Each real projection has the law of a centred real Gaussian.
  have hproj (a : 𝕜) : ∫ z, RCLike.re (a * z) ∂ν = 0 := by
    rw [← integral_map (f := fun x : ℝ ↦ x) (by fun_prop) (by fun_prop), hν a]
    exact integral_id_gaussianReal
  have := hν.isProbabilityMeasure
  have hint : Integrable (fun z : 𝕜 ↦ z) ν := (hν.memLp_id ENNReal.one_ne_top).integrable le_rfl
  refine RCLike.ext ?_ ?_
  · rw [← integral_re hint]
    simpa using hproj 1
  · rw [← integral_im hint]
    simpa [RCLike.I_mul_re, integral_neg] using hproj RCLike.I

/-- The real standard normal law is a standard Gaussian law. -/
@[simp]
theorem isStandardGaussianLaw_gaussianReal : IsStandardGaussianLaw (gaussianReal 0 1) := by
  intro a
  simp only [RCLike.re_to_real, RCLike.I_to_real, nnNorm_zero, add_zero, div_one]
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp

/-- The circular complex Gaussian law with second absolute moment one is a standard Gaussian
law. -/
@[simp]
theorem isStandardGaussianLaw_properComplexGaussianScalar :
    IsStandardGaussianLaw properComplexGaussianScalar := by
  intro a
  simp only [RCLike.re_to_complex]
  rw [map_re_mul_properComplexGaussianScalar]
  congr 1
  ext
  norm_num [RCLike.I_to_complex,
    Real.toNNReal_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ ^ 2 / 2)]

/-- A real law is a standard Gaussian law exactly when it is the standard normal law. -/
theorem isStandardGaussianLaw_iff_eq_gaussianReal {ν : Measure ℝ} :
    IsStandardGaussianLaw ν ↔ ν = gaussianReal 0 1 :=
  ⟨fun h ↦ h.unique isStandardGaussianLaw_gaussianReal,
    fun h ↦ h ▸ isStandardGaussianLaw_gaussianReal⟩

/-- A complex law is a standard Gaussian law exactly when it is the circular complex Gaussian
law with second absolute moment one. -/
theorem isStandardGaussianLaw_iff_eq_properComplexGaussianScalar {ν : Measure ℂ} :
    IsStandardGaussianLaw ν ↔ ν = properComplexGaussianScalar :=
  ⟨fun h ↦ h.unique isStandardGaussianLaw_properComplexGaussianScalar,
    fun h ↦ h ▸ isStandardGaussianLaw_properComplexGaussianScalar⟩

/-! ### Random norms with phase coefficients -/

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The random norm with independent uniform phase coefficients is the moment of the
corresponding Fourier-character sum on the torus `ι → AddCircle 1` with its product Haar
probability measure. -/
theorem lawNorm_phaseLaw_eq_eLpNorm (s : ℝ≥0∞) (x : ι → E) :
    phaseLaw.lawNorm s x = eLpNorm (fun ω : ι → AddCircle (1 : ℝ) ↦
      ∑ j, AddCircle.fourier 1 (ω j) • x j) s volume := by
  have hf : Measurable (AddCircle.fourier 1 : AddCircle (1 : ℝ) → ℂ) :=
    (AddCircle.fourier 1).continuous.measurable
  have hpi : (Measure.pi fun _ : ι ↦ phaseLaw) =
      (volume : Measure (ι → AddCircle (1 : ℝ))).map fun ω j ↦ AddCircle.fourier 1 (ω j) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
      Measure.pi_map_pi fun _ ↦ hf.aemeasurable, phaseLaw_def]
  have hsum : Continuous fun z : ι → ℂ ↦ ∑ j, z j • x j := by fun_prop
  have hω : Measurable fun (ω : ι → AddCircle (1 : ℝ)) j ↦ AddCircle.fourier 1 (ω j) := by
    fun_prop
  rw [lawNorm_def, hpi, eLpNorm_map_measure hsum.aestronglyMeasurable hω.aemeasurable,
    Function.comp_def]

/-- The random norm with independent uniform phase coefficients is the Steinhaus moment. -/
theorem lawNorm_phaseLaw (p : ℝ) {n : ℕ} (x : Fin n → E) :
    phaseLaw.lawNorm (.ofReal p) x = .ofReal (steinhausMoment p x) := by
  rw [steinhausMoment_def, ← lawNorm_phaseLaw_eq_eLpNorm, ENNReal.ofReal_toReal]
  exact (isUnitLaw_phaseLaw.memLp_id_top.mono_exponent le_top).lawNorm_ne_top x

end MeasureTheory.Measure
