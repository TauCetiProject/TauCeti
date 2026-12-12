/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.Analysis.Normed.Module.OrliczPettis
public import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
public import TauCeti.MeasureTheory.Integral.Pettis.Convex
import all Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Apply

/-!
# The vector measure of Pettis set integrals

Let `f : S → X` be a Pettis integrable function (`TauCeti.PettisIntegrable`) into a real or
complex normed space: it is *weakly integrable*, meaning every scalar test `s ↦ x' (f s)`,
`x' ∈ X⋆`, is integrable, and every set integral is represented in `X`: for each measurable set
`A` there is a vector `x_A ∈ X` with `x' x_A = ∫_A x' ∘ f dμ` for every `x' ∈ X⋆`. The vector
`x_A` is the Pettis set integral `(P)∫_A f dμ`; it is unique by the Hahn–Banach theorem.

The set function `A ↦ x_A` is then countably additive *in norm*, not only against each
functional. Against a fixed functional it is the countably additive set function
`A ↦ ∫_A x' ∘ f dμ`, and the same holds for every subfamily of a disjoint sequence of sets, so the
values on a disjoint sequence form a weakly subseries summable series. The Orlicz–Pettis theorem
`TauCeti.hasSum_of_forall_hasSum_strongDual_indicator` upgrades this to norm convergence. The
result is a vector measure, `TauCeti.pettisVectorMeasure f μ hf : VectorMeasure S X`, with
`x' (m A) = ∫_A x' ∘ f dμ` for every measurable set `A`
(`MeasurableSet.strongDual_pettisVectorMeasure_apply`), so that `m A` is the Pettis integral
`TauCeti.pettisIntegral 𝕜 (μ.restrict A) f` (`MeasurableSet.pettisVectorMeasure_apply`).
Completeness of `X` is not needed. The
measure vanishes on `μ`-null sets (`TauCeti.pettisVectorMeasure_absolutelyContinuous`), and for a
Bochner-integrable function it is the vector measure `μ.withDensityᵥ f`
(`MeasureTheory.Integrable.pettisVectorMeasure_eq_withDensityᵥ`).

The total variation of this vector measure can be infinite. Its semivariation
(`MeasureTheory.VectorMeasure.semivariation`) is a pointwise supremum: for each set `A`,
`m.semivariation A` is the supremum, over real functionals `ℓ` of norm at most one, of the
variations at `A` of its real images `B ↦ ℓ (m B)`. Each of these images is the signed measure
with density `ℓ ∘ f` (`StrongDual.mapRange_pettisVectorMeasure`), so its variation is the measure
with density `|ℓ ∘ f|`, `A ↦ ∫_A |ℓ ∘ f| dμ` (`StrongDual.variation_mapRange_pettisVectorMeasure`).
Over `ℂ` the real functionals are the real parts of the complex ones, so the real tests of `f` are
integrable as well (`TauCeti.integrable_strongDual_real_apply`).

On every set, the semivariation equals the norm of the scalar-evaluation operator from the
real dual to real `L¹` of the restricted measure. With complex scalar tests the corresponding
operator norm lies between the semivariation and twice the semivariation. Real parts of
norm-preserving complex extensions give the first bound. Splitting a complex test into its
real and imaginary parts gives the second.

## Main definitions

* `TauCeti.pettisVectorMeasure f μ hf`: the vector measure of Pettis set integrals of `f`.

## Main results

* `MeasurableSet.strongDual_pettisVectorMeasure_apply` and
  `MeasurableSet.pettisVectorMeasure_apply_eq_iff`: the scalar tests of its values on measurable
  sets, which characterize them.
* `MeasurableSet.pettisVectorMeasure_apply`: its values on measurable sets are the Pettis set
  integrals `TauCeti.pettisIntegral 𝕜 (μ.restrict A) f`.
* `TauCeti.eq_pettisVectorMeasure_iff`: a vector measure is the Pettis vector measure of `f`
  exactly when its scalar tests are the set integrals of the scalar tests of `f`.
* `TauCeti.pettisVectorMeasure_absolutelyContinuous`: it is absolutely continuous with respect
  to `μ`.
* `MeasureTheory.Integrable.pettisVectorMeasure_eq_withDensityᵥ`: for Bochner-integrable `f` it
  is the vector measure with density `f`.
* `StrongDual.mapRange_pettisVectorMeasure` and `StrongDual.variation_mapRange_pettisVectorMeasure`:
  its images under real functionals and their variations, the terms of its semivariation.
* `TauCeti.eNorm_pettisVectorMeasure_apply_le_iSup`: the norm of a Pettis set integral over `A` is
  at most the supremum of `∫_A |x' ∘ f| dμ` over the functionals `x'` of norm at most one.
* `TauCeti.semivariation_pettisVectorMeasure_eq_iSup` expresses the semivariation as the supremum
  of the scalar integrals over the real dual unit ball.
* `TauCeti.semivariation_pettisVectorMeasure_eq_eNorm_scalarEvalLp_real` identifies it with the norm
  of scalar evaluation on the real dual.
* `TauCeti.semivariation_pettisVectorMeasure_le_eNorm_scalarEvalLp` and
  `TauCeti.eNorm_scalarEvalLp_le_two_mul_semivariation_pettisVectorMeasure` compare the
  semivariation with the scalar-evaluation norm over the original field.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Definition 1.2.35 and Proposition 1.2.36.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter I, §1 (semivariation), Chapter I, §4,
  Corollary 4, and Chapter II, §3.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti

variable {𝕜 S X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {mS : MeasurableSpace S} {μ : Measure S} {f : S → X}

/-- A set function on measurable sets that is represented by the scalar set integrals of a weakly
integrable function is countably additive in norm. This is the Orlicz–Pettis theorem applied to
the values on a disjoint sequence of sets. -/
private theorem hasSum_iUnion_of_forall_strongDual_apply_eq_setIntegral
    (hw : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) {v : Set S → X}
    (hv : ∀ A, MeasurableSet A → ∀ x' : StrongDual 𝕜 X, x' (v A) = ∫ s in A, x' (f s) ∂μ)
    {A : ℕ → Set S} (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) :
    HasSum (fun n ↦ v (A n)) (v (⋃ n, A n)) := by
  -- Against each functional, every subseries sums to the set integral over the corresponding
  -- union, by countable additivity of the scalar set integral.
  have key (B : Set ℕ) (x' : StrongDual 𝕜 X) :
      HasSum (fun n ↦ x' (B.indicator (fun n ↦ v (A n)) n)) (x' (v (⋃ n ∈ B, A n))) := by
    have hBm : MeasurableSet (⋃ n ∈ B, A n) := .biUnion (to_countable B) fun n _ ↦ hA n
    have h := hasSum_integral_iUnion (fun n : B ↦ hA n)
      (hd.comp_of_injective Subtype.val_injective) (hw x').integrableOn
    rw [← comp_def x', ← indicator_comp_of_zero (map_zero x'), ← hasSum_subtype_iff_indicator]
    simpa only [comp_def, iUnion_coe_set, hv _ hBm, hv _ (hA _)] using h
  refine hasSum_of_forall_hasSum_strongDual_indicator (𝕜 := 𝕜) (fun B ↦ ⟨_, key B⟩) fun x' ↦ ?_
  simpa using key univ x'

open Classical in
/-- The vector measure `A ↦ (P)∫_A f dμ` of Pettis set integrals of a Pettis integrable function
`f`. The value on a measurable set `A` is the Pettis integral `pettisIntegral 𝕜 (μ.restrict A) f`
(`MeasurableSet.pettisVectorMeasure_apply`), the unique `x ∈ X` with `x' x = ∫_A x' ∘ f dμ` for
every `x' ∈ X⋆` (`MeasurableSet.strongDual_pettisVectorMeasure_apply`). -/
def pettisVectorMeasure (f : S → X) (μ : Measure S) (hf : PettisIntegrable 𝕜 f μ) :
    VectorMeasure S X :=
  have hv (B : Set S) (hB : MeasurableSet B) (x' : StrongDual 𝕜 X) :
      x' (if MeasurableSet B then pettisIntegral 𝕜 (μ.restrict B) f else 0) =
        ∫ s in B, x' (f s) ∂μ := by
    rw [ite_eq_left hB, hf.strongDual_apply_pettisIntegral_restrict hB.nullMeasurableSet]
  { measureOf' := fun A ↦ if MeasurableSet A then pettisIntegral 𝕜 (μ.restrict A) f else 0
    empty' := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun x' ↦
      (hv ∅ .empty x').trans (by simp)
    not_measurable' _ hA := ite_eq_right hA
    m_iUnion' _ hA hd := hasSum_iUnion_of_forall_strongDual_apply_eq_setIntegral
      hf.weaklyIntegrable.integrable_apply hv hA hd }

variable {hf : PettisIntegrable 𝕜 f μ} {A : Set S}

/-- The value of the Pettis vector measure on a measurable set `A` is the Pettis integral of `f`
over `A`. -/
theorem _root_.MeasurableSet.pettisVectorMeasure_apply (hA : MeasurableSet A) :
    pettisVectorMeasure f μ hf A = pettisIntegral 𝕜 (μ.restrict A) f :=
  ite_eq_left hA

/-- The scalar tests of a Pettis set integral over a measurable set `A` are the set integrals of the
scalar tests over `A`. -/
@[simp]
theorem _root_.MeasurableSet.strongDual_pettisVectorMeasure_apply (hA : MeasurableSet A)
    (x' : StrongDual 𝕜 X) :
    x' (pettisVectorMeasure f μ hf A) = ∫ s in A, x' (f s) ∂μ := by
  rw [hA.pettisVectorMeasure_apply,
    hf.strongDual_apply_pettisIntegral_restrict hA.nullMeasurableSet]

/-- A vector is the Pettis set integral of `f` over a measurable set `A` exactly when its scalar
tests are the set integrals of the scalar tests of `f` over `A`. -/
theorem _root_.MeasurableSet.pettisVectorMeasure_apply_eq_iff (hA : MeasurableSet A) {x : X} :
    pettisVectorMeasure f μ hf A = x ↔
      ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ := by
  rw [hA.pettisVectorMeasure_apply]
  exact (hf.restrict hA.nullMeasurableSet).pettisIntegral_eq_iff

/-- A vector measure is the Pettis vector measure of `f` exactly when its scalar tests on every
measurable set are the set integrals of the scalar tests of `f`. -/
theorem eq_pettisVectorMeasure_iff {m : VectorMeasure S X} :
    m = pettisVectorMeasure f μ hf ↔
      ∀ A, MeasurableSet A → ∀ x' : StrongDual 𝕜 X, x' (m A) = ∫ s in A, x' (f s) ∂μ := by
  refine ⟨fun h A hA x' ↦ h ▸ hA.strongDual_pettisVectorMeasure_apply x', fun h ↦ ?_⟩
  ext A hA
  exact (hA.pettisVectorMeasure_apply_eq_iff.2 (h A hA)).symm

/-- The Pettis vector measure vanishes on `μ`-null sets. -/
theorem pettisVectorMeasure_absolutelyContinuous :
    pettisVectorMeasure f μ hf ≪ᵥ μ.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA
  exact hA.pettisVectorMeasure_apply_eq_iff.2 fun x' ↦ by
    simp [Measure.restrict_eq_zero.2 hμA]

/-- For a Bochner-integrable function the Pettis set integrals are the Bochner set integrals, so the
Pettis vector measure is the vector measure with density `f`. -/
theorem _root_.MeasureTheory.Integrable.pettisVectorMeasure_eq_withDensityᵥ [NormedSpace ℝ X]
    [CompleteSpace X] (hfi : Integrable f μ) : pettisVectorMeasure f μ hf = μ.withDensityᵥ f := by
  refine (eq_pettisVectorMeasure_iff.2 fun A hA x' ↦ ?_).symm
  rw [withDensityᵥ_apply hfi hA, x'.integral_comp_comm hfi.integrableOn]

/-- The norm of the Pettis set integral over a set `A` is at most the supremum, over the
functionals `x'` of norm at most one, of the integrals of `|x' ∘ f|` over `A`. -/
theorem eNorm_pettisVectorMeasure_apply_le_iSup :
    ‖pettisVectorMeasure f μ hf A‖ₑ ≤
      ⨆ x' : StrongDual 𝕜 X, ⨆ (_ : ‖x'‖ ≤ 1), ∫⁻ s in A, ‖x' (f s)‖ₑ ∂μ := by
  by_cases hA : MeasurableSet A; swap
  · simp [VectorMeasure.not_measurable _ hA]
  obtain ⟨x', hx', hx'A⟩ := exists_dual_vector'' 𝕜 (pettisVectorMeasure f μ hf A)
  have hnorm : ‖x' (pettisVectorMeasure f μ hf A)‖ₑ = ‖pettisVectorMeasure f μ hf A‖ₑ := by
    simp [hx'A]
  refine le_iSup₂_of_le x' hx' ?_
  rw [← hnorm, hA.strongDual_pettisVectorMeasure_apply]
  exact eNorm_integral_le_lintegral_eNorm _

section Semivariation

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- The real scalar tests of a Pettis set integral over a measurable set `A` are the set integrals
of the real scalar tests over `A`. -/
@[simp]
theorem _root_.MeasurableSet.strongDual_real_pettisVectorMeasure_apply (hA : MeasurableSet A)
    (ℓ : StrongDual ℝ X) :
    ℓ (pettisVectorMeasure f μ hf A) = ∫ s in A, ℓ (f s) ∂μ :=
  strongDual_real_apply_eq_integral
    (fun x' ↦ (hf.weaklyIntegrable.integrable_apply x').integrableOn)
    (hA.strongDual_pettisVectorMeasure_apply (hf := hf)) ℓ

/-- The image of the Pettis vector measure under a real functional `ℓ` is the signed measure with
density `ℓ ∘ f`. -/
@[simp]
theorem _root_.StrongDual.mapRange_pettisVectorMeasure (ℓ : StrongDual ℝ X) :
    (pettisVectorMeasure f μ hf).mapRange (ℓ : X →+ ℝ) ℓ.continuous =
      μ.withDensityᵥ fun s ↦ ℓ (f s) := by
  ext A hA
  rw [VectorMeasure.mapRange_apply, AddMonoidHom.coe_ofClass,
    withDensityᵥ_apply
      (integrable_strongDual_real_apply hf.weaklyIntegrable.integrable_apply ℓ) hA]
  exact hA.strongDual_real_pettisVectorMeasure_apply ℓ

/-- The variation of the image of the Pettis vector measure under a real functional `ℓ` is the
measure with density `|ℓ ∘ f|`. The semivariation of the Pettis vector measure is the pointwise
supremum of these variations over the functionals of norm at most one: its value at each set `A` is
the supremum of their values at `A`. -/
theorem _root_.StrongDual.variation_mapRange_pettisVectorMeasure (ℓ : StrongDual ℝ X) :
    ((pettisVectorMeasure f μ hf).mapRange (ℓ : X →+ ℝ) ℓ.continuous).variation =
      μ.withDensity fun s ↦ ‖ℓ (f s)‖ₑ := by
  rw [ℓ.mapRange_pettisVectorMeasure,
    Measure.variation_withDensityᵥ
      (integrable_strongDual_real_apply hf.weaklyIntegrable.integrable_apply ℓ)]

/-- The semivariation of the Pettis vector measure on any set is the supremum of the
set lower integrals of the absolute values of the real scalar tests of norm at most one. -/
theorem semivariation_pettisVectorMeasure_eq_iSup :
    (pettisVectorMeasure f μ hf).semivariation A =
      ⨆ ℓ : StrongDual ℝ X, ⨆ (_ : ‖ℓ‖ ≤ 1), ∫⁻ s in A, ‖ℓ (f s)‖ₑ ∂μ := by
  have hunit (ℓ : StrongDual ℝ X) : ‖ℓ‖ₑ ≤ 1 ↔ ‖ℓ‖ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff, ← NNReal.coe_le_one, coe_nnNorm]
  -- The definition of semivariation is available through the private full import.
  simp only [VectorMeasure.semivariation, Set.mem_ofPred_eq, hunit,
    StrongDual.variation_mapRange_pettisVectorMeasure]
  refine biSup_congr fun ℓ _ ↦ ?_
  have hℓ := integrable_strongDual_real_apply hf.weaklyIntegrable.integrable_apply ℓ
  exact withDensity_apply_of_aemeasurable hℓ.aestronglyMeasurable.eNorm A

/-- The semivariation on a set equals the norm of the evaluation operator from the real dual
to real `L¹` of the restricted measure. This also applies to the real dual of a complex space. -/
theorem semivariation_pettisVectorMeasure_eq_eNorm_scalarEvalLp_real :
    (pettisVectorMeasure f μ hf).semivariation A =
      ‖scalarEvalLp (μ := μ.restrict A) f (ContinuousLinearMap.id ℝ (StrongDual ℝ X))
        (fun ℓ ↦ memLp_one_iff_integrable.2 <|
          (integrable_strongDual_real_apply
            hf.weaklyIntegrable.integrable_apply ℓ).restrict)‖ₑ := by
  rw [eNorm_scalarEvalLp_one, semivariation_pettisVectorMeasure_eq_iSup]
  simp only [ContinuousLinearMap.id_apply]

/-- The semivariation on a set is at most the norm of the scalar-evaluation operator
over the original field. -/
theorem semivariation_pettisVectorMeasure_le_eNorm_scalarEvalLp :
    (pettisVectorMeasure f μ hf).semivariation A ≤
      ‖scalarEvalLp (μ := μ.restrict A) f (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X))
        (fun x' ↦ memLp_one_iff_integrable.2 <|
          (hf.weaklyIntegrable.integrable_apply x').restrict)‖ₑ := by
  rw [semivariation_pettisVectorMeasure_eq_iSup, eNorm_scalarEvalLp_one]
  simp only [ContinuousLinearMap.id_apply]
  refine iSup₂_le fun ℓ hℓ ↦ ?_
  let x' : StrongDual 𝕜 X := ℓ.extendRCLike
  refine le_iSup₂_of_le x' (by simpa only [x', StrongDual.norm_extendRCLike] using hℓ) ?_
  refine lintegral_mono fun s ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [x', Real.norm_eq_abs, StrongDual.re_extendRCLike_apply]
      using RCLike.abs_re_le_norm (x' (f s)))

/-- The norm of the scalar-evaluation operator over the original field is at most twice
the semivariation. Over the real field the exact identity is
`TauCeti.semivariation_pettisVectorMeasure_eq_eNorm_scalarEvalLp_real`. -/
theorem eNorm_scalarEvalLp_le_two_mul_semivariation_pettisVectorMeasure :
    ‖scalarEvalLp (μ := μ.restrict A) f (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X))
      (fun x' ↦ memLp_one_iff_integrable.2 <|
        (hf.weaklyIntegrable.integrable_apply x').restrict)‖ₑ ≤
      2 * (pettisVectorMeasure f μ hf).semivariation A := by
  rw [eNorm_scalarEvalLp_one]
  simp only [ContinuousLinearMap.id_apply]
  refine iSup₂_le fun x' hx' ↦ ?_
  let reTest : StrongDual ℝ X := RCLike.reCLM.comp (x'.restrictScalars ℝ)
  let imTest : StrongDual ℝ X := RCLike.imCLM.comp (x'.restrictScalars ℝ)
  have hnorm {ℓ : StrongDual ℝ X} (h : ∀ v, ‖ℓ v‖ ≤ ‖x' v‖) : ‖ℓ‖ ≤ 1 :=
    ℓ.opNorm_le_bound zero_le_one fun v ↦ (h v).trans (x'.le_of_opNorm_le hx' v)
  have hre : ‖reTest‖ ≤ 1 := hnorm fun v ↦ by
    simpa only [reTest, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      RCLike.reCLM_apply, Real.norm_eq_abs] using RCLike.abs_re_le_norm (x' v)
  have him : ‖imTest‖ ≤ 1 := hnorm fun v ↦ by
    simpa only [imTest, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      RCLike.imCLM_apply, Real.norm_eq_abs] using RCLike.abs_im_le_norm (x' v)
  have htest (ℓ : StrongDual ℝ X) (hℓ : ‖ℓ‖ ≤ 1) :
      ∫⁻ s in A, ‖ℓ (f s)‖ₑ ∂μ ≤ (pettisVectorMeasure f μ hf).semivariation A := by
    rw [semivariation_pettisVectorMeasure_eq_iSup]
    exact le_iSup₂ (f := fun (ℓ : StrongDual ℝ X) (_ : ‖ℓ‖ ≤ 1) ↦
      ∫⁻ s in A, ‖ℓ (f s)‖ₑ ∂μ) ℓ hℓ
  calc
    (∫⁻ s in A, ‖x' (f s)‖ₑ ∂μ)
        ≤ ∫⁻ s in A, ‖reTest (f s)‖ₑ + ‖imTest (f s)‖ₑ ∂μ := lintegral_mono fun s ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [reTest, imTest, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', RCLike.reCLM_apply, RCLike.imCLM_apply,
          Real.norm_eq_abs] using RCLike.norm_le_abs_re_add_abs_im (x' (f s)))
    _ = ∫⁻ s in A, ‖reTest (f s)‖ₑ ∂μ + ∫⁻ s in A, ‖imTest (f s)‖ₑ ∂μ :=
      lintegral_add_left' (integrable_strongDual_real_apply
        hf.weaklyIntegrable.integrable_apply reTest).restrict.aestronglyMeasurable.eNorm _
    _ ≤ 2 * (pettisVectorMeasure f μ hf).semivariation A := by
      rw [two_mul]
      exact add_le_add (htest reTest hre) (htest imTest him)

end Semivariation

end TauCeti
