/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.Analysis.Normed.Module.OrliczPettis
public import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Lebesgue.Rotation
import TauCeti.MeasureTheory.Integral.StrongDual
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict
import TauCeti.MeasureTheory.VectorMeasure.Variation.Semivariation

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
with density `|ℓ ∘ f|` (`StrongDual.variation_mapRange_pettisVectorMeasure`). Therefore, for every
set `A`,

`m.semivariation A = sup {∫_A |ℓ ∘ f| dμ | ℓ : X → ℝ continuous and ℝ-linear, ‖ℓ‖ ≤ 1}`

(`TauCeti.semivariation_pettisVectorMeasure`). This is the norm of the scalar-evaluation operator
`ℓ ↦ [ℓ ∘ f]` from the real dual of `X` to `L¹(μ|_A)`
(`TauCeti.semivariation_pettisVectorMeasure_eq_eNorm_scalarEvalLp`).

Over `ℂ` the real functionals are the real parts of the complex ones, with the same norm, so the
real tests of `f` are integrable as well (`TauCeti.integrable_strongDual_real_apply`). Let `σ(A)` be
the supremum of `∫_A |x' ∘ f| dμ` over the functionals `x' ∈ X⋆` of norm at most one, which is the
norm of the scalar-evaluation operator from `X⋆` to `L¹(μ|_A)` (`TauCeti.eNorm_scalarEvalLp_one`).
Then `m.semivariation A ≤ σ(A) ≤ (π / 2) m.semivariation A`. The second bound averages the real
parts of the rotations `e^{iθ} x'` over `θ ∈ (0, π]`. Over `ℝ` the first inequality is an equality.
Over `ℂ` the constant `π / 2` is optimal: for `f θ = e^{iθ}` on `(0, π]`, with values in `ℂ`, the
semivariation of the whole space is `2` and `σ` is `π`.

## Main definitions

* `TauCeti.pettisVectorMeasure f μ hf`: the vector measure of Pettis set integrals of `f`.

## Main results

* `MeasurableSet.strongDual_pettisVectorMeasure_apply` and
  `MeasurableSet.pettisVectorMeasure_apply_eq_iff`: the scalar tests of its values on measurable
  sets, which characterize them.
* `MeasurableSet.pettisVectorMeasure_apply`: its values on measurable sets are the Pettis set
  integrals `TauCeti.pettisIntegral 𝕜 (μ.restrict A) f`.
* `TauCeti.pettisVectorMeasure_apply_singleton` and
  `TauCeti.eNorm_pettisVectorMeasure_apply_singleton`: its value on a point `s` is `μ {s} • f s`,
  of norm `‖f s‖ μ {s}`.
* `TauCeti.eq_pettisVectorMeasure_iff`: a vector measure is the Pettis vector measure of `f`
  exactly when its scalar tests are the set integrals of the scalar tests of `f`.
* `TauCeti.pettisVectorMeasure_absolutelyContinuous`: it is absolutely continuous with respect
  to `μ`.
* `MeasureTheory.Integrable.pettisVectorMeasure_eq_withDensityᵥ`: for Bochner-integrable `f` it
  is the vector measure with density `f`.
* `StrongDual.mapRange_pettisVectorMeasure` and `StrongDual.variation_mapRange_pettisVectorMeasure`:
  its images under real functionals and their variations, the terms of its semivariation.
* `TauCeti.semivariation_pettisVectorMeasure`: its semivariation at `A` is the supremum of
  `∫_A |ℓ ∘ f| dμ` over the real functionals `ℓ` of norm at most one.
* `TauCeti.semivariation_pettisVectorMeasure_eq_eNorm_scalarEvalLp`: the semivariation at `A` is the
  norm of the scalar-evaluation operator from the real dual of `X` to `L¹(μ|_A)`.
* `TauCeti.semivariation_pettisVectorMeasure_le_eNorm_scalarEvalLp` and
  `TauCeti.eNorm_scalarEvalLp_le_mul_semivariation_pettisVectorMeasure`: comparison with the norm of
  the scalar-evaluation operator from `X⋆` to `L¹(μ|_A)`, with constants `1` and `π / 2`.
* `TauCeti.eNorm_pettisVectorMeasure_apply_le_iSup`: the norm of a Pettis set integral over `A` is
  at most the supremum of `∫_A |x' ∘ f| dμ` over the functionals `x'` of norm at most one.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Definition 1.2.35 and Proposition 1.2.36.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter I, §1 (semivariation), Chapter I, §4,
  Corollary 4, and Chapter II, §3.
* [Tau Ceti PR #58400](https://github.com/TauCetiProject/TauCeti/pull/58400) by Vilin97 (closed),
  an earlier proof of the formula for the semivariation as a supremum of scalar integrals and of
  the bound by the scalar integrals of the `𝕜`-linear functionals.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal Real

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

/-- The value of the Pettis vector measure on a point `s` is `μ {s} • f s`. -/
@[simp]
theorem pettisVectorMeasure_apply_singleton [MeasurableSingletonClass S] (s : S) :
    pettisVectorMeasure f μ hf {s} = (μ.real {s} : 𝕜) • f s :=
  (measurableSet_singleton s).pettisVectorMeasure_apply_eq_iff.2 fun x' ↦ by
    rw [integral_singleton, map_smul, RCLike.real_smul_eq_coe_mul, smul_eq_mul]

/-- The norm of the value of the Pettis vector measure on a point `s` is `‖f s‖ μ {s}`. If
`μ {s} = ∞` then `f s = 0`, since every scalar test of `f` is integrable on `{s}`. -/
theorem eNorm_pettisVectorMeasure_apply_singleton [MeasurableSingletonClass S] (s : S) :
    ‖pettisVectorMeasure f μ hf {s}‖ₑ = ‖f s‖ₑ * μ {s} := by
  by_cases hμ : μ {s} = ∞
  · have hfs : f s = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun x' ↦
      by_contra fun h ↦ not_integrable_of_measure_singleton_eq_top hμ h
        (hf.weaklyIntegrable.integrable_apply x')
    simp [pettisVectorMeasure_apply_singleton, hfs]
  · rw [pettisVectorMeasure_apply_singleton, eNorm_smul, mul_comm]
    congr 1
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg, ofReal_measureReal hμ]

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

section Real

variable [NormedSpace ℝ X]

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
measure with density `|ℓ ∘ f|`. -/
theorem _root_.StrongDual.variation_mapRange_pettisVectorMeasure (ℓ : StrongDual ℝ X) :
    ((pettisVectorMeasure f μ hf).mapRange (ℓ : X →+ ℝ) ℓ.continuous).variation =
      μ.withDensity fun s ↦ ‖ℓ (f s)‖ₑ := by
  rw [ℓ.mapRange_pettisVectorMeasure,
    Measure.variation_withDensityᵥ
      (integrable_strongDual_real_apply hf.weaklyIntegrable.integrable_apply ℓ)]

/-- **The semivariation of the Pettis vector measure.** At any set `A`, measurable or not, it is the
supremum, over the real functionals `ℓ` of norm at most one, of the integrals of `|ℓ ∘ f|`
over `A`. -/
theorem semivariation_pettisVectorMeasure (A : Set S) :
    (pettisVectorMeasure f μ hf).semivariation A =
      ⨆ ℓ : StrongDual ℝ X, ⨆ (_ : ‖ℓ‖ ≤ 1), ∫⁻ s in A, ‖ℓ (f s)‖ₑ ∂μ := by
  rw [VectorMeasure.semivariation_eq_iSup]
  refine iSup_congr fun ℓ ↦ iSup_congr fun _ ↦ ?_
  rw [ℓ.variation_mapRange_pettisVectorMeasure]
  exact withDensity_apply_of_aemeasurable (integrable_strongDual_real_apply
    hf.weaklyIntegrable.integrable_apply ℓ).aestronglyMeasurable.eNorm A

/-- For a real functional `ℓ` of norm at most one, the integral of `|ℓ ∘ f|` over a set `A` is at
most the semivariation of the Pettis vector measure on `A`. -/
theorem setLIntegral_eNorm_le_semivariation_pettisVectorMeasure (A : Set S)
    {ℓ : StrongDual ℝ X} (hℓ : ‖ℓ‖ ≤ 1) :
    ∫⁻ s in A, ‖ℓ (f s)‖ₑ ∂μ ≤ (pettisVectorMeasure f μ hf).semivariation A := by
  rw [semivariation_pettisVectorMeasure]
  exact le_iSup₂_of_le ℓ hℓ le_rfl

/-- The semivariation of the Pettis vector measure on `A` is the norm of the scalar-evaluation
operator `ℓ ↦ [ℓ ∘ f]` from the real dual of `X` to `L¹(μ|_A)`. -/
theorem semivariation_pettisVectorMeasure_eq_eNorm_scalarEvalLp
    (hfA : ∀ ℓ : StrongDual ℝ X, MemLp (fun s ↦ ℓ (f s)) 1 (μ.restrict A)) :
    (pettisVectorMeasure f μ hf).semivariation A =
      ‖scalarEvalLp f (ContinuousLinearMap.id ℝ (StrongDual ℝ X)) hfA‖ₑ := by
  rw [eNorm_scalarEvalLp_one hfA]
  exact semivariation_pettisVectorMeasure A

/-- The semivariation of the Pettis vector measure on `A` is at most the supremum, over the
`𝕜`-linear functionals `x'` of norm at most one, of the integrals of `|x' ∘ f|` over `A`: every real
functional is the real part of a `𝕜`-linear functional of the same norm. -/
theorem semivariation_pettisVectorMeasure_le_iSup (A : Set S) :
    (pettisVectorMeasure f μ hf).semivariation A ≤
      ⨆ x' : StrongDual 𝕜 X, ⨆ (_ : ‖x'‖ ≤ 1), ∫⁻ s in A, ‖x' (f s)‖ₑ ∂μ := by
  rw [semivariation_pettisVectorMeasure]
  refine iSup₂_le fun ℓ hℓ ↦ le_iSup₂_of_le (ℓ.extendRCLike : StrongDual 𝕜 X)
    (by rwa [StrongDual.norm_extendRCLike]) (lintegral_mono fun s ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using RCLike.norm_re_le_norm ((ℓ.extendRCLike : StrongDual 𝕜 X) (f s))

/-- For a `𝕜`-linear functional `x'` of norm at most one, the integral of `|x' ∘ f|` over a set `A`
is at most `π / 2` times the semivariation of the Pettis vector measure on `A`: the real parts of
the multiples `c x'` with `|c| ≤ 1` are real functionals of norm at most one. -/
theorem setLIntegral_eNorm_le_mul_semivariation_pettisVectorMeasure (A : Set S)
    {x' : StrongDual 𝕜 X} (hx' : ‖x'‖ ≤ 1) :
    ∫⁻ s in A, ‖x' (f s)‖ₑ ∂μ ≤
      ENNReal.ofReal (π / 2) * (pettisVectorMeasure f μ hf).semivariation A := by
  refine lintegral_eNorm_le_of_forall_lintegral_eNorm_re_mul_le
    (hf.weaklyIntegrable.integrable_apply x').aestronglyMeasurable.restrict fun c hc ↦ ?_
  set ℓ : StrongDual ℝ X := RCLike.reCLM.comp ((c • x').restrictScalars ℝ)
  have hℓ (v : X) : ℓ v = RCLike.re (c * x' v) := by simp [ℓ]
  have hcx : ‖c • x'‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hx'
  have hℓ1 : ‖ℓ‖ ≤ 1 := ℓ.opNorm_le_bound zero_le_one fun v ↦ by
    rw [hℓ]
    exact (RCLike.norm_re_le_norm _).trans ((c • x').le_of_opNorm_le hcx v)
  simpa only [hℓ] using setLIntegral_eNorm_le_semivariation_pettisVectorMeasure (hf := hf) A hℓ1

/-- The semivariation of the Pettis vector measure on `A` is at most the norm of the
scalar-evaluation operator `x' ↦ [x' ∘ f]` from `X⋆` to `L¹(μ|_A)`. -/
theorem semivariation_pettisVectorMeasure_le_eNorm_scalarEvalLp
    (hfA : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) 1 (μ.restrict A)) :
    (pettisVectorMeasure f μ hf).semivariation A ≤
      ‖scalarEvalLp f (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)) hfA‖ₑ := by
  rw [eNorm_scalarEvalLp_one hfA]
  exact semivariation_pettisVectorMeasure_le_iSup A

/-- The norm of the scalar-evaluation operator `x' ↦ [x' ∘ f]` from `X⋆` to `L¹(μ|_A)` is at most
`π / 2` times the semivariation of the Pettis vector measure on `A`. -/
theorem eNorm_scalarEvalLp_le_mul_semivariation_pettisVectorMeasure
    (hfA : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) 1 (μ.restrict A)) :
    ‖scalarEvalLp f (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)) hfA‖ₑ ≤
      ENNReal.ofReal (π / 2) * (pettisVectorMeasure f μ hf).semivariation A :=
  (eNorm_scalarEvalLp_one hfA).trans_le <| iSup₂_le fun _ hx' ↦
    setLIntegral_eNorm_le_mul_semivariation_pettisVectorMeasure A hx'

end Real

end TauCeti
