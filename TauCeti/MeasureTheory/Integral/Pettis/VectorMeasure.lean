/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.Analysis.Normed.Module.OrliczPettis

/-!
# The vector measure of Pettis set integrals

Let `f : S → X` be a function into a real or complex normed space which is *weakly integrable*:
every scalar test `s ↦ x' (f s)`, `x' ∈ X⋆`, is integrable. Suppose that every set integral is
represented in `X`: for each measurable set `A` there is a vector `x_A ∈ X` with
`x' x_A = ∫_A x' ∘ f dμ` for every `x' ∈ X⋆`. These are the defining conditions of Pettis
integrability, and `x_A` is the Pettis set integral `(P)∫_A f dμ`; it is unique by the
Hahn–Banach theorem.

The set function `A ↦ x_A` is then countably additive *in norm*, not only against each
functional. Against a fixed functional it is the countably additive set function
`A ↦ ∫_A x' ∘ f dμ`, and the same holds for every subfamily of a disjoint sequence of sets, so the
values on a disjoint sequence form a weakly subseries summable series. The Orlicz–Pettis theorem
`TauCeti.hasSum_of_forall_hasSum_strongDual_indicator` upgrades this to norm convergence. The
result is a vector measure, `TauCeti.pettisVectorMeasure f μ hw hP : VectorMeasure S X`, with
`x' (m A) = ∫_A x' ∘ f dμ` (`TauCeti.strongDual_pettisVectorMeasure_apply`). Completeness of `X`
is not needed. The measure vanishes on `μ`-null sets
(`TauCeti.pettisVectorMeasure_absolutelyContinuous`), and for a Bochner-integrable function it is
the vector measure `μ.withDensityᵥ f` (`TauCeti.pettisVectorMeasure_eq_withDensityᵥ`).

The total variation of this vector measure can be infinite. Its semivariation
(`MeasureTheory.VectorMeasure.semivariation`) is the supremum,
over real functionals `ℓ` of norm at most one, of the variations of its real images
`A ↦ ℓ (m A)`. Each of these images is the signed measure with density `ℓ ∘ f`
(`TauCeti.mapRange_strongDual_pettisVectorMeasure`), so its variation is the measure with
density `|ℓ ∘ f|`, `A ↦ ∫_A |ℓ ∘ f| dμ`
(`TauCeti.variation_mapRange_strongDual_pettisVectorMeasure`).
Over `ℂ` the real functionals are the real parts of the complex ones, so the real tests of `f` are
integrable as well (`TauCeti.integrable_strongDual_real_apply`).

## Main definitions

* `TauCeti.pettisVectorMeasure f μ hw hP`: the vector measure of Pettis set integrals of `f`.

## Main results

* `TauCeti.strongDual_pettisVectorMeasure_apply` and `TauCeti.pettisVectorMeasure_apply_eq_iff`:
  the scalar tests of its values, which characterize them.
* `TauCeti.eq_pettisVectorMeasure_iff`: a vector measure is the Pettis vector measure of `f`
  exactly when its scalar tests are the set integrals of the scalar tests of `f`.
* `TauCeti.pettisVectorMeasure_absolutelyContinuous`: it is absolutely continuous with respect
  to `μ`.
* `TauCeti.pettisVectorMeasure_eq_withDensityᵥ`: for Bochner-integrable `f` it is the vector
  measure with density `f`.
* `TauCeti.mapRange_strongDual_pettisVectorMeasure` and
  `TauCeti.variation_mapRange_strongDual_pettisVectorMeasure`: its images under real functionals
  and their variations, the terms of its semivariation.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Definition 1.2.35 and Proposition 1.2.36.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter I, §4, Corollary 4, and Chapter II, §3.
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
  classical
  -- Against each functional, every subseries sums to the set integral over the corresponding
  -- union, by countable additivity of the scalar set integral.
  have key (B : Set ℕ) (x' : StrongDual 𝕜 X) :
      HasSum (fun n ↦ x' (B.indicator (fun n ↦ v (A n)) n)) (x' (v (⋃ n ∈ B, A n))) := by
    let A' : ℕ → Set S := fun n ↦ if n ∈ B then A n else ∅
    have hA' (n : ℕ) : MeasurableSet (A' n) := by
      by_cases hn : n ∈ B <;> simp [A', hn, hA n]
    have hd' : Pairwise (Disjoint on A') := fun i j hij ↦ by
      simp only [Function.onFun, A']
      split_ifs <;> simp [hd hij]
    have hU : ⋃ n, A' n = ⋃ n ∈ B, A n := by
      ext s
      simp only [mem_iUnion, A']
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hnB, hn⟩ ↦ ⟨n, by simpa [hnB] using hn⟩⟩
      by_cases hnB : n ∈ B
      · exact ⟨n, hnB, by simpa [hnB] using hn⟩
      · simp [hnB] at hn
    have h := hasSum_integral_iUnion hA' hd' (hw x').integrableOn
    rw [hU] at h
    have hBm : MeasurableSet (⋃ n ∈ B, A n) := .biUnion (to_countable B) fun n _ ↦ hA n
    rw [hv _ hBm]
    convert h using 2 with n
    by_cases hn : n ∈ B <;> simp [A', hn, hv _ (hA n)]
  refine hasSum_of_forall_hasSum_strongDual_indicator (𝕜 := 𝕜) (fun B ↦ ⟨_, key B⟩) fun x' ↦ ?_
  simpa using key univ x'

open Classical in
/-- A choice of the Pettis set integrals: the representing vector on measurable sets, zero
elsewhere. -/
private def pettisSetFn
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ)
    (A : Set S) : X :=
  if hA : MeasurableSet A then (hP A hA).choose else 0

private theorem strongDual_pettisSetFn
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ)
    {A : Set S} (hA : MeasurableSet A) (x' : StrongDual 𝕜 X) :
    x' (pettisSetFn hP A) = ∫ s in A, x' (f s) ∂μ := by
  simpa [pettisSetFn, hA] using (hP A hA).choose_spec x'

/-- The vector measure `A ↦ (P)∫_A f dμ` of Pettis set integrals. Here `f` is weakly integrable
(`hw`), and the set integral of `f` over each measurable set is represented by a vector of `X`
(`hP`). The value on a measurable set `A` is the unique `x ∈ X` with `x' x = ∫_A x' ∘ f dμ` for
every `x' ∈ X⋆` (`TauCeti.strongDual_pettisVectorMeasure_apply`). -/
def pettisVectorMeasure (f : S → X) (μ : Measure S)
    (hw : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ)
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ) :
    VectorMeasure S X where
  measureOf' := pettisSetFn hP
  empty' := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun x' ↦ by
    simp [strongDual_pettisSetFn hP MeasurableSet.empty x']
  not_measurable' _ hA := by simp [pettisSetFn, hA]
  m_iUnion' _ hA hd :=
    hasSum_iUnion_of_forall_strongDual_apply_eq_setIntegral hw
      (fun _ hB ↦ strongDual_pettisSetFn hP hB) hA hd

variable {hw : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ}
  {hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ}
  {A : Set S}

/-- The scalar tests of a Pettis set integral are the set integrals of the scalar tests. -/
@[simp]
theorem strongDual_pettisVectorMeasure_apply (hA : MeasurableSet A) (x' : StrongDual 𝕜 X) :
    x' (pettisVectorMeasure f μ hw hP A) = ∫ s in A, x' (f s) ∂μ :=
  strongDual_pettisSetFn hP hA x'

/-- A vector is the Pettis set integral of `f` over a measurable set `A` exactly when its scalar
tests are the set integrals of the scalar tests of `f` over `A`. -/
theorem pettisVectorMeasure_apply_eq_iff (hA : MeasurableSet A) {x : X} :
    pettisVectorMeasure f μ hw hP A = x ↔
      ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ := by
  refine ⟨fun h x' ↦ h ▸ strongDual_pettisVectorMeasure_apply hA x', fun h ↦ ?_⟩
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun x' ↦ ?_
  rw [strongDual_pettisVectorMeasure_apply hA, h]

/-- A vector measure is the Pettis vector measure of `f` exactly when its scalar tests on every
measurable set are the set integrals of the scalar tests of `f`. -/
theorem eq_pettisVectorMeasure_iff {m : VectorMeasure S X} :
    m = pettisVectorMeasure f μ hw hP ↔
      ∀ A, MeasurableSet A → ∀ x' : StrongDual 𝕜 X, x' (m A) = ∫ s in A, x' (f s) ∂μ := by
  refine ⟨fun h A hA x' ↦ h ▸ strongDual_pettisVectorMeasure_apply hA x', fun h ↦ ?_⟩
  ext A hA
  exact ((pettisVectorMeasure_apply_eq_iff hA).2 (h A hA)).symm

/-- The Pettis vector measure vanishes on `μ`-null sets. -/
theorem pettisVectorMeasure_absolutelyContinuous :
    pettisVectorMeasure f μ hw hP ≪ᵥ μ.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA
  exact (pettisVectorMeasure_apply_eq_iff hA).2 fun x' ↦ by
    simp [Measure.restrict_eq_zero.2 hμA]

/-- For a Bochner-integrable function the Pettis set integrals are the Bochner set integrals, so the
Pettis vector measure is the vector measure with density `f`. -/
theorem pettisVectorMeasure_eq_withDensityᵥ [NormedSpace ℝ X] [CompleteSpace X]
    (hf : Integrable f μ) : pettisVectorMeasure f μ hw hP = μ.withDensityᵥ f := by
  refine (eq_pettisVectorMeasure_iff.2 fun A hA x' ↦ ?_).symm
  rw [withDensityᵥ_apply hf hA, x'.integral_comp_comm hf.integrableOn]

section Real

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- The real scalar tests of a weakly integrable function are integrable: each real functional is
the real part of a functional over `𝕜`. -/
theorem integrable_strongDual_real_apply
    (hw : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) (ℓ : StrongDual ℝ X) :
    Integrable (fun s ↦ ℓ (f s)) μ := by
  simpa using (hw (StrongDual.extendRCLike (𝕜 := 𝕜) ℓ)).re

/-- The real scalar tests of a Pettis set integral are the set integrals of the real scalar tests.
-/
theorem strongDual_real_pettisVectorMeasure_apply (hA : MeasurableSet A) (ℓ : StrongDual ℝ X) :
    ℓ (pettisVectorMeasure f μ hw hP A) = ∫ s in A, ℓ (f s) ∂μ := by
  have h := congrArg RCLike.re
    (strongDual_pettisVectorMeasure_apply (hw := hw) (hP := hP) hA (StrongDual.extendRCLike ℓ))
  rw [StrongDual.re_extendRCLike_apply, ← integral_re (hw _).integrableOn] at h
  simpa using h

/-- The image of the Pettis vector measure under a real functional `ℓ` is the signed measure with
density `ℓ ∘ f`. -/
@[simp]
theorem mapRange_strongDual_pettisVectorMeasure (ℓ : StrongDual ℝ X) :
    (pettisVectorMeasure f μ hw hP).mapRange (ℓ : X →+ ℝ) ℓ.continuous =
      μ.withDensityᵥ fun s ↦ ℓ (f s) := by
  ext A hA
  rw [VectorMeasure.mapRange_apply, withDensityᵥ_apply (integrable_strongDual_real_apply hw ℓ) hA]
  exact strongDual_real_pettisVectorMeasure_apply hA ℓ

/-- The variation of the image of the Pettis vector measure under a real functional `ℓ` is the
measure with density `|ℓ ∘ f|`. The semivariation of the Pettis vector measure is the supremum of
these variations over the functionals of norm at most one. -/
theorem variation_mapRange_strongDual_pettisVectorMeasure (ℓ : StrongDual ℝ X) :
    ((pettisVectorMeasure f μ hw hP).mapRange (ℓ : X →+ ℝ) ℓ.continuous).variation =
      μ.withDensity fun s ↦ ‖ℓ (f s)‖ₑ := by
  rw [mapRange_strongDual_pettisVectorMeasure,
    Measure.variation_withDensityᵥ (integrable_strongDual_real_apply hw ℓ)]

end Real

end TauCeti
