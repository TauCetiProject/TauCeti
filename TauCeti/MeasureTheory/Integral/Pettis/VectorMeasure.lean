/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.Analysis.Normed.Module.OrliczPettis
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
import TauCeti.MeasureTheory.Integral.Pettis.Convex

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

## Main definitions

* `TauCeti.pettisVectorMeasure f μ hw hP`: the vector measure of Pettis set integrals of `f`.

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

/-- A weakly integrable function whose set integrals over measurable sets are represented in `X`
is Pettis integrable. -/
private theorem pettisIntegrable_of_forall_exists
    (hw : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ)
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ) :
    PettisIntegrable 𝕜 f μ :=
  pettisIntegrable_iff.2 ⟨weaklyIntegrable_iff.2 hw, hP⟩

open Classical in
/-- The vector measure `A ↦ (P)∫_A f dμ` of Pettis set integrals. Here `f` is weakly integrable
(`hw`), and the set integral of `f` over each measurable set is represented by a vector of `X`
(`hP`). The value on a measurable set `A` is the unique `x ∈ X` with `x' x = ∫_A x' ∘ f dμ` for
every `x' ∈ X⋆` (`MeasurableSet.strongDual_pettisVectorMeasure_apply`). -/
def pettisVectorMeasure (f : S → X) (μ : Measure S)
    (hw : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ)
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ) :
    VectorMeasure S X :=
  have hf : PettisIntegrable 𝕜 f μ := pettisIntegrable_of_forall_exists hw hP
  have hv (B : Set S) (hB : MeasurableSet B) (x' : StrongDual 𝕜 X) :
      x' (if MeasurableSet B then pettisIntegral 𝕜 (μ.restrict B) f else 0) =
        ∫ s in B, x' (f s) ∂μ := by
    rw [ite_eq_left hB, hf.strongDual_apply_pettisIntegral_restrict hB.nullMeasurableSet]
  { measureOf' := fun A ↦ if MeasurableSet A then pettisIntegral 𝕜 (μ.restrict A) f else 0
    empty' := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun x' ↦
      (hv ∅ .empty x').trans (by simp)
    not_measurable' _ hA := ite_eq_right hA
    m_iUnion' _ hA hd := hasSum_iUnion_of_forall_strongDual_apply_eq_setIntegral hw hv hA hd }

variable {hw : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ}
  {hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ}
  {A : Set S}

/-- The value of the Pettis vector measure on a measurable set `A` is the Pettis integral of `f`
over `A`. -/
theorem _root_.MeasurableSet.pettisVectorMeasure_apply (hA : MeasurableSet A) :
    pettisVectorMeasure f μ hw hP A = pettisIntegral 𝕜 (μ.restrict A) f :=
  ite_eq_left hA

/-- The scalar tests of a Pettis set integral over a measurable set `A` are the set integrals of the
scalar tests over `A`. -/
@[simp]
theorem _root_.MeasurableSet.strongDual_pettisVectorMeasure_apply (hA : MeasurableSet A)
    (x' : StrongDual 𝕜 X) :
    x' (pettisVectorMeasure f μ hw hP A) = ∫ s in A, x' (f s) ∂μ := by
  have hf : PettisIntegrable 𝕜 f μ := pettisIntegrable_of_forall_exists hw hP
  rw [hA.pettisVectorMeasure_apply,
    hf.strongDual_apply_pettisIntegral_restrict hA.nullMeasurableSet]

/-- A vector is the Pettis set integral of `f` over a measurable set `A` exactly when its scalar
tests are the set integrals of the scalar tests of `f` over `A`. -/
theorem _root_.MeasurableSet.pettisVectorMeasure_apply_eq_iff (hA : MeasurableSet A) {x : X} :
    pettisVectorMeasure f μ hw hP A = x ↔
      ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ := by
  rw [hA.pettisVectorMeasure_apply]
  exact ((pettisIntegrable_of_forall_exists hw hP).restrict
    hA.nullMeasurableSet).pettisIntegral_eq_iff

/-- A vector measure is the Pettis vector measure of `f` exactly when its scalar tests on every
measurable set are the set integrals of the scalar tests of `f`. -/
theorem eq_pettisVectorMeasure_iff {m : VectorMeasure S X} :
    m = pettisVectorMeasure f μ hw hP ↔
      ∀ A, MeasurableSet A → ∀ x' : StrongDual 𝕜 X, x' (m A) = ∫ s in A, x' (f s) ∂μ := by
  refine ⟨fun h A hA x' ↦ h ▸ hA.strongDual_pettisVectorMeasure_apply x', fun h ↦ ?_⟩
  ext A hA
  exact (hA.pettisVectorMeasure_apply_eq_iff.2 (h A hA)).symm

/-- The Pettis vector measure vanishes on `μ`-null sets. -/
theorem pettisVectorMeasure_absolutelyContinuous :
    pettisVectorMeasure f μ hw hP ≪ᵥ μ.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA
  exact hA.pettisVectorMeasure_apply_eq_iff.2 fun x' ↦ by
    simp [Measure.restrict_eq_zero.2 hμA]

/-- For a Bochner-integrable function the Pettis set integrals are the Bochner set integrals, so the
Pettis vector measure is the vector measure with density `f`. -/
theorem _root_.MeasureTheory.Integrable.pettisVectorMeasure_eq_withDensityᵥ [NormedSpace ℝ X]
    [CompleteSpace X] (hf : Integrable f μ) : pettisVectorMeasure f μ hw hP = μ.withDensityᵥ f := by
  refine (eq_pettisVectorMeasure_iff.2 fun A hA x' ↦ ?_).symm
  rw [withDensityᵥ_apply hf hA, x'.integral_comp_comm hf.integrableOn]

section Real

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- The real scalar tests of a Pettis set integral over a measurable set `A` are the set integrals
of the real scalar tests over `A`. -/
@[simp]
theorem _root_.MeasurableSet.strongDual_real_pettisVectorMeasure_apply (hA : MeasurableSet A)
    (ℓ : StrongDual ℝ X) :
    ℓ (pettisVectorMeasure f μ hw hP A) = ∫ s in A, ℓ (f s) ∂μ :=
  strongDual_real_apply_eq_integral (fun x' ↦ (hw x').integrableOn)
    (hA.strongDual_pettisVectorMeasure_apply (hw := hw) (hP := hP)) ℓ

/-- The image of the Pettis vector measure under a real functional `ℓ` is the signed measure with
density `ℓ ∘ f`. -/
@[simp]
theorem _root_.StrongDual.mapRange_pettisVectorMeasure (ℓ : StrongDual ℝ X) :
    (pettisVectorMeasure f μ hw hP).mapRange (ℓ : X →+ ℝ) ℓ.continuous =
      μ.withDensityᵥ fun s ↦ ℓ (f s) := by
  ext A hA
  rw [VectorMeasure.mapRange_apply, AddMonoidHom.coe_ofClass,
    withDensityᵥ_apply (integrable_strongDual_real_apply hw ℓ) hA]
  exact hA.strongDual_real_pettisVectorMeasure_apply ℓ

/-- The variation of the image of the Pettis vector measure under a real functional `ℓ` is the
measure with density `|ℓ ∘ f|`. The semivariation of the Pettis vector measure is the pointwise
supremum of these variations over the functionals of norm at most one: its value at each set `A` is
the supremum of their values at `A`. -/
theorem _root_.StrongDual.variation_mapRange_pettisVectorMeasure (ℓ : StrongDual ℝ X) :
    ((pettisVectorMeasure f μ hw hP).mapRange (ℓ : X →+ ℝ) ℓ.continuous).variation =
      μ.withDensity fun s ↦ ‖ℓ (f s)‖ₑ := by
  rw [ℓ.mapRange_pettisVectorMeasure,
    Measure.variation_withDensityᵥ (integrable_strongDual_real_apply hw ℓ)]

end Real

end TauCeti
