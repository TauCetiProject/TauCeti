/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
public import TauCeti.MeasureTheory.Measure.Decomposition.SingularContinuous
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Spectral types and the Lebesgue decomposition of diagonal measures

Let `P` be a projection-valued measure on a measurable space `X`, for instance the spectral
measure of a self-adjoint operator on `ℝ`, and let `ν` be a reference measure with zero singleton
masses, for instance Lebesgue measure. A vector is of *absolutely continuous*,
*singular continuous* or *pure point* type when its diagonal measure `μ_f = P.diag f` is
absolutely continuous with respect to `ν`, is mutually singular to `ν` with zero singleton masses,
or is carried by a countable set.

This file shows that the three types realise the Lebesgue decomposition of the diagonal measures:
if `f = f_ac + f_sc + f_pp` with each `f_xx` of type `xx`, then `μ_f` is the sum of the three
component measures, `μ_{f_ac}` is the absolutely continuous part of `μ_f`, `μ_{f_sc} + μ_{f_pp}` is
its singular part, `μ_{f_pp}` is its atomic part (the restriction of `μ_f` to its atoms) and
`μ_{f_sc}` is its singular continuous part. The scalar split of `μ_f` is
`MeasureTheory.Measure.atomicPart_add_withDensity_rnDeriv_add_singularContinuousPart`; the work
here is the additivity of `μ` over the vector decomposition, which rests on the spectral
orthogonality of vectors with mutually singular diagonal measures. The three-type statements are
assembled from two-component splits, absolutely continuous plus singular and diffuse plus
countably carried, which hold under weaker hypotheses.

## Main results

* `TauCeti.ProjValMeasure.diag_add_of_mem_orthogonal`: spectral orthogonality for subspaces,
  `μ_{ξ + η} = μ_ξ + μ_η` for `ξ ∈ U`, `η ∈ Uᗮ`, where the orthogonal projection onto `U`
  commutes with every `P(B)`. It specialises
  `TauCeti.ProjValMeasure.diag_add_of_forall_inner_proj_eq_zero`; the case of mutually singular
  diagonal measures is `TauCeti.ProjValMeasure.diag_add_of_mutuallySingular`.
* `TauCeti.ProjValMeasure.withDensity_rnDeriv_diag_add`,
  `TauCeti.ProjValMeasure.singularPart_diag_add`: for `μ_ξ ≪ ν` and `μ_η ⟂ₘ ν`, the Lebesgue
  decomposition of `μ_{ξ + η}` relative to `ν` is `μ_ξ + μ_η`.
* `TauCeti.ProjValMeasure.atomicPart_diag_add`, `TauCeti.ProjValMeasure.diffusePart_diag_add`:
  for `μ_ξ` with zero singleton masses and `μ_η` carried by a countable set, the atomic and
  diffuse parts of `μ_{ξ + η}` are `μ_η` and `μ_ξ`.
* `TauCeti.ProjValMeasure.exists_diag_eq_withDensity_rnDeriv`,
  `TauCeti.ProjValMeasure.exists_diag_eq_singularPart`,
  `TauCeti.ProjValMeasure.exists_diag_eq_singularContinuousPart`: the absolutely continuous,
  singular and singular continuous parts of every diagonal measure are diagonal measures of
  vectors.
* `TauCeti.ProjValMeasure.exists_mem_topologicalClosure_span_forall_proj_apply_eq_smul`: pieces
  `P(A i) (g i)` of vectors on countably many pairwise disjoint sets glue to a single vector that
  restricts on each `A i` to a nonzero multiple of its piece.
* `TauCeti.ProjValMeasure.exists_diag_absolutelyContinuous_sum_restrict_forall_diag_ne_zero`:
  vectors charging countably many pairwise disjoint sets glue to a single vector charging all of
  them, whose diagonal measure is dominated by the pieces of the glued diagonal measures.
  `TauCeti.ProjValMeasure.exists_diag_absolutelyContinuous_forall_diag_ne_zero` keeps absolute
  continuity with respect to a reference measure.
* `TauCeti.ProjValMeasure.diag_add_add_of_spectralType`: `μ_f` is the sum of the measures of the
  three type components.
* `TauCeti.ProjValMeasure.withDensity_rnDeriv_diag_of_spectralType`,
  `TauCeti.ProjValMeasure.singularPart_diag_of_spectralType`,
  `TauCeti.ProjValMeasure.atomicPart_diag_of_spectralType`,
  `TauCeti.ProjValMeasure.singularContinuousPart_diag_of_spectralType`: the components realise the
  absolutely continuous, singular, atomic and singular continuous parts of `μ_f`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, (3.83) and Lemma 3.19.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VII.2.
-/

public section

open MeasureTheory Measure
open scoped InnerProductSpace ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Spectral orthogonality -/

/-- Spectral orthogonality for orthogonal subspaces: if the orthogonal projection onto `U`
commutes with every `P(B)`, then the diagonal measures add over `ξ ∈ U` and `η ∈ Uᗮ`. -/
theorem diag_add_of_mem_orthogonal (P : ProjValMeasure X H) (U : Submodule ℂ H)
    [U.HasOrthogonalProjection]
    (hU : ∀ (B : Set X) (hB : MeasurableSet B), Commute U.starProjection (P.proj B hB))
    {ξ η : H} (hξ : ξ ∈ U) (hη : η ∈ Uᗮ) :
    P.diag (ξ + η) = P.diag ξ + P.diag η :=
  P.diag_add_of_forall_inner_proj_eq_zero fun B hB => Submodule.inner_right_of_mem_orthogonal hξ
    (Submodule.apply_mem_of_commute_starProjection
      (Submodule.commute_starProjection_orthogonal_iff.2 (hU B hB)) hη)

/-! ### Two-component splits -/

/-- If the diagonal measure of `ξ` has zero singleton masses and that of `η` is carried by a
countable set, the diagonal measure of `ξ + η` is the sum of the two. -/
theorem diag_add_of_countable (P : ProjValMeasure X H) {ξ η : H} {S : Set X}
    [NullSingletonClass (P.diag ξ)] (hS : S.Countable) (hη : P.diag η Sᶜ = 0) :
    P.diag (ξ + η) = P.diag ξ + P.diag η :=
  P.diag_add_of_mutuallySingular (MutuallySingular.of_countable hS hη).symm

/-- If the diagonal measure of `ξ` has zero singleton masses and that of `η` is carried by a
countable set, the atomic part of the diagonal measure of `ξ + η` is the diagonal measure of
`η`. -/
theorem atomicPart_diag_add (P : ProjValMeasure X H) {ξ η : H}
    {S : Set X} [NullSingletonClass (P.diag ξ)] (hS : S.Countable) (hη : P.diag η Sᶜ = 0) :
    atomicPart (P.diag (ξ + η)) = P.diag η :=
  (eq_atomicPart_and_eq_diffusePart_of_eq_add hS hη
    ((P.diag_add_of_countable hS hη).trans (add_comm _ _))).1.symm

/-- If the diagonal measure of `ξ` has zero singleton masses and that of `η` is carried by a
countable set, the diffuse part of the diagonal measure of `ξ + η` is the diagonal measure of
`ξ`. -/
theorem diffusePart_diag_add (P : ProjValMeasure X H) {ξ η : H}
    {S : Set X} [NullSingletonClass (P.diag ξ)] (hS : S.Countable) (hη : P.diag η Sᶜ = 0) :
    diffusePart (P.diag (ξ + η)) = P.diag ξ :=
  (eq_atomicPart_and_eq_diffusePart_of_eq_add hS hη
    ((P.diag_add_of_countable hS hη).trans (add_comm _ _))).2.symm

/-- If the diagonal measure of `ξ` is absolutely continuous with respect to `ν` and that of `η` is
mutually singular to `ν`, the absolutely continuous part of the diagonal measure of `ξ + η` is the
diagonal measure of `ξ`. -/
theorem withDensity_rnDeriv_diag_add (P : ProjValMeasure X H) {ν : Measure X} [SigmaFinite ν]
    {ξ η : H} (hξ : P.diag ξ ≪ ν) (hη : P.diag η ⟂ₘ ν) :
    ν.withDensity ((P.diag (ξ + η)).rnDeriv ν) = P.diag ξ := by
  refine (eq_withDensity_rnDeriv ((P.diag ξ).measurable_rnDeriv ν) hη ?_).symm.trans
    ((P.diag ξ).withDensity_rnDeriv_eq ν hξ)
  rw [P.diag_add_of_mutuallySingular (hη.mono_ac .rfl hξ).symm,
    (P.diag ξ).withDensity_rnDeriv_eq ν hξ, add_comm]

/-- If the diagonal measure of `ξ` is absolutely continuous with respect to `ν` and that of `η` is
mutually singular to `ν`, the singular part of the diagonal measure of `ξ + η` is the diagonal
measure of `η`. -/
theorem singularPart_diag_add (P : ProjValMeasure X H) {ν : Measure X} [SigmaFinite ν]
    {ξ η : H} (hξ : P.diag ξ ≪ ν) (hη : P.diag η ⟂ₘ ν) :
    (P.diag (ξ + η)).singularPart ν = P.diag η := by
  refine (eq_singularPart ((P.diag ξ).measurable_rnDeriv ν) hη ?_).symm
  rw [P.diag_add_of_mutuallySingular (hη.mono_ac .rfl hξ).symm,
    (P.diag ξ).withDensity_rnDeriv_eq ν hξ, add_comm]

/-- The absolutely continuous part of every diagonal measure is itself a diagonal measure: some
vector `g` has diagonal measure `ν.withDensity ((P.diag f).rnDeriv ν)`. -/
theorem exists_diag_eq_withDensity_rnDeriv (P : ProjValMeasure X H) (ν : Measure X) (f : H) :
    ∃ g : H, P.diag g = ν.withDensity ((P.diag f).rnDeriv ν) := by
  -- With a Lebesgue decomposition, `g` is the projection of `f` onto the null set `S` of the
  -- singular part: `S` is `ν`-conull and not charged by the singular part. Otherwise the
  -- Radon-Nikodym derivative vanishes and `g = 0`.
  by_cases hdec : (P.diag f).HaveLebesgueDecomposition ν
  · let S := (mutuallySingular_singularPart (P.diag f) ν).nullSet
    have hS : MeasurableSet S := (mutuallySingular_singularPart (P.diag f) ν).measurableSet_nullSet
    refine ⟨P.proj S hS f, ?_⟩
    have hac : ν.withDensity ((P.diag f).rnDeriv ν) Sᶜ = 0 :=
      withDensity_absolutelyContinuous ν _
        (mutuallySingular_singularPart (P.diag f) ν).measure_compl_nullSet
    rw [P.diag_proj]
    conv_lhs => rw [← singularPart_add_rnDeriv (P.diag f) ν]
    rw [restrict_add, (mutuallySingular_singularPart (P.diag f) ν).restrict_nullSet, zero_add,
      restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hac |>.mono fun _ hx ↦ by
        simpa using hx)]
  · exact ⟨0, by simp [rnDeriv_of_not_haveLebesgueDecomposition hdec]⟩

/-- The singular part of every diagonal measure is itself a diagonal measure: some vector `g` has
diagonal measure `(P.diag f).singularPart ν`. -/
theorem exists_diag_eq_singularPart (P : ProjValMeasure X H) (ν : Measure X) (f : H) :
    ∃ g : H, P.diag g = (P.diag f).singularPart ν := by
  -- With a Lebesgue decomposition, `g` is the projection of `f` onto the `ν`-null set `Sᶜ`, where
  -- `S` is not charged by the singular part. Otherwise the singular part vanishes and `g = 0`.
  by_cases hdec : (P.diag f).HaveLebesgueDecomposition ν
  · obtain ⟨S, hS, hsS, hνS⟩ := mutuallySingular_singularPart (P.diag f) ν
    exact ⟨P.proj Sᶜ hS.compl f, by
      rw [P.diag_proj, singularPart_eq_restrict (by rwa [compl_compl]) hνS]⟩
  · exact ⟨0, by simp [singularPart_of_not_haveLebesgueDecomposition hdec]⟩

/-- With measurable singletons, the singular continuous part of every diagonal measure is itself a
diagonal measure: some vector `g` has diagonal measure `singularContinuousPart (P.diag f) ν`. -/
theorem exists_diag_eq_singularContinuousPart [MeasurableSingletonClass X]
    (P : ProjValMeasure X H) (ν : Measure X) (f : H) :
    ∃ g : H, P.diag g = singularContinuousPart (P.diag f) ν := by
  have hA := (measurableSet_positiveSingletons (P.diag f)).compl
  obtain ⟨g, hg⟩ := P.exists_diag_eq_singularPart ν (P.proj _ hA f)
  exact ⟨g, by rw [hg, P.diag_proj, singularContinuousPart_def, diffusePart_def]⟩

open Function in
/-- Spectrally disjoint pieces of vectors glue: if `A i`, for `i` in a countable type, are pairwise
disjoint measurable sets, then a single vector `f` in the closed span of the pieces
`P(A i) (g i)` restricts on each `A i` to a nonzero multiple of the piece:
`P(A i) f = c i • P(A i) (g i)` with `c i ≠ 0`. -/
theorem exists_mem_topologicalClosure_span_forall_proj_apply_eq_smul
    (P : ProjValMeasure X H) {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) (g : ι → H) :
    ∃ f ∈ (Submodule.span ℂ (Set.range fun i ↦ P.proj (A i) (hA i) (g i))).topologicalClosure,
      ∀ i, ∃ c : ℂ, c ≠ 0 ∧ P.proj (A i) (hA i) f = c • P.proj (A i) (hA i) (g i) := by
  classical
  let _ : Encodable ι := Encodable.ofCountable ι
  -- The projected vectors `w i = P(A i) (g i)` are separated by the projections.
  set w : ι → H := fun i ↦ P.proj (A i) (hA i) (g i)
  have hPw : ∀ j i, P.proj (A j) (hA j) (w i) = if i = j then w j else 0 := by
    intro j i
    split_ifs with hij
    · subst hij
      exact P.proj_apply_proj _ _ _
    · simp only [w, ← mul_apply_eq_comp,
        P.proj_mul_eq_zero_of_disjoint (hA j) (hA i) (hd (Ne.symm hij)), zero_apply]
  -- Scale the `w i` to norm at most `2⁻¹ ^ encode i` and sum.
  set c : ι → ℂ := fun i ↦ ((2 : ℝ) ^ Encodable.encode i * (‖w i‖ + 1) : ℝ)⁻¹
  have hle : ∀ i, ‖c i • w i‖ ≤ (2⁻¹ : ℝ) ^ Encodable.encode i := by
    intro i
    have h1 : 0 < ‖w i‖ + 1 := by positivity
    simp only [c, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_two, abs_of_pos h1, inv_pow, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ h1]
    linarith
  have hsum : Summable fun i ↦ c i • w i :=
    .of_norm_bounded summable_geometric_two_encode fun i ↦ (hle i).trans_eq (by rw [one_div])
  have hspan : (∑' i, c i • w i) ∈
      (Submodule.span ℂ (Set.range w)).topologicalClosure := by
    apply tsum_mem (Submodule.isClosed_topologicalClosure _)
    intro i
    exact Submodule.smul_mem _ _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨∑' i, c i • w i, hspan, fun j ↦
    ⟨c j, inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)), ?_⟩⟩
  rw [ContinuousLinearMap.map_tsum _ hsum]
  simp only [map_smul]
  rw [tsum_eq_single j fun i hij ↦ by simp [hPw, hij], hPw]
  simp only [↓reduceIte, w]

open Function in
/-- Spectrally disjoint vectors glue: if `A i`, for `i` in a countable type, are pairwise disjoint
measurable sets and each `g i` charges `A i`, then a single vector charges every `A i`, and its
diagonal measure is absolutely continuous with respect to the sum of the restrictions of the
diagonal measures of the `g i` to the `A i`. -/
theorem exists_diag_absolutelyContinuous_sum_restrict_forall_diag_ne_zero
    (P : ProjValMeasure X H) {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) {g : ι → H}
    (hgA : ∀ i, P.diag (g i) (A i) ≠ 0) :
    ∃ f : H, P.diag f ≪ Measure.sum (fun i ↦ (P.diag (g i)).restrict (A i)) ∧
      ∀ i, P.diag f (A i) ≠ 0 := by
  obtain ⟨f, hf, hfA⟩ := P.exists_mem_topologicalClosure_span_forall_proj_apply_eq_smul hA hd g
  refine ⟨f, ?_, fun i ↦ ?_⟩
  · simpa only [P.diag_proj] using
      P.absolutelyContinuous_diag_sum_of_mem_topologicalClosure_span _ f hf
  · obtain ⟨c, hc, hfi⟩ := hfA i
    rw [Ne, P.diag_apply_eq_zero_iff (hA i), hfi, smul_eq_zero, not_or]
    exact ⟨hc, (P.diag_apply_eq_zero_iff (hA i) (g i)).not.1 (hgA i)⟩

open Function in
/-- Spectrally disjoint vectors glue: if `A i`, for `i` in a countable type, are pairwise disjoint
measurable sets and each `g i` has diagonal measure absolutely continuous with respect to `ν` and
charging `A i`, then a single vector with diagonal measure absolutely continuous with respect to
`ν` charges every `A i`. -/
theorem exists_diag_absolutelyContinuous_forall_diag_ne_zero (P : ProjValMeasure X H)
    {ν : Measure X} {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) {g : ι → H}
    (hg : ∀ i, P.diag (g i) ≪ ν) (hgA : ∀ i, P.diag (g i) (A i) ≠ 0) :
    ∃ f : H, P.diag f ≪ ν ∧ ∀ i, P.diag f (A i) ≠ 0 := by
  obtain ⟨f, hf, hfA⟩ :=
    P.exists_diag_absolutelyContinuous_sum_restrict_forall_diag_ne_zero hA hd hgA
  exact ⟨f, hf.trans (absolutelyContinuous_sum_left fun i ↦
    (absolutelyContinuous_of_le restrict_le_self).trans (hg i)), hfA⟩

/-! ### The three spectral types

Throughout, `ν` is a reference measure with zero singleton masses, `f_ac` has diagonal measure
absolutely continuous with respect to `ν`, `f_sc` has diagonal measure mutually singular to `ν`
with zero singleton masses, and `f_pp` has diagonal measure carried by a countable set `S`. -/

variable {ν : Measure X} [NullSingletonClass ν]

/-- The diagonal measure of a vector decomposed into absolutely continuous, singular continuous
and pure point components is the sum of the diagonal measures of the three components. -/
theorem diag_add_add_of_spectralType (P : ProjValMeasure X H) {fac fsc fpp : H} {S : Set X}
    (hac : P.diag fac ≪ ν) (hsc : P.diag fsc ⟂ₘ ν) [NullSingletonClass (P.diag fsc)]
    (hS : S.Countable) (hpp : P.diag fpp Sᶜ = 0) :
    P.diag (fac + fsc + fpp) = P.diag fac + P.diag fsc + P.diag fpp := by
  have := NullSingletonClass.of_absolutelyContinuous hac
  rw [P.diag_add_of_countable hS hpp, P.diag_add_of_mutuallySingular (hsc.mono_ac .rfl hac).symm]

/-- The absolutely continuous component realises the absolutely continuous part of the
diagonal measure: `ν.withDensity (μ_f.rnDeriv ν) = μ_{f_ac}`. -/
theorem withDensity_rnDeriv_diag_of_spectralType [SigmaFinite ν] (P : ProjValMeasure X H)
    {fac fsc fpp : H} {S : Set X} (hac : P.diag fac ≪ ν) (hsc : P.diag fsc ⟂ₘ ν)
    (hS : S.Countable) (hpp : P.diag fpp Sᶜ = 0) :
    ν.withDensity ((P.diag (fac + fsc + fpp)).rnDeriv ν) = P.diag fac := by
  rw [add_assoc]
  exact P.withDensity_rnDeriv_diag_add hac
    (P.mutuallySingular_diag_add hsc (.of_countable hS hpp))

/-- The singular continuous and pure point components together realise the singular part of the
diagonal measure: `μ_f.singularPart ν = μ_{f_sc} + μ_{f_pp}`. -/
theorem singularPart_diag_of_spectralType [SigmaFinite ν] (P : ProjValMeasure X H)
    {fac fsc fpp : H} {S : Set X} (hac : P.diag fac ≪ ν) (hsc : P.diag fsc ⟂ₘ ν)
    [NullSingletonClass (P.diag fsc)] (hS : S.Countable) (hpp : P.diag fpp Sᶜ = 0) :
    (P.diag (fac + fsc + fpp)).singularPart ν = P.diag fsc + P.diag fpp := by
  rw [add_assoc, P.singularPart_diag_add hac
    (P.mutuallySingular_diag_add hsc (.of_countable hS hpp)),
    P.diag_add_of_countable hS hpp]

/-- The pure point component realises the atomic part of the diagonal measure, its restriction to
the points of positive mass: `atomicPart μ_f = μ_{f_pp}`. -/
theorem atomicPart_diag_of_spectralType (P : ProjValMeasure X H)
    {fac fsc fpp : H} {S : Set X} (hac : P.diag fac ≪ ν) [NullSingletonClass (P.diag fsc)]
    (hS : S.Countable) (hpp : P.diag fpp Sᶜ = 0) :
    atomicPart (P.diag (fac + fsc + fpp)) = P.diag fpp := by
  have := NullSingletonClass.of_absolutelyContinuous hac
  exact P.atomicPart_diag_add hS hpp

/-- The singular continuous component realises the singular continuous part of the diagonal
measure: `singularContinuousPart μ_f ν = μ_{f_sc}`. By
`MeasureTheory.Measure.singularContinuousPart_eq_restrict_singularPart` this is the restriction of
`μ_f.singularPart ν` to the points of zero mass. -/
theorem singularContinuousPart_diag_of_spectralType [SigmaFinite ν]
    (P : ProjValMeasure X H) {fac fsc fpp : H} {S : Set X} (hac : P.diag fac ≪ ν)
    (hsc : P.diag fsc ⟂ₘ ν) [NullSingletonClass (P.diag fsc)] (hS : S.Countable)
    (hpp : P.diag fpp Sᶜ = 0) :
    singularContinuousPart (P.diag (fac + fsc + fpp)) ν = P.diag fsc := by
  have := NullSingletonClass.of_absolutelyContinuous hac
  rw [singularContinuousPart_def, P.diffusePart_diag_add hS hpp, P.singularPart_diag_add hac hsc]

end ProjValMeasure
end TauCeti
