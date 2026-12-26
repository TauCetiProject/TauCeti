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
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Disjointed
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Topology.Algebra.InfiniteSum.Real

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
* `TauCeti.ProjValMeasure.exists_ae_diag_eq_ae_sum_restrict`: the sum of countably many diagonal
  measures restricted to pairwise disjoint sets has the same null sets as a single diagonal
  measure.
* `TauCeti.ProjValMeasure.exists_ae_diag_eq_ae_sum`: the sum of any countable family of diagonal
  measures has the same null sets as a single diagonal measure.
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
  set w : ι → H := fun i ↦ P.proj (A i) (hA i) (g i)
  have hPw : ∀ j i, P.proj (A j) (hA j) (w i) = if i = j then w j else 0 := by
    intro j i
    split_ifs with hij
    · subst hij
      exact P.proj_apply_proj _ _ _
    · simp only [w, ← mul_apply_eq_comp,
        P.proj_mul_eq_zero_of_disjoint (hA j) (hA i) (hd (Ne.symm hij)), zero_apply]
  -- Positive weights make the series absolutely summable, including zero vectors.
  obtain ⟨a, ha, hsum⟩ := exists_pos_forall_summable_mul
    (F := fun i (_ : Unit) ↦ ‖w i‖) fun _ ↦ continuous_const
  let c : ι → ℂ := fun i ↦ a i
  have hc (i : ι) : c i ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i).ne'
  have hsum : Summable fun i ↦ c i • w i := by
    apply Summable.of_norm
    simpa only [norm_smul, c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha _)]
      using hsum ()
  set f : H := ∑' i, c i • w i
  have hproj (j : ι) : P.proj (A j) (hA j) f = c j • w j := by
    simp only [f, ContinuousLinearMap.map_tsum _ hsum]
    simp only [map_smul, hPw]
    rw [tsum_eq_single j (fun i hij ↦ by simp [hij])]
    simp
  have hspan : f ∈ (Submodule.span ℂ (Set.range w)).topologicalClosure := by
    apply tsum_mem (Submodule.isClosed_topologicalClosure _)
    intro i
    exact Submodule.smul_mem _ _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨f, hspan, fun j ↦ ⟨c j, hc j, hproj j⟩⟩

open Function in
/-- The sum of countably many diagonal measures restricted to pairwise disjoint measurable sets
has the same null sets as a single diagonal measure. -/
theorem exists_ae_diag_eq_ae_sum_restrict
    (P : ProjValMeasure X H) {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) (g : ι → H) :
    ∃ f : H, MeasureTheory.ae (P.diag f) =
      MeasureTheory.ae (Measure.sum (fun i ↦ (P.diag (g i)).restrict (A i))) := by
  obtain ⟨f, hspan, hf⟩ := P.exists_mem_topologicalClosure_span_forall_proj_apply_eq_smul hA hd g
  refine ⟨f, le_antisymm ?_ ?_⟩
  · apply Measure.AbsolutelyContinuous.ae_le
    simpa only [P.diag_proj] using
      P.absolutelyContinuous_diag_sum_of_mem_topologicalClosure_span _ f hspan
  · apply Measure.AbsolutelyContinuous.ae_le
    apply absolutelyContinuous_sum_left
    intro i
    obtain ⟨c, hc, hfi⟩ := hf i
    have heq : (P.diag f).restrict (A i) = ‖c‖ₑ ^ 2 • (P.diag (g i)).restrict (A i) := by
      rw [← P.diag_proj _ (hA i), hfi, P.diag_smul, P.diag_proj]
    exact ((absolutelyContinuous_smul (by simp [hc])).trans
      (heq.symm ▸ absolutelyContinuous_restrict))

/-- The diagonal measure of a single vector realises the null sets of the sum of any countable
family of diagonal measures. -/
theorem exists_ae_diag_eq_ae_sum (P : ProjValMeasure X H) {ι : Type*} [Countable ι] (g : ι → H) :
    ∃ f : H, MeasureTheory.ae (P.diag f) =
      MeasureTheory.ae (Measure.sum (fun i ↦ P.diag (g i))) := by
  let μ : Measure X := Measure.sum (fun i ↦ P.diag (g i))
  let ν := μ.toFinite
  have hac (i : ι) : P.diag (g i) ≪ ν :=
    (absolutelyContinuous_sum_right i (AbsolutelyContinuous.rfl : P.diag (g i) ≪ _)).trans
      (absolutelyContinuous_toFinite μ)
  let S (i : ι) : Set X := {x | (P.diag (g i)).rnDeriv ν x ≠ 0}
  have hS (i : ι) : MeasurableSet (S i) :=
    ((measurable_rnDeriv _ _) (measurableSet_singleton 0)).compl
  have hSae (i : ι) : MeasureTheory.ae (P.diag (g i)) = MeasureTheory.ae (ν.restrict (S i)) :=
    (hac i).ae_eq_ae_restrict_rnDeriv_ne_zero
  obtain ⟨A, hAS, hA, hd, hcover, _⟩ :=
    Set.countable_univ.exists_measurableSet_pairwiseDisjoint_biUnion_eq (S := S) fun i _ ↦ hS i
  simp only [Set.PairwiseDisjoint, Set.pairwise_univ] at hd
  simp only [Set.biUnion_univ] at hcover
  have hAae (i : ι) : MeasureTheory.ae ((P.diag (g i)).restrict (A i)) =
      MeasureTheory.ae (ν.restrict (A i)) := by
    refine le_antisymm ((hac i).restrict (A i)).ae_le ?_
    have h := (hSae i).ge.absolutelyContinuous_of_ae.restrict (A i)
    rw [restrict_restrict_of_subset (hAS i)] at h
    exact h.ae_le
  obtain ⟨f, hf⟩ := P.exists_ae_diag_eq_ae_sum_restrict hA hd g
  refine ⟨f, hf.trans ?_⟩
  rw [Measure.ae_sum_eq, Measure.ae_sum_eq]
  simp_rw [hAae, hSae]
  rw [← ae_restrict_iUnion_eq, ← ae_restrict_iUnion_eq, hcover]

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
  obtain ⟨f, hf⟩ := P.exists_ae_diag_eq_ae_sum_restrict hA hd g
  refine ⟨f, hf.le.absolutelyContinuous_of_ae, fun i hzero ↦ hgA i ?_⟩
  have hsum := hf.ge.absolutelyContinuous_of_ae hzero
  have hi := (Measure.sum_apply_eq_zero' (hA i)).1 hsum i
  simpa only [restrict_apply (hA i), Set.inter_self] using hi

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
