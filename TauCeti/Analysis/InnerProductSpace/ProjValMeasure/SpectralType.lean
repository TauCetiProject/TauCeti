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
