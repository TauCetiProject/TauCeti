/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Coefficients elliptic at almost every point

A coefficient field `a` is uniformly elliptic with constants `λ, Λ` at the point `x` when
`TauCeti.PDE.UniformlyEllipticOn {x} a λ Λ` holds, so

`∀ᵐ x ∂μ.restrict s, UniformlyEllipticOn {x} a λ Λ`

says that `a` is uniformly elliptic at almost every point of `s`. This is the natural hypothesis on
the coefficients of an equation that holds almost everywhere on `s`. This file replaces such a field
by one that is elliptic at every point of the space, without changing it where it is already
elliptic:

* `TauCeti.PDE.exists_uniformlyEllipticOn_univ_and_forall_eq`: set `a = λ I` at the other points.
  This suffices when `a` is elliptic almost everywhere in the whole space, since then `a` changes
  only on a null set (`TauCeti.PDE.exists_uniformlyEllipticOn_univ_ae_eq`).
* `TauCeti.PDE.exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le`: compose `a` with a
  Lipschitz retraction onto the elliptic matrices. This keeps local integrability, and multiplies
  the VMO modulus by at most a constant `L` depending only on the size of the matrices, so it
  applies to fields elliptic almost everywhere on a set `s` only.

The retraction exists because the operators elliptic with constants `λ, Λ` form a closed convex set
in a finite-dimensional space, whose norm is equivalent to a Euclidean one
(`TauCeti.PDE.exists_forall_lipschitzWith_retraction_ellipticCLMSet`). Its Lipschitz constant does
not depend on `λ` and `Λ`. In contrast to an interpolation with a constant matrix by a cutoff
function (`TauCeti.PDE.UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball`), it needs no
neighbourhood of `s` on which `a` is elliptic; but it controls the oscillation of the new field only
at the scales at which that of `a` is controlled.
-/

public section

open MeasureTheory Set Matrix
open scoped ENNReal NNReal

namespace TauCeti.PDE

variable {X ι : Type*} [Fintype ι] [DecidableEq ι] {a : X → Matrix ι ι ℝ} {lam Lam : ℝ}

/-- Uniform ellipticity at the single point `x`, in terms of the operator of `a x`. -/
theorem uniformlyEllipticOn_singleton_iff {x : X} : UniformlyEllipticOn {x} a lam Lam ↔
    0 < lam ∧ lam ≤ Lam ∧ toEuclideanCLM (𝕜 := ℝ) (a x) ∈ ellipticCLMSet lam Lam := by
  simp [uniformlyEllipticOn_iff, toEuclideanCLM_mem_ellipticCLMSet_iff]

/-- A coefficient field uniformly elliptic on a measurable set is uniformly elliptic at almost every
point of it. -/
theorem UniformlyEllipticOn.ae_restrict [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (h : UniformlyEllipticOn s a lam Lam) (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ.restrict s, UniformlyEllipticOn {x} a lam Lam :=
  (ae_restrict_mem hs).mono fun _ hx => h.mono_set (singleton_subset_iff.2 hx)

/-- A coefficient field uniformly elliptic on the whole space is uniformly elliptic at almost every
point, for every measure. -/
theorem UniformlyEllipticOn.ae [MeasurableSpace X] {μ : Measure X}
    (h : UniformlyEllipticOn univ a lam Lam) : ∀ᵐ x ∂μ, UniformlyEllipticOn {x} a lam Lam :=
  ae_of_all _ fun _ => h.mono_set (subset_univ _)

/-- If `a` is uniformly elliptic with constants `λ, Λ` at almost every point of a set of nonzero
measure, then `0 < λ ≤ Λ`. -/
theorem pos_and_le_of_ae_restrict_uniformlyEllipticOn [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : μ s ≠ 0) (h : ∀ᵐ x ∂μ.restrict s, UniformlyEllipticOn {x} a lam Lam) :
    0 < lam ∧ lam ≤ Lam := by
  have : (ae (μ.restrict s)).NeBot := ae_neBot.2 (Measure.restrict_eq_zero.not.2 hs)
  obtain ⟨x, hx⟩ := h.exists
  exact ⟨hx.pos, hx.le⟩

/-- **Filling in a coefficient field.** For `0 < λ ≤ Λ`, every coefficient field `a` agrees, at all
points where it is elliptic with constants `λ, Λ`, with a field elliptic with these constants at
every point. The new field is `λ I` at the other points. -/
theorem exists_uniformlyEllipticOn_univ_and_forall_eq (hlam : 0 < lam) (hle : lam ≤ Lam)
    (a : X → Matrix ι ι ℝ) :
    ∃ a' : X → Matrix ι ι ℝ, UniformlyEllipticOn univ a' lam Lam ∧
      ∀ x, UniformlyEllipticOn {x} a lam Lam → a' x = a x := by
  classical
  refine ⟨fun x => if UniformlyEllipticOn {x} a lam Lam then a x else lam • 1,
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hlam hle fun x _ => ?_,
    fun x hx => ite_eq_left hx⟩
  by_cases hx : UniformlyEllipticOn {x} a lam Lam
  · simpa only [ite_eq_left hx] using (uniformlyEllipticOn_singleton_iff.1 hx).2.2
  · simpa only [ite_eq_right hx] using (uniformlyEllipticOn_singleton_iff.1
      (uniformlyEllipticOn_const_smul_one (n := ι) {x} hlam le_rfl hle)).2.2

/-- **An elliptic representative.** A coefficient field uniformly elliptic with constants `λ, Λ` at
almost every point agrees almost everywhere with a field elliptic with these constants at every
point. The operators of the new field are still locally integrable, and have the same VMO modulus at
every scale. -/
theorem exists_uniformlyEllipticOn_univ_ae_eq [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [NeZero μ] (hell : ∀ᵐ x ∂μ, UniformlyEllipticOn {x} a lam Lam)
    (ha : LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ) :
    ∃ a' : X → Matrix ι ι ℝ, UniformlyEllipticOn univ a' lam Lam ∧ a' =ᵐ[μ] a ∧
      LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ ∧
      ∀ r, vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ r =
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ r := by
  obtain ⟨x, hx⟩ := hell.exists
  obtain ⟨a', hell', haa'⟩ := exists_uniformlyEllipticOn_univ_and_forall_eq hx.pos hx.le a
  have h : a' =ᵐ[μ] a := hell.mono haa'
  have hop : (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) =ᵐ[μ]
      fun x => toEuclideanCLM (𝕜 := ℝ) (a x) := h.fun_comp (toEuclideanCLM (𝕜 := ℝ))
  exact ⟨a', hell', h, ha.congr hop.symm, vmoModulus_congr_ae hop⟩

/-- **Lipschitz retractions onto the elliptic operators.** There is a constant `L > 0`, depending
only on the dimension, such that for all `0 < λ ≤ Λ` some `L`-Lipschitz map `P` sends every operator
on Euclidean space to one elliptic with constants `λ, Λ`, and fixes the operators which already
are. -/
theorem exists_forall_lipschitzWith_retraction_ellipticCLMSet (ι : Type*) [Fintype ι] :
    ∃ L : ℝ≥0, 0 < L ∧ ∀ {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ P : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
        LipschitzWith L P ∧ (∀ M, P M ∈ ellipticCLMSet lam Lam) ∧
          ∀ M ∈ ellipticCLMSet lam Lam, P M = M := by
  classical
  -- Project in the Euclidean norm given by the coordinates `e`.
  let e := toEuclidean (E := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  refine ⟨‖e.symm.toContinuousLinearMap‖₊ * (1 * ‖e.toContinuousLinearMap‖₊) + 1, by positivity,
    fun {lam Lam} hlam hle => ?_⟩
  set K := e.symm ⁻¹' ellipticCLMSet (n := ι) lam Lam
  have hKc : IsComplete K :=
    ((isClosed_ellipticCLMSet lam Lam).preimage e.symm.continuous).isComplete
  have hK : Convex ℝ K :=
    (convex_ellipticCLMSet lam Lam).linear_preimage e.symm.toContinuousLinearMap.toLinearMap
  have hmem {M} (hM : M ∈ ellipticCLMSet lam Lam) : e M ∈ K := by
    rwa [mem_preimage, e.symm_apply_apply]
  have hne : K.Nonempty := ⟨_, hmem (uniformlyEllipticOn_singleton_iff.1
    (uniformlyEllipticOn_const_smul_one (n := ι) {()} hlam le_rfl hle)).2.2⟩
  refine ⟨fun M => e.symm (metricProj K (e M)), ?_, fun M => metricProj_mem hne hKc hK _,
    fun M hM => ?_⟩
  · exact (e.symm.toContinuousLinearMap.lipschitzWith.comp
      ((hKc.lipschitzWith_one_metricProj hK).comp e.toContinuousLinearMap.lipschitzWith)).weaken
        (le_add_of_nonneg_right zero_le_one)
  · beta_reduce
    rw [metricProj_eq_self_of_mem (hmem hM), e.symm_apply_apply]

/-- **Making a coefficient field elliptic everywhere, with control of the VMO modulus.** There is a
constant `L > 0`, depending only on the size of the matrices, with the following property. Let
`0 < λ ≤ Λ` and let `a` be a coefficient field whose operators `a(x)` are locally integrable. Then
`a` agrees, at all points where it is elliptic with constants `λ, Λ`, with a field `a'` which is
elliptic with these constants at every point, whose operators are locally integrable, and whose VMO
modulus is at most `L` times that of `a` at every scale. -/
theorem exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le (X ι : Type*)
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] [Fintype ι] [DecidableEq ι] :
    ∃ L : ℝ≥0, 0 < L ∧ ∀ {lam Lam : ℝ}, 0 < lam → lam ≤ Lam → ∀ {a : X → Matrix ι ι ℝ},
      LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ →
      ∃ a' : X → Matrix ι ι ℝ,
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ ∧
        UniformlyEllipticOn univ a' lam Lam ∧
        (∀ r, vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ r ≤
          L * vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ r) ∧
        ∀ x, UniformlyEllipticOn {x} a lam Lam → a' x = a x := by
  obtain ⟨L, hL, hP⟩ := exists_forall_lipschitzWith_retraction_ellipticCLMSet ι
  refine ⟨2 * L, by positivity, fun {lam Lam} hlam hle {a} ha => ?_⟩
  obtain ⟨P, hPL, hPmem, hPfix⟩ := hP hlam hle
  have he : (fun x => toEuclideanCLM (𝕜 := ℝ)
      ((toEuclideanCLM (𝕜 := ℝ)).symm (P (toEuclideanCLM (𝕜 := ℝ) (a x))))) =
        P ∘ fun x => toEuclideanCLM (𝕜 := ℝ) (a x) :=
    funext fun x => StarAlgEquiv.apply_symm_apply _ _
  refine ⟨fun x => (toEuclideanCLM (𝕜 := ℝ)).symm (P (toEuclideanCLM (𝕜 := ℝ) (a x))), ?_,
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hlam hle fun x _ => ?_, fun r => ?_,
    fun x hx => ?_⟩
  · rw [he]
    exact locallyIntegrableOn_univ.1 ((locallyIntegrableOn_univ.2 ha).comp_lipschitz hPL)
  · rw [StarAlgEquiv.apply_symm_apply]
    exact hPmem _
  · rw [he]
    simpa using hPL.vmoModulus_comp_le ha.aestronglyMeasurable r
  · beta_reduce
    rw [hPfix _ (uniformlyEllipticOn_singleton_iff.1 hx).2.2, StarAlgEquiv.symm_apply_apply]

end TauCeti.PDE
