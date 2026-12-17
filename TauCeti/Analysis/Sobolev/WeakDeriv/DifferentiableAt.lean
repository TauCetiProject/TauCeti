/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Measurable.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.TypeStar

/-!
# Weak derivatives at classical differentiability points

A weak Fréchet derivative agrees almost everywhere with the classical derivative at the
points where the given representative is differentiable. The conclusion is conditional on
differentiability at the point; neither continuity of the representative nor almost-everywhere
differentiability is assumed.

The measurable set of differentiability points is covered by countably many Lipschitz pieces
using Mathlib's linear approximation partition. On each piece, extend to a globally Lipschitz
map. Locality of weak derivatives compares the weak derivative with that of the extension;
locality of classical derivatives follows from the zero-error linear approximation estimate
on the equality set. Almost-everywhere strong measurability in each direction on the
differentiability set and continuous linear functionals extend the comparison for self-maps to
arbitrary normed targets.
-/

public section

open Filter MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem HasWeakFDerivOn.ae_eq_fderiv_of_differentiableAt_self {Ω : Opens E} {u : E → E}
    {U : E → E →L[ℝ] E} (h : HasWeakFDerivOn μ Ω u U) :
    ∀ᵐ x ∂μ.restrict Ω, DifferentiableAt ℝ u x → U x = fderiv ℝ u x := by
  let s := {x | DifferentiableAt ℝ u x}
  have hs : MeasurableSet s := measurableSet_of_differentiableAt ℝ u
  obtain ⟨t, A, -, ht, hcover, ha, -⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt u s (fderiv ℝ u)
      (fun x hx ↦ hx.hasFDerivAt.hasFDerivWithinAt) (fun _ ↦ 1) (by simp)
  have hpiece (n : ℕ) :
      ∀ᵐ x ∂μ.restrict Ω, x ∈ s ∩ t n → U x = fderiv ℝ u x := by
    obtain ⟨g, hg, hfg⟩ :=
      (lipschitzOnWith_iff_restrict.2 (ha n).lipschitzWith).extend_finite_dimension
    let q := (s ∩ t n) ∩ {x | DifferentiableAt ℝ g x}
    have hq : MeasurableSet q :=
      (hs.inter (ht n)).inter (measurableSet_of_differentiableAt ℝ g)
    have ha₀ : ApproximatesLinearOn (fun x ↦ u x - g x) (0 : E →L[ℝ] E) q 0 := by
      intro x hx y hy
      simp [hfg hx.1, hfg hy.1]
    have hd (x : E) (hx : x ∈ q) : HasFDerivWithinAt (fun y ↦ u y - g y)
        (fderiv ℝ u x - fderiv ℝ g x) q x :=
      (hx.1.1.hasFDerivAt.sub hx.2.hasFDerivAt).hasFDerivWithinAt
    have hc : ∀ᵐ x ∂μ, x ∈ q → fderiv ℝ u x = fderiv ℝ g x := by
      apply (ae_restrict_iff' hq).1
      filter_upwards [ha₀.norm_fderiv_sub_le μ hq _ hd] with x hx
      exact sub_eq_zero.mp (nnNorm_eq_zero.mp (by simpa using nonpos_iff_eq_zero.mp hx))
    filter_upwards [h.ae_eq_on_eq hg.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv,
      ae_restrict_of_ae hc, ae_restrict_of_ae (hg.ae_differentiableAt (μ := μ))]
      with x hw hc hd hx
    exact (hw (hfg hx)).trans (hc ⟨hx, hd⟩).symm
  filter_upwards [ae_all_iff.2 hpiece] with x hx hd
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hcover hd)
  exact hx n ⟨hd, hn⟩

/-- A weak Fréchet derivative agrees almost everywhere with the classical derivative at every
point where the given representative is differentiable, for any normed target.
No continuity or almost-everywhere differentiability assumption on the representative is needed.
Completeness of the target is already part of the weak derivative hypothesis. -/
theorem HasWeakFDerivOn.ae_eq_fderiv_of_differentiableAt {Ω : Opens E} {u : E → F}
    {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    ∀ᵐ x ∂μ.restrict Ω, DifferentiableAt ℝ u x → U x = fderiv ℝ u x := by
  have := h.completeSpace
  cases subsingleton_or_nontrivial E
  · exact ae_of_all _ fun x _ ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [Subsingleton.elim v 0, map_zero, map_zero]
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let s := (Ω : Set E) ∩ {x | DifferentiableAt ℝ u x}
  have hs : MeasurableSet s := Ω.isOpen.measurableSet.inter (measurableSet_of_differentiableAt ℝ u)
  have hdir (v : E) : ∀ᵐ x ∂μ.restrict s, U x v = fderiv ℝ u x v := by
    have hmd : AEStronglyMeasurable (fun x ↦ fderiv ℝ u x v) (μ.restrict s) :=
      h.locallyIntegrableOn.aestronglyMeasurable.of_ae_hasLineDerivAt_of_mem_nhds
        ((ae_restrict_mem hs).mono fun x hx ↦ Ω.isOpen.mem_nhds hx.1)
        ((ae_restrict_mem hs).mono fun x hx ↦ hx.2.hasFDerivAt.hasLineDerivAt v)
    have hm : AEStronglyMeasurable (fun x ↦ U x v - fderiv ℝ u x v) (μ.restrict s) :=
      ((h.hasWeakLineDerivOn v).locallyIntegrableOn_deriv.aestronglyMeasurable.mono_set
        inter_subset_left).sub hmd
    obtain ⟨t, ht, hxt⟩ := hm.isSeparable_ae_range
    have hzero : (fun x ↦ U x v - fderiv ℝ u x v) =ᵐ[μ.restrict s] 0 := by
      refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht (fun ℓ ↦ ?_) hxt
      let L : F →L[ℝ] E := ℓ.smulRight e
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (h.clm_comp L).ae_eq_fderiv_of_differentiableAt_self, ae_restrict_mem hs] with x hx hxs
      have hcomp := L.hasFDerivAt.comp x hxs.2.hasFDerivAt
      have heq : L.comp (U x) = fderiv ℝ (L ∘ u) x := hx hcomp.differentiableAt
      rw [hcomp.fderiv] at heq
      have hscalar : ℓ (U x v) = ℓ (fderiv ℝ u x v) := smul_left_injective ℝ he (by
        simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using
          DFunLike.congr_fun heq v)
      simpa only [map_sub, Pi.zero_apply] using sub_eq_zero.mpr hscalar
    exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx
  let b := Module.finBasis ℝ E
  have hEq : U =ᵐ[μ.restrict s] fderiv ℝ u := by
    filter_upwards [ae_all_iff.2 fun i ↦ hdir (b i)] with x hx
    exact ContinuousLinearMap.coe_injective (b.ext hx)
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).2
  filter_upwards [(ae_restrict_iff' hs).1 hEq] with x hx hxΩ hd
  exact hx ⟨hxΩ, hd⟩

end TauCeti
