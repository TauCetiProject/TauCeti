/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Sobolev.GraphStep.ScalarProjection
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Locality of weak Fréchet derivatives on equality sets

On an open subset of a finite-dimensional real normed space, two Banach-valued weakly
differentiable functions have the same derivative almost everywhere where their values agree.
In particular the derivative vanishes almost everywhere on the preimage of a countable set.
Both statements apply directly to the given representatives, for any additive Haar measure.

In Euclidean coordinates we project onto scalar Sobolev functions on relatively compact opens
and apply `TauCeti.W1p.gradient_ae_eq_zero_on_level_set`. Strong measurability of the derivative
gives an essentially separable range in each direction. Mathlib's
`ae_eq_zero_of_forall_dual_of_isSeparable` then recovers vector equality without requiring a
separable target.

## References

* A. Convent and J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces
  between manifolds*, Proposition 1.8 (arXiv:1312.5858v1, locality for finite-dimensional targets).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}

private theorem HasWeakFDerivOn.ae_apply_eq_zero_on_level_set_of_integrableOn
    (hu : HasWeakFDerivOn μ Ω u Du) (h₁ : IntegrableOn u Ω μ) (h₂ : IntegrableOn Du Ω μ)
    (c : F) (d : E) : ∀ᵐ x ∂μ.restrict Ω, u x = c → Du x d = 0 := by
  borelize F
  have := hu.completeSpace
  have hs : NullMeasurableSet {x | u x = c} (μ.restrict Ω) :=
    h₁.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton c)
  apply (ae_restrict_iff'₀ hs).1
  have hm := ((hu.hasWeakLineDerivOn d).locallyIntegrableOn_deriv.aestronglyMeasurable).restrict
    (s := {x | u x = c})
  obtain ⟨t, ht, hxt⟩ := hm.isSeparable_ae_range
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht (fun ℓ ↦ ?_) hxt
  obtain ⟨v, hv, hgrad⟩ := W1p.exists_value_inner_gradient_ae_eq_clm_of_hasWeakFDerivOn
    (memLp_one_iff_integrable.2 h₁) (memLp_one_iff_integrable.2 h₂) hu ℓ
  refine (ae_restrict_iff'₀ hs).2 ?_
  filter_upwards [hv, hgrad, W1p.gradient_ae_eq_zero_on_level_set (by simp) v (ℓ c)] with x hx hd hz
  intro hxc
  have hzero := hz (hx.trans (congrArg ℓ hxc))
  simpa only [hzero, inner_zero_left, Pi.zero_apply] using (hd d).symm

private theorem HasWeakFDerivOn.ae_eq_zero_on_level_set_inner (hu : HasWeakFDerivOn μ Ω u Du)
    (c : F) : ∀ᵐ x ∂μ.restrict Ω, u x = c → Du x = 0 := by
  obtain ⟨V, hVc, hVΩ, -, hV, -⟩ := Ω.exists_monotone_isCompact_closure_iUnion_eq
  rw [← hV, ae_restrict_iUnion_iff]
  intro n
  have hsub : V n ≤ Ω := subset_closure.trans (hVΩ n)
  have h₁ := (hu.locallyIntegrableOn.integrableOn_compact_subset (hVΩ n) (hVc n)).mono_set
    subset_closure
  have h₂ := (hu.locallyIntegrableOn_deriv.integrableOn_compact_subset (hVΩ n) (hVc n)).mono_set
    subset_closure
  let b := Module.finBasis ℝ E
  filter_upwards [ae_all_iff.2 fun i ↦
    (hu.mono hsub).ae_apply_eq_zero_on_level_set_of_integrableOn h₁ h₂ c (b i)] with x hx hxc
  exact ContinuousLinearMap.coe_injective (b.ext fun i ↦ by simp [hx i hxc])

end Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u v : E → F} {Du Dv : E → E →L[ℝ] F}

/-- A weak Fréchet derivative vanishes almost everywhere on each level set. -/
theorem HasWeakFDerivOn.ae_eq_zero_on_level_set (hu : HasWeakFDerivOn μ Ω u Du) (c : F) :
    ∀ᵐ x ∂μ.restrict Ω, u x = c → Du x = 0 := by
  let e := toEuclidean (E := E)
  let V := Ω.comap e.symm.toHomeomorph.toContinuousMap
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have h := (hu.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ.map e) e.symm
    (U := V) (mapsTo_preimage e.symm (Ω : Set E))).ae_eq_zero_on_level_set_inner c
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [Measure.restrict_map e.continuous.measurable V.isOpen.measurableSet, he.ae_map_iff] at h
  have hpre : e ⁻¹' (V : Set _) = Ω := by ext x; simp [V]
  rw [hpre] at h
  filter_upwards [h] with x hx hxc
  have hzero := hx (by simpa using hxc)
  ext d
  simpa using DFunLike.congr_fun hzero (e d)

/-- For any countable set of values, a weak Fréchet derivative vanishes almost everywhere
on its preimage. The exceptional null set may depend on the chosen set. -/
theorem HasWeakFDerivOn.ae_eq_zero_on_preimage (hu : HasWeakFDerivOn μ Ω u Du)
    {C : Set F} (hC : C.Countable) : ∀ᵐ x ∂μ.restrict Ω, u x ∈ C → Du x = 0 := by
  filter_upwards [(ae_ball_iff hC).2 fun c _ ↦ hu.ae_eq_zero_on_level_set c] with x hx hxc
  exact hx _ hxc rfl

/-- Weak Fréchet derivatives agree almost everywhere where the original functions agree. -/
theorem HasWeakFDerivOn.ae_eq_on_eq (hu : HasWeakFDerivOn μ Ω u Du)
    (hv : HasWeakFDerivOn μ Ω v Dv) : ∀ᵐ x ∂μ.restrict Ω, u x = v x → Du x = Dv x := by
  filter_upwards [(hu.sub hv).ae_eq_zero_on_level_set 0] with x hx heq
  exact sub_eq_zero.mp (hx (sub_eq_zero.mpr heq))

end TauCeti
