/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
import TauCeti.MeasureTheory.Integral.LocalHomeomorph
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Fibre sums and the measure of a pulled-back top form

Let `f : M → N` be a differentiable local homeomorphism between manifolds modelled on spaces of the
same dimension `k`, such as a local diffeomorphism, and let `ψ` be a top form on `N`. Then the
measure `|f^* ψ|` (`TauCeti.RoughForm.measure`) integrates functions through their sums over the
fibres of `f`:

`∫⁻ x, g x ∂|f^* ψ| = ∫⁻ y, ∑' x : f ⁻¹' {y}, g x ∂|ψ|`

for every measurable `g : M → [0, ∞]` (`IsLocalHomeomorph.lintegral_measure_mpullback`). For
injective `f` this is the change of variables `MeasurableEmbedding.measure_mpullback`, which gives
it on each sheet of `f`; the sheets are assembled by
`IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber`. No orientation is involved, and `g` need not
have compact support, in contrast with the formula for oriented integrals
`IsLocalDiffeomorph.integralTopForm_fun_smul_mpullback`.

## Main results

* `IsLocalHomeomorph.lintegral_measure_mpullback`: integration against `|f^* ψ|` by fibre sums.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (densities and their integrals).
-/

public section

open Module MeasureTheory Set TauCeti
open scoped ENNReal Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] {k : ℕ} [Fact (finrank ℝ E = k)]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [Fact (finrank ℝ E' = k)] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] [MeasurableSpace N] [BorelSpace N]
  [LindelofSpace M] [LindelofSpace N] {f : M → N}

/-- **Integration against a pulled-back top form by fibre sums.** Let `f : M → N` be a
differentiable local homeomorphism between Lindelöf manifolds modelled on spaces of the same
dimension, and `ψ` a top form on `N`. The integral of a measurable function `g : M → [0, ∞]`
against the measure of `f^* ψ` is the integral against the measure of `ψ` of the sums of `g` over
the fibres of `f`. -/
theorem IsLocalHomeomorph.lintegral_measure_mpullback (hf : IsLocalHomeomorph f)
    (hfd : MDifferentiable I J f) (ψ : RoughForm J N ℝ k) {g : M → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(mpullback I J f ψ).measure = ∫⁻ y, ∑' x : f ⁻¹' {y}, g x ∂ψ.measure := by
  refine hf.lintegral_eq_lintegral_tsum_fiber (fun x ↦ ?_) hg
  obtain ⟨e, hxe, rfl⟩ := hf x
  -- On the sheet `U`, both measures of `s ⊆ U` are that of `s` for the pullback of `ψ` to `U`.
  let U : TopologicalSpace.Opens M := ⟨e.source, e.open_source⟩
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof H M
  refine ⟨U, U.isOpen.mem_nhds hxe, fun s hsU _ ↦ ?_⟩
  have hval : MeasurableEmbedding (Subtype.val : U → M) :=
    .subtypeVal U.isOpen.measurableSet
  have hvald : MDifferentiable I I (Subtype.val : U → M) :=
    (contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero
  have he : MeasurableEmbedding (e ∘ (Subtype.val : U → M)) :=
    e.isOpenEmbedding_restrict.measurableEmbedding
  have key : ((mpullback I J e ψ).measure).comap (Subtype.val : U → M) =
      ψ.measure.comap (e ∘ (Subtype.val : U → M)) := by
    rw [← hval.measure_mpullback hvald, ← he.measure_mpullback (hfd.comp hvald),
      mpullback_comp hvald hfd]
  have hsU' : Subtype.val '' (Subtype.val ⁻¹' s : Set U) = s :=
    image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hsU)
  have := congrArg (· (Subtype.val ⁻¹' s : Set U)) key
  simpa only [hval.comap_apply, he.comap_apply, image_comp, hsU'] using this
