/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Coordinates
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.MeasureTheory.Integral.ComapSubtype
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Coordinate pairings of forms on open subsets of a Euclidean space

Let `b` be an orthonormal basis of a finite-dimensional real inner product space `V` and `U` an
open subset of `V`. In the coordinates `OrthonormalBasis.alternatingFormCoeffs` of `b`, a smooth
`k`-form `β` on `V` pairs with a family `Θ : V → Finset ι → ℝ` of coordinate vectors to the
function `x ↦ ∑ s, Θ x s * b.alternatingFormCoeffs k (β x) s`. This file compares the integral of
this pairing over `V` with the integral over `U` of the pairing of the restriction of `β` to `U`.

## Main results

* `OrthonormalBasis.integral_comap_sum_mul_alternatingFormCoeffs_mpullback_subtypeVal`: for `β`
  supported in `U`, the pairing integrates to the same value over `U` and over `V`.
* `OrthonormalBasis.integrable_comap_sum_mul_alternatingFormCoeffs_mpullback_subtypeVal`: for a
  compactly supported `β` and a continuous `Θ`, the pairing on `U` is integrable.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold

namespace OrthonormalBasis

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
  {k : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The pairing of a form with a coordinate family on an open subset.** For a smooth form `β`
on `V` supported in an open subset `U`, the integral over `U` of the pairing of the restriction of
`β` to `U` with a family `Θ`, in the coordinates of an orthonormal basis `b`, is the integral over
`V` of the pairing of `β` with `Θ`. -/
theorem integral_comap_sum_mul_alternatingFormCoeffs_mpullback_subtypeVal
    (b : OrthonormalBasis ι ℝ V) {U : Opens V} (Θ : V → Finset ι → ℝ)
    {β : SmoothForm 𝓘(ℝ, V) V ℝ k} (hβU : _root_.tsupport (α := V [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ U) :
    ∫ y : U, ∑ s, Θ y s * b.alternatingFormCoeffs k
        ((SmoothForm.mpullback Subtype.val contMDiff_subtypeVal β).val y) s
        ∂(μ.comap Subtype.val) =
      ∫ x, ∑ s, Θ x s * b.alternatingFormCoeffs k (β.val x) s ∂μ := by
  simp only [SmoothForm.coe_mpullback_subtype_val_apply]
  -- The pairing vanishes outside `U`, where `β` does.
  refine (integral_eq_subtype_comap_of_ae_eq_zero (μ := μ)
    (f := fun x ↦ ∑ s, Θ x s * b.alternatingFormCoeffs k (β.val x) s) U.isOpen.measurableSet
    (ae_restrict_of_forall_mem U.isOpen.measurableSet.compl fun x hx ↦ ?_)).symm
  have h0 : b.alternatingFormCoeffs k (β.val x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hβU h)]
    exact LinearMap.map_zero _
  simp [h0]

/-- For a compactly supported smooth form `β` on `V` and a continuous family `Θ`, the pairing on an
open subset `U` of the restriction of `β` to `U` with `Θ`, in the coordinates of an orthonormal
basis `b`, is integrable. -/
theorem integrable_comap_sum_mul_alternatingFormCoeffs_mpullback_subtypeVal
    [IsFiniteMeasureOnCompacts μ] (b : OrthonormalBasis ι ℝ V) {U : Opens V}
    {Θ : V → Finset ι → ℝ} (hΘ : Continuous Θ) {β : SmoothForm 𝓘(ℝ, V) V ℝ k}
    (hβ : β ∈ compactlySupportedForms 𝓘(ℝ, V) V k) :
    Integrable (fun y : U ↦ ∑ s, Θ y s * b.alternatingFormCoeffs k
      ((SmoothForm.mpullback Subtype.val contMDiff_subtypeVal β).val y) s)
      (μ.comap Subtype.val) := by
  simp only [SmoothForm.coe_mpullback_subtype_val_apply]
  set g : V → ℝ := fun x ↦ ∑ s, Θ x s * b.alternatingFormCoeffs k (β.val x) s
  -- The pairing `g` on `V` is continuous and vanishes wherever `β` does.
  have hg : Continuous g := continuous_finsetSum _ fun s _ ↦
    ((continuous_apply s).comp hΘ).mul ((continuous_apply s).comp
      ((LinearMap.toContinuousLinearMap (b.alternatingFormCoeffs k)).continuous.comp
        (isSmoothForm_modelSpace_iff.1 β.isSmoothForm).continuous))
  have hg0 (x : V) (hx : β.val x = 0) : g x = 0 := by
    have h0 : b.alternatingFormCoeffs k (β.val x) = 0 := by rw [hx]; exact LinearMap.map_zero _
    simp [g, h0]
  have hgc : HasCompactSupport g :=
    ((mem_compactlySupportedForms 𝓘(ℝ, V)).1 hβ).of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx h ↦ hx (hg0 x h))
  exact (integrableOn_iff_comap_subtypeVal U.isOpen.measurableSet).1
    (hg.integrable_of_hasCompactSupport (μ := μ) hgc).integrableOn

end OrthonormalBasis
