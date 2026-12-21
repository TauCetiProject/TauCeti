/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Dense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LpSection.StrongContinuity

/-!
# Integrals of continuous families of `L²` sections

Let `E → B` be a smooth bundle with Hermitian fibres and continuous fibre norm over a compact
manifold, `μ` a finite measure on `B`, and `(g, x) ↦ f g x` a family of sections indexed by a
compact space `G` with a finite measure `ν`, jointly continuous as a map into the total space. The
classes `u g` of the sections `f g` in `L²(E, μ)` depend continuously on `g`
(`TauCeti.LpSection.continuous_of_ae_eq`), so they are Bochner integrable. Their Bochner integral
`∫ u g dν` in `L²(E, μ)` is the class of the pointwise average of the `f g`
(`TauCeti.LpSection.eq_integral_of_forall_apply_eq_integral`). The fibres carry no measure-theoretic
structure, so the pointwise average is given weakly: a section `q` with
`φ (q x) = ∫ φ (f g x) dν(g)` for every continuous linear functional `φ` on `E x`. This is the form
in which Haar averages of operators between bundles are known pointwise, and the theorem identifies
them with the averages of the operators on `L²(E, μ)`.

Both sides are tested against the classes of smooth sections `w`, which are dense in `L²(E, μ)`
(`ContMDiffSection.denseRange_toLp`). Taking `φ = ⟪w x, ·⟫` in the weak formula and integrating
over `x`, the claim becomes the exchange of the integrals over `B` and `G` of
`(x, g) ↦ ⟪w x, f g x⟫`, which is continuous on the compact space `B × G` (Fubini's theorem,
`MeasureTheory.integral_integral_swap`).

## Main results

* `TauCeti.LpSection.eq_integral_of_forall_apply_eq_integral`: the Bochner integral of these
  classes in `L²(E, μ)` is the class of the weak pointwise average.
-/

public section

noncomputable section

open Bundle MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Manifold ContDiff

namespace TauCeti.LpSection

section Integral

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold I ∞ B] [T2Space B] [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
  [BorelSpace B] {μ : Measure B} [IsFiniteMeasure μ] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ∞ F E I]
  [ContinuousFiberNorm F E] {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]

include I in
/-- **The `L²` integral of a continuous family of sections is the pointwise average.** Let
`(g, x) ↦ f g x` be a family of sections of a smooth bundle with Hermitian fibres over a compact
manifold, indexed by a compact space `G` with a finite measure `ν` and jointly continuous as a map
into the total space, and let `u g` be the class of `f g` in `L²(E, μ)`. If `q` is the weak
pointwise average of the `f g`, `φ (q x) = ∫ φ (f g x) dν(g)` for every continuous linear
functional `φ` on `E x`, then the class of `q` is the Bochner integral `∫ u g dν(g)`. -/
theorem eq_integral_of_forall_apply_eq_integral {f : G → ∀ x, E x}
    (hf : Continuous fun q : G × B ↦ TotalSpace.mk' F q.2 (f q.1 q.2))
    {u : G → LpSection ℂ F E 2 μ} (hu : ∀ g, ∀ᵐ x ∂μ, u g x = f g x)
    {v : LpSection ℂ F E 2 μ} {q : ∀ x, E x} (hv : ∀ᵐ x ∂μ, v x = q x)
    (hq : ∀ x (φ : E x →L[ℂ] ℂ), φ (q x) = ∫ g, φ (f g x) ∂ν) :
    v = ∫ g, u g ∂ν := by
  have hint : Integrable u ν := (continuous_of_ae_eq hf hu).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace u)
  refine (ContMDiffSection.denseRange_toLp (I := I) (F := F) (E := E) 2 μ
    ENNReal.ofNat_ne_top).eq_of_inner_right ℂ fun w ↦ ?_
  -- Inner products with the class of a smooth section `w` are integrals of fibre inner products.
  have hinner (z : LpSection ℂ F E 2 μ) (r : ∀ x, E x) (hz : ∀ᵐ x ∂μ, z x = r x) :
      ⟪ContMDiffSection.toLp 2 μ w, z⟫_ℂ = ∫ x, ⟪w x, r x⟫_ℂ ∂μ := by
    rw [inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContMDiffSection.coeFn_toLp 2 μ w, hz] with x h₁ h₂
    rw [h₁, h₂]
  have hq' (x : B) : ⟪w x, q x⟫_ℂ = ∫ g, ⟪w x, f g x⟫_ℂ ∂ν := by
    simpa using hq x (innerSL ℂ (w x))
  rw [hinner v q hv, ← integral_inner hint,
    integral_congr_ae (Eventually.of_forall fun g ↦ hinner (u g) (f g) (hu g))]
  simp_rw [hq']
  -- The integrand `(x, g) ↦ ⟪w x, f g x⟫` is continuous on the compact space `B × G`.
  refine integral_integral_swap (Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.of_compactSpace _))
  exact (w.contMDiff.continuous.comp continuous_fst).inner_bundle_of_continuousFiberNorm
    (hf.comp continuous_swap)

end Integral

end TauCeti.LpSection
