/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Green
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Vertical
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Continuity
import TauCeti.Geometry.Manifold.Riemannian.FormMetric.Slice

/-!
# Harmonic projections of smooth families of forms

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, of dimension
`m = k + 2 + l`, so that `k + 1` is an intermediate degree. A smooth form `σ` on `ℝ × M` is read as
the time-dependent family of its slices `σ_t = ι_t^* σ`, with velocities the slices `∂_t σ_t` of
its time derivative (`TauCeti.SmoothForm.timeDeriv`).

The harmonic projections `H σ_t` (`TauCeti.harmonicProjection`) are constant in `t` exactly when
every velocity has zero harmonic projection. The form `H φ` is determined by the pairings
`∫_M ⟨φ, θ⟩ dvol` with the harmonic forms `θ`
(`TauCeti.harmonicProjection_eq_harmonicProjection_iff`), and differentiating under the integral
sign gives `d/dt ∫_M ⟨σ_t, θ⟩ dvol = ∫_M ⟨∂_t σ_t, θ⟩ dvol`
(`TauCeti.SmoothForm.hasDerivAt_integral_alternatingFormInner_mpullback_prodMk`). So the pairings
of `H σ_t` with harmonic forms are constant in `t` exactly when those of `H (∂_t σ_t)` vanish
(`TauCeti.harmonicProjection_mpullback_prodMk_timeDeriv_eq_zero_iff`).

For a family of closed forms, `H σ_t` is the harmonic representative of the de Rham class of
`σ_t`, and a closed form is exact exactly when its harmonic projection vanishes
(`TauCeti.harmonicProjection_eq_zero_iff_mem_exactForms`). The velocities of a family of closed
forms are closed (`TauCeti.SmoothForm.isClosed_mpullback_prodMk_timeDeriv`). Hence a smooth family
of closed forms has constant de Rham class if and only if every velocity `∂_t σ_t` is exact
(`TauCeti.mpullback_prodMk_timeDeriv_mem_exactForms_iff`). Then the primitive selector
`S = d* ∘ G` (`TauCeti.primitiveSelector`) gives a primitive of each velocity,
`d (S (∂_t σ_t)) = ∂_t σ_t`
(`TauCeti.mextDerivₗ_primitiveSelector_mpullback_prodMk_timeDeriv`). Cohomologous endpoints are not
enough: if a smooth path of closed forms joins two cohomologous forms but its de Rham class moves in
between, then some of its velocities are not exact.

Moser's argument for a path of cohomologous symplectic forms needs these primitives as one smooth
form on `ℝ × M`. The primitives `S η_t` of the slices of a smooth form `η` on `ℝ × M` form a jointly
smooth family (`TauCeti.contMDiff_primitiveSelectorSection_mpullback_prodMk`), so their vertical
form (`TauCeti.verticalForm`), which vanishes on `∂_t` and has slices `S η_t`, is a smooth form
`TauCeti.primitiveSelectorFamily η` on `ℝ × M`
(`TauCeti.mpullback_prodMk_primitiveSelectorFamily`). For a family `σ` of closed, pairwise
cohomologous forms, the slices of `TauCeti.primitiveSelectorFamily σ.timeDeriv` are primitives of
the velocities of `σ`
(`TauCeti.mextDerivₗ_mpullback_prodMk_primitiveSelectorFamily_timeDeriv`), which is the
time-dependent primitive of Moser's argument.

The statements are in the intermediate degrees `0 < k + 1 < m`, where the harmonic projection and
the primitive selector are defined.

## Main definitions

* `TauCeti.primitiveSelectorFamily`: the primitive selectors of the slices of a smooth form on
  `ℝ × M`, as a smooth form on `ℝ × M`.

## Main results

* `TauCeti.harmonicProjection_mpullback_prodMk_timeDeriv_eq_zero_iff`: the harmonic projections of
  the slices of a smooth family are constant exactly when the velocities have zero harmonic
  projection.
* `TauCeti.mpullback_prodMk_timeDeriv_mem_exactForms_iff`: a smooth family of closed forms has
  constant de Rham class exactly when all its velocities are exact.
* `TauCeti.mextDerivₗ_primitiveSelector_mpullback_prodMk_timeDeriv`: for a smooth family of
  cohomologous closed forms, the primitive selector of each velocity is a primitive of it.
* `TauCeti.mpullback_prodMk_primitiveSelectorFamily`: the slices of the primitive-selector family
  are the primitive selectors of the slices.
* `TauCeti.mextDerivₗ_mpullback_prodMk_primitiveSelectorFamily_timeDeriv`: for a smooth family `σ`
  of cohomologous closed forms, the slices of `primitiveSelectorFamily σ.timeDeriv` are primitives
  of the velocities of `σ`.

## References

* J. Moser, *On the volume elements on a manifold*, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017, Section 3.2
  (Moser's argument for a smooth family of cohomologous symplectic forms).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.8 (the Hodge decomposition and harmonic representatives).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceHarmonicFamily :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- **The harmonic projections of a family are constant exactly when its velocities have zero
harmonic projection.** For a smooth form `σ` on `ℝ × M`, the harmonic projections `H σ_t` of its
slices do not depend on `t` if and only if every velocity `∂_t σ_t` has zero harmonic
projection. -/
theorem harmonicProjection_mpullback_prodMk_timeDeriv_eq_zero_iff {l' : ℕ}
    (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + l' = m)
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1)) :
    (∀ t, harmonicProjection o hkl hkl'
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv) = 0) ↔
      ∀ s t, harmonicProjection o hkl hkl'
          (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ) =
        harmonicProjection o hkl hkl'
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) := by
  -- Pairing the slices with a harmonic form `θ` gives a function of `t` whose derivative is the
  -- pairing of the velocity with `θ`.
  have hF (θ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) (u : ℝ) :=
    SmoothForm.hasDerivAt_integral_alternatingFormInner_mpullback_prodMk
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) σ θ u
  simp_rw [harmonicProjection_eq_zero_iff, harmonicProjection_eq_harmonicProjection_iff]
  refine ⟨fun h s t θ hθ ↦ ?_, fun h t θ hθ ↦ ?_⟩
  · -- Zero derivative everywhere: the pairing is constant in time.
    exact is_const_of_deriv_eq_zero (fun u ↦ (hF θ u).differentiableAt)
      (fun u ↦ (hF θ u).deriv.trans (h u θ hθ)) s t
  · -- A constant pairing has zero derivative.
    exact (hF θ t).unique ((hasDerivAt_const t _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ h u t θ hθ))

variable (hkl : k + 1 + 1 + l = m)

include o hkl in
/-- **A family of closed forms has constant de Rham class exactly when its velocity is exact.** For
a smooth form `σ` on `ℝ × M` whose slices `σ_t` are all closed, every velocity `∂_t σ_t` is exact
if and only if `σ_s - σ_t` is exact for all times `s` and `t`. -/
theorem mpullback_prodMk_timeDeriv_mem_exactForms_iff
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1))
    (hσ : ∀ u,
      (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ).IsClosed) :
    (∀ t, SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv ∈
        exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) ↔
      ∀ s t, SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ -
          SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ ∈
        exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  have hkl' : k + 1 + (l + 1) = m := by omega
  -- Both sides are about closed forms, whose exactness is the vanishing of the harmonic projection.
  refine (forall_congr' fun t ↦ (harmonicProjection_eq_zero_iff_mem_exactForms o hkl hkl'
    (SmoothForm.isClosed_mpullback_prodMk_timeDeriv σ hσ t).mem_closedForms).symm).trans <|
      (harmonicProjection_mpullback_prodMk_timeDeriv_eq_zero_iff o hkl hkl' σ).trans <|
        forall₂_congr fun s t ↦ ?_
  rw [← sub_eq_zero, ← map_sub]
  exact harmonicProjection_eq_zero_iff_mem_exactForms o hkl hkl'
    (sub_mem (hσ s).mem_closedForms (hσ t).mem_closedForms)

/-- **The primitive selector gives primitives of the velocity of a cohomologous family.** For a
smooth form `σ` on `ℝ × M` whose slices `σ_t` are closed and pairwise cohomologous, the primitive
selector `S = d* ∘ G` of each velocity `∂_t σ_t` is a primitive of it: `d (S (∂_t σ_t)) = ∂_t σ_t`.
-/
theorem mextDerivₗ_primitiveSelector_mpullback_prodMk_timeDeriv (hkl' : k + 1 + (l + 1) = m)
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1))
    (hσ : ∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ).IsClosed)
    (hσ' : ∀ s t, SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ -
        SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ ∈
      exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) (t : ℝ) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelector o hkl hkl'
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv)) =
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv :=
  mextDerivₗ_primitiveSelector_of_mem_exactForms o hkl hkl'
    ((mpullback_prodMk_timeDeriv_mem_exactForms_iff o hkl σ hσ).2 hσ' t)

/-! ### The primitive selectors of a family as a form on `ℝ × M` -/

section Family

variable [NeZero n] (hkl' : k + 1 + (l + 1) = m)

/-- **The primitive selectors of a smooth family, as a form on `ℝ × M`.** For a smooth
`(k + 1)`-form `η` on `ℝ × M`, representing the family of its slices `η_t`, the smooth `k`-form on
`ℝ × M` which vanishes on `∂_t` and whose slice at `t` is the primitive selector `S η_t`
(`TauCeti.mpullback_prodMk_primitiveSelectorFamily`): the vertical form of the family `S η_t`,
which is smooth because this family is jointly smooth
(`TauCeti.contMDiff_primitiveSelectorSection_mpullback_prodMk`). -/
def primitiveSelectorFamily
    (η : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1)) :
    SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ k :=
  ⟨verticalForm 𝓘(ℝ, ℝ) fun t ↦ primitiveSelectorSection o hkl hkl'
      (SmoothBundleForm.toContMDiffSection
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) η)),
    IsSmoothForm.mem_smoothBundleForms <| isSmoothForm_verticalForm_of_contMDiff <|
      contMDiff_primitiveSelectorSection_mpullback_prodMk o hkl hkl' η⟩

/-- The primitive-selector family is the vertical form of the primitive selectors of the slices,
read on sections. -/
theorem coe_primitiveSelectorFamily
    (η : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1)) :
    (primitiveSelectorFamily o hkl hkl' η).val = verticalForm 𝓘(ℝ, ℝ) fun t ↦
      primitiveSelectorSection o hkl hkl' (SmoothBundleForm.toContMDiffSection
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) η)) :=
  (rfl)

/-- **The slices of the primitive-selector family** are the primitive selectors of the slices: the
slice at `t` of `TauCeti.primitiveSelectorFamily η` is `S η_t`. -/
@[simp]
theorem mpullback_prodMk_primitiveSelectorFamily
    (η : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1)) (t : ℝ) :
    SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (primitiveSelectorFamily o hkl hkl' η) =
      primitiveSelector o hkl hkl'
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) η) :=
  Subtype.ext <| by
    rw [SmoothForm.coe_mpullback, coe_primitiveSelectorFamily, mpullback_prodMk_verticalForm,
      ← SmoothBundleForm.coe_ofContMDiffSection, ofContMDiffSection_primitiveSelectorSection,
      SmoothBundleForm.ofContMDiffSection_toContMDiffSection]

/-- **The primitive-selector family of the velocity is a family of primitives.** For a smooth form
`σ` on `ℝ × M` whose slices `σ_t` are closed and pairwise cohomologous, the slices of the
primitive-selector family of the time derivative `∂_t σ` are primitives of the velocities:
`d (S (∂_t σ_t)) = ∂_t σ_t`. -/
theorem mextDerivₗ_mpullback_prodMk_primitiveSelectorFamily_timeDeriv
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1))
    (hσ : ∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ).IsClosed)
    (hσ' : ∀ s t, SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ -
        SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ ∈
      exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) (t : ℝ) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (SmoothForm.mpullback (Prod.mk t)
        (contMDiff_const.prodMk contMDiff_id) (primitiveSelectorFamily o hkl hkl' σ.timeDeriv)) =
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv := by
  rw [mpullback_prodMk_primitiveSelectorFamily]
  exact mextDerivₗ_primitiveSelector_mpullback_prodMk_timeDeriv o hkl hkl' σ hσ hσ' t

end Family

end TauCeti
