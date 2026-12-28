/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Parametrization
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Measures in the coordinates of a local parametrization

Let `ψ` be a local parametrization of `A ∩ O` by `T` with retraction `ρ`
(`TauCeti.IsLocalParametrization`), and let `μ` be a measure on the ambient space. The retraction is
almost everywhere measurable for `μ.restrict O`
(`TauCeti.IsLocalParametrization.aemeasurable_retraction`), and the image of `μ.restrict O` under it
is carried by `T` (`TauCeti.IsLocalParametrization.ae_map_retraction_mem`). If `μ` is carried by `A`
over `O`, then `ψ` inverts the retraction almost everywhere on `O`
(`TauCeti.IsLocalParametrization.ae_apply_retraction`), so `μ.restrict O` can be recovered from its
image in the coordinates.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace TauCeti.IsLocalParametrization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace E]
  [OpensMeasurableSpace E] {r : ℕ∞ω} {ψ : F → E} {ρ : E → F} {T : Set F} {O A : Set E}

/-- The retraction of a local parametrization is almost everywhere measurable on its domain, for
every measure on the ambient space. -/
theorem aemeasurable_retraction [MeasurableSpace F] [BorelSpace F]
    (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (μ : Measure E) : AEMeasurable ρ (μ.restrict O) :=
  h.contDiffOn_retraction.continuousOn.aemeasurable h.isOpen_target.measurableSet

/-- The image of a measure on `O` under the retraction of a local parametrization is carried by the
parameter domain. -/
theorem ae_map_retraction_mem [MeasurableSpace F] [BorelSpace F]
    (h : IsLocalParametrization 𝕜 r ψ ρ T O A) (μ : Measure E) :
    ∀ᵐ t ∂(μ.restrict O).map ρ, t ∈ T :=
  (ae_map_iff (h.aemeasurable_retraction μ) h.isOpen_source.measurableSet).2
    (ae_restrict_of_forall_mem h.isOpen_target.measurableSet h.mapsTo_retraction)

/-- If a measure is carried by `A` over `O`, then a local parametrization of `A ∩ O` inverts its
retraction almost everywhere on `O`. -/
theorem ae_apply_retraction (h : IsLocalParametrization 𝕜 r ψ ρ T O A) {μ : Measure E}
    (hA : ∀ᵐ x ∂μ, x ∈ O → x ∈ A) : ∀ᵐ x ∂μ.restrict O, ψ (ρ x) = x :=
  (ae_restrict_iff' h.isOpen_target.measurableSet).2
    (hA.mono fun _ hx hxO ↦ h.apply_retraction ⟨hx hxO, hxO⟩)

end TauCeti.IsLocalParametrization
