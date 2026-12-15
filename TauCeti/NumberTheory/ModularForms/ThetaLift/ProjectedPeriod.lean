/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.PoincareMap
public import TauCeti.RepresentationTheory.Intertwining.ProjectedPairing

/-!
# Periods of normalized projected Poincaré maps

Pair a normalized translate of a Poincaré map against a test form in the good subspace.
The orthogonal projector disappears from the pairing and the translation is replaced by
an inverse translation of the test form. Thus the projected map itself can be constructed
from a period on the good subspace, without first taking Riesz representatives in the
ambient space. The projection hypothesis applies to central idempotents of the group
algebra by `Representation.isSymmetricProjection_asAlgebraHom_of_mem_centralIdempotents`.

The Poincaré period and normalization are those of `New.Data.poincareAt` and
`New.Data.normalizedPoincare` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate

namespace Representation.IntertwiningMap

variable {G V S Y : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [AddCommMonoid S] [Module ℂ S] [MeasurableSpace Y]
  {μ : Measure Y} {ρ : Representation ℂ G V}

/-- A normalized projected Poincaré map is the Riesz representative on the image
subrepresentation of the scaled period with inverse-translated evaluation. The evaluation
map need only be linear; in particular this works for restriction to a period orbit. -/
theorem normalizedProjectedTranslate_poincareMapOfPeriod (p : ρ.IntertwiningMap ρ)
    (hp : p.toLinearMap.IsSymmetricProjection) (g : G)
    (hg : ∀ v w, ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (e : V →ₗ[ℂ] (Y → ℂ)) (W : S →ₗ[ℂ] (Y → ℂ))
    (h : ∀ s v, Integrable (fun y ↦ W s y * conj (e v y)) μ) (c : ℂ) :
    p.normalizedProjectedTranslate (poincareMapOfPeriod e W h) c g =
      poincareMapOfPeriod (μ := μ) (e ∘ₗ ρ g⁻¹ ∘ₗ p.range.toSubmodule.subtype) (c • W)
        (fun s v ↦ by
          simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
            Pi.smul_apply, smul_eq_mul, mul_assoc] using (h s (ρ g⁻¹ (v : V))).const_mul c) := by
  apply (eq_poincareMapOfPeriod_iff ..).mpr
  intro s v
  rw [p.inner_normalizedProjectedTranslate hp g hg, inner_poincareMapOfPeriod]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

end Representation.IntertwiningMap
