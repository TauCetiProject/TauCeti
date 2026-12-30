/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise

/-!
# Examples: fibre translation by `dθ` on the cotangent bundle of a circle

On a circle `ℝ / pℤ`, such as `ℝ / 2πℤ`, every covector at `θ` is a multiple `a dθ` of the time
form `dθ` (`AddCircle.timeForm`), so the cotangent bundle is the cylinder of pairs `(θ, a)`, the
pair standing for the covector `a dθ` at `θ`. This file computes the fibre translation `τ` by `dθ`
on this cylinder and shows that it is a symplectomorphism of `T*(ℝ / pℤ)` which is not a cotangent
lift. Unqualified names below are in
`TauCeti.Examples.CotangentCircleTranslation`.

* **The translation is `(θ, a) ↦ (θ, a + 1)`.** It adds `dθ` to every covector, so it sends the
  covector `a dθ` at `θ` to `(a + 1) dθ` at `θ`
  (`vectorBundleTranslateDiffeomorph_timeForm_mk`).
* **It is a symplectomorphism.** It preserves the canonical symplectic form `ω = -dλ`, since `dθ`
  is closed (`mpullback_vectorBundleTranslateDiffeomorph_timeForm_symplecticForm`).
* **It is not a cotangent lift.** It does not preserve the Liouville form `λ`, since `dθ` is not
  zero (`mpullback_vectorBundleTranslateDiffeomorph_timeForm_liouvilleForm_ne`). Cotangent lifts
  of diffeomorphisms preserve `λ` (`Diffeomorph.mpullback_cotangent_liouvilleForm`), so the
  translation is the cotangent lift of no diffeomorphism of the circle
  (`cotangent_ne_vectorBundleTranslateDiffeomorph_timeForm`). By
  `TauCeti.CotangentBundle.cotangentMap_ne_vectorBundleTranslateDiffeomorph` it is not even the
  cotangent map of any map from the circle to itself.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2.
-/

public section

noncomputable section

open Bundle TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentCircleTranslation

variable (p : ℝ) [Fact (0 < p)]

/-- **Fibre translation by `dθ` is `(θ, a) ↦ (θ, a + 1)`.** On the circle `ℝ / pℤ`, translating
the fibres of the cotangent bundle by the time form `dθ` sends the covector `a dθ` at `θ`, where
`dθ` is the identity of `ℝ` in the chart, to the covector `(a + 1) dθ` at `θ`. -/
theorem vectorBundleTranslateDiffeomorph_timeForm_mk (θ : AddCircle p) (a : ℝ) :
    vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (AddCircle.timeForm p))
        (SmoothForm.degreeOneEquiv (AddCircle.timeForm p)).contMDiff
        (TotalSpace.mk' (ℝ →L[ℝ] ℝ) θ (a • ContinuousLinearMap.id ℝ ℝ)) =
      TotalSpace.mk' (ℝ →L[ℝ] ℝ) θ ((a + 1) • ContinuousLinearMap.id ℝ ℝ) := by
  simp only [vectorBundleTranslateDiffeomorph_apply, AddCircle.degreeOneEquiv_timeForm, add_smul,
    one_smul]
  -- The two sides differ only in the addition used: on the fibre `T_θ*` on the left, on `ℝ →L[ℝ] ℝ`
  -- on the right. The fibre is `ℝ →L[ℝ] ℝ` by definition of the tangent space of `ℝ / pℤ`.
  rfl

/-- **Fibre translation by `dθ` is symplectic.** On the circle `ℝ / pℤ`, translating the fibres of
the cotangent bundle by the closed form `dθ` preserves the canonical symplectic form. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_timeForm_symplecticForm :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (AddCircle.timeForm p))
          (SmoothForm.degreeOneEquiv (AddCircle.timeForm p)).contMDiff).contMDiff
        (symplecticForm 𝓘(ℝ) (AddCircle p)) =
      symplecticForm 𝓘(ℝ) (AddCircle p) :=
  (mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff _).2
    (AddCircle.isClosed_timeForm p)

/-- **Fibre translation by `dθ` does not preserve `λ`.** On the circle `ℝ / pℤ`, translating the
fibres of the cotangent bundle by the nonzero form `dθ` does not preserve the Liouville form. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_timeForm_liouvilleForm_ne :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (AddCircle.timeForm p))
          (SmoothForm.degreeOneEquiv (AddCircle.timeForm p)).contMDiff).contMDiff
        (liouvilleForm 𝓘(ℝ) (AddCircle p)) ≠
      liouvilleForm 𝓘(ℝ) (AddCircle p) :=
  (mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm_eq_self_iff _).not.2
    (AddCircle.timeForm_ne_zero p)

/-- **Fibre translation by `dθ` is not a cotangent lift.** On the circle `ℝ / pℤ`, translating the
fibres of the cotangent bundle by `dθ` is not the cotangent lift of any diffeomorphism of the
circle. -/
theorem cotangent_ne_vectorBundleTranslateDiffeomorph_timeForm
    (h : AddCircle p ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle p) :
    h.cotangent ≠
      vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (AddCircle.timeForm p))
        (SmoothForm.degreeOneEquiv (AddCircle.timeForm p)).contMDiff :=
  h.cotangent_ne_vectorBundleTranslateDiffeomorph (AddCircle.timeForm_ne_zero p)

end TauCeti.Examples.CotangentCircleTranslation
