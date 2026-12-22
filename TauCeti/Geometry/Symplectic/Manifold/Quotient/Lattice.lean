/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Symplectic.Manifold.Quotient

/-!
# Constant symplectic forms on quotients by discrete subgroups

Let `L` be a discrete subgroup of a finite-dimensional real vector space `E`, for instance a full
lattice, so that `E / L` (Tau Ceti's orbit space `AddAction.orbitRel.Quotient L E`) is a manifold
whose charts are the local inverses of the projection `π : E → E / L`. A symplectic form `σ` on
`E`, regarded as a constant two-form, is preserved by every translation
(`TauCeti.SymplecticForm.mpullback_const_add_constSmooth`), so it descends to a two-form
`L.orbitRelQuotientSymplecticForm σ` on `E / L`. This is the unique two-form whose pullback along
`π` is `σ` (`Submodule.eq_orbitRelQuotientSymplecticForm_iff`); in the quotient charts it is the
constant form `σ` (`Submodule.eval₂_orbitRelQuotientSymplecticForm_mk`), and it is symplectic
(`Submodule.isSymplectic_orbitRelQuotientSymplecticForm`). For `E = ℝ²`, `L = ℤ²` and the area
form this is the standard symplectic torus.

## Main definitions

* `Submodule.orbitRelQuotientSymplecticForm L σ`: the descent of the constant form `σ` to `E / L`.

## Main results

* `Submodule.mpullback_mk_orbitRelQuotientSymplecticForm`,
  `Submodule.eq_orbitRelQuotientSymplecticForm_iff`: it is the unique two-form on `E / L` whose
  pullback to `E` is `σ`.
* `Submodule.eval₂_orbitRelQuotientSymplecticForm_mk`: in the quotient charts it is `σ`.
* `Submodule.isSymplectic_orbitRelQuotientSymplecticForm`: it is symplectic.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Homework 1 (symplectic tori).
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- The **two-form on `E / L` induced by a symplectic form `σ` on `E`**: the descent of the
constant form `σ`, which the translations by `L` preserve, to the orbit space. It is the unique
two-form pulling back to `σ` along the projection
(`Submodule.eq_orbitRelQuotientSymplecticForm_iff`). For a complex torus and `σ` compatible with
multiplication by `i` it is a flat Kähler form
(`Submodule.isKahler_orbitRelQuotientSymplecticForm_iff`). -/
def orbitRelQuotientSymplecticForm (σ : SymplecticForm E) :
    SmoothTwoForm 𝓘(ℝ, E) (AddAction.orbitRel.Quotient L E) :=
  -- Translations preserve every constant form.
  SmoothForm.addDescend σ.constSmooth fun l ↦ σ.mpullback_const_add_constSmooth (l : E)

variable (σ : SymplecticForm E)

/-- The form induced by `σ` pulls back to `σ` along the projection `E → E / L`. -/
@[simp]
theorem mpullback_mk_orbitRelQuotientSymplecticForm :
    SmoothForm.mpullback (_root_.Quotient.mk (AddAction.orbitRel L E))
        isLocalDiffeomorph_addQuotientMk.contMDiff (L.orbitRelQuotientSymplecticForm σ) =
      σ.constSmooth :=
  SmoothForm.mpullback_addQuotientMk_addDescend

variable {L σ} in
/-- The form induced by `σ` is the unique two-form on `E / L` whose pullback to `E` is `σ`. -/
theorem eq_orbitRelQuotientSymplecticForm_iff
    {κ : SmoothTwoForm 𝓘(ℝ, E) (AddAction.orbitRel.Quotient L E)} :
    κ = L.orbitRelQuotientSymplecticForm σ ↔
      SmoothForm.mpullback (_root_.Quotient.mk (AddAction.orbitRel L E))
          isLocalDiffeomorph_addQuotientMk.contMDiff κ = σ.constSmooth :=
  SmoothForm.eq_addDescend_iff

/-- **The induced form is constant in the quotient charts.** At the class of `x`, whose tangent
space is `E`, the form induced by `σ` is `σ` itself. -/
@[simp]
theorem eval₂_orbitRelQuotientSymplecticForm_mk (x u w : E) :
    (L.orbitRelQuotientSymplecticForm σ).eval₂ (_root_.Quotient.mk (AddAction.orbitRel L E) x) u w =
      σ u w := by
  have h := SmoothForm.eval₂_mpullback _ isLocalDiffeomorph_addQuotientMk.contMDiff
    (L.orbitRelQuotientSymplecticForm σ) x u w
  rw [mpullback_mk_orbitRelQuotientSymplecticForm, Submodule.mfderiv_orbitRelQuotient_mk] at h
  exact h.symm.trans (SymplecticForm.constSmooth_apply σ x u w)

/-- The form induced on `E / L` by a symplectic form on `E` is symplectic. -/
theorem isSymplectic_orbitRelQuotientSymplecticForm :
    (L.orbitRelQuotientSymplecticForm σ).IsSymplectic :=
  SmoothTwoForm.isSymplectic_addDescend_iff.2 (SymplecticForm.isSymplectic_constSmooth σ)

end Submodule
