/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Kahler.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.Quotient
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Translation

/-!
# The flat Kähler forms of a complex torus

Let `L` be a discrete subgroup of a finite-dimensional complex vector space `E`, for instance a
full lattice, so that `E / L` (Tau Ceti's orbit space `AddAction.orbitRel.Quotient L E`) is a
complex torus. Its complex manifold structure has the local inverses of the projection
`π : E → E / L` as charts (`Submodule.instLieAddGroupOrbitRelQuotient`).

A real symplectic form `σ` on `E`, regarded as a constant two-form, is invariant under the
translations by `L`, so it descends to a two-form `L.orbitRelQuotientSymplecticForm σ` on `E / L`,
the unique two-form whose pullback along `π` is `σ`
(`Submodule.eq_orbitRelQuotientSymplecticForm_iff`); in the quotient charts it is the constant
form `σ` (`Submodule.eval₂_orbitRelQuotientSymplecticForm_mk`). It is a symplectic form. It is a
**Kähler form exactly when `σ` is compatible with multiplication by `i`**
(`Submodule.isKahler_orbitRelQuotientSymplecticForm_iff`), that is, when `σ` is the imaginary part
`σ = Im h` of a positive definite Hermitian form `h` on `E`, `h(u, v) = σ(u, i v) + i σ(u, v)`
(`TauCeti.SymplecticForm.complexAssociatedForm`, `TauCeti.SymplecticForm.Compatible.hermitianCore`).
These are the **flat Kähler metrics** of the complex torus, given by the constant positive
Hermitian forms (Demailly, Chapter VI, (4.5)). For a complex inner product space `E` the form
`Im ⟪·, ·⟫_ℂ` is one of them
(`Submodule.isKahler_orbitRelQuotientSymplecticForm_imInnerSymplecticForm`), and since every
finite-dimensional complex vector space carries a positive definite Hermitian form
(`TauCeti.AlmostComplexStructure.exists_compatible`), **every complex torus is Kähler**
(`Submodule.exists_isKahler_orbitRelQuotient`).

None of these statements needs `L` to be a full lattice, or `E / L` to be compact: the cylinder
`ℂ / ℤ` carries flat Kähler forms in the same way.

## Main definitions

* `Submodule.orbitRelQuotientSymplecticForm L σ`: the descent of the constant form `σ` to `E / L`.

## Main results

* `Submodule.mpullback_mk_orbitRelQuotientSymplecticForm`,
  `Submodule.eq_orbitRelQuotientSymplecticForm_iff`: it is the unique two-form on `E / L` whose
  pullback to `E` is `σ`.
* `Submodule.eval₂_orbitRelQuotientSymplecticForm_mk`: in the quotient charts it is `σ`.
* `Submodule.isSymplectic_orbitRelQuotientSymplecticForm`: it is symplectic.
* `Submodule.isKahler_orbitRelQuotientSymplecticForm_iff`: it is Kähler for the complex structure
  of `E / L` exactly when `σ` is compatible with multiplication by `i`.
* `Submodule.isKahler_orbitRelQuotientSymplecticForm_imInnerSymplecticForm`: the form
  `Im ⟪·, ·⟫_ℂ` of a complex inner product space descends to a Kähler form.
* `Submodule.exists_isKahler_orbitRelQuotient`: every complex torus is a Kähler manifold.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (4.5) (complex tori
  and their flat Kähler metrics).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1 (examples of Kähler manifolds).
-/

public section

noncomputable section

open Function TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace Submodule

section Real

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

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- **The flat Kähler forms of a complex torus.** The form induced on `E / L` by a symplectic form
`σ` on `E` is Kähler for the complex structure of `E / L` exactly when `σ` is compatible with
multiplication by `i`: invariant under it and positive on complex lines, that is, the imaginary
part of a positive definite Hermitian form on `E`. -/
theorem isKahler_orbitRelQuotientSymplecticForm_iff (σ : SymplecticForm E) :
    (L.orbitRelQuotientSymplecticForm σ).IsKahler
        (ofComplexManifold E (AddAction.orbitRel.Quotient L E)) ↔
      σ.Compatible (AlmostComplexStructure.ofComplexModule E) := by
  rw [← isLocalDiffeomorph_addQuotientMk.isKahler_mpullback_ofComplexManifold_iff
      _root_.Quotient.mk_surjective
      ((isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, E)) (n := ⊤)).contMDiff.mdifferentiable
        (by simp)),
    mpullback_mk_orbitRelQuotientSymplecticForm, ofComplexManifold_self_eq_constSmooth,
    SymplecticForm.isKahler_constSmooth_iff]

/-- **Every complex torus is Kähler**: the quotient of a finite-dimensional complex vector space by
a discrete subgroup carries a Kähler form, induced by a constant positive definite Hermitian
form. -/
theorem exists_isKahler_orbitRelQuotient :
    ∃ κ : SmoothTwoForm 𝓘(ℝ, E) (AddAction.orbitRel.Quotient L E),
      κ.IsKahler (ofComplexManifold E (AddAction.orbitRel.Quotient L E)) :=
  have ⟨σ, hσ⟩ := (AlmostComplexStructure.ofComplexModule E).exists_compatible
  ⟨L.orbitRelQuotientSymplecticForm σ, (L.isKahler_orbitRelQuotientSymplecticForm_iff σ).2 hσ⟩

end Complex

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- On a complex inner product space, the form `Im ⟪·, ·⟫_ℂ` descends to a Kähler form on
`E / L`. Its metric `ω(·, i ·)` is the real inner product `Re ⟪·, ·⟫_ℂ` in the quotient charts
(`TauCeti.imInnerSymplecticForm_associatedBilinForm_apply`). -/
theorem isKahler_orbitRelQuotientSymplecticForm_imInnerSymplecticForm :
    (L.orbitRelQuotientSymplecticForm (imInnerSymplecticForm E)).IsKahler
      (ofComplexManifold E (AddAction.orbitRel.Quotient L E)) :=
  (L.isKahler_orbitRelQuotientSymplecticForm_iff _).2 imInnerSymplecticForm_compatible

end InnerProductSpace

end Submodule
