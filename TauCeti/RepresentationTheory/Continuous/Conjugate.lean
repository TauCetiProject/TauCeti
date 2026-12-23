/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Basic
public import TauCeti.RepresentationTheory.Continuous.LinHom

/-!
# The conjugate of a continuous representation

Complex conjugation of the matrix entries of a representation gives another representation, the
**conjugate** (equivalently, for a unitary representation, the contragredient). It is what the span
of the matrix coefficients needs in order to be closed under the involution of `C(G, 𝕜)`:
conjugating a matrix coefficient of `π` produces a matrix coefficient of the conjugate of `π`, not
of `π` itself.

There is no canonical conjugation on an abstract inner product space, so the construction takes an
orthonormal basis `e` as data and conjugates each action operator by the coordinatewise conjugation
`OrthonormalBasis.conjugation` of that basis, using `OrthonormalBasis.conjCLM`. Different bases
give conjugates that are isomorphic representations, so the choice is immaterial for the uses
downstream, which only need one conjugate to exist.

## Main definitions

* `OrthonormalBasis.conjugate`: the conjugate representation.
* `ContRepresentation.IsUnitary.conjugateEquivDual`: for a finite orthonormal basis, the
  conjugate of a unitary representation is equivalent to its continuous dual.

## Main statements

* `OrthonormalBasis.continuous_conjugate` and
  `OrthonormalBasis.isUnitary_conjugate`: the conjugate of a continuous representation is
  continuous, and of a unitary one is unitary.
* `OrthonormalBasis.conjugate_conjugate`: conjugating twice returns the original
  representation.
* `OrthonormalBasis.star_matrixCoeff_eq_matrixCoeff_conjugate`: the conjugate of a matrix
  coefficient of `π` is a matrix coefficient of the conjugate of `π`.

The mathematical development follows Daniel Bump, *Lie Groups*, second edition, Chapter 2.
-/

public section

open ContRepresentation

open scoped InnerProductSpace

namespace OrthonormalBasis

variable {𝕜 ι G V : Type*} [RCLike 𝕜] [Fintype ι] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (e : OrthonormalBasis ι 𝕜 V)

/-- **The conjugate of a continuous representation** with respect to an orthonormal basis: the
action operators are conjugated entrywise in that basis. -/
noncomputable def conjugate (π : ContRepresentation 𝕜 G V) : ContRepresentation 𝕜 G V :=
  .ofMonoidHom
    { toFun g := e.conjCLM (π g)
      map_one' := by simp
      map_mul' g h := by rw [map_mul, conjCLM_mul] }

variable (π : ContRepresentation 𝕜 G V)

omit [TopologicalSpace G] in
/-- The action operators of the conjugate representation. -/
@[simp]
theorem conjugate_apply (g : G) : conjugate e π g = e.conjCLM (π g) :=
  (rfl)

omit [TopologicalSpace G] in
/-- **Conjugating twice returns the original representation**, because conjugation of operators is
an involution. -/
@[simp]
theorem conjugate_conjugate : conjugate e (conjugate e π) = π :=
  DFunLike.ext _ _ fun g ↦ by simp

/-- The conjugate of a continuous representation has a continuous operator-valued action. -/
theorem continuous_conjugate (hπ : Continuous π) : Continuous (conjugate e π) :=
  e.conjCLM.continuous.comp hπ

omit [TopologicalSpace G] in
/-- The conjugate of a unitary representation is unitary. -/
theorem isUnitary_conjugate {π : ContRepresentation 𝕜 G V} (hπ : IsUnitary π) :
    IsUnitary (OrthonormalBasis.conjugate e π) :=
  (isUnitary_iff_norm_map _).mpr fun g x ↦ by simp [hπ.norm_map]

/-- **The conjugate of a matrix coefficient is a matrix coefficient of the conjugate
representation**, at the conjugated vectors. This is the identity that makes the span of all matrix
coefficients stable under the involution of `C(G, 𝕜)`. -/
theorem star_matrixCoeff_eq_matrixCoeff_conjugate (hπ : Continuous π) (v w : V) :
    star (matrixCoeff π hπ v w) =
      matrixCoeff (conjugate e π) (continuous_conjugate e π hπ)
        (e.conjugation v) (e.conjugation w) := by
  ext g
  simp [inner_conjugation_conjugation, RCLike.star_def]

end OrthonormalBasis

namespace ContRepresentation

section ConjugateDual

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V]

namespace IsUnitary

variable {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary)
  {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 V)

/-- An invariant Hermitian form identifies the conjugate representation with the
contragredient.  The source is the conjugate representation: the basis conjugation and Riesz map
are both star-semilinear, and their composite is linear. -/
noncomputable def conjugateEquivDual :
    (e.conjugate π).Equiv π.dual := by
  letI : FiniteDimensional 𝕜 V := Module.Finite.of_basis e.toBasis
  letI : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  exact .mk e.conjugateToDualLinearEquiv.toContinuousLinearEquiv fun g => by
    ext v w
    simp only [ContinuousLinearMap.comp_apply]
    -- Expose equivariance of the underlying linear equivalence at a test vector before
    -- rewriting the conjugate and contragredient representation actions.
    change e.conjugateToDualLinearEquiv ((e.conjugate π) g v) w =
      π.dual g (e.conjugateToDualLinearEquiv v) w
    rw [OrthonormalBasis.conjugateToDualLinearEquiv_apply_apply,
      OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply,
      e.conjugation_conjugation, dual_apply_apply,
      OrthonormalBasis.conjugateToDualLinearEquiv_apply_apply]
    exact hπ.inner_map_left g (e.conjugation v) w

/-- Evaluation of the equivariant conjugate-to-contragredient equivalence. -/
@[simp]
theorem conjugateEquivDual_apply_apply (v w : V) :
    conjugateEquivDual (π := π) hπ e v w = ⟪e.conjugation v, w⟫_𝕜 :=
  OrthonormalBasis.conjugateToDualLinearEquiv_apply_apply e v w

end IsUnitary

end ConjugateDual

end ContRepresentation
