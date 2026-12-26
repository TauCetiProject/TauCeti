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

Coordinate conjugation of the matrix entries over an `RCLike` field gives another representation,
the **conjugate**. For a unitary group representation with a finite orthonormal basis, the
conjugate is equivariantly equivalent to the continuous dual by `IsUnitary.conjugateEquivDual`.
It is what the span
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
* `ContRepresentation.IsUnitary.conjugateEquivDual`: for a unitary group representation and a
  finite orthonormal basis, a basis-dependent linear equivariant equivalence from the conjugate
  representation to the continuous dual. It does not identify the original action with its dual.

## Main statements

* `OrthonormalBasis.continuous_conjugate` and
  `OrthonormalBasis.isUnitary_conjugate`: the conjugate of a continuous representation is
  continuous, and of a unitary one is unitary.
* `OrthonormalBasis.conjugate_conjugate`: conjugating twice returns the original
  representation.
* `ContRepresentation.IsUnitary.conjugateEquivDual_apply_apply`: evaluation at `v` and `w` is
  `⟪e.conjugation v, w⟫_𝕜`, with the test vector `w` in the linear second argument.
* `ContRepresentation.IsUnitary.inner_conjugation_conjugateEquivDual_symm_apply`: the inverse
  evaluated by the same pairing recovers the original functional.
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

/-- For a unitary group representation and a finite orthonormal basis `e`, coordinate conjugation
followed by Riesz gives an equivariant equivalence from `e.conjugate π` to `π.dual`.
Both factors are star-semilinear, so their composite is linear on the underlying space `V`.
Unitarity supplies equivariance for the conjugate action, rather than the original action.
Finite-dimensionality and completeness are derived from `e`. -/
noncomputable def conjugateEquivDual :
    (e.conjugate π).Equiv π.dual := by
  letI : FiniteDimensional 𝕜 V := Module.Finite.of_basis e.toBasis
  letI : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  exact .mk
    (e.conjugation.toLinearEquiv.trans
      (InnerProductSpace.toDual 𝕜 V).toLinearEquiv).toContinuousLinearEquiv fun g => by
    ext v w
    simp only [ContinuousLinearMap.comp_apply]
    -- Evaluate the composed coordinate conjugation and Riesz map at the test vector.
    -- This exposes the two star-semilinear factors before using the public action formulas.
    change ⟪e.conjugation ((e.conjugate π) g v), w⟫_𝕜 =
      π.dual g ((InnerProductSpace.toDual 𝕜 V) (e.conjugation v)) w
    rw [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply,
      e.conjugation_conjugation, dual_apply_apply]
    exact hπ.inner_map_left g (e.conjugation v) w

/-- The conjugate-to-dual equivalence evaluates to `⟪e.conjugation v, w⟫_𝕜`.
The test vector `w` is in Mathlib's linear second argument. -/
@[simp]
theorem conjugateEquivDual_apply_apply (v w : V) :
    conjugateEquivDual (π := π) hπ e v w = ⟪e.conjugation v, w⟫_𝕜 := by
  let _ : FiniteDimensional 𝕜 V := Module.Finite.of_basis e.toBasis
  let _ : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  simp [conjugateEquivDual]

/-- The vector obtained by the inverse conjugate-to-dual equivalence represents `ℓ` under
the pairing `⟪e.conjugation ·, w⟫_𝕜`. -/
@[simp]
theorem inner_conjugation_conjugateEquivDual_symm_apply (ℓ : StrongDual 𝕜 V) (w : V) :
    ⟪e.conjugation ((hπ.conjugateEquivDual e).symm ℓ), w⟫_𝕜 = ℓ w := by
  rw [← hπ.conjugateEquivDual_apply_apply e ((hπ.conjugateEquivDual e).symm ℓ) w,
    ContRepresentation.Equiv.apply_symm_apply]

end IsUnitary

end ConjugateDual

end ContRepresentation
