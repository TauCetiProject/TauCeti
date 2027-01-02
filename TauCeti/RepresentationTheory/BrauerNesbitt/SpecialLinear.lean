/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear

/-!
# Brauer–Nesbitt for representations into `SL(2, K)`

A matrix of `SL(2, K)` has characteristic polynomial `X ^ 2 - tr X + 1`, so two representations
of a monoid into `SL(2, K)` with the same traces have the same characteristic polynomials. By the
Brauer–Nesbitt theorem, two such semisimple representations are equivalent, that is, conjugate by a
matrix of `GL(2, K)`. Over an algebraically closed field every matrix of `GL(2, K)` is a matrix of
`SL(2, K)` times a scalar matrix, and scalars act trivially by conjugation, so the two
representations are conjugate by a matrix of `SL(2, K)`.

## Main results

* `MonoidHom.exists_conj_of_trace_eq`: over an algebraically closed field, semisimple
  representations into `SL(2, K)` with the same traces are conjugate by an element of `SL(2, K)`.

## References

* M. Culler, P. B. Shalen, *Varieties of group representations and splittings of
  3-manifolds*, Ann. of Math. (2) 117 (1983), 109–146, §1.4.
* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  Theorem 30.16 (Brauer–Nesbitt).
-/

public section

open Matrix

open scoped MatrixGroups

namespace MonoidHom

variable {G : Type*} [Monoid G] {K : Type*} [Field K] [IsAlgClosed K]

/-- **Characters determine semisimple representations into `SL(2, K)`.** Over an algebraically
closed field, two semisimple representations `ρ, σ : G →* SL(2, K)` with the same trace at every
element are conjugate by an element of `SL(2, K)`. -/
theorem exists_conj_of_trace_eq {ρ σ : G →* SL(2, K)}
    (hρ : (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation)
    (hσ : (Representation.ofGL (SpecialLinearGroup.toGL.comp σ)).IsSemisimpleRepresentation)
    (h : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K).trace = (σ g : Matrix (Fin 2) (Fin 2) K).trace) :
    ∃ P : SL(2, K), ∀ g, σ g = P * ρ g * P⁻¹ := by
  -- The characteristic polynomials `X ^ 2 - tr X + 1` agree, so Brauer–Nesbitt applies.
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation
    (.ofGL (SpecialLinearGroup.toGL.comp σ)) (.ofGL (SpecialLinearGroup.toGL.comp ρ)) fun g ↦ by
      simp [Matrix.charpoly_fin_two, h g]
  obtain ⟨Q, hQ⟩ := e.exists_conj_ofGL
  -- `Q` is a determinant-one matrix `P` times a scalar matrix, which commutes with everything.
  obtain ⟨P, z, hPz⟩ := GeneralLinearGroup.exists_toGL_mul_scalar_eq Q
  refine ⟨P, fun g ↦ SpecialLinearGroup.toGL_injective ?_⟩
  have hg := hQ g
  rw [comp_apply, comp_apply, ← hPz, mul_assoc (SpecialLinearGroup.toGL P),
    GeneralLinearGroup.scalar_commute] at hg
  rw [hg, map_mul, map_mul, map_inv]
  group

end MonoidHom
