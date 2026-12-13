/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading

/-!
# The root-lattice grading restricted to `U⁻` and `U⁺`

Let `D` be a symmetrizable Cartan datum, `q` an element of a field `K`, and
`U = QuantizedEnvelopingAlgebra D q`, graded by the root lattice `Q = ι →₀ ℤ` with `Eᵢ` in degree
`αᵢ` and `Fᵢ` in degree `-αᵢ` (`TauCeti.QuantizedEnvelopingAlgebra.gradedPiece`). The maps `f → U`,
`θᵢ ↦ Eᵢ` and `θᵢ ↦ Fᵢ`, from Lusztig's algebra `f` send the piece of `f` of degree `ν ∈ Q⁺` into
the pieces of `U` of degree `ν` and `-ν`, so the grading of `U` restricts to `U⁺` and `U⁻`.

For `q ≠ 0` these maps are injective
(`TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_injective`). Together with the grading of `f` and
its degree-zero piece (`TauCeti.halfGradedPiece_zero`), these maps give the grading of `U^±` by
`Q⁺` and identify `U⁺₀` with `K`. Each piece of `f` is a multidegree word span
(`TauCeti.halfGradedPiece_eq_wordSpan`), hence finite-dimensional
(`TauCeti.GradedAlgebra.finite_wordSpan_single`).

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_mem_gradedPiece`,
  `negativeHalf_mem_gradedPiece`: the maps `f → U` are graded.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1 and §3.2.
-/

public section

noncomputable section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {ν : ι →₀ ℕ}
  {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}

/-- `f → U`, `θᵢ ↦ Eᵢ`, sends the piece of degree `ν ∈ Q⁺` into the piece of degree `ν`. -/
theorem positiveHalf_mem_gradedPiece (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν) :
    positiveHalf D q x ∈ gradedPiece D q (Finsupp.mapRange.addMonoidHom
      (Nat.castAddMonoidHom ℤ) ν) :=
  GradedAlgebra.map_mem_of_mem_wordSpan (positiveHalf D q) _
    (fun i => by simpa using e_mem_gradedPiece (D := D) (q := q) i)
    (halfGradedPiece_eq_wordSpan _ (cartanBraiding_symm D q) ν ▸ hx)

/-- `f → U`, `θᵢ ↦ Fᵢ`, sends the piece of degree `ν ∈ Q⁺` into the piece of degree `-ν`. -/
theorem negativeHalf_mem_gradedPiece (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν) :
    negativeHalf D q x ∈ gradedPiece D q (-Finsupp.mapRange.addMonoidHom
      (Nat.castAddMonoidHom ℤ) ν) :=
  GradedAlgebra.map_mem_of_mem_wordSpan (negativeHalf D q)
    (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
    (fun i => by simpa using f_mem_gradedPiece (D := D) (q := q) i)
    (halfGradedPiece_eq_wordSpan _ (cartanBraiding_symm D q) ν ▸ hx)

end QuantizedEnvelopingAlgebra

end TauCeti
