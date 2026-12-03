/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.SerreGrading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Serre

/-!
# The root-lattice grading restricted to `U⁻` and `U⁺`

Let `D` be a symmetrizable Cartan datum, `q` an element of a field `K`, and
`U = QuantizedEnvelopingAlgebra D q`, graded by the root lattice `Q = ι →₀ ℤ` with `Eᵢ` in degree
`αᵢ` and `Fᵢ` in degree `-αᵢ` (`TauCeti.QuantizedEnvelopingAlgebra.gradedPiece`). The maps
`T / I_S → U`, `θᵢ ↦ Eᵢ` and `θᵢ ↦ Fᵢ`, send the piece of `T / I_S` of degree `ν ∈ Q⁺` into the
pieces of `U` of degree `ν` and `-ν`, so the grading of `U` restricts to `U⁺` and `U⁻`.

For `q ≠ 0` and nonzero Serre quantum factorials these maps are injective
(`TauCeti.QuantizedEnvelopingAlgebra.positiveHalfSerre_injective`). Together with the grading of
`T / I_S` (`TauCeti.isInternal_halfSerreGradedPiece`), its finite-dimensional pieces and
`TauCeti.finrank_halfSerreGradedPiece_zero`, this is the grading of `U^±` by `Q⁺` with
finite-dimensional pieces and `U⁺₀ = K`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalfSerre_mem_gradedPiece`,
  `negativeHalfSerre_mem_gradedPiece`: the maps `T / I_S → U` are graded.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1 and §3.2.
-/

public section

noncomputable section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  {D : CartanDatum ι X Y} {q : K}

/-- `T / I_S → U`, `θᵢ ↦ Eᵢ`, sends the piece of degree `ν ∈ Q⁺` into the piece of degree `ν`. -/
theorem positiveHalfSerre_mem_gradedPiece {ν : ι →₀ ℕ} {x : HalfSerre D q}
    (hx : x ∈ halfSerreGradedPiece D q ν) :
    positiveHalfSerre D q x ∈ gradedPiece D q (Finsupp.mapRange.addMonoidHom
      (Nat.castAddMonoidHom ℤ) ν) :=
  GradedAlgebra.map_mem_of_mem_wordSpan (positiveHalfSerre D q) _
    (fun i => by simpa using e_mem_gradedPiece (D := D) (q := q) i)
    ((halfSerreGradedPiece_def D q ν) ▸ hx)

/-- `T / I_S → U`, `θᵢ ↦ Fᵢ`, sends the piece of degree `ν ∈ Q⁺` into the piece of degree `-ν`. -/
theorem negativeHalfSerre_mem_gradedPiece {ν : ι →₀ ℕ} {x : HalfSerre D q}
    (hx : x ∈ halfSerreGradedPiece D q ν) :
    negativeHalfSerre D q x ∈ gradedPiece D q (-Finsupp.mapRange.addMonoidHom
      (Nat.castAddMonoidHom ℤ) ν) :=
  GradedAlgebra.map_mem_of_mem_wordSpan (negativeHalfSerre D q)
    (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
    (fun i => by simpa using f_mem_gradedPiece (D := D) (q := q) i)
    ((halfSerreGradedPiece_def D q ν) ▸ hx)

end QuantizedEnvelopingAlgebra

end TauCeti
