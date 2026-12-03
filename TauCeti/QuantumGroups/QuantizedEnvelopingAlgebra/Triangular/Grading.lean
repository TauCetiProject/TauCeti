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
(`TauCeti.QuantizedEnvelopingAlgebra.positiveHalfSerre_injective`), and the pieces of `U` are
independent, so the pieces `TauCeti.halfSerreGradedPiece D q ν` form an internal direct sum
decomposition of `T / I_S`. Together with `TauCeti.instFiniteDimensionalHalfSerreGradedPiece` and
`TauCeti.finrank_halfSerreGradedPiece_zero`, this is the grading of `U^±` by `Q⁺` with
finite-dimensional pieces and `U⁺₀ = K`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalfSerre_mem_gradedPiece`,
  `negativeHalfSerre_mem_gradedPiece`: the maps `T / I_S → U` are graded.
* `TauCeti.QuantizedEnvelopingAlgebra.isInternal_halfSerreGradedPiece`: the pieces of `T / I_S` form
  an internal direct sum.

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

/-- A family of submodules whose images under an injective linear map are independent is
independent. -/
private theorem iSupIndep_of_map {κ M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {p : κ → Submodule K M} (φ : M →ₗ[K] N) (hφ : Function.Injective φ)
    (h : iSupIndep fun i => (p i).map φ) : iSupIndep p := fun i => by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hmem : φ x ∈ (⨆ (j) (_ : j ≠ i), p j).map φ := Submodule.mem_map_of_mem hx'
  simp only [Submodule.map_iSup] at hmem
  exact hφ (by simpa using Submodule.disjoint_def.1 (h i) (φ x) (Submodule.mem_map_of_mem hx) hmem)

variable (D q) in
/-- For `q ≠ 0` and nonzero Serre quantum factorials, the pieces of `T / I_S` of the degrees
`ν ∈ Q⁺` form an internal direct sum decomposition. -/
theorem isInternal_halfSerreGradedPiece [DecidableEq ι] (hq : q ≠ 0)
    (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    DirectSum.IsInternal (halfSerreGradedPiece D q) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_of_map (positiveHalfSerre D q).toLinearMap
    (positiveHalfSerre_injective (Y := Y) hq hfac) ?_, iSup_halfSerreGradedPiece D q⟩
  have hσ : Function.Injective (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) :
      (ι →₀ ℕ) →+ (ι →₀ ℤ)) :=
    Finsupp.mapRange_injective _ (map_zero (Nat.castAddMonoidHom ℤ)) Nat.cast_injective
  refine ((isInternal_gradedPiece D q).submodule_iSupIndep.comp hσ).mono fun ν => ?_
  rw [Submodule.map_le_iff_le_comap]
  exact fun x hx => positiveHalfSerre_mem_gradedPiece hx

end QuantizedEnvelopingAlgebra

end TauCeti
