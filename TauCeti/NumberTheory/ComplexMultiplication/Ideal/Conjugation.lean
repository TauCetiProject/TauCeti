/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny.Conjugation
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Pair

/-!
# Complex conjugation of CM ideal pairs

For fractional ideals `I = 𝔫 J` of a number field order `O` and an embedding `σ : K → ℂ`, the
isogeny `idealIsogeny : ℂ / σ(I) → ℂ / σ(J)` is induced by the identity on `ℂ`. Complex
conjugation carries the lattice `σ(I)` to `conj(σ(I))`, the lattice of the same ideal under the
conjugate embedding `σ' = NumberField.ComplexEmbedding.conjugate σ`, that is `x ↦ conj (σ x)`
(`PeriodPair.coe_lattice_star_eq_image_conjugate`). Base change of curves and isogenies along
`conj` therefore carries the CM pair of `(I, 𝔫)` for `σ` to the CM pair of `(I, 𝔫)` for `σ'`:
under the identifications `E_Λ.map conj = E_{conj Λ}` of `PeriodPair.mapConjIsogeny`, the
conjugate isogeny is the ideal isogeny of the conjugate lattices (`idealIsogeny_map_conj`). So the
conjugate of a CM pair is isomorphic, by the degree-one isogenies `PeriodPair.mapConjIsogeny` at
both ends, to the CM pair of the same ideals and level ideal under the conjugate embedding; in
particular it is again a `Γ₀(N)` structure when the original pair is one
(`isAddCyclic_ker_idealIsogeny_and_degree_eq_iff`).

For an imaginary quadratic field `K` one has `σ' = σ ∘ ι` for the nontrivial automorphism `ι` of
`K`, so `σ'(I) = σ(ι I)`: complex conjugation of Heegner points replaces the source ideal and the
level ideal by their Galois conjugates.

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.idealIsogeny_map_conj`: the conjugate of the ideal
  isogeny of `(σ, I, 𝔫)` is the ideal isogeny of `(σ', I, 𝔫)`.

## References

* B. H. Gross, *Heegner points on X₀(N)*, in *Modular forms (Durham, 1983)*,
  Ellis Horwood, 1984, §§I.2–I.4.
-/
public noncomputable section

open TauCeti.Isogeny FractionalIdeal
open scoped ComplexConjugate

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
  {σ : K →+* ℂ} {I J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}
  {𝔫 : Ideal O.toSubalgebra} {L M : PeriodPair}

variable (hL : (L.lattice : Set ℂ) = σ '' I) (hM : (M.lattice : Set ℂ) = σ '' J)
  (hIJ : I = ↑𝔫 * J)

/-- **Complex conjugation of an ideal isogeny.** Under the identifications
`E_Λ.map conj = E_{conj Λ}` of `PeriodPair.mapConjIsogeny`, the conjugate of the isogeny
`ℂ / σ(I) → ℂ / σ(J)` attached to `I = 𝔫 J` is the isogeny `ℂ / σ'(I) → ℂ / σ'(J)` attached to
the same ideals under the conjugate embedding `σ' = NumberField.ComplexEmbedding.conjugate σ`. -/
theorem idealIsogeny_map_conj :
    M.mapConjIsogeny.comp ((idealIsogeny hL hM hIJ).map (starRingEnd ℂ)) =
      (idealIsogeny (L.coe_lattice_star_eq_image_conjugate hL)
        (M.coe_lattice_star_eq_image_conjugate hM) hIJ).comp L.mapConjIsogeny := by
  simp only [idealIsogeny_def, PeriodPair.scalarIsogeny_map_conj, star_one]

end TauCeti.GlobalNumberFields.NumberFieldOrder
