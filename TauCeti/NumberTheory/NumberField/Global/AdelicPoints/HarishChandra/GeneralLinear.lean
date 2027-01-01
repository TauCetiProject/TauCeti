/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Character
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra.Parabolic

/-!
# The Harish-Chandra map along the upper triangular subgroup of `GLₙ`

Let `K` be a number field, `Bₙ` the upper triangular subgroup of `GLₙ` and `C` a compact subgroup of
`GLₙ(𝔸_K)`. The characters of `Bₙ` include the diagonal entries `χᵢ` and their monomials
`b ↦ ∏ᵢ bᵢᵢ ^ dᵢ`. The map `H₀ : GLₙ(𝔸_K) → a₀` along `Bₙ`
(`TauCeti.AdelicPoints.parabolicHarishChandra`) therefore satisfies, for an upper triangular adelic
matrix `b` and `c ∈ C`,
```
⟨H₀(b c), χᵢ⟩ = log ‖bᵢᵢ‖.
```
This holds for every compact subgroup `C`. When `C` is the standard maximal compact subgroup
`TauCeti.AdelicPoints.generalLinearMaxCompact`, every element of `GLₙ(𝔸_K)` is of the form
`b c`, by the Iwasawa decomposition
`TauCeti.AdelicPoints.range_mapDomain_upperTriangular_mul_generalLinearMaxCompact_eq_univ`, so
the formula computes `⟨H₀(x), χᵢ⟩` for all `x ∈ GLₙ(𝔸_K)`.

## Main declarations

* `TauCeti.AdelicPoints.parabolicHarishChandra_upperTriangular_diagonalGroupLike`: the formula for
  `χᵢ`.
* `TauCeti.AdelicPoints.parabolicHarishChandra_upperTriangular_weightGroupLike`: the formula for a
  monomial in the diagonal entries.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 24.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.GeneralLinear
open scoped NNReal

namespace TauCeti.AdelicPoints

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {C : Subgroup (AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))}

/-- **The map `H₀` of `GLₙ`**: for an upper triangular adelic matrix `b` and `c ∈ C`, the pairing of
`H₀(b c)` with the `i`-th diagonal character is `log ‖bᵢᵢ‖`. -/
theorem parabolicHarishChandra_upperTriangular_diagonalGroupLike
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))))
    (b : upperTriangularGroup (Fin n) (AdeleRing (𝓞 K) K))
    {c : AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)} (hc : c ∈ C) (i : Fin n) :
    parabolicHarishChandra (UpperTriangular.coordinateMap K n).hom C
        ((GeneralLinear.pointsMulEquiv n).symm b.val * c)
        (UpperTriangular.diagonalGroupLike K n i) =
      Real.log (ideleNorm (UpperTriangularGroup.diag b i) : ℝ≥0) := by
  rw [← UpperTriangular.mapDomain_coordinateMap_pointsMulEquiv_symm,
    parabolicHarishChandra_mapDomain_mul_of_mem_apply
      (weightParabolicCoordinateMap_surjective K _) hC _ hc,
    UpperTriangular.characterValue_diagonalGroupLike, MulEquiv.apply_symm_apply]

/-- For an upper triangular adelic matrix `b` and `c ∈ C`, the pairing of `H₀(b c)` with the
character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` is `∑ᵢ dᵢ log ‖bᵢᵢ‖`. -/
theorem parabolicHarishChandra_upperTriangular_weightGroupLike
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n))))
    (b : upperTriangularGroup (Fin n) (AdeleRing (𝓞 K) K))
    {c : AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)} (hc : c ∈ C)
    (d : Fin n → ℤ) :
    parabolicHarishChandra (UpperTriangular.coordinateMap K n).hom C
        ((GeneralLinear.pointsMulEquiv n).symm b.val * c) (UpperTriangular.weightGroupLike K n d) =
      ∑ i, d i * Real.log (ideleNorm (UpperTriangularGroup.diag b i) : ℝ≥0) := by
  rw [UpperTriangular.weightGroupLike_def, RealCharacterSpace.apply_prod]
  simp only [RealCharacterSpace.apply_zpow,
    parabolicHarishChandra_upperTriangular_diagonalGroupLike hC b hc]

end TauCeti.AdelicPoints
