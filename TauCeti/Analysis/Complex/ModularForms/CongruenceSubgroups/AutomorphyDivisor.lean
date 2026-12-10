/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Divisor
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality

/-!
# The degree of the even-weight divisor of a modular curve

Let `H ≤ SL(2, ℤ)` have finite index and let `X(H)` be its compactified modular curve, of genus
`g`, with `ε₂` and `ε₃` elliptic points of orders `2` and `3` and `ε∞` cusps. For even `k = 2 n`
and a nonzero meromorphic `1`-form `ω` on `X(H)`, the weight-`k` automorphy sections of `H` are the
global sections of `𝒪(D_k)` for `D_k = n · div ω + Σ_x ⌊n δ(x)⌋ [x]`
(`Subgroup.CompactifiedQuotient.automorphySectionsEquivDivisorSections`). Every elliptic point of
`H` has order `2` or `3`, where the floor corrections are `⌊n / 2⌋ = ⌊k / 4⌋` and
`⌊2 n / 3⌋ = ⌊k / 3⌋`, so

`deg D_k = k (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2) ε∞`

(`Subgroup.degree_automorphyDivisor_map_sl2zToPSL2R`), the degree entering the dimension formula
for modular forms of even weight.

## Main results

* `Subgroup.map_mk'_map_specialLinearGroupMap`: the automorphy sections of the lift of `H` to
  `SL(2, ℝ)` live on `X(H)`.
* `Subgroup.degree_automorphyDivisor_map_sl2zToPSL2R`: the degree of `D_k`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §§3.1 and
  3.5.
-/

public noncomputable section

open MulAction UpperHalfPlane TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- The image in `PSL(2, ℝ)` of the lift of `H` to `SL(2, ℝ)` is the effective image of `H`, so
the automorphy sections of the lift live on the modular curve `X(H)`. -/
theorem map_mk'_map_specialLinearGroupMap :
    (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))).map
        (QuotientGroup.mk' (center SL(2, ℝ))) = H.map sl2zToPSL2R := by
  rw [map_map]
  congr 1
  ext g
  simp [sl2zToPSL2R_apply]

variable [H.FiniteIndex]

/-- **The degree of the weight-`k` divisor of a modular curve**, for even `k = 2 n`:
`deg D_k = k (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2) ε∞`, where `g` is the genus of `X(H)`,
`ε₂` and `ε₃` count its elliptic points of orders `2` and `3`, and `ε∞` counts its cusps. -/
theorem degree_automorphyDivisor_map_sl2zToPSL2R
    {ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient} (hω : ∀ x, ω.MeromorphicAt x)
    (hω₀ : ∀ x, ω.order x ≠ ⊤) (n : ℕ) :
    WeilDivisor.degree (automorphyDivisor ω n) =
      2 * n * ((genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 1) +
        (2 * n / 4 : ℕ) *
          Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} +
        (2 * n / 3 : ℕ) *
          Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} +
        n * Nat.card (H.map sl2zToPSL2R).CuspOrbit := by
  rw [degree_automorphyDivisor ω hω hω₀, analyticGenus_eq_genus,
    H.finsum_mem_ellipticOrbits_map_sl2zToPSL2R_comp
      (fun e ↦ ((n * (e - 1) : ℕ) : ℤ) / e)]
  have h2 : ((n * (2 - 1) : ℕ) : ℤ) / ((2 : ℕ) : ℤ) = ((2 * n / 4 : ℕ) : ℤ) := by omega
  have h3 : ((n * (3 - 1) : ℕ) : ℤ) / ((3 : ℕ) : ℤ) = ((2 * n / 3 : ℕ) : ℤ) := by omega
  rw [h2, h3, nsmul_eq_mul, nsmul_eq_mul]
  ring

end Subgroup
