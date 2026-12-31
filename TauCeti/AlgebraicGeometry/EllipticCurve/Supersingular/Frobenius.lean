/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.JInvariant
-- Proof-only: supersingularity is factorisation of `[p]` through `F²`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
-- Proof-only: an isogeny of degree one is a change of variables.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
-- Proof-only: `deg [p ^ k] = p ^ (2k)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree

/-!
# Supersingular `j`-invariants are fixed by the `p²`-power map

Let `W` be an elliptic curve over a field `K` of exponential characteristic `p`. If `W` is
supersingular, multiplication by `p` factors through the `p²`-power relative Frobenius
`F² : W → W⁽ᵖ²⁾`
(`WeierstrassCurve.isSupersingular_iff_existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq`).
Both have degree `p²`, so the factor `W⁽ᵖ²⁾ → W` has degree one
(`TauCeti.Isogeny.degree_eq_one_of_comp_eq_of_degree_le`) and is an isomorphism `W⁽ᵖ²⁾ ≅ W`.
So `j(W) ^ (p ^ 2) = j(W⁽ᵖ²⁾) = j(W)` (Silverman V.3.1).

In characteristic `p > 0` this says that a supersingular `j`-invariant lies in `K ∩ 𝔽_(p²)`, where
`𝔽_(p²)` is the subfield with `p²` elements of an algebraic closure of `K`. The field `K` itself
need not contain `𝔽_(p²)`; for example `K` can be `𝔽_p`. When `p = 1`, the characteristic-zero case,
every curve counts as supersingular and the statement is the trivial `j ^ 1 = j`.

## Main results

* `WeierstrassCurve.IsSupersingular.j_pow_pow_two_eq_self`: a supersingular `j`-invariant
  satisfies `j ^ (p ^ 2) = j`, and `TauCeti.pow_pow_two_eq_self_of_mem_supersingularJInvariants`
  restates it for the supersingular `j`-locus.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.12, III.1.4 and V.3.1.
* A. A. Burungale, S. Kobayashi, K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, Lemmas 5.1 and 5.2.
-/

public section

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (W : WeierstrassCurve K) [W.IsElliptic]

/-- **A supersingular `j`-invariant is fixed by the `p²`-power map**: if `W` is supersingular, then
`j(W) ^ (p ^ 2) = j(W)`, so in characteristic `p > 0` the `j`-invariant lies in the subfield
`𝔽_(p²)` of an algebraic closure of `K`; when `p = 1` the statement is trivial (Silverman V.3.1). -/
theorem IsSupersingular.j_pow_pow_two_eq_self (hW : W.IsSupersingular p) :
    W.j ^ p ^ 2 = W.j := by
  obtain ⟨v, hv, -⟩ :=
    (isSupersingular_iff_existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p W one_ne_zero).1 hW
  -- `[p] = v ∘ F²` with both of degree `p²`, so `v : W⁽ᵖ²⁾ → W` is a change of variables
  obtain ⟨C, hC, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one v
    (degree_eq_one_of_comp_eq_of_degree_le hv (by
      rw [degree_mulByIntIsogenyOfNeZero_natCast_pow, degree_iterateRelativeFrobeniusIsogeny]))
  -- compare `j = Δ⁻¹ c₄³`, which needs no ellipticity instance, along `C • W⁽ᵖ²⁾ = W`
  have hj := congrArg (fun E : WeierstrassCurve K ↦ E.Δ⁻¹ * E.c₄ ^ 3) hC
  rwa [← j_eq, ← j_eq, variableChange_j, map_j, iterateFrobenius_def, mul_one] at hj

end WeierstrassCurve

namespace TauCeti

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p]

/-- **The supersingular `j`-locus is fixed by the `p²`-power map**: every supersingular
`j`-invariant over a field of exponential characteristic `p` satisfies `j ^ (p ^ 2) = j`. In
characteristic `p > 0` this places the supersingular `j`-locus in the subfield `𝔽_(p²)` of an
algebraic closure of `K`; when `p = 1` the statement is trivial. -/
theorem pow_pow_two_eq_self_of_mem_supersingularJInvariants {j : K}
    (hj : j ∈ supersingularJInvariants K p) : j ^ p ^ 2 = j := by
  obtain ⟨W, _, hW, rfl⟩ := mem_supersingularJInvariants.1 hj
  exact hW.j_pow_pow_two_eq_self

end TauCeti

end
