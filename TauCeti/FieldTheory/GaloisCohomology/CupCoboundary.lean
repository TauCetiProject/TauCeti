/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison

/-!
# Cup products into `μₙ` vanish exactly when they bound in `(Kˢ)ˣ`

Let `K` be a field, `Kˢ` a separable closure, `G_K = AbsoluteGaloisGroup K`, and `n` a natural
number invertible in `K`. Let `M` and `N` be topological `G_K`-modules, `b : M × N → μₙ` a
continuous biadditive map with `b (g • x, g • y) = g • b (x, y)`, and `a : G_K → M`,
`c : G_K → N` continuous `1`-cocycles. The cup product of their classes in `H²(G_K, μₙ)` is the
class of the `2`-cocycle

```text
(g, h) ↦ b (a g, g • c h).
```

This file proves that the cup product vanishes if and only if this cocycle, read in `(Kˢ)ˣ`, is the
coboundary of a continuous `1`-cochain `G_K → (Kˢ)ˣ`. The point is that the coboundary may be
taken with values in all of `(Kˢ)ˣ` rather than in `μₙ`: the map `H²(G_K, μₙ) → H²(G_K, (Kˢ)ˣ)`
is injective by the Kummer sequence and Hilbert 90, which gives the criterion for an arbitrary
`2`-cocycle into `μₙ`, `TauCeti.H2pi_kummerCoeff_eq_zero_iff`. The same holds for every closed
subgroup of `G_K` in place of `G_K`, by `TauCeti.H2pi_kummerCoeff_eq_zero_iff_of_isClosed`, and
for the canonical cup product on Mathlib's continuous cohomology, through the comparison
`TauCeti.ContCohomology.explicitAddEquiv_cup11`.

## Main results

* `TauCeti.explicitCup11_kummerCoeff_eq_zero_iff`: for `n` invertible in `K`, the explicit cup
  product of the classes of `a` and `c` through `b` vanishes in `H²(G_K, μₙ)` exactly when
  `(g, h) ↦ b (a g, g • c h)`, read in `(Kˢ)ˣ`, is a continuous `2`-coboundary;
  `TauCeti.explicitCup11_kummerCoeff_eq_zero_iff_of_isClosed` is the same statement for a closed
  subgroup of `G_K`.
* `TauCeti.cup_ofDiscreteModulePairing_kummerCoeff_eq_zero_iff`: the same criterion for the
  canonical cup product on Mathlib's continuous cohomology, for discrete modules `M` and `N`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-! ### The explicit cup product -/

/-- **A cup product into `μₙ` vanishes exactly when its cocycle bounds in `(Kˢ)ˣ`.** Let `n` be
invertible in `K`, `b : M × N → μₙ` a continuous biadditive map with
`b (g • x, g • y) = g • b (x, y)`, and `a`, `c` continuous `1`-cocycles of `G_K` with values in `M`
and `N`. The explicit cup product of their classes through `b` vanishes in `H²(G_K, μₙ)` if and
only if `(g, h) ↦ b (a g, g • c h)`, read in `(Kˢ)ˣ`, is the coboundary of a continuous
`1`-cochain `G_K → (Kˢ)ˣ`. -/
theorem explicitCup11_kummerCoeff_eq_zero_iff (hn : IsUnit (n : K))
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup K) N] [ContinuousSMul (AbsoluteGaloisGroup K) N]
    (b : M →+ N →+ KummerCoeff K n) (hb : Continuous fun p : M × N => b p.1 p.2)
    (hequiv : ∀ (g : AbsoluteGaloisGroup K) (x : M) (y : N), b (g • x) (g • y) = g • b x y)
    (a : Z1 (AbsoluteGaloisGroup K) M) (c : Z1 (AbsoluteGaloisGroup K) N) :
    explicitCup11 _ M N (KummerCoeff K n) b hb hequiv (a : H1 _ M) (c : H1 _ N) = 0 ↔
      (fun q : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K =>
        kummerCoeffIncl K n (b ((a : _ → M) q.1) (q.1 • (c : _ → N) q.2))) ∈
        B2 (AbsoluteGaloisGroup K) (UnitsCoeff K) := by
  rw [explicitCup11_mk, H2pi_kummerCoeff_eq_zero_iff hn]

/-- **A cup product into `μₙ` vanishes exactly when its cocycle bounds in `(Kˢ)ˣ`**, for a
closed subgroup `U` of `G_K`. Let `n` be invertible in `K`, `b : M × N → μₙ` a continuous
biadditive map with `b (g • x, g • y) = g • b (x, y)` for `g ∈ U`, and `a`, `c` continuous
`1`-cocycles of `U` with values in `M` and `N`. The explicit cup product of their classes through
`b` vanishes in `H²(U, μₙ)` if and only if `(g, h) ↦ b (a g, g • c h)`, read in `(Kˢ)ˣ`, is the
coboundary of a continuous `1`-cochain `U → (Kˢ)ˣ`. -/
theorem explicitCup11_kummerCoeff_eq_zero_iff_of_isClosed (hn : IsUnit (n : K))
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : IsClosed (U : Set (AbsoluteGaloisGroup K)))
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction U M] [ContinuousSMul U M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction U N] [ContinuousSMul U N]
    (b : M →+ N →+ KummerCoeff K n) (hb : Continuous fun p : M × N => b p.1 p.2)
    (hequiv : ∀ (g : U) (x : M) (y : N), b (g • x) (g • y) = g • b x y)
    (a : Z1 U M) (c : Z1 U N) :
    explicitCup11 U M N (KummerCoeff K n) b hb hequiv (a : H1 U M) (c : H1 U N) = 0 ↔
      (fun q : U × U => kummerCoeffIncl K n (b ((a : U → M) q.1) (q.1 • (c : U → N) q.2))) ∈
        B2 U (UnitsCoeff K) := by
  rw [explicitCup11_mk, H2pi_kummerCoeff_eq_zero_iff_of_isClosed hn hU]

/-! ### The canonical cup product -/

/-- **A canonical cup product into `μₙ` vanishes exactly when its cocycle bounds in `(Kˢ)ˣ`.**
Let `n` be invertible in `K`, `M` and `N` discrete `G_K`-modules, `b : M × N → μₙ` a biadditive
map with `b (g • x, g • y) = g • b (x, y)`, and `a`, `c` continuous `1`-cocycles with values in
`M` and `N`. The cup product, on Mathlib's continuous cohomology, of the classes of `a` and `c`
through `b` vanishes in `H²(G_K, μₙ)` if and only if `(g, h) ↦ b (a g, g • c h)`, read in
`(Kˢ)ˣ`, is the coboundary of a continuous `1`-cochain `G_K → (Kˢ)ˣ`. -/
theorem cup_ofDiscreteModulePairing_kummerCoeff_eq_zero_iff (hn : IsUnit (n : K))
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup K) N] [ContinuousSMul (AbsoluteGaloisGroup K) N]
    (b : M →+ N →+ KummerCoeff K n)
    (hequiv : ∀ (g : AbsoluteGaloisGroup K) (x : M) (y : N), b (g • x) (g • y) = g • b x y)
    (a : Z1 (AbsoluteGaloisGroup K) M) (c : Z1 (AbsoluteGaloisGroup K) N) :
    (ofDiscreteModulePairing b hequiv).cup 1 1
        (explicitH1AddEquivContinuousCohomology _ M (a : H1 _ M))
        (explicitH1AddEquivContinuousCohomology _ N (c : H1 _ N)) = 0 ↔
      (fun q : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K =>
        kummerCoeffIncl K n (b ((a : _ → M) q.1) (q.1 • (c : _ → N) q.2))) ∈
        B2 (AbsoluteGaloisGroup K) (UnitsCoeff K) := by
  rw [explicitAddEquiv_cup11, AddEquiv.map_eq_zero_iff,
    explicitCup11_kummerCoeff_eq_zero_iff hn]

end TauCeti
