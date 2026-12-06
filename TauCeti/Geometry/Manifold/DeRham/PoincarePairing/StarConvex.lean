/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.StarConvex

/-!
# Poincaré duality on star-shaped open subsets of `ℝⁿ`

Let `U` be an open subset of a finite-dimensional real normed space `E` of dimension `n`,
star-shaped about a point `a ∈ U`. For every orientation of `U` the Poincaré pairing
`H^k_dR(U) → (H^l_c(U))^*`, `k + l = n`, is bijective (`StarConvex.bijective_poincarePairing`).
The convex coordinate domains of a manifold are of this kind, so this is the base case of
Poincaré duality on manifolds by Mayer–Vietoris induction over convex chart domains
(`TauCeti.bijective_poincarePairing`).

In degrees `(0, n)` the pairing is bijective on every connected manifold
(`TauCeti.bijective_poincarePairing_zero`). In all other degrees both sides vanish:
`H^k_dR(U) = 0` for `k ≠ 0` (`StarConvex.subsingleton_deRhamCohomology`) and `H^l_c(U) = 0` for
`l ≠ n` (`StarConvex.subsingleton_compactlySupportedDeRhamCohomology`).

## Main results

* `StarConvex.bijective_poincarePairing`: Poincaré duality on `U`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5 (Poincaré duality
  on a good cover).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Problems 18-6 to 18-8 (Poincaré
  duality).
-/

public section

noncomputable section

open TopologicalSpace Module
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Opens E} {a : E}

/-- **Poincaré duality on a star-shaped open subset of `ℝⁿ`.** For an open subset `U` of a
finite-dimensional real normed space, star-shaped about a point of `U`, and every orientation of
`U`, the Poincaré pairing `H^k_dR(U) → (H^l_c(U))^*` is bijective in all complementary degrees:
in degrees `(0, n)` both sides are lines and the pairing is integration, and in all other degrees
both sides vanish. -/
theorem _root_.StarConvex.bijective_poincarePairing (hU : StarConvex ℝ a (U : Set E)) (ha : a ∈ U)
    {k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) U (Fin (k + l))) :
    Function.Bijective (poincarePairing 𝓘(ℝ, E) U o) := by
  cases k with
  | zero =>
    have : ConnectedSpace U := isConnected_iff_connectedSpace.mp
      (hU.isPathConnected ha).isConnected
    exact bijective_poincarePairing_zero o
  | succ k =>
    have hn : k + 1 + l = finrank ℝ E := by simpa using o.card_eq
    have := hU.subsingleton_deRhamCohomology ha k.succ_ne_zero
    have := hU.subsingleton_compactlySupportedDeRhamCohomology ha (l := l) (by omega)
    refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun f ↦ ⟨0, LinearMap.ext fun y ↦ ?_⟩⟩
    rw [Subsingleton.elim y 0, map_zero, map_zero]

end TauCeti
