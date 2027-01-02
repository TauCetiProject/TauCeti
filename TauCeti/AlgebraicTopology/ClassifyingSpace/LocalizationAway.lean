/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.LocalizationAway

/-!
# The homology of the classifying space of `ℤ[1/m]`

For an integer `m`, let `L` be a localization `ℤ[1/m]` of `ℤ` away from `m`
(`IsLocalization.Away m L`), such as `Localization.Away m` or its lift to any universe.
For a commutative ring `k` in which `m = 0`, the additive group of `L` has vanishing group
homology with trivial coefficients `k` in every positive degree, by
`TauCeti.isZero_groupHomology_one_localizationAway` and the trivial-coefficient case of
`TauCeti.isZero_groupHomology_localizationAway`.

Through the identification of the singular homology of Milnor's classifying space `BG` with the
group homology of `G`, the classifying space `K(ℤ[1/m], 1)` has the homology of a point with
coefficients in any ring `k` in which `m = 0`
(`TauCeti.isZero_classifyingSpace_singularHomology_localizationAway`). For `m = 2` and
`k = 𝔽₂` this is the mod-two acyclicity of `K(ℤ[1/2], 1)`, the basic case of the vanishing of
the reduced mod-two homology of `K(A, 1)` for every uniquely two-divisible abelian group `A`.

## Main results

* `TauCeti.isZero_classifyingSpace_singularHomology_localizationAway`: the classifying space
  of `ℤ[1/m]` has no homology in positive degrees with coefficients in which `m = 0`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, Proposition 5.3.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953).
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

variable (k : Type u) [CommRing k] {m : ℤ} (L : Type u) [CommRing L] [Algebra ℤ L]
  [IsLocalization.Away m L]

/-- **The classifying space of `ℤ[1/m]` is acyclic modulo `m`.** For an integer `m` and a
commutative ring `k` in which `m = 0`, the singular homology of the classifying space of the
additive group of a localization `L = ℤ[1/m]` with coefficients in `k` vanishes in every positive
degree. For `m = 2` and `k = ZMod 2`, the space `K(ℤ[1/2], 1)` has the mod-two homology of a
point. -/
theorem isZero_classifyingSpace_singularHomology_localizationAway (hmk : (m : k) = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    IsZero (((singularChains k).obj
      (TopCat.of (classifyingSpace (Multiplicative L)))).homology n) := by
  refine IsZero.of_iso ?_ (classifyingSpaceSingularHomologyIsoGroupHomology k _ n)
  obtain rfl | hn := hn.eq_or_lt
  · exact isZero_groupHomology_one_localizationAway (m := m)
      (A := Rep.trivial k (Multiplicative L) k) fun c ↦ by rw [zsmul_eq_mul, hmk, zero_mul]
  · exact isZero_groupHomology_localizationAway (A := Rep.trivial k (Multiplicative L) k) m hn

end TauCeti
