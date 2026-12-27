/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.LocalizationAway
import Mathlib.Tactic.LinearCombination

/-!
# The homology of the classifying space of `ℤ[1/m]`

For a nonzero integer `m`, let `L` be a localization `ℤ[1/m]` of `ℤ` away from `m`
(`IsLocalization.Away m L`), such as `Localization.Away m` or its lift to any universe. Its
additive group is the directed union of the infinite cyclic subgroups `m⁻ʳ ℤ`, so its group
homology vanishes in degrees `n ≥ 2` with arbitrary coefficients
(`TauCeti.isZero_groupHomology_localizationAway`). We use this with the trivial representation
on a commutative ring `k`. In degree one, `H₁(ℤ[1/m], k) = ℤ[1/m] ⊗ k` vanishes when `m = 0` in
`k`, since `ℤ[1/m]` is `m`-divisible (`TauCeti.isZero_groupHomology_one_localizationAway`,
an instance of `TauCeti.groupHomology.isZero_H1_of_forall_exists_zpow_eq`).

Through the identification of the singular homology of Milnor's classifying space `BG` with the
group homology of `G`, the classifying space `K(ℤ[1/m], 1)` has the homology of a point with
coefficients in any ring `k` in which `m = 0`
(`TauCeti.isZero_classifyingSpace_singularHomology_localizationAway`). For `m = 2` and
`k = 𝔽₂` this is the mod-two acyclicity of `K(ℤ[1/2], 1)`, the basic case of the vanishing of
the reduced mod-two homology of `K(A, 1)` for every uniquely two-divisible abelian group `A`.

## Main results

* `TauCeti.isZero_groupHomology_one_localizationAway`: `H₁(ℤ[1/m], k) = 0` when `m = 0` in `k`.
* `TauCeti.isZero_classifyingSpace_singularHomology_localizationAway`: the classifying space
  of `ℤ[1/m]` has no homology in positive degrees with coefficients in which `m = 0`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, Proposition 5.3.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953).
-/

public section

open CategoryTheory Limits groupHomology

universe u

namespace TauCeti

variable (k : Type u) [CommRing k]

section LocalizationAway

open IsLocalization.Away

variable {m : ℤ} (L : Type u) [CommRing L] [Algebra ℤ L] [IsLocalization.Away m L]

/-- **The first homology of `ℤ[1/m]`.** If `m = 0` in `k`, the first group homology of the
additive group of a localization `L = ℤ[1/m]` with trivial coefficients `k` vanishes: it is
`L ⊗ k`, and `L` is divisible by `m`. -/
theorem isZero_groupHomology_one_localizationAway (hmk : (m : k) = 0) :
    IsZero (groupHomology (Rep.trivial k (Multiplicative L) k) 1) :=
  TauCeti.groupHomology.isZero_H1_of_forall_exists_zpow_eq _ m
    (fun g ↦ ⟨Multiplicative.ofAdd (invSelf (S := L) m * g.toAdd),
      Multiplicative.toAdd.injective <| by
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, ← eq_intCast (algebraMap ℤ L)]
      linear_combination g.toAdd * mul_invSelf (S := L) m⟩)
    fun c ↦ by rw [zsmul_eq_mul, hmk, zero_mul]

/-- **The classifying space of `ℤ[1/m]` is acyclic modulo `m`.** For a nonzero integer `m` and a
commutative ring `k` in which `m = 0`, the singular homology of the classifying space of the
additive group of a localization `L = ℤ[1/m]` with coefficients in `k` vanishes in every positive
degree. For `m = 2` and `k = ZMod 2`, the space `K(ℤ[1/2], 1)` has the mod-two homology of a
point. -/
theorem isZero_classifyingSpace_singularHomology_localizationAway (hm : m ≠ 0)
    (hmk : (m : k) = 0) {n : ℕ} (hn : 1 ≤ n) :
    IsZero (((singularChains k).obj
      (TopCat.of (classifyingSpace (Multiplicative L)))).homology n) := by
  refine IsZero.of_iso ?_ (classifyingSpaceSingularHomologyIsoGroupHomology k _ n)
  obtain rfl | hn := hn.eq_or_lt
  · exact isZero_groupHomology_one_localizationAway k L hmk
  · exact isZero_groupHomology_localizationAway (A := Rep.trivial k (Multiplicative L) k) hm hn

end LocalizationAway

end TauCeti
