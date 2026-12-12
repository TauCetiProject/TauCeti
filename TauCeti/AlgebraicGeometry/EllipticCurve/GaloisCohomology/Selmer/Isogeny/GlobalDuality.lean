/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.RestrictedLocalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Place
public import TauCeti.Topology.Algebra.RestrictedProduct.Pairing

/-!
# The global duality pairing for an isogeny and its dual

Let `φ : E₁ → E₂` be an isogeny of elliptic curves over a number field `K`, of degree `n`, with
dual `φ̂`. At every place `v` of `K`, finite or infinite, the local Tate pairing

`H¹(K_v, E₁[φ]) × H¹(K_v, E₂[φ̂]) → ℤ/n`

(`TauCeti.Isogeny.placeTateKerWeilPairing`, in
`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Place`) is perfect, and
the local Kummer condition `H¹_φ(K_v)` is the exact annihilator of `H¹_φ̂(K_v)`. Write

`P¹(E₁[φ]) = Πʳ_v [H¹(K_v, E₁[φ]), H¹_φ(K_v)]`,   `P¹(E₂[φ̂]) = Πʳ_v [H¹(K_v, E₂[φ̂]), H¹_φ̂(K_v)]`

for the restricted products over all places, the targets of the localisation maps of global
cohomology (`TauCeti.Isogeny.restrictedKerLocalization` and
`TauCeti.Isogeny.restrictedDualKerLocalization`). Summing the local pairings over all places gives
the global pairing of Poitou–Tate duality

`P¹(E₁[φ]) × P¹(E₂[φ̂]) → ℤ/n`

(`TauCeti.Isogeny.restrictedTateKerWeilPairing`), and this file proves:

* it is nondegenerate on both sides: an element pairing to zero with every element of the other
  restricted product is zero;
* the everywhere-integral subgroup `∏_v H¹_φ(K_v)`, whose preimage under localisation is the
  `φ`-Selmer group (`TauCeti.Isogeny.selmerGroup_eq_comap_restrictedKerLocalization`), is the
  exact annihilator of `∏_v H¹_φ̂(K_v)`;
* **global reciprocity**: the localisations of global classes of `H¹(K, E₁[φ])` and
  `H¹(K, E₂[φ̂])` pair to zero. This is the product formula for the local invariants of their
  Weil cup product (`TauCeti.Isogeny.sum_placeTateKerWeilPairing_eq_zero` for a finite set of
  places).

Poitou–Tate duality for `E₁[φ]` adds that the localisation of `H¹(K, E₁[φ])` is the exact
annihilator of the localisation of `H¹(K, E₂[φ̂])` under this pairing. Reciprocity is the
inclusion of the former in the latter's annihilator. The topological statement that the pairing
identifies each restricted product with the Pontryagin dual of the other is not treated here.

## Main definitions

All in the namespace `TauCeti.Isogeny`:

* `restrictedTateKerWeilPairing`: the sum of the local pairings over all places.

## Main results

All in the namespace `TauCeti.Isogeny`:

* `restrictedTateKerWeilPairing_injective`, `restrictedTateKerWeilPairing_flip_injective`:
  nondegeneracy.
* `integralAddSubgroup_eq_ker_compl₂_restrictedTateKerWeilPairing_subtype`: the product of the
  local conditions of `φ` is the exact annihilator of the product of those of `φ̂`.
* `restrictedTateKerWeilPairing_restrictedKerLocalization_restrictedDualKerLocalization_eq_zero`:
  global reciprocity.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, §4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology Hom
open IsDedekindDomain _root_.NumberField
open scoped RestrictedProduct

variable {K : Type} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)

/-! ### The global pairing -/

/-- **The global duality pairing.** The sum over all places `v` of `K` of the local Tate pairings
`H¹(K_v, E₁[φ]) × H¹(K_v, E₂[φ̂]) → ℤ/deg φ` (`placeTateKerWeilPairing`), as a pairing of the
restricted products of the local cohomology groups relative to the local Kummer conditions of
`φ` and of `φ̂`. The sum is finite since the local conditions are orthogonal. -/
def restrictedTateKerWeilPairing :
    (Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
          ((φ.baseChange v.Completion).localKummerCondition : Set _)]) →+
      (Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion)
            (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
          ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)]) →+
        ZMod φ.degree :=
  AddMonoidHom.restrictedProductPairing φ.placeTateKerWeilPairing
    (Filter.Eventually.of_forall fun v _ ha _ hb ↦
      φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v ha hb)

/-- The global pairing is the sum over all places of the local pairings. -/
theorem restrictedTateKerWeilPairing_apply
    (x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set _)])
    (y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)]) :
    φ.restrictedTateKerWeilPairing x y = ∑ᶠ v, φ.placeTateKerWeilPairing v (x v) (y v) := by
  rw [restrictedTateKerWeilPairing, AddMonoidHom.restrictedProductPairing_apply]

/-- The global pairing is nondegenerate on the left. -/
theorem restrictedTateKerWeilPairing_injective :
    Function.Injective φ.restrictedTateKerWeilPairing := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.restrictedProductPairing_injective _ _ fun v ↦
    (φ.placeTateKerWeilPairing_bijective v).1

/-- The global pairing is nondegenerate on the right. -/
theorem restrictedTateKerWeilPairing_flip_injective :
    Function.Injective φ.restrictedTateKerWeilPairing.flip := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.restrictedProductPairing_flip_injective _ _
    φ.placeTateKerWeilPairing_flip_injective

/-- **The product of the local conditions is an exact annihilator.** Under the global pairing,
the elements of `P¹(E₁[φ])` lying in the local condition of `φ` at every place form the exact
annihilator of the elements of `P¹(E₂[φ̂])` lying in the local condition of `φ̂` at every
place. -/
theorem integralAddSubgroup_eq_ker_compl₂_restrictedTateKerWeilPairing_subtype :
    integralAddSubgroup (fun v : GlobalNumberFields.Place K ↦
        (φ.baseChange v.Completion).localKummerCondition) =
      (φ.restrictedTateKerWeilPairing.compl₂ (integralAddSubgroup
        fun v : GlobalNumberFields.Place K ↦
          (φ.baseChange v.Completion).dual.localKummerCondition).subtype).ker := by
  rw [restrictedTateKerWeilPairing, ← integralAddSubgroupOf_self, ← integralAddSubgroupOf_self]
  exact AddMonoidHom.integralAddSubgroupOf_eq_ker_compl₂_restrictedProductPairing_subtype _ _
    φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype

variable (τ : ∀ v : GlobalNumberFields.Place K,
  SeparableClosure K →ₐ[K] SeparableClosure v.Completion)

/-- **Global reciprocity.** For global classes `c ∈ H¹(K, E₁[φ])` and `d ∈ H¹(K, E₂[φ̂])`, the
local pairings of their restrictions sum to zero over all places of `K`: the localisations of
`H¹(K, E₁[φ])` and `H¹(K, E₂[φ̂])` are orthogonal under the global pairing. -/
theorem restrictedTateKerWeilPairing_restrictedKerLocalization_restrictedDualKerLocalization_eq_zero
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff)
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    φ.restrictedTateKerWeilPairing (φ.restrictedKerLocalization τ c)
      (φ.restrictedDualKerLocalization τ d) = 0 := by
  -- the finitely many places where `c` or `d` fails its local condition
  have hfin := Filter.eventually_cofinite.mp
    ((φ.eventually_kerRes_mem_localKummerCondition τ c).and
      (φ.eventually_dualKerRes_mem_localKummerCondition τ d))
  let S := hfin.toFinset
  have hS (v : GlobalNumberFields.Place K) (hv : v ∉ S) :
      φ.kerRes (τ v) c ∈ (φ.baseChange v.Completion).localKummerCondition ∧
        φ.dualKerRes (τ v) d ∈ (φ.baseChange v.Completion).dual.localKummerCondition := by
    simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hv
  rw [restrictedTateKerWeilPairing_apply, finsum_eq_sum_of_support_subset (s := S) _ fun v hv ↦
    by_contra fun hvS ↦ hv ?_]
  · simpa only [restrictedKerLocalization_apply, restrictedDualKerLocalization_apply] using
      φ.sum_placeTateKerWeilPairing_eq_zero τ S (fun v hv ↦ (hS v hv).1) fun v hv ↦ (hS v hv).2
  · simpa only [restrictedKerLocalization_apply, restrictedDualKerLocalization_apply] using
      φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v (hS v hvS).1 (hS v hvS).2

end TauCeti.Isogeny
