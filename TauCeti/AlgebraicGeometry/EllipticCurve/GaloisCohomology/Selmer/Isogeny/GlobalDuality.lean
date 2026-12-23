/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.RestrictedLocalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Place
public import TauCeti.Topology.Algebra.RestrictedProduct.Pairing
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Topology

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

With the restricted-product topology of the discrete local groups, the pairing also represents
continuous characters and identifies double annihilators:

* every continuous homomorphism from one restricted product to `ℤ/n` is pairing with a unique
  element of the other, and pairing with a fixed element is continuous;
* consequently a closed subgroup of either restricted product is the annihilator of its
  annihilator.

Poitou–Tate duality for `E₁[φ]` adds that the localisation of `H¹(K, E₁[φ])` is the exact
annihilator of the localisation of `H¹(K, E₂[φ̂])` under this pairing. Reciprocity is the
inclusion of the former in the latter's annihilator. Since both localisation images are closed
(`TauCeti.Isogeny.isClosed_range_restrictedKerLocalization`), the double-annihilator theorem shows
that this statement is equivalent to its mirror image, in which the roles of `E₁[φ]` and
`E₂[φ̂]` are exchanged. The reverse inclusion itself, the remaining input of Poitou–Tate duality,
is not proved here.

## Main definitions

All in the namespace `TauCeti.Isogeny`:

* `restrictedTateKerWeilPairing`: the sum of the local pairings over all places.

## Main results

All in the namespace `TauCeti.Isogeny`:

* `restrictedTateKerWeilPairing_injective`, `restrictedTateKerWeilPairing_flip_injective`:
  nondegeneracy.
* `integralAddSubgroup_eq_ker_compl₂_restrictedTateKerWeilPairing_subtype`,
  `integralAddSubgroup_dual_eq_ker_compl₂_restrictedTateKerWeilPairing_flip_subtype`: the
  products of the local conditions of `φ` and of `φ̂` are each other's exact annihilators.
* `restrictedTateKerWeilPairing_restrictedKerLocalization_restrictedDualKerLocalization_eq_zero`:
  global reciprocity.
* `exists_restrictedTateKerWeilPairing_eq_of_continuous`,
  `exists_restrictedTateKerWeilPairing_flip_eq_of_continuous`: every continuous homomorphism
  from one restricted product to `ℤ/deg φ` is pairing with an element of the other.
* `mem_of_forall_restrictedTateKerWeilPairing_eq_zero`,
  `mem_of_forall_restrictedTateKerWeilPairing_flip_eq_zero`: closed subgroups are their own
  double annihilators.
* `range_restrictedKerLocalization_eq_ker_compl₂_iff`: the two sides of Poitou–Tate exactness
  for `E₁[φ]` are equivalent.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, §4, Theorem 4.10 and its proof.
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

-- The body is exposed because importing modules cannot be kernel-checked otherwise, even when
-- they only use the lemmas below: the body contains auxiliary proofs private to this module
-- (`restrictedTateKerWeilPairing._proof_1` and others, from the implicit proofs inside its type),
-- and the kernel may unfold the definition while checking a defeq. Without `@[expose]`, the
-- private theorem `exists_mem_selmerGroup_relaxedAt_of_forall_eq_zero` in
-- `TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Comparison` fails with
-- `(kernel) unknown constant ...restrictedTateKerWeilPairing._proof_1` at its final step, which
-- rewrites with `restrictedTateKerWeilPairing_single_right`.
/-- **The global duality pairing.** The sum over all places `v` of `K` of the local Tate pairings
`H¹(K_v, E₁[φ]) × H¹(K_v, E₂[φ̂]) → ℤ/deg φ` (`placeTateKerWeilPairing`), as a pairing of the
restricted products of the local cohomology groups relative to the local Kummer conditions of
`φ` and of `φ̂`. The sum is finite since the local conditions are orthogonal. -/
@[expose] def restrictedTateKerWeilPairing :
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

/-- Pairing with an element supported at the place `v` is the local pairing at `v`. -/
@[simp]
theorem restrictedTateKerWeilPairing_single_right [DecidableEq (GlobalNumberFields.Place K)]
    (x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set _)])
    (v : GlobalNumberFields.Place K)
    (b : H1 (AbsoluteGaloisGroup v.Completion)
      (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff) :
    φ.restrictedTateKerWeilPairing x (RestrictedProduct.single _ v b) =
      φ.placeTateKerWeilPairing v (x v) b := by
  rw [restrictedTateKerWeilPairing, AddMonoidHom.restrictedProductPairing_single_right]

/-- Pairing an element supported at the place `v` is the local pairing at `v`. -/
@[simp]
theorem restrictedTateKerWeilPairing_single_left [DecidableEq (GlobalNumberFields.Place K)]
    (v : GlobalNumberFields.Place K)
    (a : H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff)
    (y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)]) :
    φ.restrictedTateKerWeilPairing (RestrictedProduct.single _ v a) y =
      φ.placeTateKerWeilPairing v a (y v) := by
  rw [restrictedTateKerWeilPairing, AddMonoidHom.restrictedProductPairing_single_left]

/-- If `x` and `y` satisfy the local conditions of `φ` and of `φ̂` at every place outside a finite
set `S`, their global pairing is the sum of their local pairings at the places of `S`. -/
theorem restrictedTateKerWeilPairing_eq_sum (S : Finset (GlobalNumberFields.Place K))
    (x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set _)])
    (y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)])
    (hx : ∀ v ∉ S, x v ∈ (φ.baseChange v.Completion).localKummerCondition)
    (hy : ∀ v ∉ S, y v ∈ (φ.baseChange v.Completion).dual.localKummerCondition) :
    φ.restrictedTateKerWeilPairing x y = ∑ v ∈ S, φ.placeTateKerWeilPairing v (x v) (y v) := by
  rw [restrictedTateKerWeilPairing_apply]
  exact finsum_eq_sum_of_support_subset _ fun v hv ↦ by_contra fun hvS ↦ Function.mem_support.mp hv
    (φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v (hx v hvS) (hy v hvS))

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

/-! ### Continuous characters and double annihilators -/

/-- The global pairing with the two restricted products exchanged is the restricted pairing of
the flipped local pairings. -/
private theorem restrictedTateKerWeilPairing_flip_eq :
    φ.restrictedTateKerWeilPairing.flip =
      AddMonoidHom.restrictedProductPairing (fun v ↦ (φ.placeTateKerWeilPairing v).flip)
        (Filter.Eventually.of_forall fun v _ hb _ ha ↦
          φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v ha hb) := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.restrictedProductPairing_flip _ _ _

/-- **The product of the dual local conditions is an exact annihilator.** Under the global
pairing, the elements of `P¹(E₂[φ̂])` lying in the local condition of `φ̂` at every place form the
exact annihilator of the elements of `P¹(E₁[φ])` lying in the local condition of `φ` at every
place. -/
theorem integralAddSubgroup_dual_eq_ker_compl₂_restrictedTateKerWeilPairing_flip_subtype :
    integralAddSubgroup (fun v : GlobalNumberFields.Place K ↦
        (φ.baseChange v.Completion).dual.localKummerCondition) =
      (φ.restrictedTateKerWeilPairing.flip.compl₂ (integralAddSubgroup
        fun v : GlobalNumberFields.Place K ↦
          (φ.baseChange v.Completion).localKummerCondition).subtype).ker := by
  rw [restrictedTateKerWeilPairing_flip_eq, ← integralAddSubgroupOf_self,
    ← integralAddSubgroupOf_self]
  exact AddMonoidHom.integralAddSubgroupOf_eq_ker_compl₂_restrictedProductPairing_subtype _ _
    φ.dual_localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_flip_subtype

/-- Pairing with a fixed element of `P¹(E₁[φ])` is a continuous homomorphism on `P¹(E₂[φ̂])`. -/
theorem continuous_restrictedTateKerWeilPairing_apply
    (x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff))]) :
    Continuous (φ.restrictedTateKerWeilPairing x) := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.continuous_restrictedProductPairing_apply _ _
    (fun _ _ ↦ continuous_of_discreteTopology) x

/-- Pairing with a fixed element of `P¹(E₂[φ̂])` is a continuous homomorphism on `P¹(E₁[φ])`. -/
theorem continuous_restrictedTateKerWeilPairing_flip_apply
    (y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff))]) :
    Continuous (φ.restrictedTateKerWeilPairing.flip y) := by
  rw [restrictedTateKerWeilPairing_flip_eq]
  exact AddMonoidHom.continuous_restrictedProductPairing_apply _ _
    (fun _ _ ↦ continuous_of_discreteTopology) y

/-- **Continuous characters of `P¹(E₂[φ̂])` come from `P¹(E₁[φ])`.** Every continuous
homomorphism `P¹(E₂[φ̂]) → ℤ/deg φ` is pairing with an element of `P¹(E₁[φ])` under the global
pairing; that element is unique by `restrictedTateKerWeilPairing_injective`. -/
theorem exists_restrictedTateKerWeilPairing_eq_of_continuous
    (χ : (Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff))]) →+ ZMod φ.degree)
    (hχ : Continuous χ) :
    ∃ x, φ.restrictedTateKerWeilPairing x = χ := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.exists_restrictedProductPairing_eq_of_continuous _ _
    (fun v ↦ (φ.placeTateKerWeilPairing_bijective v).2)
    (.of_forall fun v ↦
      (φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype v).ge) χ hχ

/-- **Continuous characters of `P¹(E₁[φ])` come from `P¹(E₂[φ̂])`.** Every continuous
homomorphism `P¹(E₁[φ]) → ℤ/deg φ` is pairing with an element of `P¹(E₂[φ̂])` under the global
pairing; that element is unique by `restrictedTateKerWeilPairing_flip_injective`. -/
theorem exists_restrictedTateKerWeilPairing_flip_eq_of_continuous
    (χ : (Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff))]) →+ ZMod φ.degree)
    (hχ : Continuous χ) :
    ∃ y, φ.restrictedTateKerWeilPairing.flip y = χ := by
  rw [restrictedTateKerWeilPairing_flip_eq]
  exact AddMonoidHom.exists_restrictedProductPairing_eq_of_continuous _ _
    φ.placeTateKerWeilPairing_flip_surjective
    (.of_forall fun v ↦
      (φ.dual_localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_flip_subtype v).ge) χ hχ

/-! ### Double annihilators -/

/-- **Double annihilators in `P¹(E₁[φ])`.** Let `H` be a closed subgroup of `P¹(E₁[φ])`. An
element of `P¹(E₁[φ])` pairing to zero with every element of `P¹(E₂[φ̂])` orthogonal to `H` lies
in `H`: the subgroup `H` is the annihilator of its annihilator. -/
theorem mem_of_forall_restrictedTateKerWeilPairing_eq_zero
    {H : AddSubgroup (Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff))])}
    (hH : IsClosed (SetLike.coe H))
    {x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff))]}
    (hx : ∀ y, (∀ a ∈ H, φ.restrictedTateKerWeilPairing a y = 0) →
      φ.restrictedTateKerWeilPairing x y = 0) :
    x ∈ H := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  rw [restrictedTateKerWeilPairing] at hx
  refine AddMonoidHom.mem_of_forall_restrictedProductPairing_eq_zero φ.placeTateKerWeilPairing _
    (fun v ↦ ?_) φ.placeTateKerWeilPairing_flip_surjective
    (.of_forall fun v ↦
      (φ.dual_localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_flip_subtype v).ge) hH hx
  exact φ.degree_nsmul_H1_kerCoeff_baseChange_eq_zero

/-- **Double annihilators in `P¹(E₂[φ̂])`.** Let `H` be a closed subgroup of `P¹(E₂[φ̂])`. An
element of `P¹(E₂[φ̂])` pairing to zero with every element of `P¹(E₁[φ])` orthogonal to `H` lies
in `H`: the subgroup `H` is the annihilator of its annihilator. -/
theorem mem_of_forall_restrictedTateKerWeilPairing_flip_eq_zero
    {H : AddSubgroup (Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff))])}
    (hH : IsClosed (SetLike.coe H))
    {y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff))]}
    (hy : ∀ x, (∀ b ∈ H, φ.restrictedTateKerWeilPairing.flip b x = 0) →
      φ.restrictedTateKerWeilPairing.flip y x = 0) :
    y ∈ H := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  rw [restrictedTateKerWeilPairing_flip_eq] at hy
  refine AddMonoidHom.mem_of_forall_restrictedProductPairing_eq_zero
    (fun v ↦ (φ.placeTateKerWeilPairing v).flip) _ (fun v ↦ ?_)
    (fun v ↦ (φ.placeTateKerWeilPairing_bijective v).2)
    (.of_forall fun v ↦
      (φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype v).ge) hH hy
  exact φ.degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero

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
  rw [restrictedTateKerWeilPairing_eq_sum φ S _ _
    (fun v hv ↦ by rw [restrictedKerLocalization_apply]; exact (hS v hv).1)
    fun v hv ↦ by rw [restrictedDualKerLocalization_apply]; exact (hS v hv).2]
  simpa only [restrictedKerLocalization_apply, restrictedDualKerLocalization_apply] using
    φ.sum_placeTateKerWeilPairing_eq_zero τ S (fun v hv ↦ (hS v hv).1) fun v hv ↦ (hS v hv).2

/-! ### Poitou–Tate exactness on either side -/

/-- **The two halves of Poitou–Tate exactness for `E₁[φ]` are equivalent.** The localisation
image of `H¹(K, E₁[φ])` is the exact annihilator of the localisation image of `H¹(K, E₂[φ̂])` under
the global pairing if and only if the localisation image of `H¹(K, E₂[φ̂])` is the exact annihilator
of that of `H¹(K, E₁[φ])`. -/
theorem range_restrictedKerLocalization_eq_ker_compl₂_iff :
    (φ.restrictedKerLocalization τ).range =
        (φ.restrictedTateKerWeilPairing.compl₂ (φ.restrictedDualKerLocalization τ)).ker ↔
      (φ.restrictedDualKerLocalization τ).range =
        (φ.restrictedTateKerWeilPairing.flip.compl₂ (φ.restrictedKerLocalization τ)).ker := by
  have hrec (c d) :=
    restrictedTateKerWeilPairing_restrictedKerLocalization_restrictedDualKerLocalization_eq_zero
      φ τ c d
  constructor
  · intro h
    refine le_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨d, rfl⟩
      ext c
      exact hrec c d
    · refine φ.mem_of_forall_restrictedTateKerWeilPairing_flip_eq_zero
        (by rw [AddMonoidHom.coe_range]; exact φ.isClosed_range_restrictedDualKerLocalization τ)
        fun x hx ↦ ?_
      have hxmem : x ∈ (φ.restrictedKerLocalization τ).range := by
        rw [h]
        ext d
        exact hx _ ⟨d, rfl⟩
      obtain ⟨c, rfl⟩ := hxmem
      exact DFunLike.congr_fun hy c
  · intro h
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨c, rfl⟩
      ext d
      exact hrec c d
    · refine φ.mem_of_forall_restrictedTateKerWeilPairing_eq_zero
        (by rw [AddMonoidHom.coe_range]; exact φ.isClosed_range_restrictedKerLocalization τ)
        fun y hy ↦ ?_
      have hymem : y ∈ (φ.restrictedDualKerLocalization τ).range := by
        rw [h]
        ext c
        exact hy _ ⟨c, rfl⟩
      obtain ⟨d, rfl⟩ := hymem
      exact DFunLike.congr_fun hx d

end TauCeti.Isogeny
