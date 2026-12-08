/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.Topology.ComplexProjectiveSpace.Inclusion

/-!
# The inclusion `CPⁿ ⊆ CPⁿ⁺¹` on singular homology

`CPⁿ` is the `(2n + 1)`-skeleton of `CPⁿ⁺¹`, which has a single further cell, of dimension
`2n + 2` (`TauCeti.ComplexProjectiveSpace.skeletonLT_eq_range_inclusion`,
`TauCeti.ComplexProjectiveSpace.skeletonLT_cwComplex_eq_univ`). Attaching it leaves homology
unchanged below degree `2n + 1` (`TauCeti.isIso_singularHomologyMap_of_range_eq_skeletonLT`), and
in degree `2n + 1` both homology groups vanish. So the inclusion induces isomorphisms
`Hₖ(CPⁿ; R) ≅ Hₖ(CPⁿ⁺¹; R)` for every `k ≠ 2n + 2`, with coefficients in any abelian category
with coproducts (`TauCeti.ComplexProjectiveSpace.isIso_singularHomologyMap_inclusion`).

These degreewise isomorphisms are the input for computing the homology of `CP∞` as a colimit,
which is not done here.

The inclusion of a skeleton is as connected as the skeleton's dimension, so the inclusion
`CPⁿ → CPⁿ⁺¹` is `(2n + 1)`-connected (`TauCeti.ComplexProjectiveSpace.isNConnected_inclusion`).
Hence restricting cohomology classes from `CPⁿ⁺¹` to `CPⁿ` is an isomorphism in every degree
`m ≤ 2n`, with any coefficients
(`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_inclusion`). Restriction is a ring
homomorphism, so this carries cup powers on `CPⁿ` up to `CPⁿ⁺¹` in the computation of the
cohomology ring of `CPⁿ`.

## Main results

* `TauCeti.ComplexProjectiveSpace.isIso_singularHomologyMap_inclusion`: `Hₖ(CPⁿ) ≅ Hₖ(CPⁿ⁺¹)` for
  `k ≠ 2n + 2`.
* `TauCeti.ComplexProjectiveSpace.isNConnected_inclusion`: the inclusion is `(2n + 1)`-connected.
* `TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_inclusion`: restriction from
  `CPⁿ⁺¹` to `CPⁿ` is an isomorphism on cohomology in degrees `m ≤ 2n`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Example 0.6, Section 2.2, Lemma 2.34, and Section 4.1, Corollary 4.12.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe v u

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] cwComplex Abelian.hasFiniteBiproducts

variable {n : ℕ} {A : Type u} [Category.{v} A] [HasCoproducts.{0} A] [Abelian A] (R : A)

/-- **`Hₖ(CPⁿ) ≅ Hₖ(CPⁿ⁺¹)` for `k ≠ 2n + 2`.** The inclusion `CPⁿ → CPⁿ⁺¹` induces an
isomorphism on singular homology in every degree other than `2n + 2`, with coefficients in any
abelian category with coproducts: `CPⁿ⁺¹` is `CPⁿ` with one cell of dimension `2n + 2` attached.
In degree `2n + 1` both groups vanish. -/
theorem isIso_singularHomologyMap_inclusion {k : ℕ} (hk : k ≠ 2 * n + 2) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor A k).obj R).map
      (TopCat.ofHom (inclusion n))) := by
  by_cases hk' : k = 2 * n + 1
  · -- In the odd degree `2n + 1` both homology groups vanish.
    have hX := isZero_singularHomology_of_odd (n := n) R (k := k) ⟨n, hk'⟩
    have hY := isZero_singularHomology_of_odd (n := n + 1) R (k := k) ⟨n, hk'⟩
    exact ⟨hY.to_ _, hX.eq_of_src _ _, hY.eq_of_src _ _⟩
  exact isIso_singularHomologyMap_of_range_eq_skeletonLT
    (univ : Set (ComplexProjectiveSpace (n + 1))) R (isClosedEmbedding_inclusion n).isEmbedding
    (skeletonLT_eq_range_inclusion n).symm
    (by rw [show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring]; exact skeletonLT_cwComplex_eq_univ) hk
    (by omega)

variable (n) in
/-- **The inclusion `CPⁿ → CPⁿ⁺¹` is `(2n + 1)`-connected**: it is the inclusion of the
`(2n + 1)`-skeleton of the CW structure of `CPⁿ⁺¹`. -/
theorem isNConnected_inclusion : (inclusion n).IsNConnected (2 * n + 1) :=
  isNConnected_of_range_eq_skeletonLT (isClosedEmbedding_inclusion n).isEmbedding rfl
    (skeletonLT_eq_range_inclusion n).symm

/-- **Restriction from `CPⁿ⁺¹` to `CPⁿ` is an isomorphism on cohomology up to degree `2n`**: for
every coefficient ring `R`, every `R`-module `M` and every `m ≤ 2n`, the inclusion `CPⁿ → CPⁿ⁺¹`
induces an isomorphism `Hᵐ(CPⁿ⁺¹; M) ≅ Hᵐ(CPⁿ; M)`. -/
theorem isIso_singularCohomologyMap_inclusion (R : Type) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ} (hm : m ≤ 2 * n) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (inclusion n)) m) :=
  (isNConnected_inclusion n).isIso_singularCohomologyMap R k M (by omega)

end TauCeti.ComplexProjectiveSpace
