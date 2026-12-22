/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion

/-!
# Connectivity of the inclusion `RPⁿ ⊆ RPⁿ⁺¹`

The inclusion `TauCeti.RealProjectiveSpace.inclusion n : RPⁿ → RPⁿ⁺¹` is the inclusion of the
`n`-skeleton of the CW structure of `RPⁿ⁺¹`
(`TauCeti.RealProjectiveSpace.skeletonLT_eq_range_inclusion`). The inclusion of the `n`-skeleton
is `n`-connected, hence so is the inclusion `RPⁿ → RPⁿ⁺¹`
(`TauCeti.RealProjectiveSpace.isNConnected_inclusion`), and restricting cohomology classes from
`RPⁿ⁺¹` to `RPⁿ` is injective in every degree `m ≤ n`, with any coefficients
(`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_inclusion`).

The injectivity of restriction carries nonzero cup products from `RPⁿ` up to `RPⁿ⁺¹`, and down
again in degrees at most `n`, in the computation of the mod `2` cohomology ring of `RPᴺ`.

## Main declarations

* `TauCeti.RealProjectiveSpace.isNConnected_inclusion`: the inclusion is `n`-connected.
* `TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_inclusion`: restriction from `RPⁿ⁺¹` to
  `RPⁿ` is injective on cohomology in degrees `m ≤ n`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollary 4.12.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- **The inclusion `RPⁿ → RPⁿ⁺¹` is `n`-connected**: it is the inclusion of the `n`-skeleton of
the CW structure of `RPⁿ⁺¹`. -/
theorem isNConnected_inclusion : (inclusion n).IsNConnected n :=
  letI := cwComplex (n + 1)
  isNConnected_of_range_eq_skeletonLT (isClosedEmbedding_inclusion n).isEmbedding rfl
    (skeletonLT_eq_range_inclusion n).symm

/-- **Restriction from `RPⁿ⁺¹` to `RPⁿ` is injective on cohomology up to degree `n`**: for every
coefficient ring `R`, every `R`-module `M` and every `m ≤ n`, the inclusion `RPⁿ → RPⁿ⁺¹` induces a
monomorphism `Hᵐ(RPⁿ⁺¹; M) → Hᵐ(RPⁿ; M)`. -/
theorem mono_singularCohomologyMap_inclusion (R : Type) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ} (hm : m ≤ n) :
    Mono (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (inclusion n)) m) :=
  (isNConnected_inclusion n).mono_singularCohomologyMap R k M hm

end TauCeti.RealProjectiveSpace
