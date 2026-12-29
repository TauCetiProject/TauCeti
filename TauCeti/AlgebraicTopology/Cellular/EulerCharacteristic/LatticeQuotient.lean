/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus

/-!
# The Euler characteristic of a lattice quotient

Let `L : Submodule ℤ E` be a full lattice, `IsZLattice ℝ L`, in a finite-dimensional real normed
space `E`, and let `E / L` be the orbit space `AddAction.orbitRel.Quotient L E` of translation by
`L`. The circle coordinates of a lattice basis identify `E / L` with a product of circles
(`Module.Basis.orbitRelQuotientLatticeEquiv`), so `E / L` has finite CW type
(`Submodule.instFiniteCWTypeOrbitRelQuotient`). When `E` is nonzero there is at least one circle
factor, so the Euler characteristic of `E / L` is zero (`Submodule.eulerChar_orbitRelQuotient`) and
its genus is one (`Submodule.genus_orbitRelQuotient`). For `E = 0` the quotient is a point, of
Euler characteristic one.

For a lattice `L` in `ℂ` the quotient `ℂ / L` is a complex torus, a compact connected Riemann
surface with the charts of the orbit projection. The vanishing of its Euler characteristic is the
input `χ(Y) = 0` of the Riemann–Hurwitz statements over a target of genus one in the namespace
`TauCeti.RiemannSurface`, such as `FiniteHolomorphicMap.eulerChar_eq_neg_ramificationDegree` and
`FiniteHolomorphicMap.isCoveringMap_and_genus_eq_one_and_singularity_eq_zero_of_le_zero`: a
compact holomorphic curve projecting onto the torus `ℂ / L` and satisfying the adjunction
inequality `2 g - 2 + 2 δ ≤ 0` is an unbranched cover of it.

The same statements hold for the coset space `E ⧸ Λ` of an additive subgroup `Λ` that is a full
lattice, which is homeomorphic to the orbit space.

## Main results

* `Submodule.instFiniteCWTypeOrbitRelQuotient`: the quotient `E / L` has finite CW type.
* `Submodule.eulerChar_orbitRelQuotient`: `χ(E / L) = 0` for nonzero `E`.
* `Submodule.genus_orbitRelQuotient`: the topological genus of `E / L` is one for nonzero `E`.
* `AddSubgroup.instFiniteCWTypeQuotient`, `AddSubgroup.eulerChar_quotient`,
  `AddSubgroup.genus_quotient`: the same for the coset space `E ⧸ Λ` of a full lattice `Λ`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, the Euler characteristic after Theorem 2.44.
* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Section 1.1.
-/

public section

open Module TauCeti

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- **A lattice quotient has finite CW type.** The circle coordinates of a lattice basis are a
homeomorphism from `E / L` onto a product of circles. -/
instance instFiniteCWTypeOrbitRelQuotient : FiniteCWType (AddAction.orbitRel.Quotient L E) :=
  (Free.chooseBasis ℤ L).orbitRelQuotientLatticeEquiv.toHomeomorph.finiteCWType

/-- **The Euler characteristic of a lattice quotient.** For a full lattice `L` in a nonzero
finite-dimensional real normed space `E`, the quotient `E / L` is a torus of positive dimension, so
its Euler characteristic is zero. In particular a complex torus `ℂ / L` has `χ = 0`. -/
@[simp]
theorem eulerChar_orbitRelQuotient [Nontrivial E] :
    eulerChar (AddAction.orbitRel.Quotient L E) = 0 := by
  -- A basis of `L` has `finrank ℤ L = finrank ℝ E > 0` elements, one per circle factor.
  have : Nonempty (Free.ChooseBasisIndex ℤ L) := by
    rw [← Fintype.card_pos_iff, ← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
    exact finrank_pos
  rw [(Free.chooseBasis ℤ L).orbitRelQuotientLatticeEquiv.toHomeomorph.eulerChar_eq]
  exact eulerChar_torus _

/-- **The genus of a lattice quotient.** For a full lattice `L` in a nonzero finite-dimensional
real normed space `E`, the topological genus of `E / L` is one. In particular a complex torus
`ℂ / L` has genus one. -/
@[simp]
theorem genus_orbitRelQuotient [Nontrivial E] :
    RiemannSurface.genus (AddAction.orbitRel.Quotient L E) = 1 :=
  RiemannSurface.genus_eq_of_eulerChar_eq (by rw [eulerChar_orbitRelQuotient]; norm_num)

end Submodule

namespace AddSubgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Λ : AddSubgroup E) [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]

/-- **The coset space of a lattice has finite CW type**: it is homeomorphic to the orbit space. -/
instance instFiniteCWTypeQuotient : FiniteCWType (E ⧸ Λ) :=
  -- The quotient by `Λ` is the quotient module by `Λ.toIntSubmodule`, with the same topology.
  Λ.toIntSubmodule.orbitRelQuotientContinuousAddEquiv.symm.toHomeomorph.finiteCWType

/-- **The Euler characteristic of the coset space of a lattice** in a nonzero real normed space is
zero. -/
@[simp]
theorem eulerChar_quotient [Nontrivial E] : eulerChar (E ⧸ Λ) = 0 := by
  -- The coset space `E ⧸ Λ` is by definition the quotient module `E ⧸ Λ.toIntSubmodule`, with the
  -- same topology, so the homeomorphism from the orbit space applies to it.
  have : FiniteCWType (E ⧸ Λ.toIntSubmodule) := Λ.instFiniteCWTypeQuotient
  exact Λ.toIntSubmodule.orbitRelQuotientContinuousAddEquiv.toHomeomorph.eulerChar_eq.symm.trans
    Λ.toIntSubmodule.eulerChar_orbitRelQuotient

/-- **The genus of the coset space of a lattice** in a nonzero real normed space is one. In
particular a complex torus `ℂ ⧸ Λ` has genus one. -/
@[simp]
theorem genus_quotient [Nontrivial E] : RiemannSurface.genus (E ⧸ Λ) = 1 :=
  RiemannSurface.genus_eq_of_eulerChar_eq (by rw [eulerChar_quotient]; norm_num)

end AddSubgroup
