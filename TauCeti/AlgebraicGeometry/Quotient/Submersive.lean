/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.QuotientMap
public import TauCeti.AlgebraicGeometry.Quotient.ComoduleAlgebra
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.QuotientMap

/-!
# Universal submersiveness of the affine quotient by a linearly reductive group

Let `G = Spec H` be a linearly reductive affine monoid scheme over a field, acting on an affine
scheme `X = Spec A`. The quotient morphism `X ⟶ X // G = Spec A^{co H}` is universally submersive:
after every base change `T ⟶ X // G`, for an arbitrary scheme `T`, the map from `X ×_{X // G} T` to
`T` is a topological quotient map. The scheme `X` can be nonreduced and reducible, and it need not
be of finite type.

Linear reductivity cannot be omitted. For the additive group acting on `SL₂` by translations by
unipotent upper triangular matrices, the affine quotient is `𝔸²`, and the image of `SL₂` misses the
origin.

## Main results

* `TauCeti.ComoduleAlgebra.AffineQuotient.universally_isQuotientMap_projection`: the quotient
  morphism is universally submersive.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, Definition 0.6 and Chapter 1, §2, Theorem 1.1.
* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Adv. Math. **26** (1977), 225–274,
  Theorem 3.
-/

public section

open AlgebraicGeometry

namespace TauCeti.ComoduleAlgebra.AffineQuotient

universe u v

/-- **The affine quotient by a linearly reductive group is universally submersive**: every base
change of the quotient morphism `X ⟶ X // G` is a quotient map of topological spaces. -/
theorem universally_isQuotientMap_projection {k : Type v} {H A : Type u} [Field k]
    [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
    (hH : Coalgebra.IsLinearlyReductive.{v, u, v} k H) :
    (topologically @Topology.IsQuotientMap).universally (projection k H A) := by
  rw [projection_def]
  exact universally_isQuotientMap_specAlgebraMap fun B _ _ ↦
    isQuotientMap_comap_algebraMap_baseChange B hH

end TauCeti.ComoduleAlgebra.AffineQuotient
