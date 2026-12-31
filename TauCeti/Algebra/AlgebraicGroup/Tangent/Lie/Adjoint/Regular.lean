/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Orbit
public import TauCeti.Algebra.Lie.Killing.Regular

/-!
# Regular elements of the Lie algebra of an affine group

Let `G = Spec H` be a finite-type affine group over a field `k` of characteristic zero, with Lie
algebra `𝔤`. An element `x ∈ 𝔤` is regular (`LieAlgebra.IsCentralizerRegular`) when its
centralizer `ker (ad x)` in `𝔤` has minimal dimension. By Cartier's theorem the scheme-theoretic
centralizer `C_G(x)` is smooth with Lie algebra `ker (ad x)`, so `dim C_G(x) = dim ker (ad x)`
(`TauCeti.ringKrullDim_quotient_centralizerHopfIdeal`). Hence the regular elements are exactly
the elements whose group centralizer `C_G(x)` has minimal dimension
(`Module.Dual.isCentralizerRegular_iff_forall_ringKrullDim_le`). Dimensions are Krull dimensions of
coordinate rings.

In positive characteristic a centralizer can be nonreduced, its Lie algebra can be larger than its
dimension, and the two notions need not agree; the comparison is stated in characteristic zero.

When moreover `k` is algebraically closed and `𝔤` has nondegenerate Killing form, a regular
element has an adjoint orbit of dimension `dim 𝔤 - rank 𝔤`, the dimension of the nilpotent cone
(`TauCeti.ringKrullDim_quotient_nilpotentConeIdeal`), while the centralizer of an element that is
not regular has dimension at least `rank 𝔤 + 2`
(`LieAlgebra.rank_add_two_le_finrank_ker_ad_of_not_isCentralizerRegular`). So the adjoint orbit
of an element that is not regular has dimension at most `dim 𝔤 - rank 𝔤 - 2`
(`Module.Dual.topologicalKrullDim_range_projectiveOrbitMap_mk_one_add_two_le`): a nonregular
nilpotent orbit has codimension at least two in the nilpotent cone.

## Main results

* `Module.Dual.isCentralizerRegular_iff_forall_ringKrullDim_le`: in characteristic zero,
  `x ∈ 𝔤` is regular exactly when `C_G(x)` has minimal dimension among the centralizers `C_G(y)`.
* `Module.Dual.topologicalKrullDim_range_projectiveOrbitMap_mk_one_add_two_le`: for `𝔤` with
  nondegenerate Killing form over an algebraically closed field of characteristic zero, the
  adjoint orbit of an element that is not regular has dimension at most `dim 𝔤 - rank 𝔤 - 2`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §1.3 and Chapter 4.
-/

public section

open TauCeti

namespace Module.Dual

universe u

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **Regular elements have centralizers of minimal dimension.** Over a field of characteristic
zero, an element `x` of the Lie algebra of a finite-type affine group `G` is regular, in the sense
that `ker (ad x)` has minimal dimension, exactly when its centralizer `C_G(x)` has minimal dimension
among the centralizers of elements of the Lie algebra. -/
theorem isCentralizerRegular_iff_forall_ringKrullDim_le
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    LieAlgebra.IsCentralizerRegular k x ↔
      ∀ y : Module.Dual k (Bialgebra.CotangentSpace k H),
        ringKrullDim (H ⧸ (centralizerHopfIdeal H x).toIdeal) ≤
          ringKrullDim (H ⧸ (centralizerHopfIdeal H y).toIdeal) := by
  simp only [LieAlgebra.isCentralizerRegular_iff_forall_finrank_ker_le,
    ringKrullDim_quotient_centralizerHopfIdeal, Nat.cast_le]

attribute [local instance] Derivation.adjointComodule Comodule.prodTrivial

/-- **Adjoint orbits of nonregular elements have codimension at least two.** For an affine group
`G` of finite type over an algebraically closed field of characteristic zero whose Lie algebra `𝔤`
has nondegenerate Killing form, the adjoint orbit of an element `x` that is not regular has
dimension at most `dim 𝔤 - rank 𝔤 - 2`. Regular orbits, and the nilpotent cone, have dimension
`dim 𝔤 - rank 𝔤`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_mk_one_add_two_le [IsAlgClosed k]
    [LieAlgebra.IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]
    {x : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : ¬ LieAlgebra.IsCentralizerRegular k x) :
    topologicalKrullDim (Set.range (Comodule.projectiveOrbitMap (H := H)
        ((x, 1) : Module.Dual k (Bialgebra.CotangentSpace k H) × k)
        (Module.isUnimodular_mk_one x))) + 2 ≤
      (Module.finrank k (Module.Dual k (Bialgebra.CotangentSpace k H)) -
        LieAlgebra.rank k (Module.Dual k (Bialgebra.CotangentSpace k H)) : ℕ) := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range_ad]
  have hker := LieAlgebra.rank_add_two_le_finrank_ker_ad_of_not_isCentralizerRegular hx
  have hsum :=
    (LieAlgebra.ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) x).finrank_range_add_finrank_ker
  norm_cast
  omega

end Module.Dual
