/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Representation.GeometricSemisimplePoint
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.FiniteSubgroup
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.BaseChange

/-!
# Geometric points of linearly reductive groups in positive characteristic are semisimple

Let `G` be a linearly reductive affine group of finite type over a field of characteristic
`p > 0`. A unipotent point of `G` has order a power of `p`, while linear reductivity forces the
order of every point of finite order to be prime to `p`; so `G` has no nontrivial unipotent
geometric point, that is, every geometric point of `G` is semisimple.

The statement over a perfect field, for rational points, is
`TauCeti.HopfAlgebra.isSemisimplePoint_of_isLinearlyReductive_of_charP`. Linear reductivity
ascends to the algebraic closure, which gives the statement for geometric points over an
arbitrary field of characteristic `p`.

## Main declarations

* `TauCeti.linearlyReductiveCommHopfAlgProperty.geometricallySemisimplePoints`: in characteristic
  `p`, every geometric point of a linearly reductive group of finite type is semisimple.

## References

* M. Nagata, *Complete reducibility of rational representations of a matric group*,
  J. Math. Kyoto Univ. 1 (1961), 87--99.
* M. Kohls, *A user friendly proof of Nagata's characterization of linearly reductive groups in
  positive characteristics*, Linear Multilinear Algebra 59 (2011), 271--278.
* J. S. Milne, *Algebraic Groups* (2017), §12.g.
-/

public section

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- **In characteristic `p`, every geometric point of a linearly reductive affine group of
finite type is semisimple.** Linear reductivity ascends to the algebraic closure, where every
rational point of a linearly reductive group is semisimple. -/
theorem linearlyReductiveCommHopfAlgProperty.geometricallySemisimplePoints
    (p : ℕ) [Fact p.Prime] [CharP k p] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (hH : linearlyReductiveCommHopfAlgProperty k H) :
    geometricallySemisimplePointsCommHopfAlgProperty k H := by
  let K := AlgebraicClosure k
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  rw [geometricallySemisimplePointsCommHopfAlgProperty_iff]
  intro g
  exact (HopfAlgebra.isSemisimplePoint_baseChangePointsMulEquiv_iff (K := K) g).mp
    (HopfAlgebra.isSemisimplePoint_of_isLinearlyReductive_of_charP p
      ((linearlyReductiveCommHopfAlgProperty_iff K _).mp (hH.baseChange K)) _)

end TauCeti
