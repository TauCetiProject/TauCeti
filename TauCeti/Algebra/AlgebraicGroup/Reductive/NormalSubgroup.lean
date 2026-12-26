/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.NormalSubgroup
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Normal closed subgroups of reductive groups

A smooth geometrically connected normal closed subgroup of a reductive affine group is
reductive, over any field and in every characteristic. After extension to an algebraic closure,
the subgroup's unipotent radical is normal in the ambient group, and hence lies in its trivial
unipotent radical. The quotient base-change isomorphism then identifies this with the geometric
radical of the original subgroup.

Smoothness and geometric connectedness of the subgroup remain explicit: normal subgroups of
reductive groups can be non-smooth or disconnected. The theorem applies in particular to the
derived subgroup once its smoothness and geometric connectedness have been established, supplying
the reductivity step toward its semisimplicity.

## References

* A. Borel, *Linear Algebraic Groups*, §14.
* J. S. Milne, *Algebraic Groups* (2017), §19.
-/

public section

open scoped TensorProduct

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A smooth geometrically connected normal closed subgroup of a reductive affine group is
reductive. The quotient of coordinate Hopf algebras represents the closed subgroup. -/
theorem quotient_of_isNormal (hH : reductiveCommHopfAlgProperty k H)
    (I : HopfIdeal k H) (hI : I.IsNormal)
    (hsmooth : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hconnected : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) := by
  let _ : Algebra.Smooth k H := hH.smooth
  let _ : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) :=
    isReduced_of_smooth (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)
  rw [reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation]
    at hH ⊢
  exact ⟨hsmooth, hconnected,
    H.unipotentRadicalDefiningIdeal_baseChange_quotient_eq_augmentation_of_isNormal I hI hH.2.2⟩

end TauCeti.reductiveCommHopfAlgProperty
