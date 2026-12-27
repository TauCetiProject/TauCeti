/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ScalarTorus
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Central

/-!
# The split centre of the general linear group

Over a field `k`, the largest central split torus of `GLₙ` is its centre, the group of scalar
matrices: the closed subgroup cut out by the kernel of the coordinate map of `t ↦ t • 1`. For
`0 < n` this map is surjective (`TauCeti.GeneralLinear.weightCocharacter_const_one_surjective`), so
the scalar matrices form a copy of `𝔾ₘ`.

## Main declarations

* `TauCeti.GeneralLinear.ker_weightCocharacter_const_one_eq_splitCenterDefiningIdeal`: the image of
  `t ↦ t • 1` is the split centre of `GLₙ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 2.4 and §21.
-/

public section

open scoped LaurentPolynomial

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] (n : ℕ)

/-- **The split centre of `GLₙ` consists of the scalar matrices.** For `n = 0` both are trivial. -/
theorem ker_weightCocharacter_const_one_eq_splitCenterDefiningIdeal :
    HopfIdeal.ker (weightCocharacter (R := k) (N := n) fun _ ↦ 1) =
      FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal
        ⟨coordinateHopfAlgebra k n, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩ := by
  let H : FiniteTypeCommHopfAlgCat k :=
    ⟨coordinateHopfAlgebra k n, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
  have hker := ker_weightCocharacter_const_one n k
  refine le_antisymm (hker.trans_le
    (FiniteTypeCommHopfAlgCat.centerDefiningIdeal_le_splitCenterDefiningIdeal (H := H)))
      (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal_le (H := H) ?_)
  exact HopfIdeal.isCentralSplitTorus_ker (splitTorusCommHopfAlgProperty_laurentPolynomial k)
    (_root_.CommHopfAlgCat.ofHom (weightCocharacter (R := k) (N := n) fun _ ↦ 1))
    ((CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).mono hker.ge)

end TauCeti.GeneralLinear
