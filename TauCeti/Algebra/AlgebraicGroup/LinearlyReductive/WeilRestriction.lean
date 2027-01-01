/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.Product
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Property

/-!
# Weil restriction of linearly reductive groups

Let `L / k` be a finite separable field extension and `G` an affine group of finite type over `L`.
The Weil restriction `Res_{L/k} G` is linearly reductive if and only if `G` is. This is an instance
of the criterion `TauCeti.FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff`, because linear
reductivity is invariant under extension of the ground field and a finite product is linearly
reductive if and only if every factor is. In contrast to
`TauCeti.reductiveCommHopfAlgProperty.weilRestriction_iff` this includes disconnected groups.

## Main result

* `TauCeti.linearlyReductiveCommHopfAlgProperty.weilRestriction_iff`: `Res_{L/k} G` is linearly
  reductive if and only if `G` is.
-/

public section

open CategoryTheory

namespace TauCeti.linearlyReductiveCommHopfAlgProperty

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Algebra.IsSeparable k L]

/-- **The Weil restriction of an affine group along a finite separable field extension is linearly
reductive if and only if the group is.** -/
theorem weilRestriction_iff (H : FiniteTypeCommHopfAlgCat.{u, u} L) :
    linearlyReductiveCommHopfAlgProperty k (.of k (Algebra.WeilRestriction k L H)) ↔
      linearlyReductiveCommHopfAlgProperty L H.obj :=
  FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff
    (fun F _ ↦ (linearlyReductiveCommHopfAlgProperty F).inverseImage
      (finiteTypeCommHopfAlgProperty F).ι)
    (fun _ E _ _ _ X ↦ linearlyReductiveCommHopfAlgProperty_baseChange_iff E X.obj)
    (fun F _ _ _ X ↦ by
      rw [ObjectProperty.prop_inverseImage_iff, ObjectProperty.ι_obj,
        FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj]
      exact iteratedTensorProduct_iff) H

end TauCeti.linearlyReductiveCommHopfAlgProperty
