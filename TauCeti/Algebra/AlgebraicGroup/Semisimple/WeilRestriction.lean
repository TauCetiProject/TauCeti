/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.Semisimple.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Product
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Property

/-!
# Weil restriction of semisimple groups

Let `L / k` be a finite separable field extension and `G` an affine group of finite type over `L`.
The Weil restriction `Res_{L/k} G` is semisimple if and only if `G` is semisimple. This is an
instance of the criterion `TauCeti.FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff`, because
semisimplicity is invariant under extension of the ground field and a finite product is semisimple
if and only if every factor is.

Separability cannot be dropped: `Res_{L/k} PGL₂` is not semisimple for a nontrivial finite purely
inseparable extension `L / k`.

## Main results

* `TauCeti.semisimpleCommHopfAlgProperty.weilRestriction_iff`: `Res_{L/k} G` is semisimple if and
  only if `G` is.
* `TauCeti.semisimpleCommHopfAlgProperty.iff_of_bialgEquiv_weilRestriction`: the same for a group
  isomorphic to `Res_{L/k} G`.

## References

* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations, and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.3.
* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Algebra.IsSeparable k L]

/-- **The Weil restriction of an affine group along a finite separable field extension is semisimple
if and only if the group is.** -/
theorem semisimpleCommHopfAlgProperty.weilRestriction_iff (H : FiniteTypeCommHopfAlgCat.{u, u} L) :
    semisimpleCommHopfAlgProperty k (.of k (Algebra.WeilRestriction k L H)) ↔
      semisimpleCommHopfAlgProperty L H :=
  FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff semisimpleCommHopfAlgProperty
    (fun _ _ _ _ _ ↦ semisimpleCommHopfAlgProperty.baseChange_iff)
    (fun _ _ _ _ _ ↦ semisimpleCommHopfAlgProperty.iteratedTensorProduct_iff) H

/-- An affine group over `k` that is isomorphic to the Weil restriction of an affine group `G` along
a finite separable field extension is semisimple if and only if `G` is. -/
theorem semisimpleCommHopfAlgProperty.iff_of_bialgEquiv_weilRestriction
    {R : FiniteTypeCommHopfAlgCat.{u, u} k} {H : FiniteTypeCommHopfAlgCat.{u, u} L}
    (e : R ≃ₐc[k] Algebra.WeilRestriction k L H) :
    semisimpleCommHopfAlgProperty k R ↔ semisimpleCommHopfAlgProperty L H :=
  ((semisimpleCommHopfAlgProperty k).prop_iff_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk e))).trans (weilRestriction_iff H)

end TauCeti
