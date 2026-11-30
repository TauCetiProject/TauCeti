/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Map.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.BaseChange

/-!
# Base-change properties for centralizer maps

When a morphism `φ : H →ₐc[k] K` of commutative Hopf algebras over a field `k` is faithfully flat
and pulls the target centralizer ideal back to the source centralizer ideal (in particular, when the
differential of `φ` is injective), the induced morphism `BialgHom.centralizerMap` between
centralizer coordinate rings is obtained by base change and is therefore faithfully flat.

## Main declarations

* `BialgHom.faithfullyFlat_centralizerMap_of_map_eq`: faithful flatness of `centralizerMap` when
  the centralizer ideal pulls back to the target centralizer ideal.
* `BialgHom.faithfullyFlat_centralizerMap_of_injective_differential`: specialization when the
  differential `dualCotangentMap φ` is injective.
-/

public section

open TauCeti Derivation

universe u

namespace BialgHom

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing K] [HopfAlgebra k K]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Finite k (Bialgebra.CotangentSpace k K)]

/-- If the target centralizer pulls back to the source centralizer along `Spec K → Spec H` and
`φ` is faithfully flat, then `φ.centralizerMap x` is faithfully flat by base change. -/
theorem faithfullyFlat_centralizerMap_of_map_eq (φ : H →ₐc[k] K)
    (hff : φ.toAlgHom.toRingHom.FaithfullyFlat)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hideal : (centralizerHopfIdeal H (dualCotangentMap φ x)).map φ =
      centralizerHopfIdeal K x) :
    (φ.centralizerMap x).toAlgHom.toRingHom.FaithfullyFlat := by
  have h := RingHom.FaithfullyFlat.isStableUnderBaseChange.hopfIdealQuotientMap
    (H := _root_.CommHopfAlgCat.of k H) (K := _root_.CommHopfAlgCat.of k K)
    RingHom.FaithfullyFlat.respectsIso
    (centralizerHopfIdeal H (dualCotangentMap φ x)) (centralizerHopfIdeal K x)
    (_root_.CommHopfAlgCat.ofHom φ) (h := φ.map_centralizerHopfIdeal_le x) hideal hff
  simpa only [← _root_.CommHopfAlgCat.ofHom_centralizerMap φ x,
    _root_.CommHopfAlgCat.hom_ofHom] using h

/-- If `φ` is faithfully flat with injective differential, then `φ.centralizerMap x` is
faithfully flat. -/
theorem faithfullyFlat_centralizerMap_of_injective_differential (φ : H →ₐc[k] K)
    (hff : φ.toAlgHom.toRingHom.FaithfullyFlat)
    (hinj : Function.Injective (dualCotangentMap φ))
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    (φ.centralizerMap x).toAlgHom.toRingHom.FaithfullyFlat :=
  φ.faithfullyFlat_centralizerMap_of_map_eq hff x
    (φ.map_centralizerHopfIdeal_eq_of_injective hinj x)

end BialgHom
