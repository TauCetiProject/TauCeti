/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Map.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Map.BaseChange
import Mathlib.RingTheory.RingHom.Finite

/-!
# Centralizers under separable isogenies

For an isogeny `π : G → G'` of affine groups with étale kernel and finite-dimensional cotangent
spaces over an arbitrary field `k`, the differential identifies their Lie algebras. The centralizer
of `x` in `G` is the scheme-theoretic inverse image of the centralizer of `dπ(x)` in `G'`. This
gives a comparison of the actual defining ideals, and therefore of their points over every
coefficient algebra.

In characteristic zero, Cartier's theorem supplies smoothness and reducedness of the finite
kernel, so no smoothness or étale-kernel hypothesis is required. Centrality, connectedness,
finite type, and semisimplicity are not needed either. In particular the comparison applies to
central isogenies of semisimple complex groups.

The restricted map `BialgHom.centralizerMap` is itself an isogeny: it is the base change of
`π` along the closed immersion of the target centralizer. This does not identify the two
centralizers or their component groups, and does not assert an isomorphism. In particular,
surjectivity on points follows over algebraically closed fields, not over arbitrary value
algebras; for the component-group specializations over an algebraically closed field, see
`TauCeti.Algebra.AlgebraicGroup.Isogeny.Centralizer.ComponentGroup`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 18.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  Van Nostrand Reinhold, 1993, §1.3.
-/

public section

open Derivation

namespace TauCeti.CommHopfAlgCat.IsIsogeny

universe u

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k} {f : H ⟶ K}

/-- An isogeny of affine groups with étale kernel and finite-dimensional cotangent spaces pulls a
Lie algebra centralizer back to the centralizer of the corresponding source element, including its
scheme structure. The coordinate arrow `f : H ⟶ K` represents `Spec K → Spec H`. -/
theorem map_centralizerHopfIdeal_of_etaleKernel
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Finite k (Bialgebra.CotangentSpace k K)]
    (hf : IsIsogeny f)
    (hker : Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal))
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    (centralizerHopfIdeal H (dualCotangentMap f.hom x)).map f.hom =
      centralizerHopfIdeal K x :=
  f.hom.map_centralizerHopfIdeal_eq_of_injective
    (hf.dualCotangentMap_bijective_of_etaleKernel hker).injective x

/-- In characteristic zero, an affine isogeny between groups with finite-dimensional cotangent
spaces pulls back centralizers of Lie algebra elements. In particular this applies to semisimple
central isogenies, without asserting that centralizers or component groups are invariant. -/
theorem map_centralizerHopfIdeal_of_charZero [CharZero k]
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Finite k (Bialgebra.CotangentSpace k K)]
    (hf : IsIsogeny f)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    (centralizerHopfIdeal H (dualCotangentMap f.hom x)).map f.hom =
      centralizerHopfIdeal K x :=
  hf.map_centralizerHopfIdeal_of_etaleKernel
    hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero x

private theorem centralizerMap_of_map_eq
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Finite k (Bialgebra.CotangentSpace k K)]
    (hf : IsIsogeny f) (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hideal : (centralizerHopfIdeal H (dualCotangentMap f.hom x)).map f.hom =
      centralizerHopfIdeal K x) :
    IsIsogeny (_root_.CommHopfAlgCat.ofHom (f.hom.centralizerMap x)) := by
  refine (isIsogeny_iff _).mpr ⟨?_, ?_⟩
  · rw [_root_.CommHopfAlgCat.ofHom_centralizerMap, AlgHom.Finite]
    exact RingHom.finite_isStableUnderBaseChange.hopfIdealQuotientMap
      RingHom.finite_respectsIso _ _ (_root_.CommHopfAlgCat.ofHom f.hom) hideal hf.finite
  · rw [_root_.CommHopfAlgCat.hom_ofHom]
    exact f.hom.faithfullyFlat_centralizerMap_of_map_eq hf.faithfullyFlat x hideal

/-- An isogeny with injective differential restricts to an isogeny between the centralizers
of corresponding Lie algebra elements. The coordinate map is finite and faithfully flat,
not necessarily bijective. -/
theorem centralizerMap_of_injective
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Finite k (Bialgebra.CotangentSpace k K)]
    (hf : IsIsogeny f) (hinj : Function.Injective (dualCotangentMap f.hom))
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    IsIsogeny (_root_.CommHopfAlgCat.ofHom (f.hom.centralizerMap x)) :=
  hf.centralizerMap_of_map_eq x
    (f.hom.map_centralizerHopfIdeal_eq_of_injective hinj x)

/-- A separable isogeny between affine groups with finite-dimensional cotangent spaces restricts
to an isogeny on Lie-element centralizers. The étale-kernel hypothesis ensures injectivity of the
differential. -/
theorem centralizerMap_of_etaleKernel
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Finite k (Bialgebra.CotangentSpace k K)]
    (hf : IsIsogeny f)
    (hker : Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal))
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    IsIsogeny (_root_.CommHopfAlgCat.ofHom (f.hom.centralizerMap x)) :=
  hf.centralizerMap_of_injective
    (hf.dualCotangentMap_bijective_of_etaleKernel hker).injective x

/-- In characteristic zero, an affine isogeny between groups with finite-dimensional cotangent
spaces restricts to an isogeny on centralizers of Lie algebra elements. This includes semisimple
central isogenies, but does not require centrality, connectedness, finite type, or
semisimplicity. -/
theorem centralizerMap_of_charZero [CharZero k]
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Finite k (Bialgebra.CotangentSpace k K)]
    (hf : IsIsogeny f) (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    IsIsogeny (_root_.CommHopfAlgCat.ofHom (f.hom.centralizerMap x)) :=
  hf.centralizerMap_of_etaleKernel
    hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero x

end TauCeti.CommHopfAlgCat.IsIsogeny
