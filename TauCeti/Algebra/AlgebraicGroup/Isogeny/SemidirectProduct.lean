/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Isogenies of semidirect products

Let `G'` and `G` be affine groups over a commutative ring acting on affine groups `N'` and `N`. Two
isogenies `G' → G` and `N' → N` that intertwine the actions induce an isogeny `N' ⋊ G' → N ⋊ G`.

The case `G' = G` is the one of L-groups. Let a finite Galois group `Γ` act on the dual group `D` of
a semisimple group, and on its simply connected cover `D_sc`, the dual of the adjoint group. The
central isogeny `D_sc → D` is equivariant, so it induces an isogeny `D_sc ⋊ Γ → D ⋊ Γ` between the
L-groups of the adjoint group and of the group itself.

## Main results

* `TauCeti.CommHopfAlgCat.IsIsogeny.coordinateMap`: equivariant isogenies induce an isogeny of
  semidirect products.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definition 2.20 and §6.a.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.CommHopfAlgCat.IsIsogeny

universe u

variable {k : Type u} [CommRing k] {H K H' K' : _root_.CommHopfAlgCat.{u} k}
  {A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)}
  {A' : GrpObj.Action (CommHopfAlgCat.grpObj K') (CommHopfAlgCat.grpObj H')}
  {e : K ⟶ K'} {f : H ⟶ H'}

/-- **Equivariant isogenies induce an isogeny of semidirect products.** The coordinate morphisms `e`
and `f` represent isogenies of the acting groups and of the groups acted on, and `h` says that these
intertwine the actions. -/
theorem coordinateMap (he : IsIsogeny e) (hf : IsIsogeny f)
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom) :
    IsIsogeny (GrpObj.Action.coordinateMap h) := by
  -- on the underlying algebras the coordinate map is `f ⊗ e`
  have hmap : A'.coordinateAlgEquiv.toAlgHom.comp (GrpObj.Action.coordinateMap h).hom.toAlgHom =
      (Algebra.TensorProduct.map f.hom.toAlgHom e.hom.toAlgHom).comp
        A.coordinateAlgEquiv.toAlgHom :=
    AlgHom.ext fun x ↦ GrpObj.Action.coordinateAlgEquiv_coordinateMap h x
  -- so it is the composite of `f ⊗ e` with two isomorphisms
  have hcomp : (GrpObj.Action.coordinateMap h).hom.toAlgHom.toRingHom =
      A'.coordinateAlgEquiv.symm.toAlgHom.toRingHom.comp
        ((Algebra.TensorProduct.map f.hom.toAlgHom e.hom.toAlgHom).toRingHom.comp
          A.coordinateAlgEquiv.toAlgHom.toRingHom) :=
    RingHom.ext fun x ↦
      (A'.coordinateAlgEquiv.symm_apply_eq.2 (DFunLike.congr_fun hmap x).symm).symm
  refine (isIsogeny_iff _).2 ⟨?_, ?_⟩
  · rw [AlgHom.Finite, hcomp]
    exact A'.coordinateAlgEquiv.symm.toRingEquiv.finite.comp
      ((RingHom.Finite.tensorProductMap hf.finite he.finite).comp
        A.coordinateAlgEquiv.toRingEquiv.finite)
  · rw [hcomp]
    exact ((RingHom.FaithfullyFlat.of_bijective A.coordinateAlgEquiv.bijective).comp
      (RingHom.FaithfullyFlat.tensorProductMap hf.faithfullyFlat he.faithfullyFlat)).comp
        (.of_bijective A'.coordinateAlgEquiv.symm.bijective)

end TauCeti.CommHopfAlgCat.IsIsogeny
