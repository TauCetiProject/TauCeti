/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Mathlib.LinearAlgebra.LeftExact
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# The root spaces of a kernel and of an extension

Let `N` be the kernel of a homomorphism `G → Q` of affine groups, and let a diagonalizable group
`D(X)` map to `N`. It acts trivially on `Lie Q`, so the weight spaces of the nontrivial characters
on `Lie G` are those on `Lie N`. This applies in particular to an extension
`1 → N → G → Q → 1`.

## Main results

* `TauCeti.CommHopfAlgCat.map_dualCotangentMap_adjointWeightSpace_of_ker_eq`: the weight space of a
  nontrivial character on `Lie G` is the image of its weight space on `Lie N`, for the kernel `N` of
  a homomorphism `G → Q`.
* `TauCeti.CommHopfAlgCat.IsShortExact.map_dualCotangentMap_adjointWeightSpace`: the same for a
  short exact sequence.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [CommRing k] {Q G N : _root_.CommHopfAlgCat.{u} k}
  [Module.Finite k (Bialgebra.CotangentSpace k Q)]
  [Module.Projective k (Bialgebra.CotangentSpace k Q)]
  [Module.Finite k (Bialgebra.CotangentSpace k G)]
  [Module.Projective k (Bialgebra.CotangentSpace k G)]
  [Module.Finite k (Bialgebra.CotangentSpace k N)]
  [Module.Projective k (Bialgebra.CotangentSpace k N)]
  {p : Q ⟶ G} {i : G ⟶ N} {X : Type u} [CommGroup X]

/-- **The root spaces of a kernel.** Let `N` be the scheme-theoretic kernel of a homomorphism
`G → Q` of affine groups whose cotangent spaces at the identity are finite projective, and let a
diagonalizable group map to `N`. For a nontrivial character `α`, the weight space of `α` on `Lie G`
is the image of the weight space of `α` on `Lie N`, because the diagonalizable group maps trivially
to `Q`. -/
theorem map_dualCotangentMap_adjointWeightSpace_of_ker_eq (hi : Function.Surjective i.hom)
    (hker : RingHom.ker i.hom.toAlgHom.toRingHom = (kernelHopfIdeal p).toIdeal)
    (π : N →ₐc[k] MonoidAlgebra k X) {α : X} (hα : α ≠ 1) :
    (Derivation.adjointWeightSpace π α).map (Derivation.dualCotangentMap i.hom) =
      Derivation.adjointWeightSpace (π.comp i.hom) α := by
  classical
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ hx ↦
    i.hom.dualCotangentMap_mem_adjointWeightSpace π α hx) fun x hx ↦ ?_
  have h0 : Derivation.dualCotangentMap p.hom x = 0 := by
    have hx' := p.hom.dualCotangentMap_mem_adjointWeightSpace (π.comp i.hom) α hx
    have hpi : (π.comp i.hom).comp p.hom =
        (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k Q) := by
      rw [BialgHom.comp_assoc, ← _root_.CommHopfAlgCat.hom_comp,
        (comp_eq_unit_comp_counit_iff p i).mpr hker.ge, _root_.CommHopfAlgCat.hom_ofHom,
        BialgHom.comp_unitBialgHom_comp_counitBialgHom]
    rwa [hpi, Derivation.adjointWeightSpace_eq_weightSpace,
      DiagonalizableGroup.weightSpace_unitBialgHom_comp_counitBialgHom, ite_eq_right hα,
      Submodule.mem_bot] at hx'
  have hexact : Function.Exact (Bialgebra.cotangentSpaceMap p.hom)
      (Bialgebra.cotangentSpaceMap i.hom) :=
    Bialgebra.exact_cotangentSpaceMap hi
      (hker.trans (by rw [kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal]))
  rw [Derivation.dualCotangentMap_eq_dualMap, LinearMap.dualMap_apply'] at h0
  obtain ⟨y, hy⟩ := (LinearMap.exact_lcomp_of_exact_of_surjective k hexact
    (Bialgebra.cotangentSpaceMap_surjective hi) x).mp (by rwa [LinearMap.lcomp_apply'])
  obtain rfl : Derivation.dualCotangentMap i.hom y = x := by
    rw [Derivation.dualCotangentMap_eq_dualMap, LinearMap.dualMap_apply', ← hy,
      LinearMap.lcomp_apply']
  exact ⟨y, (Derivation.dualCotangentMap_mem_adjointWeightSpace_iff i.hom hi π α y).mp hx, rfl⟩

/-- **The root spaces of an extension.** Let `1 → N → G → Q → 1` be a short exact sequence of affine
groups whose cotangent spaces at the identity are finite projective, and let a diagonalizable group
map to `N`. For a nontrivial character `α`, the weight space of `α` on `Lie G` is the image of the
weight space of `α` on `Lie N`. -/
theorem IsShortExact.map_dualCotangentMap_adjointWeightSpace (h : IsShortExact p i)
    (π : N →ₐc[k] MonoidAlgebra k X) {α : X} (hα : α ≠ 1) :
    (Derivation.adjointWeightSpace π α).map (Derivation.dualCotangentMap i.hom) =
      Derivation.adjointWeightSpace (π.comp i.hom) α :=
  map_dualCotangentMap_adjointWeightSpace_of_ker_eq h.surjective h.ker_eq π hα

end TauCeti.CommHopfAlgCat
