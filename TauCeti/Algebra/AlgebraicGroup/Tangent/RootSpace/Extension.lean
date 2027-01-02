/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# The root spaces of an extension

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups, and let a
diagonalizable group `D(X)` map to `N`. It acts trivially on `Lie Q`, so the weight spaces of the
nontrivial characters on `Lie G` are those on `Lie N`.

## Main results

* `TauCeti.CommHopfAlgCat.IsShortExact.map_dualCotangentMap_adjointWeightSpace`: the weight space of
  a nontrivial character on `Lie G` is the image of its weight space on `Lie N`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u w

variable {k : Type u} [CommRing k] {Q G N : _root_.CommHopfAlgCat.{u} k}
  [Module.Finite k (Bialgebra.CotangentSpace k Q)]
  [Module.Projective k (Bialgebra.CotangentSpace k Q)]
  [Module.Finite k (Bialgebra.CotangentSpace k G)]
  [Module.Projective k (Bialgebra.CotangentSpace k G)]
  [Module.Finite k (Bialgebra.CotangentSpace k N)]
  [Module.Projective k (Bialgebra.CotangentSpace k N)]
  {p : Q ⟶ G} {i : G ⟶ N} {X : Type w} [CommGroup X]

/-- **The root spaces of an extension.** Let `1 → N → G → Q → 1` be a short exact sequence of affine
groups whose cotangent spaces at the identity are finite projective, and let a diagonalizable group
map to `N`. For a nontrivial character `α`, the weight space of `α` on `Lie G`
is the image of the weight space of `α` on `Lie N`, because the diagonalizable group maps trivially
to `Q`. -/
theorem map_dualCotangentMap_adjointWeightSpace (h : IsShortExact p i)
    (π : N →ₐc[k] MonoidAlgebra k X) {α : X} (hα : α ≠ 1) :
    (Derivation.adjointWeightSpace π α).map (Derivation.dualCotangentMap i.hom) =
      Derivation.adjointWeightSpace (π.comp i.hom) α := by
  classical
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact i.hom.dualCotangentMap_mem_adjointWeightSpace π α hy
  · have h0 : Derivation.dualCotangentMap p.hom x = 0 := by
      have hx' := p.hom.dualCotangentMap_mem_adjointWeightSpace (π.comp i.hom) α hx
      have hpi : (π.comp i.hom).comp p.hom =
          (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k Q) := by
        rw [BialgHom.comp_assoc, ← _root_.CommHopfAlgCat.hom_comp, h.comp_eq_unit_comp_counit,
          _root_.CommHopfAlgCat.hom_ofHom, BialgHom.comp_unitBialgHom_comp_counitBialgHom]
      rwa [hpi, Derivation.adjointWeightSpace_eq_weightSpace,
        DiagonalizableGroup.weightSpace_unitBialgHom_comp_counitBialgHom, ite_eq_right hα,
        Submodule.mem_bot] at hx'
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (Derivation.dualCotangentMap i.hom) := by
      rw [Derivation.dualCotangentMap_eq_dualMap,
        LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _
          (Bialgebra.cotangentSpaceMap_surjective h.surjective),
        h.exact_cotangentSpaceMap.linearMap_ker_eq, Submodule.mem_dualAnnihilator]
      rintro _ ⟨y, rfl⟩
      rw [Derivation.dualCotangentMap_eq_dualMap] at h0
      rw [← LinearMap.dualMap_apply, h0, LinearMap.zero_apply]
    refine ⟨y, ?_, rfl⟩
    -- The injective differential commutes with the projections onto the weight spaces of `α`.
    rw [SetLike.mem_coe, ← Submodule.projection_eq_self_iff (π.isCompl_adjointWeightSpace α)]
    refine i.hom.dualCotangentMap_injective_of_surjective h.surjective ?_
    rw [← i.hom.projection_dualCotangentMap, Submodule.projection_eq_self_iff]
    exact hx

end TauCeti.CommHopfAlgCat.IsShortExact
