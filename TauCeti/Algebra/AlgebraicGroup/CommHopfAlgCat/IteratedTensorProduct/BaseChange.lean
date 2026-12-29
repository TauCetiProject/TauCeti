/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-!
# Scalar extension of a finite product of affine groups

A product formed before extending scalars has the same projections as the product of the
extended groups under `baseChangeIteratedTensorProductIso`. This permits working with the
original projections when studying geometric points and their Galois actions.

The comparison uses `CommHopfAlgCat.iteratedTensorProductPointsMulEquiv` to read off the
coordinates of a point and `baseChangePointsMulEquiv` to restrict its scalars.
-/

public section

open CategoryTheory
open CommHopfAlgCat (iteratedTensorProduct includeFactor iteratedTensorProductDesc
  iteratedTensorProductPointsMulEquiv)

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {k : Type u} (K : Type (max u v w)) [CommRing k] [CommRing K] [Algebra k K]
  {ι : Type*} [Finite ι] (H : ι → _root_.CommHopfAlgCat.{max u v} k)

private theorem isIso_iteratedTensorProductDesc_baseChangeMap :
    IsIso (iteratedTensorProductDesc K (fun i ↦ baseChange (K := K) (H i))
      (fun i ↦ baseChangeMap (includeFactor k H i))) := by
  let f := iteratedTensorProductDesc K (fun i ↦ baseChange (K := K) (H i))
    (fun i ↦ baseChangeMap (includeFactor k H i))
  have : IsIso (_root_.CommHopfAlgCat.Hom.mapPointsFunctor.{_, _, max u v w} f) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro A
    apply (ConcreteCategory.isIso_iff_bijective _).2
    -- Expose the underlying mapDomain homomorphism so the coordinates below have
    -- point types in place of the bundled objects of the points functor.
    change Function.Bijective (BialgHom.mapDomain (A := A) f.hom)
    -- Compare the two orders of taking coordinates and restricting scalars.
    let e := iteratedTensorProductPointsMulEquiv K A (fun i ↦ baseChange (K := K) (H i))
    let e' := iteratedTensorProductPointsMulEquiv k
      (CommAlgCat.restrictScalarsObj (algebraMap k K) A) H
    let r := fun i ↦ ⇑(baseChangePointsMulEquiv A (H i))
    have hr : Function.Bijective (Pi.map r) :=
      Function.Bijective.piMap fun i ↦ (baseChangePointsMulEquiv A (H i)).bijective
    refine ((hr.comp e.bijective).of_comp_iff' _).mp ?_
    have eq : (Pi.map r ∘ e) ∘ BialgHom.mapDomain (A := A) f.hom =
        e' ∘ baseChangePointsMulEquiv A (iteratedTensorProduct k H) := by
      funext p i
      simp only [Function.comp, Pi.map_apply, r, e, e', f]
      rw [CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductDesc,
        baseChangePointsMulEquiv_mapDomain,
        CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_apply,
        mapDomain_eq_pointsFunctor_map]
    rw [eq]
    exact e'.bijective.comp (baseChangePointsMulEquiv A (iteratedTensorProduct k H)).bijective
  exact isIso_of_isIso_mapPointsFunctor f

/-- Scalar extension commutes with finite products of affine groups, on coordinate algebras. -/
noncomputable def baseChangeIteratedTensorProductIso :
    baseChange (K := K) (iteratedTensorProduct k H) ≅
      iteratedTensorProduct K (fun i ↦ baseChange (K := K) (H i)) :=
  letI := isIso_iteratedTensorProductDesc_baseChangeMap K H
  (asIso (iteratedTensorProductDesc K (fun i ↦ baseChange (K := K) (H i))
    (fun i ↦ baseChangeMap (includeFactor k H i)))).symm

/-- The inverse comparison is induced by the scalar extensions of the projections. -/
theorem baseChangeIteratedTensorProductIso_inv :
    (baseChangeIteratedTensorProductIso K H).inv =
      iteratedTensorProductDesc K (fun i ↦ baseChange (K := K) (H i))
        (fun i ↦ baseChangeMap (includeFactor k H i)) :=
  (rfl)

/-- Each projection of the extended product is the extension of the corresponding projection. -/
@[reassoc (attr := simp)]
theorem includeFactor_comp_baseChangeIteratedTensorProductIso_inv (i : ι) :
    includeFactor K (fun j ↦ baseChange (K := K) (H j)) i ≫
      (baseChangeIteratedTensorProductIso K H).inv =
        baseChangeMap (includeFactor k H i) := by
  rw [baseChangeIteratedTensorProductIso_inv,
    CommHopfAlgCat.includeFactor_iteratedTensorProductDesc]

/-- The comparison carries the scalar extension of each factor inclusion to the new inclusion. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_includeFactor_comp_baseChangeIteratedTensorProductIso_hom (i : ι) :
    baseChangeMap (K := K) (includeFactor k H i) ≫ (baseChangeIteratedTensorProductIso K H).hom =
      includeFactor K (fun j ↦ baseChange (K := K) (H j)) i := by
  rw [← Iso.eq_comp_inv, includeFactor_comp_baseChangeIteratedTensorProductIso_inv]

end TauCeti.CommHopfAlgCat
