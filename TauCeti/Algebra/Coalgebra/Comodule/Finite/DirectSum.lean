/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso

/-!
# Finite direct sums of finitely generated comodules are biproducts

Let `C` be a coalgebra over a commutative ring `R`. The direct sum of a finite family of finitely
generated comodules is their biproduct in `TauCeti.FGComoduleCat R C`. If `C` is flat over `R`, so
that subcomodules are comodules, a finitely generated comodule that is the internal direct sum of
finitely many subcomodules is the biproduct of them.

## Main declarations

* `TauCeti.FGComoduleCat.directSumIsoBiproduct`: the direct sum comodule is the biproduct.
* `TauCeti.FGComoduleCat.isoBiproductOfIsInternal`: a comodule is the biproduct of the subcomodules
  in a finite internal direct sum decomposition.
-/

public section

open CategoryTheory Limits
open scoped DirectSum

namespace TauCeti

universe u v w

variable {R : Type u} [CommRing R] {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace FGComoduleCat

section DirectSum

variable (M : ι → Type w) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, Comodule R C (M i)] [∀ i, Module.Finite R (M i)]

attribute [local instance] Comodule.directSum

/-- The direct sum comodule with its inclusions and projections, as a bicone. -/
private noncomputable def directSumBicone : Bicone fun i ↦ (of (M i) : FGComoduleCat.{u, v, w} R C)
    where
  pt := of (⨁ i, M i)
  π i := ofHom (Comodule.directSumComponent M i)
  ι i := ofHom (Comodule.directSumLof M i)
  ι_π i j := by
    refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
    rw [ConcreteCategory.comp_apply, ofHom_apply, ofHom_apply, Comodule.directSumLof_apply]
    by_cases h : i = j
    · subst h
      rw [Comodule.directSumComponent_lof_self, dite_eq_left rfl, eqToHom_refl,
        ConcreteCategory.id_apply]
    · rw [Comodule.directSumComponent_lof_of_ne M h, dite_eq_right h, zero_apply]

/-- **The direct sum of a finite family of finitely generated comodules is their biproduct.** -/
noncomputable def directSumIsoBiproduct :
    (of (⨁ i, M i) : FGComoduleCat.{u, v, w} R C) ≅ ⨁ fun i ↦ of (M i) :=
  biproduct.uniqueUpToIso _ <| isBilimitOfTotal (directSumBicone (C := C) M) <| by
    classical
    refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
    refine (sum_apply Finset.univ _ m).trans ?_
    -- The inclusions and projections of the bicone are those of the direct sum comodule.
    exact Comodule.sum_directSumLof_directSumComponent M m (Finset.subset_univ _)

/-- The inclusion of a summand of the biproduct is the inclusion in the direct sum. -/
@[reassoc (attr := simp)]
theorem ι_directSumIsoBiproduct_inv (i : ι) :
    biproduct.ι (fun i ↦ (of (M i) : FGComoduleCat.{u, v, w} R C)) i ≫
      (directSumIsoBiproduct (C := C) M).inv = ofHom (Comodule.directSumLof M i) :=
  biproduct.ι_desc _ _

end DirectSum

section IsInternal

variable [Module.Flat R C] {V : Type w} [AddCommGroup V] [Module R V] [Comodule R C V]
  [Module.Finite R V] {N : ι → Subcomodule R C V}

omit [Fintype ι] [Module.Flat R C] in
/-- The summands of an internal direct sum decomposition of a finitely generated comodule are
finitely generated. -/
theorem _root_.TauCeti.Subcomodule.finite_of_isInternal
    (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) (i : ι) : Module.Finite R (N i) := by
  have : Module.Finite R (⨁ i, (N i).toSubmodule) :=
    .equiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (N i).toSubmodule) hN).symm
  exact .of_surjective (DirectSum.component R ι (fun i ↦ (N i).toSubmodule) i) fun x ↦
    ⟨DirectSum.lof R ι _ i x, DirectSum.component.lof_self R (M := fun i ↦ (N i).toSubmodule) i x⟩

variable [∀ i, Module.Finite R (N i)]

omit [Fintype ι] [Module.Finite R V] [∀ i, Module.Finite R (N i)] in
/-- The sum map of an internal direct sum of subcomodules is bijective. -/
private theorem directSumDesc_subtype_bijective
    (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) :
    letI := Comodule.directSum (R := R) (C := C) fun i ↦ N i
    Function.Bijective (Comodule.directSumDesc (fun i ↦ N i) fun i ↦ (N i).subtype) := by
  let := Comodule.directSum (R := R) (C := C) fun i ↦ N i
  have h : (Comodule.directSumDesc (fun i ↦ N i) fun i ↦ (N i).subtype).toLinearMap =
      DirectSum.coeLinearMap fun i ↦ (N i).toSubmodule :=
    DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦
      ((Comodule.directSumDesc_lof (fun i ↦ N i) _ i x).trans (Subcomodule.subtype_apply _ x)).trans
        (DirectSum.coeLinearMap_lof (fun i ↦ (N i).toSubmodule) i x).symm
  have h' : Function.Bijective (DirectSum.coeLinearMap fun i ↦ (N i).toSubmodule) := hN
  rwa [← h] at h'

attribute [local instance] Comodule.directSum in
/-- **A finitely generated comodule which is the internal direct sum of finitely many subcomodules
is their biproduct**, over a coalgebra that is flat over the base ring. The summands are finitely
generated by `TauCeti.Subcomodule.finite_of_isInternal`. -/
noncomputable def isoBiproductOfIsInternal
    (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) :
    (of V : FGComoduleCat.{u, v, w} R C) ≅ ⨁ fun i ↦ of (N i) :=
  (isoOfBijective (M := of (⨁ i, N i)) (N := of V)
    (Comodule.directSumDesc (fun i ↦ N i) fun i ↦ (N i).subtype)
    (directSumDesc_subtype_bijective hN)).symm ≪≫
    directSumIsoBiproduct fun i ↦ N i

/-- The inclusion of a summand of the biproduct is the inclusion of the subcomodule. -/
@[reassoc (attr := simp)]
theorem ι_isoBiproductOfIsInternal_inv (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule)
    (i : ι) :
    biproduct.ι (fun i ↦ (of (N i) : FGComoduleCat.{u, v, w} R C)) i ≫
      (isoBiproductOfIsInternal hN).inv = ofHom (N i).subtype := by
  let := Comodule.directSum (R := R) (C := C) fun i ↦ N i
  rw [isoBiproductOfIsInternal, Iso.trans_inv, Iso.symm_inv, ι_directSumIsoBiproduct_inv_assoc,
    isoOfBijective_hom]
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [ConcreteCategory.comp_apply, ofHom_apply, ofHom_apply, ofHom_apply,
    Comodule.directSumLof_apply, Comodule.directSumDesc_lof]

end IsInternal

end FGComoduleCat

end TauCeti
