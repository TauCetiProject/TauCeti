/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Radical.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.BaseChange
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Normal
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# Normal-subgroup-freeness properties of finite products

Let `Q` be one of the properties `geometricNormalSubgroupFreeCommHopfAlgProperty k P` of affine
groups of finite type over a field `k`; reductivity and semisimplicity are of this form. This file
proves that a finite product `∏ᵢ G i` has the property `Q` if and only if every factor `G i` has it,
provided that `Q` passes to binary products.

The factors of a smooth connected product are smooth and connected because they are quotients of it.
Over the algebraic closure, a connected normal subgroup of a factor that satisfies `P` is also such
a subgroup of the product, so it is trivial. For the converse, the empty product is the trivial
group, which has the property `Q` for every `P`.

## Main results

* `TauCeti.geometricNormalSubgroupFreeCommHopfAlgProperty.of_algEquiv`: the trivial group has the
  property.
* `TauCeti.geometricNormalSubgroupFreeCommHopfAlgProperty.of_iteratedTensorProduct`: the factors of
  a product with the property have it.
* `TauCeti.geometricNormalSubgroupFreeCommHopfAlgProperty.iteratedTensorProduct_iff`: the criterion
  for finite products.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k]
  {P : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))}

namespace geometricNormalSubgroupFreeCommHopfAlgProperty

/-- The trivial group has every geometric normal-subgroup-freeness property. -/
theorem of_algEquiv {H : FiniteTypeCommHopfAlgCat.{u, u} k} (e : H ≃ₐ[k] k) :
    geometricNormalSubgroupFreeCommHopfAlgProperty k P H := by
  rw [geometricNormalSubgroupFreeCommHopfAlgProperty_iff]
  refine ⟨?_, (geometricallyConnectedCommHopfAlgProperty_iff k H.obj).2 fun K _ _ ↦ ?_,
    fun I _ _ _ ↦ HopfIdeal.ext fun x ↦ ?_⟩
  · let _ : Algebra.Smooth k k := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv e.symm
  · let eK := (Algebra.TensorProduct.congr e AlgEquiv.refl).trans (Algebra.TensorProduct.lid k K)
    exact (PrimeSpectrum.homeomorphOfRingEquiv eK.toRingEquiv).connectedSpace_iff.mpr inferInstance
  · rw [HopfIdeal.mem_augmentation]
    refine ⟨fun hx ↦ I.counit_eq_zero hx, fun hx ↦ ?_⟩
    let eK := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := AlgebraicClosure k)
      (A₁ := AlgebraicClosure k)) e).trans
      (Algebra.TensorProduct.rid k (AlgebraicClosure k) (AlgebraicClosure k))
    obtain ⟨c, rfl⟩ : ∃ c, algebraMap (AlgebraicClosure k) _ c = x :=
      ⟨eK x, eK.injective (eK.commutes _)⟩
    rw [Bialgebra.counit_algebraMap] at hx
    rw [hx, map_zero]
    exact zero_mem I

variable [P.IsClosedUnderIsomorphisms] {ι : Type*} [Finite ι]
  {H : ι → FiniteTypeCommHopfAlgCat.{u, u} k}

/-- If a finite product of affine groups has a geometric normal-subgroup-freeness property, then so
does every factor. -/
theorem of_iteratedTensorProduct
    (hH : geometricNormalSubgroupFreeCommHopfAlgProperty k P
      (FiniteTypeCommHopfAlgCat.iteratedTensorProduct k H)) (i : ι) :
    geometricNormalSubgroupFreeCommHopfAlgProperty k P (H i) := by
  let F : ι → CommHopfAlgCat k := fun j ↦ (H j).obj
  have hF : finiteTypeCommHopfAlgProperty k (CommHopfAlgCat.iteratedTensorProduct k F) :=
    (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance
  rw [show FiniteTypeCommHopfAlgCat.iteratedTensorProduct k H = ⟨_, hF⟩ from
    ObjectProperty.FullSubcategory.ext
      (FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj k H)] at hH
  -- The projection of the product to the factor `i` has a section, so its coordinate map is
  -- injective, and smoothness and connectedness descend to the factor.
  let j := (CommHopfAlgCat.includeFactor k F i).hom.toAlgHom
  have hj : Function.Injective j :=
    Function.LeftInverse.injective (g := (CommHopfAlgCat.projectFactor k F i).hom) fun x ↦
      congr($(CommHopfAlgCat.includeFactor_projectFactor_self k F i).hom x)
  have := hH.smooth
  rw [geometricNormalSubgroupFreeCommHopfAlgProperty_iff]
  refine ⟨(smoothCommHopfAlgProperty_iff _).1 (j.smoothCommHopfAlgProperty_of_injective hj),
    .of_injective j hj hH.geometricallyConnected, fun I hI hconnected hP ↦ ?_⟩
  -- Over the algebraic closure, a normal subgroup of the factor is one of the product.
  let E := CommHopfAlgCat.baseChangeIteratedTensorProductIso (AlgebraicClosure k) F
  let Fbar := fun j ↦ CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (F j)
  have hE := ConcreteCategory.bijective_of_isIso E.hom
  have hp := CommHopfAlgCat.projectFactor_surjective (AlgebraicClosure k) Fbar i
  let f := E.hom ≫ CommHopfAlgCat.projectFactor (AlgebraicClosure k) Fbar i
  have hf : Function.Surjective f.hom := hp.comp hE.2
  let e := CommHopfAlgCat.Hom.quotientIsoOfSurjective f hf I
  have hnormal : (I.comapOfSurjective f.hom hf).IsNormal :=
    HopfIdeal.comapOfSurjective_comapOfSurjective I _ hp E.hom.hom hE.2 ▸
      (HopfIdeal.IsNormal.comapOfSurjective_projectFactor (H := Fbar) hI
        ).comapOfSurjective_of_bijective E.hom.hom hE.1 hE.2
  have h := hH.eq_augmentation _ hnormal
    ((geometricallyConnectedCommHopfAlgProperty _).prop_of_iso e.symm hconnected)
    (P.prop_of_iso (ObjectProperty.isoMk _ e.symm) hP)
  rwa [← HopfIdeal.comapOfSurjective_augmentation f.hom hf,
    HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff] at h

/-- **Finite products and normal-subgroup-freeness.** Suppose that a geometric
normal-subgroup-freeness property is inherited by binary products. Then a finite product of affine
groups has the property if and only if every factor has it. -/
theorem iteratedTensorProduct_iff
    (htensor : ∀ X Y : FiniteTypeCommHopfAlgCat.{u, u} k,
      geometricNormalSubgroupFreeCommHopfAlgProperty k P X →
      geometricNormalSubgroupFreeCommHopfAlgProperty k P Y →
      geometricNormalSubgroupFreeCommHopfAlgProperty k P (X.tensorProduct Y)) :
    geometricNormalSubgroupFreeCommHopfAlgProperty k P
        (FiniteTypeCommHopfAlgCat.iteratedTensorProduct k H) ↔
      ∀ i, geometricNormalSubgroupFreeCommHopfAlgProperty k P (H i) := by
  refine ⟨of_iteratedTensorProduct, fun hH ↦ ?_⟩
  obtain ⟨h, hP⟩ := CommHopfAlgCat.iteratedTensorProduct_induction k (fun i ↦ (H i).obj)
    (P := fun X ↦ ∃ h, geometricNormalSubgroupFreeCommHopfAlgProperty k P ⟨X, h⟩)
    (fun X e ↦ ⟨(finiteTypeCommHopfAlgProperty_iff X).2 (.equiv inferInstance e.symm),
      of_algEquiv e⟩)
    (fun X Y ⟨hX, hPX⟩ ⟨hY, hPY⟩ ↦ ⟨_, htensor ⟨X, hX⟩ ⟨Y, hY⟩ hPX hPY⟩)
    fun i ↦ ⟨(H i).property, hH i⟩
  rwa [show FiniteTypeCommHopfAlgCat.iteratedTensorProduct k H = ⟨_, h⟩ from
    ObjectProperty.FullSubcategory.ext (FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj k H)]

end geometricNormalSubgroupFreeCommHopfAlgProperty

end TauCeti
