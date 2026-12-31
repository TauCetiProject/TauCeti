/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Product.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Smooth

/-!
# Smoothness of products of affine groups

The coordinate algebra of a direct or semidirect product of affine groups is the tensor product
of the two coordinate algebras. Smoothness is preserved by base change and composition, so the
product is smooth when both factors are. Smoothness then descends to a scheme-theoretic image in
a finite-type ambient affine group.

## Main declarations

* `TauCeti.smoothCommHopfAlgProperty.tensorProduct`: a direct product of smooth affine groups is
  smooth.
* `TauCeti.FiniteTypeCommHopfAlgCat.smooth_tensorProduct`: the same statement for finite-type
  coordinate Hopf algebras, phrased with `Algebra.Smooth`.
* `CommHopfAlgCat.smooth_iteratedTensorProduct` extends smoothness to any finite family,
  including the empty family. The same holds in the finite-type full subcategory.
* `TauCeti.smoothCommHopfAlgProperty.semidirectProduct`: a semidirect product of smooth affine
  groups is smooth.
* `TauCeti.smoothCommHopfAlgProperty.normalSemidirectProduct`: the conjugation semidirect-product
  source associated to two smooth closed subgroups is smooth.
* `TauCeti.smoothCommHopfAlgProperty.productOfNormal`: the multiplication image of a normal
  smooth subgroup and another smooth subgroup is smooth in a finite-type ambient affine group.

This supplies the smoothness part of binary-product closure for the unipotent radical.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v

noncomputable section

namespace smoothCommHopfAlgProperty

variable {R : Type u} [CommRing R]

/-- The tensor product of two smooth coordinate Hopf algebras is smooth. Contravariantly, direct
products of smooth affine groups are smooth. -/
theorem tensorProduct (H K : CommHopfAlgCat.{v} R)
    (hH : smoothCommHopfAlgProperty R H)
    (hK : smoothCommHopfAlgProperty R K) :
    smoothCommHopfAlgProperty R (CommHopfAlgCat.of R (H ⊗[R] K)) := by
  rw [smoothCommHopfAlgProperty_iff] at hH hK ⊢
  let _ : Algebra.Smooth R H := hH
  let _ : Algebra.Smooth R K := hK
  let _ : Algebra.Smooth H (H ⊗[R] K) := Algebra.Smooth.baseChange R K H
  exact Algebra.Smooth.comp R H _

/-- The semidirect product associated to an action of smooth affine groups is smooth. -/
theorem semidirectProduct (H K : CommHopfAlgCat.{u} R)
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (hH : smoothCommHopfAlgProperty R H)
    (hK : smoothCommHopfAlgProperty R K) :
    smoothCommHopfAlgProperty R A.coordinateHopfAlgebra := by
  have h := tensorProduct H K hH hK
  rw [smoothCommHopfAlgProperty_iff] at h ⊢
  let _ : Algebra.Smooth R (H ⊗[R] K) := h
  -- Transport the inferred tensor-product smoothness across the coordinate-algebra equivalence.
  exact Algebra.Smooth.of_equiv A.coordinateAlgEquiv.symm

/-- The conjugation semidirect-product source associated to a normal smooth closed subgroup and
another smooth closed subgroup is smooth. -/
theorem normalSemidirectProduct (H : CommHopfAlgCat.{u} R)
    (I J : HopfIdeal R H) (hI : I.IsNormal)
    (hIs : smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient H I))
    (hJs : smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient H J)) :
    smoothCommHopfAlgProperty R
      (CommHopfAlgCat.normalSemidirectProduct H I J hI) := by
  let A := CommHopfAlgCat.quotientNormalConjugation H I J hI
  exact (smoothCommHopfAlgProperty R).prop_of_iso
    (CommHopfAlgCat.normalSemidirectProductIso H I J hI).symm
    (semidirectProduct (CommHopfAlgCat.quotient H I)
      (CommHopfAlgCat.quotient H J) A hIs hJs)

variable {k : Type u} [Field k]

/-- The scheme-theoretic multiplication image of a normal smooth closed affine subgroup and
another smooth closed affine subgroup is smooth when the ambient affine group is finite type. -/
theorem productOfNormal (H : CommHopfAlgCat.{u} k) [Algebra.FiniteType k H]
    (I J : HopfIdeal k H) (hI : I.IsNormal)
    (hIs : smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    (hJs : smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient H J)) :
    smoothCommHopfAlgProperty k (CommHopfAlgCat.productOfNormal H I J hI) := by
  apply image (CommHopfAlgCat.productMapOfNormal H I J hI)
  exact normalSemidirectProduct H I J hI hIs hJs

end smoothCommHopfAlgProperty

/-- A finite product of smooth affine groups is smooth, including the empty product. -/
theorem _root_.CommHopfAlgCat.smooth_iteratedTensorProduct (R : Type u) [CommRing R]
    {ι : Type*} [Finite ι] (H : ι → CommHopfAlgCat.{max u v} R)
    (h : ∀ i, Algebra.Smooth R (H i)) :
    Algebra.Smooth R (CommHopfAlgCat.iteratedTensorProduct R H) := by
  refine CommHopfAlgCat.iteratedTensorProduct_induction R H
    (P := fun X => Algebra.Smooth R X) ?_ ?_ h
  · intro X e
    let _ : Algebra.Smooth R R := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv e.symm
  · intro X Y hX hY
    exact (smoothCommHopfAlgProperty_iff _).mp <|
      smoothCommHopfAlgProperty.tensorProduct X Y
        ((smoothCommHopfAlgProperty_iff _).mpr hX) ((smoothCommHopfAlgProperty_iff _).mpr hY)

/-- A finite product of smooth affine groups is smooth. -/
instance _root_.CommHopfAlgCat.instSmoothIteratedTensorProduct {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] {H : ι → CommHopfAlgCat.{max u v} R} [h : ∀ i, Algebra.Smooth R (H i)] :
    Algebra.Smooth R (CommHopfAlgCat.iteratedTensorProduct.{u, v} R H) :=
  _root_.CommHopfAlgCat.smooth_iteratedTensorProduct R H h

namespace FiniteTypeCommHopfAlgCat

variable {R : Type u} [CommRing R]

/-- The finite-type product of two smooth coordinate Hopf algebras is smooth. Contravariantly,
direct products of smooth affine group schemes of finite type are smooth. -/
theorem smooth_tensorProduct {H K : FiniteTypeCommHopfAlgCat.{u, v} R}
    (hH : Algebra.Smooth R H) (hK : Algebra.Smooth R K) :
    Algebra.Smooth R (tensorProduct H K) :=
  (smoothCommHopfAlgProperty_iff _).mp <|
    smoothCommHopfAlgProperty.tensorProduct H.obj K.obj
      ((smoothCommHopfAlgProperty_iff _).mpr hH) ((smoothCommHopfAlgProperty_iff _).mpr hK)

/-- The finite-type full subcategory inherits smoothness of finite products. -/
theorem smooth_iteratedTensorProduct (R : Type u) [CommRing R] {ι : Type*} [Finite ι]
    (H : ι → FiniteTypeCommHopfAlgCat.{u, max u v} R)
    (h : ∀ i, Algebra.Smooth R (H i)) : Algebra.Smooth R (iteratedTensorProduct R H) := by
  apply (smoothCommHopfAlgProperty_iff (iteratedTensorProduct R H).obj).mp
  rw [iteratedTensorProduct_obj, smoothCommHopfAlgProperty_iff]
  exact _root_.CommHopfAlgCat.smooth_iteratedTensorProduct R (fun i => (H i).obj) h

end FiniteTypeCommHopfAlgCat

end

end TauCeti
