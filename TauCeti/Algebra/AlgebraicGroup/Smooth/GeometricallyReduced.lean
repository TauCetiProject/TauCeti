/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Smooth
public import TauCeti.RingTheory.Smooth.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import Mathlib.Algebra.Field.ULift
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.BaseChange

/-!
# Smoothness and geometric reducedness of affine groups

Mathlib proves that a geometrically reduced group scheme locally of finite type over a field is
smooth. Conversely, a smooth algebra over a field remains smooth, and hence reduced, after every
field extension. Transporting both directions through Tau Ceti's affine Hopf/group-scheme
dictionary gives the coordinate criterion

```text
finite type + commutative Hopf algebra: geometrically reduced ⇔ smooth.
```

The finite-type hypothesis is kept separate throughout. In particular, neither geometric
reducedness nor smoothness is built into the category of commutative Hopf algebras.

## Main declarations

* `TauCeti.isReduced_of_smoothCommHopfAlgProperty`: a smooth commutative Hopf algebra over a
  reduced ring, in particular over a field, is reduced.
* `TauCeti.smoothCommHopfAlgProperty_of_geometricallyReduced`: a finite-type geometrically
  reduced commutative Hopf algebra over a field is smooth.
* `TauCeti.geometricallyReducedCommHopfAlgProperty_of_smooth`: a smooth commutative Hopf algebra
  over a field is geometrically reduced.
* `TauCeti.smoothCommHopfAlgProperty_iff_geometricallyReduced`: the finite-type equivalence.
* `AlgHom.smoothCommHopfAlgProperty_of_injective`: smoothness descends to a finite-type
  commutative Hopf algebra along an injective homomorphism into a smooth algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.26 and Corollary 1.27.

The forward implication uses Mathlib's `AlgebraicGeometry.smooth_of_grpObj`; the reverse
uses `TauCeti.isReduced_of_smooth` after arbitrary field extension.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

open AlgebraicGeometry

universe u v w

noncomputable section

/-- A smooth commutative Hopf algebra over a reduced ring, in particular over a field, is
reduced. -/
theorem isReduced_of_smoothCommHopfAlgProperty
    {R : Type u} [CommRing R] [IsReduced R] {H : CommHopfAlgCat.{v} R}
    (hH : smoothCommHopfAlgProperty R H) :
    IsReduced H :=
  let _ : Algebra.Smooth R H := (smoothCommHopfAlgProperty_iff H).mp hH
  isReduced_of_smooth R H

/-- **A smooth commutative Hopf algebra over a field is geometrically reduced.**

Smoothness is preserved by extension of the ground field. The resulting tensor product is
reduced by `TauCeti.isReduced_of_smooth`; commuting the tensor factors puts the result
in the orientation used by `geometricallyReducedCommHopfAlgProperty`. -/
theorem geometricallyReducedCommHopfAlgProperty_of_smooth
    (k : Type u) [Field k] (H : CommHopfAlgCat.{v} k)
    (hH : smoothCommHopfAlgProperty k H) :
    geometricallyReducedCommHopfAlgProperty k H := by
  rw [geometricallyReducedCommHopfAlgProperty_iff]
  intro K _ _
  let _ : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff H).mp hH
  let _ : Algebra.Smooth K (K ⊗[k] H) := Algebra.Smooth.baseChange k H K
  let _ : IsReduced (K ⊗[k] H) := isReduced_of_smooth K (K ⊗[k] H)
  exact isReduced_of_injective (Algebra.TensorProduct.comm k H K).toRingHom
    (Algebra.TensorProduct.comm k H K).injective

/-- **A finite-type geometrically reduced commutative Hopf algebra over a field is smooth.**
-/
theorem smoothCommHopfAlgProperty_of_geometricallyReduced
    (k : Type u) [Field k] (H : CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H]
    (hH : geometricallyReducedCommHopfAlgProperty k H) :
    smoothCommHopfAlgProperty k H := by
  let K : Type (max u v) := ULift.{v} k
  let eK : k ≃ₐ[k] K := (ULift.algEquiv (R := k) (A := k)).symm
  let HK := CommHopfAlgCat.baseChange (K := K) H
  have hHK : geometricallyReducedCommHopfAlgProperty K HK :=
    geometricallyReducedCommHopfAlgProperty.baseChange K hH
  have hSmooth : smoothCommHopfAlgProperty K HK := by
    let _ : Algebra.FiniteType K HK := inferInstance
    let _ : LocallyOfFiniteType
        (((hopfSpec (CommRingCat.of K)).obj (Opposite.op HK)).X.hom) :=
      (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec K HK).mp inferInstance
    let _ : GeometricallyReduced
        (((hopfSpec (CommRingCat.of K)).obj (Opposite.op HK)).X.hom) :=
      (geometricallyReducedCommHopfAlg_iff_geometricallyReduced_hopfSpec K HK).mp hHK
    -- `smooth_of_grpObj` asks for the `Over.mk X.hom` spelling of the Hopf spectrum object `X`.
    let _ : GrpObj
        (Over.mk (((hopfSpec (CommRingCat.of K)).obj (Opposite.op HK)).X.hom)) :=
      inferInstanceAs (GrpObj ((hopfSpec (CommRingCat.of K)).obj (Opposite.op HK)).X)
    apply (algebraSmooth_iff_smooth_hopfSpec K HK).mpr
    rw [smoothAffineGroupSchemeProperty_iff]
    exact smooth_of_grpObj _
  rw [smoothCommHopfAlgProperty_iff] at hSmooth ⊢
  let _ : Algebra.Smooth K (K ⊗[k] H) := hSmooth
  have hMap : Function.Bijective (algebraMap k K) := by
    have heK : (eK : k → K) = algebraMap k K := by
      funext x
      simpa using eK.commutes x
    rw [← heK]
    exact eK.bijective
  let e : H ≃ₐ[k] (K ⊗[k] H) :=
    AlgEquiv.ofBijective Algebra.TensorProduct.includeRight
      (Algebra.TensorProduct.includeRight_bijective hMap)
  let _ : Algebra.Smooth k K := Algebra.Smooth.of_equiv eK
  let _ : Algebra.Smooth k (K ⊗[k] H) := Algebra.Smooth.comp k K _
  exact Algebra.Smooth.of_equiv e.symm

/-- Smoothness descends to a finite-type commutative Hopf algebra along an injective algebra
homomorphism into a smooth algebra, in any universe. Contravariantly, a finite-type affine group
receiving a schematically dominant morphism from a smooth affine scheme is smooth. -/
theorem _root_.AlgHom.smoothCommHopfAlgProperty_of_injective
    {k : Type u} [Field k] {H : CommHopfAlgCat.{v} k} [Algebra.FiniteType k H]
    {A : Type w} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (f : (H : Type v) →ₐ[k] A) (hf : Function.Injective f) :
    smoothCommHopfAlgProperty k H := by
  refine smoothCommHopfAlgProperty_of_geometricallyReduced k H
    ((geometricallyReducedCommHopfAlgProperty_iff k H).mpr fun K _ _ ↦ ?_)
  let _ : Algebra.Smooth K (K ⊗[k] A) := Algebra.Smooth.baseChange k A K
  let _ : IsReduced (K ⊗[k] A) := isReduced_of_smooth K (K ⊗[k] A)
  exact isReduced_of_injective
    ((Algebra.TensorProduct.comm k A K).toAlgHom.comp
      (Algebra.TensorProduct.map f (AlgHom.id k K))).toRingHom
    ((Algebra.TensorProduct.comm k A K).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf))

/-- For a finite-type commutative Hopf algebra over a field, smoothness is equivalent to geometric
reducedness. -/
theorem smoothCommHopfAlgProperty_iff_geometricallyReduced
    (k : Type u) [Field k] (H : CommHopfAlgCat.{v} k) [Algebra.FiniteType k H] :
    smoothCommHopfAlgProperty k H ↔ geometricallyReducedCommHopfAlgProperty k H :=
  ⟨geometricallyReducedCommHopfAlgProperty_of_smooth k H,
    smoothCommHopfAlgProperty_of_geometricallyReduced k H⟩

end

end TauCeti
