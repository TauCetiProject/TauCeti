/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# Products of affine group schemes

For commutative Hopf algebras `H` and `K` over `R`, the spectrum of `H ⊗[R] K` is the product of
`Spec H` and `Spec K` in the category of group schemes over `Spec R`. Its projections are the
spectra of the inclusions `x ↦ x ⊗ 1` and `y ↦ 1 ⊗ y`.

## Main declarations

* `CommHopfAlgCat.isLimitHopfSpecTensorProductFan`: the universal property of the product.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] (H K : CommHopfAlgCat.{u} R)

/-- The algebra map `H ⊗[R] K → H ⊗[R] K` induced by the two inclusions is bijective: it is the
identity. -/
private theorem bijective_lift_includeLeft_includeRight :
    Function.Bijective (Algebra.TensorProduct.lift (includeLeft H K).hom.toAlgHom
      (includeRight H K).hom.toAlgHom fun _ _ ↦ .all _ _) := by
  simp only [hom_ofHom, TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom,
    TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom]
  exact (congrArg (fun f : _ →ₐ[R] _ ↦ Function.Bijective f)
    Algebra.TensorProduct.lift_includeLeft_includeRight).mpr Function.bijective_id

/-- **The universal property of a product of affine group schemes**: with the spectra of the two
inclusions as projections, `Spec (H ⊗[R] K)` is the product of `Spec H` and `Spec K` in the category
of group schemes over `Spec R`. -/
noncomputable def isLimitHopfSpecTensorProductFan :
    IsLimit (BinaryFan.mk ((hopfSpec (CommRingCat.of R)).map (includeLeft H K).op)
      ((hopfSpec (CommRingCat.of R)).map (includeRight H K).op)) :=
  have := TauCeti.isIso_lift_hopfSpec_map (includeLeft H K) (includeRight H K)
    (bijective_lift_includeLeft_includeRight H K)
  (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _).ofIsoLimit
    (BinaryFan.ext (asIso (CartesianMonoidalCategory.lift
      ((hopfSpec (CommRingCat.of R)).map (includeLeft H K).op)
      ((hopfSpec (CommRingCat.of R)).map (includeRight H K).op)))
      (CartesianMonoidalCategory.lift_fst _ _).symm
      (CartesianMonoidalCategory.lift_snd _ _).symm).symm

end CommHopfAlgCat
