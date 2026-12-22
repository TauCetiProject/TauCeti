/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent

/-!
# Differentials of projections of a closed subgroup of a product

For a closed subgroup of a product of two affine groups, surjectivity of the pair
of differentials implies that the subgroup has full Lie algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

variable {R A D B : Type*} [CommRing R] [CommRing A] [CommRing D]
  [_root_.HopfAlgebra R A] [_root_.HopfAlgebra R D] [CommRing B] [Algebra R B]

/-- Joint surjectivity of the two projections on tangent spaces forces the Lie
subalgebra of a closed subgroup of a product to be the whole Lie algebra. -/
theorem lieSubalgebra_eq_top_of_surjective_prod
    (I : HopfIdeal R (A ⊗[R] D))
    (h : Function.Surjective
      ((derivationCompLieHom (B := B) ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp
        (Bialgebra.TensorProduct.includeLeft (H₁ := A) (H₂ := D)))).prod
       (derivationCompLieHom (B := B) ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp
        (Bialgebra.TensorProduct.includeRight (H₁ := A) (H₂ := D)))))) :
    I.lieSubalgebra (B := B) = ⊤ := by
  rw [lieSubalgebra_eq_range]
  apply (I.quotientLieHom (B := B)).range_eq_top.mpr
  rw [derivationCompLieHom_comp, derivationCompLieHom_comp] at h
  let e := Derivation.tensorProductLieEquiv (R := R) (B := B) (H₁ := A) (H₂ := D)
  have hs : Function.Surjective (e ∘ I.quotientLieHom (B := B)) := by
    convert h using 1
    funext d
    simp only [Function.comp_apply, e, Derivation.tensorProductLieEquiv_apply,
      quotientLieHom_apply, LieHom.prod_apply, LieHom.comp_apply, derivationCompLieHom_apply]
  exact hs.of_comp_left e.injective

end TauCeti.HopfIdeal
