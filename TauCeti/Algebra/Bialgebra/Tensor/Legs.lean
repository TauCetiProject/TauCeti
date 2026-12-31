/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The identity `(id ⊗ Δ) θ = θ₁₃ θ₁₂` under tensor products of morphisms

For a tensor `θ : B ⊗[k] A` whose right factor is a bialgebra, `(id ⊗ Δ) θ` can be compared with
the product of the two legs of `θ` in either order. The order `θ₁₂ θ₁₃` is that of
`TauCeti.Bialgebra.TensorProduct.comul_right_map`. This file treats the order
`θ₁₃ θ₁₂`, which is that of an R-matrix.

## Main results

* `TauCeti.Bialgebra.TensorProduct.comul_right_map_reverse`: the identity passes to the image of `θ`
  under tensor products of morphisms.
-/

public section

open scoped TensorProduct

namespace TauCeti.Bialgebra.TensorProduct

/-- The identity `(id ⊗ Δ) θ = θ₁₃ θ₁₂`, for `θ` in `B ⊗[k] A`, passes to the image of `θ` under an
algebra morphism of the left factor and a bialgebra morphism of the right factor. The version with
the legs in the other order is `TauCeti.Bialgebra.TensorProduct.comul_right_map`. -/
theorem comul_right_map_reverse {k A B A' B' : Type*} [CommSemiring k]
    [Semiring A] [Bialgebra k A] [Semiring A'] [Bialgebra k A'] [Semiring B] [Algebra k B]
    [Semiring B'] [Algebra k B'] {θ : B ⊗[k] A}
    (h : Algebra.TensorProduct.map (AlgHom.id k B) (Bialgebra.comulAlgHom k A) θ =
      Algebra.TensorProduct.map (AlgHom.id k B)
          (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) θ *
        Algebra.TensorProduct.map (AlgHom.id k B)
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) θ)
    (f : B →ₐ[k] B') (g : A →ₐc[k] A') :
    Algebra.TensorProduct.map (AlgHom.id k B') (Bialgebra.comulAlgHom k A')
        (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) =
      Algebra.TensorProduct.map (AlgHom.id k B')
          (Algebra.TensorProduct.includeRight : A' →ₐ[k] A' ⊗[k] A')
          (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) *
        Algebra.TensorProduct.map (AlgHom.id k B')
          (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] A')
          (Algebra.TensorProduct.map f (g : A →ₐ[k] A') θ) := by
  -- `g ⊗ g` commutes with the comultiplication and with both inclusions of the factors.
  have hΔ := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_right
    f (BialgHom.map_comp_comulAlgHom g)) θ
  have hl := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_right
    f (Algebra.TensorProduct.map_comp_includeLeft (g : A →ₐ[k] A') (g : A →ₐ[k] A'))) θ
  have hr := AlgHom.congr_fun (Algebra.TensorProduct.map_comp_map_of_comp_eq_right
    f (Algebra.TensorProduct.map_comp_includeRight (g : A →ₐ[k] A') (g : A →ₐ[k] A'))) θ
  simp only [AlgHom.comp_apply] at hΔ hl hr
  rw [hΔ, h, map_mul, hl, hr]

end TauCeti.Bialgebra.TensorProduct
