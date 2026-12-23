/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Invertible matrices acting through a basis, under change of scalars

A finite basis `b` of a module `M` identifies invertible matrices with the linear automorphisms of
`M` (`Module.Basis.matrixLinearEquiv`). This file records its description in
coordinates and its behaviour under extension of scalars.

For a commutative `R`-algebra `A`, a matrix over `A` acts on `A ⊗[R] M` through the basis
`b.baseChange A`. A homomorphism `φ : A →ₐ[R] B` of algebras induces a map
`A ⊗[R] M → B ⊗[R] M`, and this map intertwines the action of a matrix with the action of its image
under `φ`. So the automorphism groups of the modules `A ⊗[R] M` are identified with the groups
`GL ι A` naturally in `A`.

## Main results

* `Module.Basis.matrixLinearEquiv_equivFun_symm`: in coordinates a matrix acts by multiplication.
* `Module.Basis.rTensor_matrixLinearEquiv_baseChange`: naturality in the algebra.
-/

public section

open TensorProduct

namespace Module.Basis

section Semiring

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]
  [DecidableEq ι]

/-- **A matrix acts on coordinates by multiplication**: the automorphism attached to `g` sends the
vector with coordinates `x` to the vector with coordinates `g *ᵥ x`. -/
theorem matrixLinearEquiv_equivFun_symm (b : Module.Basis ι R M)
    (g : Matrix.GeneralLinearGroup ι R) (x : ι → R) :
    b.matrixLinearEquiv g (b.equivFun.symm x) = b.equivFun.symm (g.val.mulVec x) := by
  rw [matrixLinearEquiv_apply, Matrix.toLin_apply, ← equivFun_apply,
    LinearEquiv.apply_symm_apply, equivFun_symm_apply]

end Semiring

section Ring

variable {R A B M ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M]

/-- **The action of matrices on scalar extensions is natural in the algebra**: the map
`A ⊗[R] M → B ⊗[R] M` induced by `φ : A →ₐ[R] B` intertwines the action of a matrix through
`b.baseChange A` with the action of its image under `φ` through `b.baseChange B`. -/
theorem rTensor_matrixLinearEquiv_baseChange [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (φ : A →ₐ[R] B) (g : Matrix.GeneralLinearGroup ι A) (x : A ⊗[R] M) :
    φ.toLinearMap.rTensor M ((b.baseChange A).matrixLinearEquiv g x) =
      (b.baseChange B).matrixLinearEquiv (Matrix.GeneralLinearGroup.map (φ : A →+* B) g)
        (φ.toLinearMap.rTensor M x) := by
  have hb (i : ι) : φ.toLinearMap.rTensor M (b.baseChange A i) = b.baseChange B i := by simp
  have hg (i : ι) : φ.toLinearMap.rTensor M ((b.baseChange A).matrixLinearEquiv g
      (b.baseChange A i)) = (b.baseChange B).matrixLinearEquiv
        (Matrix.GeneralLinearGroup.map (φ : A →+* B) g) (b.baseChange B i) := by
    simp only [matrixLinearEquiv_apply, Matrix.toLin_self, map_sum,
      φ.rTensor_toLinearMap_apply_smul, hb, Matrix.GeneralLinearGroup.val_map_apply,
      RingHom.coe_coe, Matrix.map_apply]
  rw [← (b.baseChange A).sum_equivFun x]
  simp only [map_sum, map_smul, φ.rTensor_toLinearMap_apply_smul, hb, hg]

end Ring

end Module.Basis
