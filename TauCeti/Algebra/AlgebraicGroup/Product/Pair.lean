/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Product

/-!
# Points of the square of an affine monoid

Let `G = Spec H` be an affine monoid over `R`. The equivalence
`TauCeti.AffineGroup.Product.pointsMulEquiv` gives a point of `G × G` as a pair of points of `G`.
This file indexes the two components by `Bool`. Then a point of `G × G` is a family of points of `G`
with an index for each generator of the free group on `Bool`, as for the values of a crossed cocycle
of this group.

## Main definitions

* `TauCeti.AffineGroup.Product.pairPointEquiv`: a point of `G × G` as the family of its two
  components.
-/

public section

open TensorProduct WithConv

namespace TauCeti.AffineGroup.Product

variable {R H A : Type*} [CommSemiring R] [Semiring H] [_root_.Bialgebra R H] [CommSemiring A]
  [Algebra R A]

/-- The components of a point of `G × G`: the first one at `false` and the second one at `true`.
This is `TauCeti.AffineGroup.Product.pointsMulEquiv` with the two factors indexed by `Bool`. -/
noncomputable def pairPointEquiv : (H ⊗[R] H →ₐ[R] A) ≃ (Bool → WithConv (H →ₐ[R] A)) :=
  (WithConv.equiv _).symm.trans <|
    (pointsMulEquiv (R := R) (H₁ := H) (H₂ := H)).toEquiv.trans (Equiv.boolArrowEquivProd _).symm

theorem pairPointEquiv_apply_false (φ : H ⊗[R] H →ₐ[R] A) :
    pairPointEquiv φ false = (pointsMulEquiv (toConv φ)).1 :=
  (rfl)

theorem pairPointEquiv_apply_true (φ : H ⊗[R] H →ₐ[R] A) :
    pairPointEquiv φ true = (pointsMulEquiv (toConv φ)).2 :=
  (rfl)

@[simp]
theorem ofConv_pairPointEquiv_false (φ : H ⊗[R] H →ₐ[R] A) :
    (pairPointEquiv φ false).ofConv = φ.comp Algebra.TensorProduct.includeLeft := by
  simp [pairPointEquiv_apply_false, BialgHom.mapDomain_apply]

@[simp]
theorem ofConv_pairPointEquiv_true (φ : H ⊗[R] H →ₐ[R] A) :
    (pairPointEquiv φ true).ofConv = φ.comp Algebra.TensorProduct.includeRight := by
  simp [pairPointEquiv_apply_true, BialgHom.mapDomain_apply]

/-- The point of `G × G` with the components `g` sends `x ⊗ y` to the product of the values of the
first component at `x` and of the second one at `y`. -/
@[simp]
theorem pairPointEquiv_symm_apply_tmul (g : Bool → WithConv (H →ₐ[R] A)) (x y : H) :
    pairPointEquiv.symm g (x ⊗ₜ y) = (g false).ofConv x * (g true).ofConv y := by
  obtain ⟨φ, rfl⟩ := pairPointEquiv.surjective g
  simp [← map_mul]

/-- The components of a point are natural in the algebra of values. -/
theorem pairPointEquiv_comp {B : Type*} [CommSemiring B] [Algebra R B] (f : A →ₐ[R] B)
    (φ : H ⊗[R] H →ₐ[R] A) (b : Bool) :
    pairPointEquiv (f.comp φ) b = AlgHom.mapValue f (pairPointEquiv φ b) := by
  have h : toConv (f.comp φ) = AlgHom.mapValue f (toConv φ) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv]
  cases b
  · rw [pairPointEquiv_apply_false, pairPointEquiv_apply_false, h, pointsMulEquiv_mapValue_fst]
  · rw [pairPointEquiv_apply_true, pairPointEquiv_apply_true, h, pointsMulEquiv_mapValue_snd]

end TauCeti.AffineGroup.Product
