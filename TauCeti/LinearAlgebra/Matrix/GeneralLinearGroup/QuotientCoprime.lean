/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Congruence kernels over a product of comaximal ideals

When `I` and `J` are comaximal, requiring a matrix over `R/(IJ)` to reduce to the identity
modulo `I` leaves an arbitrary invertible matrix over `R/J`. This identifies the group of
basis changes at a node with principal congruence at the deep level and no restriction at
the coprime twisting modulus. No squarefreeness or locality of either quotient is needed.

The construction uses `Ideal.quotientMulEquivQuotientProd` and
`Matrix.GeneralLinearGroup.prodEquiv`.
-/

public section

open Ideal
open scoped MatrixGroups

namespace Matrix.GeneralLinearGroup

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {I J : Ideal R}

/-- The Chinese remainder decomposition of the general linear group over `R/(IJ)`. -/
noncomputable def quotientMulEquivProd (h : IsCoprime I J) :
    GL n (R ⧸ I * J) ≃* GL n (R ⧸ I) × GL n (R ⧸ J) :=
  (mapEquiv n (quotientMulEquivQuotientProd I J h)).trans (prodEquiv n _ _)

/-- The first coordinate of the Chinese remainder decomposition is reduction modulo `I`. -/
@[simp] theorem quotientMulEquivProd_fst (h : IsCoprime I J) (g : GL n (R ⧸ I * J)) :
    (quotientMulEquivProd h g).1 = map (Ideal.Quotient.factor mul_le_left) g := by
  ext i j
  simp [quotientMulEquivProd, prodEquiv_apply, map_apply]

/-- The second coordinate of the Chinese remainder decomposition is reduction modulo `J`. -/
@[simp] theorem quotientMulEquivProd_snd (h : IsCoprime I J) (g : GL n (R ⧸ I * J)) :
    (quotientMulEquivProd h g).2 = map (Ideal.Quotient.factor mul_le_right) g := by
  ext i j
  simp [quotientMulEquivProd, prodEquiv_apply, map_apply]

/-- If `I` and `J` are comaximal, reduction modulo `J` identifies the kernel of reduction modulo
`I` in `GL n (R/(IJ))` with the full general linear group over `R/J`. -/
noncomputable def kerMapQuotientMulEquivOfIsCoprime (h : IsCoprime I J) :
    (map (n := n) (Ideal.Quotient.factor (mul_le_left : I * J ≤ I))).ker ≃*
      GL n (R ⧸ J) where
  toFun g := (quotientMulEquivProd h g).2
  invFun u := ⟨(quotientMulEquivProd h).symm (1, u), MonoidHom.mem_ker.mpr (by
    rw [← quotientMulEquivProd_fst h, MulEquiv.apply_symm_apply])⟩
  left_inv g := Subtype.ext <| (quotientMulEquivProd h).injective <| by
    rw [MulEquiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    rw [quotientMulEquivProd_fst]
    exact (MonoidHom.mem_ker.mp g.property).symm
  right_inv u := congrArg Prod.snd ((quotientMulEquivProd h).apply_symm_apply (1, u))
  map_mul' g g' := congrArg Prod.snd (map_mul (quotientMulEquivProd h) g.val g'.val)

/-- The kernel equivalence acts by the ordinary reduction modulo `J`. -/
@[simp] theorem kerMapQuotientMulEquivOfIsCoprime_apply (h : IsCoprime I J)
    (g : (map (n := n) (Ideal.Quotient.factor (mul_le_left : I * J ≤ I))).ker) :
    kerMapQuotientMulEquivOfIsCoprime h g = map (Ideal.Quotient.factor mul_le_right) g.val :=
  quotientMulEquivProd_snd h g.val

/-- The inverse lifts a matrix modulo `J` together with the identity modulo `I`. -/
@[simp] theorem quotientMulEquivProd_kerMapQuotientMulEquivOfIsCoprime_symm
    (h : IsCoprime I J) (g : GL n (R ⧸ J)) :
    quotientMulEquivProd h ((kerMapQuotientMulEquivOfIsCoprime h).symm g).val = (1, g) :=
  (quotientMulEquivProd h).apply_symm_apply (1, g)

end Matrix.GeneralLinearGroup
