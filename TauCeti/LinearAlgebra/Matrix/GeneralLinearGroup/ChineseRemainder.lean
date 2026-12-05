/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# General linear groups over coprime quotients

Entrywise reduction identifies the general linear group over a quotient by a product
of coprime ideals with the product of the two general linear groups. This lets one
compute the index of a level with different conditions at the two factors.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]
  {I J : Ideal R} (hIJ : IsCoprime I J)

/-- The Chinese remainder isomorphism on invertible matrices. -/
noncomputable def quotientMulEquivProd : GL n (R ⧸ I * J) ≃* GL n (R ⧸ I) × GL n (R ⧸ J) :=
  (mapEquiv n (Ideal.quotientMulEquivQuotientProd I J hIJ)).trans (prodEquiv n (R ⧸ I) (R ⧸ J))

/-- The first component of the Chinese remainder map reduces the entries modulo `I`. -/
@[simp] theorem quotientMulEquivProd_apply_fst (g : GL n (R ⧸ I * J)) :
    (quotientMulEquivProd n hIJ g).1 = map (Ideal.Quotient.factor Ideal.mul_le_left) g := by
  apply Units.ext
  ext i j
  simp [quotientMulEquivProd, prodEquiv_apply, GeneralLinearGroup.map_apply]

/-- The second component of the Chinese remainder map reduces the entries modulo `J`. -/
@[simp] theorem quotientMulEquivProd_apply_snd (g : GL n (R ⧸ I * J)) :
    (quotientMulEquivProd n hIJ g).2 = map (Ideal.Quotient.factor Ideal.mul_le_right) g := by
  apply Units.ext
  ext i j
  simp [quotientMulEquivProd, prodEquiv_apply, GeneralLinearGroup.map_apply]

include hIJ in
/-- The order of the general linear group is multiplicative in coprime moduli. -/
theorem natCard_quotient_mul :
    Nat.card (GL n (R ⧸ I * J)) = Nat.card (GL n (R ⧸ I)) * Nat.card (GL n (R ⧸ J)) :=
  (Nat.card_congr (quotientMulEquivProd n hIJ).toEquiv).trans (Nat.card_prod _ _)

end Matrix.GeneralLinearGroup
