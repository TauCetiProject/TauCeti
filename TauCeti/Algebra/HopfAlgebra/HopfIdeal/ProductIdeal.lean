/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Bialgebra.ProductIdeal
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic

/-!
# Hopf ideals and the product of ideals

A Hopf ideal `P` of a Hopf algebra `H` is contained in its product ideal with itself, the preimage
of `P ⊗ H + H ⊗ P` under the comultiplication, and it is stable under the antipode. On points with
values in a commutative algebra this says that the points vanishing on `P` are closed under
convolution products and inverses: they form a subgroup of the convolution group.

## Main declarations

* `TauCeti.HopfIdeal.toIdeal_le_productIdeal`: a Hopf ideal lies in its product ideal with itself.
* `TauCeti.HopfIdeal.toIdeal_le_ker_convMul`, `TauCeti.HopfIdeal.toIdeal_le_ker_convInv`: the
  points vanishing on a Hopf ideal are closed under convolution products and inverses.

## References

* A. Borel, *Linear Algebraic Groups*, Section I.2.2.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- A Hopf ideal is contained in its product ideal with itself. -/
theorem toIdeal_le_productIdeal (P : HopfIdeal R H) :
    P.toIdeal ≤ Bialgebra.productIdeal R P.toIdeal P.toIdeal :=
  fun _ hx ↦ Bialgebra.mem_productIdeal.mpr (P.comul_mem hx)

/-- The convolution product of two points vanishing on a Hopf ideal vanishes on it. -/
theorem toIdeal_le_ker_convMul (P : HopfIdeal R H) (f g : WithConv (H →ₐ[R] A))
    (hf : P.toIdeal ≤ RingHom.ker (f.ofConv : H →+* A))
    (hg : P.toIdeal ≤ RingHom.ker (g.ofConv : H →+* A)) :
    P.toIdeal ≤ RingHom.ker ((f * g).ofConv : H →+* A) :=
  P.toIdeal_le_productIdeal.trans (Bialgebra.productIdeal_le_ker_convMul f g hf hg)

/-- The convolution inverse of a point vanishing on a Hopf ideal vanishes on it. -/
theorem toIdeal_le_ker_convInv (P : HopfIdeal R H) (f : WithConv (H →ₐ[R] A))
    (hf : P.toIdeal ≤ RingHom.ker (f.ofConv : H →+* A)) :
    P.toIdeal ≤ RingHom.ker ((f⁻¹).ofConv : H →+* A) := fun x hx ↦ by
  simpa using RingHom.mem_ker.mp (hf (P.antipode_mem hx))

end TauCeti.HopfIdeal
