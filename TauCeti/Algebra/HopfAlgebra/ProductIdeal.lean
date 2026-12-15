/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic

/-!
# The product of two ideals of a bialgebra

Let `H` be a bialgebra over `R`, regarded as the coordinate ring of an affine monoid scheme `G`.
For ideals `I` and `J` of `H`, cutting out closed subschemes `X` and `Y` of `G`, the *product
ideal* is the preimage of `I ⊗ H + H ⊗ J` under the comultiplication. It consists of the functions
on `G` whose pullback along the multiplication `G × G ⟶ G` vanishes on `X × Y`, so it cuts out the
schematic closure of the product `X · Y`.

On points this says that the convolution product of a point vanishing on `I` and a point vanishing
on `J` vanishes on the product ideal. Taking one of the two points to be the unit shows that the
product ideal is contained in `I` as soon as `J` lies in the augmentation ideal, and symmetrically.

## Main declarations

* `TauCeti.Bialgebra.productIdeal`: the product ideal.
* `TauCeti.Bialgebra.productIdeal_le_ker_convMul`: products of points of the two ideals are
  points of the product ideal.
* `TauCeti.Bialgebra.productIdeal_eq_ker`: the product ideal is the kernel of the composite of
  the comultiplication with the tensor product of the two quotient maps.
* `TauCeti.Bialgebra.productIdeal_le_left`, `TauCeti.Bialgebra.productIdeal_le_right`: the
  product ideal lies in a factor when the other factor lies in the augmentation ideal.
* `TauCeti.Bialgebra.isPrime_productIdeal`: the product ideal is prime when the tensor product of
  the two quotients is a domain.
* `BialgHom.ker_le_ker_counitAlgHom`: the kernel of a homomorphism of bialgebras lies in the
  augmentation ideal.
* `TauCeti.HopfIdeal.toIdeal_le_productIdeal`: a Hopf ideal lies in its product ideal with itself.
* `TauCeti.HopfIdeal.toIdeal_le_ker_convMul`, `TauCeti.HopfIdeal.toIdeal_le_ker_convInv`: the
  points vanishing on a Hopf ideal are closed under convolution products and inverses.

## References

* A. Borel, *Linear Algebraic Groups*, Section I.2.2.
-/

public section

open TensorProduct WithConv

namespace TauCeti.Bialgebra

universe u v w

section Semiring

variable (R : Type u) {H : Type v} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The product of two ideals `I` and `J` of a bialgebra `H`: the preimage of `I ⊗ H + H ⊗ J`
under the comultiplication. It cuts out the closure of the product of the closed subschemes
defined by `I` and `J`. -/
def productIdeal (I J : Ideal H) : Ideal H :=
  (Ideal.leftTensorIdeal R H I ⊔ Ideal.rightTensorIdeal R H J).comap (Bialgebra.comulAlgHom R H)

variable {R}

/-- An element lies in the product ideal exactly when its comultiplication lies in
`I ⊗ H + H ⊗ J`. -/
theorem mem_productIdeal {I J : Ideal H} {x : H} :
    x ∈ productIdeal R I J ↔
      Coalgebra.comul (R := R) x ∈ Ideal.leftTensorIdeal R H I ⊔ Ideal.rightTensorIdeal R H J :=
  Iff.rfl

/-- The product ideal is monotone in both factors. -/
theorem productIdeal_mono {I I' J J' : Ideal H} (hI : I ≤ I') (hJ : J ≤ J') :
    productIdeal R I J ≤ productIdeal R I' J' :=
  Ideal.comap_mono
    (sup_le_sup (Ideal.leftTensorIdeal_mono R H hI) (Ideal.rightTensorIdeal_mono R H hJ))

/-- The convolution product of a point vanishing on `I` and a point vanishing on `J` vanishes on
the product ideal of `I` and `J`. -/
theorem productIdeal_le_ker_convMul {A : Type w} [CommSemiring A] [Algebra R A] {I J : Ideal H}
    (f g : WithConv (H →ₐ[R] A)) (hf : I ≤ RingHom.ker (f.ofConv : H →+* A))
    (hg : J ≤ RingHom.ker (g.ofConv : H →+* A)) :
    productIdeal R I J ≤ RingHom.ker ((f * g).ofConv : H →+* A) := by
  have hle : Ideal.leftTensorIdeal R H I ⊔ Ideal.rightTensorIdeal R H J ≤
      RingHom.ker ((Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map f.ofConv g.ofConv) : H ⊗[R] H →+* A) := by
    refine sup_le ((Ideal.leftTensorIdeal_le_iff R H).mpr fun x hx ↦ ?_)
      ((Ideal.rightTensorIdeal_le_iff R H).mpr fun x hx ↦ ?_)
    · simpa using hf hx
    · simpa using hg hx
  intro x hx
  simpa [AlgHom.convMul_def] using hle hx

/-- The unit point of a bialgebra vanishes on the augmentation ideal. -/
theorem ker_counitAlgHom_le_ker_convOne (A : Type w) [CommSemiring A] [Algebra R A] :
    RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R) ≤
      RingHom.ker ((1 : WithConv (H →ₐ[R] A)).ofConv : H →+* A) := fun x hx ↦ by
  have hx0 : Coalgebra.counit (R := R) x = 0 := by simpa using RingHom.mem_ker.mp hx
  rw [RingHom.mem_ker, RingHom.coe_coe, AlgHom.convOne_apply, hx0, map_zero]

/-- The kernel of a homomorphism of bialgebras lies in the augmentation ideal. -/
theorem _root_.BialgHom.ker_le_ker_counitAlgHom {K : Type w} [Semiring K] [Bialgebra R K]
    (f : H →ₐc[R] K) :
    RingHom.ker (f : H →+* K) ≤ RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R) :=
  fun x hx ↦ by simpa using congrArg (Coalgebra.counit (R := R)) (RingHom.mem_ker.mp hx)

end Semiring

section CommRing

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [Bialgebra R H]

/-- The product ideal of `I` and `J` is the kernel of the comultiplication followed by the tensor
product of the quotient maps by `I` and `J`. -/
theorem productIdeal_eq_ker (I J : Ideal H) :
    productIdeal R I J =
      RingHom.ker
        ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)).comp
          (Bialgebra.comulAlgHom R H) : H →+* (H ⧸ I) ⊗[R] (H ⧸ J)) := by
  rw [productIdeal, ← Ideal.ker_tensorProduct_map_quotient_quotient, AlgHom.comp_toRingHom,
    ← RingHom.comap_ker]

/-- The product ideal is prime when the tensor product of the two quotient rings is a domain. -/
theorem isPrime_productIdeal (I J : Ideal H) [IsDomain ((H ⧸ I) ⊗[R] (H ⧸ J))] :
    (productIdeal R I J).IsPrime :=
  productIdeal_eq_ker (R := R) I J ▸ RingHom.ker_isPrime _

/-- If `J` lies in the augmentation ideal, then the product ideal of `I` and `J` lies in `I`: the
closure of the product of two closed subschemes contains the first when the second contains the
unit. -/
theorem productIdeal_le_left (I : Ideal H) {J : Ideal H}
    (hJ : J ≤ RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)) : productIdeal R I J ≤ I := by
  have h := productIdeal_le_ker_convMul (toConv (Ideal.Quotient.mkₐ R I)) 1
    (Ideal.Quotient.mkₐ_ker R I).ge (hJ.trans (ker_counitAlgHom_le_ker_convOne (H ⧸ I)))
  rwa [mul_one, ofConv_toConv, Ideal.Quotient.mkₐ_ker] at h

/-- If `I` lies in the augmentation ideal, then the product ideal of `I` and `J` lies in `J`. -/
theorem productIdeal_le_right {I : Ideal H} (J : Ideal H)
    (hI : I ≤ RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)) : productIdeal R I J ≤ J := by
  have h := productIdeal_le_ker_convMul 1 (toConv (Ideal.Quotient.mkₐ R J))
    (hI.trans (ker_counitAlgHom_le_ker_convOne (H ⧸ J))) (Ideal.Quotient.mkₐ_ker R J).ge
  rwa [one_mul, ofConv_toConv, Ideal.Quotient.mkₐ_ker] at h

end CommRing

end TauCeti.Bialgebra

namespace TauCeti.HopfIdeal

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- A Hopf ideal is contained in its product ideal with itself. -/
theorem toIdeal_le_productIdeal (P : HopfIdeal R H) :
    P.toIdeal ≤ Bialgebra.productIdeal R P.toIdeal P.toIdeal :=
  fun _ hx ↦ P.comul_mem hx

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
