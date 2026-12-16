/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.TensorProduct.Ideal

/-!
# The product of two ideals of a bialgebra

Let `H` be a bialgebra over `R`, regarded as the coordinate ring of an affine monoid scheme `G`.
For ideals `I` and `J` of `H`, cutting out closed subschemes `X` and `Y` of `G`, the *product
ideal* is the preimage of `I ⊗ H + H ⊗ J` under the comultiplication. It consists of the functions
on `G` whose pullback along the multiplication `G × G ⟶ G` vanishes on `X × Y`, so it cuts out the
schematic closure of the product `X · Y`.

On points this says that the convolution product of a point vanishing on `I` and a point vanishing
on `J` vanishes on the product ideal. Applying the counit to one tensor factor shows that the
product ideal is contained in `I` as soon as `J` lies in the augmentation ideal, and symmetrically.

## Main declarations

* `TauCeti.Bialgebra.productIdeal`: the product ideal, with its unfolding
  `TauCeti.Bialgebra.productIdeal_def` and its order universal property
  `TauCeti.Bialgebra.le_productIdeal_iff`.
* `TauCeti.Bialgebra.productIdeal_le_ker_convMul`: products of points of the two ideals are
  points of the product ideal.
* `Ideal.productIdeal_le_left`, `Ideal.productIdeal_le_right`: the product ideal lies in a factor
  when the other factor lies in the augmentation ideal.
* `Ideal.productIdeal_eq_ker`: the product ideal of two two-sided ideals is the kernel of the
  composite of the comultiplication with the tensor product of the two quotient maps.
* `Ideal.isPrime_productIdeal`: the product ideal is prime when the tensor product of the two
  quotients is a domain.

## References

* A. Borel, *Linear Algebraic Groups*, Section I.2.2.
-/

public section

open TensorProduct WithConv

universe u v w

namespace TauCeti.Bialgebra

variable (R : Type u) {H : Type v} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The product of two ideals `I` and `J` of a bialgebra `H`: the preimage of `I ⊗ H + H ⊗ J`
under the comultiplication. It cuts out the closure of the product of the closed subschemes
defined by `I` and `J`. -/
def productIdeal (I J : Ideal H) : Ideal H :=
  (Ideal.leftTensorIdeal R H I ⊔ Ideal.rightTensorIdeal R H J).comap (Bialgebra.comulAlgHom R H)

/-- The product ideal of `I` and `J` is the preimage of `I ⊗ H + H ⊗ J` under the
comultiplication. -/
theorem productIdeal_def (I J : Ideal H) :
    productIdeal R I J =
      (Ideal.leftTensorIdeal R H I ⊔ Ideal.rightTensorIdeal R H J).comap
        (Bialgebra.comulAlgHom R H) :=
  (rfl)

variable {R}

/-- An element lies in the product ideal exactly when its comultiplication lies in
`I ⊗ H + H ⊗ J`. -/
theorem mem_productIdeal {I J : Ideal H} {x : H} :
    x ∈ productIdeal R I J ↔
      Coalgebra.comul (R := R) x ∈ Ideal.leftTensorIdeal R H I ⊔ Ideal.rightTensorIdeal R H J :=
  Iff.rfl

/-- The order universal property of the product ideal: an ideal lies in the product ideal of `I`
and `J` exactly when the comultiplication sends it into `I ⊗ H + H ⊗ J`. -/
theorem le_productIdeal_iff {K I J : Ideal H} :
    K ≤ productIdeal R I J ↔
      K.map (Bialgebra.comulAlgHom R H) ≤
        Ideal.leftTensorIdeal R H I ⊔ Ideal.rightTensorIdeal R H J :=
  Ideal.map_le_iff_le_comap.symm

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

end TauCeti.Bialgebra

namespace Ideal

open TauCeti.Bialgebra

section Semiring

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- If `J` lies in the augmentation ideal, then the product ideal of `I` and `J` lies in `I`: the
closure of the product of two closed subschemes contains the first when the second contains the
unit. -/
theorem productIdeal_le_left (I : Ideal H) {J : Ideal H}
    (hJ : J ≤ RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)) : productIdeal R I J ≤ I := by
  -- Apply the counit to the second tensor factor.
  let ψ : H ⊗[R] H →ₐ[R] H := (Algebra.TensorProduct.rid R R H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.counitAlgHom R H))
  have hle : leftTensorIdeal R H I ⊔ rightTensorIdeal R H J ≤ I.comap ψ := by
    refine sup_le ((leftTensorIdeal_le_iff R H).mpr fun x hx ↦ ?_)
      ((rightTensorIdeal_le_iff R H).mpr fun x hx ↦ ?_)
    · simpa [ψ] using hx
    · have hx0 : Coalgebra.counit (R := R) x = 0 := by simpa using RingHom.mem_ker.mp (hJ hx)
      simp [ψ, hx0]
  -- By definition `ψ (Δ x)` is the image of `(id ⊗ ε) (Δ x)` under `H ⊗ R ≃ H`, and
  -- `(id ⊗ ε) (Δ x) = x ⊗ 1` by the counit axiom.
  have hψ (x : H) : ψ (Coalgebra.comul (R := R) x) = x :=
    (congrArg (Algebra.TensorProduct.rid R R H) (Coalgebra.lTensor_counit_comul (R := R) x)).trans
      (by simp)
  intro x hx
  simpa [hψ] using hle (mem_productIdeal.mp hx)

/-- If `I` lies in the augmentation ideal, then the product ideal of `I` and `J` lies in `J`. -/
theorem productIdeal_le_right (J : Ideal H) {I : Ideal H}
    (hI : I ≤ RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)) : productIdeal R I J ≤ J := by
  -- Apply the counit to the first tensor factor.
  let ψ : H ⊗[R] H →ₐ[R] H := (Algebra.TensorProduct.lid R H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R H) (AlgHom.id R H))
  have hle : leftTensorIdeal R H I ⊔ rightTensorIdeal R H J ≤ J.comap ψ := by
    refine sup_le ((leftTensorIdeal_le_iff R H).mpr fun x hx ↦ ?_)
      ((rightTensorIdeal_le_iff R H).mpr fun x hx ↦ ?_)
    · have hx0 : Coalgebra.counit (R := R) x = 0 := by simpa using RingHom.mem_ker.mp (hI hx)
      simp [ψ, hx0]
    · simpa [ψ] using hx
  -- By definition `ψ (Δ x)` is the image of `(ε ⊗ id) (Δ x)` under `R ⊗ H ≃ H`, and
  -- `(ε ⊗ id) (Δ x) = 1 ⊗ x` by the counit axiom.
  have hψ (x : H) : ψ (Coalgebra.comul (R := R) x) = x :=
    (congrArg (Algebra.TensorProduct.lid R H) (Coalgebra.rTensor_counit_comul (R := R) x)).trans
      (by simp)
  intro x hx
  simpa [hψ] using hle (mem_productIdeal.mp hx)

end Semiring

section Ring

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]

/-- The product ideal of two two-sided ideals `I` and `J` is the kernel of the comultiplication
followed by the tensor product of the quotient maps by `I` and `J`. -/
theorem productIdeal_eq_ker (I J : Ideal H) [I.IsTwoSided] [J.IsTwoSided] :
    productIdeal R I J =
      RingHom.ker
        ((Algebra.TensorProduct.map (Quotient.mkₐ R I) (Quotient.mkₐ R J)).comp
          (Bialgebra.comulAlgHom R H) : H →+* (H ⧸ I) ⊗[R] (H ⧸ J)) := by
  rw [productIdeal_def, ← ker_tensorProduct_map_quotient_quotient, AlgHom.comp_toRingHom,
    ← RingHom.comap_ker]

/-- The product ideal of two two-sided ideals is prime when the tensor product of the two quotient
rings is a domain. -/
theorem isPrime_productIdeal (I J : Ideal H) [I.IsTwoSided] [J.IsTwoSided]
    [IsDomain ((H ⧸ I) ⊗[R] (H ⧸ J))] : (productIdeal R I J).IsPrime :=
  productIdeal_eq_ker (R := R) I J ▸ RingHom.ker_isPrime _

end Ring

end Ideal
