/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# The product of two ideals of a bialgebra

Let `H` be a bialgebra over `R`. For ideals `I` and `J` of `H`, the *product ideal* is the preimage
of `I ⊗ H + H ⊗ J` under the comultiplication.

The geometric meaning is available when `R` and `H` are commutative rings. Then `H` is the
coordinate ring of an affine monoid scheme `G` over `R`, the ideals `I` and `J` cut out closed
subschemes `X` and `Y` of `G`, and the product ideal consists of the functions on `G` whose
pullback along the multiplication `G × G ⟶ G` vanishes on `X × Y`, so it cuts out the schematic
closure of the product `X · Y`.

In general, the convolution product of a point vanishing on `I` and a point vanishing on `J`, both
with values in a commutative `R`-algebra, vanishes on the product ideal. Applying the counit to one
tensor factor shows that the product ideal is contained in `I` as soon as `J` lies in the
augmentation ideal, and symmetrically.

## Main declarations

* `TauCeti.Bialgebra.productIdeal`: the product ideal, with its unfolding
  `TauCeti.Bialgebra.productIdeal_def` and its order universal property
  `TauCeti.Bialgebra.le_productIdeal_iff`.
* `TauCeti.Bialgebra.productCoordinateMap`: the comultiplication followed by the tensor product of
  the two quotient maps, which is the coordinate morphism of the multiplication `X × Y ⟶ G`. Its
  effect on points is `TauCeti.Bialgebra.toConv_comp_productCoordinateMap`, and the points that
  factor through it are the products of points of the two ideals
  (`TauCeti.Bialgebra.exists_comp_productCoordinateMap_eq_iff`).
* `WithConv.productIdeal_le_ker_convMul`: products of points of the two ideals are
  points of the product ideal.
* `Ideal.productIdeal_le_left`, `Ideal.productIdeal_le_right`: the product ideal lies in a factor
  when the other factor lies in the augmentation ideal.
* `Ideal.productIdeal_eq_ker`: the product ideal of two two-sided ideals is the kernel of
  `TauCeti.Bialgebra.productCoordinateMap`.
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
under the comultiplication. When `R` and `H` are commutative rings, it cuts out the closure of the
product of the closed subschemes defined by `I` and `J`. -/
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

section Ring

variable (R : Type u) {H : Type v} [CommRing R] [Ring H] [Bialgebra R H]
variable (I J : Ideal H) [I.IsTwoSided] [J.IsTwoSided]

/-- The comultiplication followed by the tensor product of the quotient maps by two two-sided
ideals `I` and `J`. When `H` is commutative, it is the coordinate morphism of the multiplication
`X × Y ⟶ G` of the closed subschemes `X` and `Y` defined by `I` and `J`. -/
def productCoordinateMap : H →ₐ[R] (H ⧸ I) ⊗[R] (H ⧸ J) :=
  (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)).comp
    (Bialgebra.comulAlgHom R H)

/-- The product coordinate morphism is the comultiplication followed by the two quotient maps. -/
theorem productCoordinateMap_def :
    productCoordinateMap R I J =
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)).comp
        (Bialgebra.comulAlgHom R H) :=
  (rfl)

/-- The linear map underlying the product coordinate morphism. -/
theorem productCoordinateMap_toLinearMap :
    (productCoordinateMap R I J).toLinearMap =
      TensorProduct.map (Ideal.Quotient.mkₐ R I).toLinearMap
        (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ Coalgebra.comul :=
  (rfl)

/-- The value of the product coordinate morphism at an element. -/
theorem productCoordinateMap_apply (x : H) :
    productCoordinateMap R I J x =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R J)
        (Coalgebra.comul (R := R) x) :=
  (rfl)

variable {R I J} in
/-- Composing a point of `X × Y` with the product coordinate morphism multiplies its two factors,
as points of the ambient monoid. -/
theorem toConv_comp_productCoordinateMap {A : Type w} [CommSemiring A] [Algebra R A]
    (f : (H ⧸ I) ⊗[R] (H ⧸ J) →ₐ[R] A) :
    toConv (f.comp (productCoordinateMap R I J)) =
      toConv ((f.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R I)) *
        toConv ((f.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R J)) := by
  rw [productCoordinateMap, ← AlgHom.comp_assoc, AlgHom.toConv_comp_comulAlgHom]
  simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]

variable {R I J} in
/-- A point of the ambient monoid factors through the product coordinate morphism if and only if it
is the product of a point vanishing on `I` and a point vanishing on `J`. -/
theorem exists_comp_productCoordinateMap_eq_iff {A : Type w} [CommSemiring A] [Algebra R A]
    {g : H →ₐ[R] A} :
    (∃ f : (H ⧸ I) ⊗[R] (H ⧸ J) →ₐ[R] A, f.comp (productCoordinateMap R I J) = g) ↔
      ∃ x y : WithConv (H →ₐ[R] A), I ≤ RingHom.ker (x.ofConv : H →+* A) ∧
        J ≤ RingHom.ker (y.ofConv : H →+* A) ∧ x * y = toConv g := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨_, _, fun a ha ↦ ?_, fun a ha ↦ ?_, (toConv_comp_productCoordinateMap f).symm⟩ <;>
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨Algebra.TensorProduct.productMap
      (Ideal.Quotient.liftₐ I x.ofConv fun a ha ↦ RingHom.mem_ker.mp (hx ha))
      (Ideal.Quotient.liftₐ J y.ofConv fun a ha ↦ RingHom.mem_ker.mp (hy ha)),
      toConv_injective ?_⟩
    simp only [toConv_comp_productCoordinateMap, Algebra.TensorProduct.productMap_left,
      Algebra.TensorProduct.productMap_right, Ideal.Quotient.liftₐ_comp, toConv_ofConv, hxy]

end Ring

end TauCeti.Bialgebra

namespace WithConv

open TauCeti.Bialgebra

/-- The convolution product of a point vanishing on `I` and a point vanishing on `J` vanishes on
the product ideal of `I` and `J`. -/
theorem productIdeal_le_ker_convMul {R : Type u} {H : Type v} [CommSemiring R] [Semiring H]
    [Bialgebra R H] {A : Type w} [CommSemiring A] [Algebra R A] {I J : Ideal H}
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

end WithConv

namespace Ideal

open TauCeti.Bialgebra

section Semiring

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- If `J` lies in the augmentation ideal, then the product ideal of `I` and `J` lies in `I`. When
`R` and `H` are commutative rings, this says that the closure of the product of two closed
subschemes contains the first when the second contains the unit. -/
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
followed by the tensor product of the quotient maps by `I` and `J`: the functions on `G` that
vanish on the product of the two closed subschemes. -/
theorem productIdeal_eq_ker (I J : Ideal H) [I.IsTwoSided] [J.IsTwoSided] :
    productIdeal R I J =
      RingHom.ker (productCoordinateMap R I J : H →+* (H ⧸ I) ⊗[R] (H ⧸ J)) := by
  rw [productCoordinateMap_def, productIdeal_def, ← ker_tensorProduct_map_quotient_quotient,
    AlgHom.comp_toRingHom, ← RingHom.comap_ker]

/-- The product ideal of two two-sided ideals is prime when the tensor product of the two quotient
rings is a domain. -/
theorem isPrime_productIdeal (I J : Ideal H) [I.IsTwoSided] [J.IsTwoSided]
    [IsDomain ((H ⧸ I) ⊗[R] (H ⧸ J))] : (productIdeal R I J).IsPrime :=
  productIdeal_eq_ker (R := R) I J ▸ RingHom.ker_isPrime _

end Ring

end Ideal
