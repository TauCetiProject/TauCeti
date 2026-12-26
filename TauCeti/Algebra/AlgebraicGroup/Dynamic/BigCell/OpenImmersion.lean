/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Smooth.Etale
import TauCeti.Algebra.Category.Ring.Epi
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# The dynamic big cell is open

Let `λ` be a cocharacter of a smooth affine group `G` over a field. Multiplication
`U_G(λ) × P_G(-λ) → G` is an open immersion. The Levi decomposition `P_G(-λ) = U_G(-λ) ⋊ Z_G(λ)`
turns it, after inversion, into the open immersion `U_G(-λ) × Z_G(λ) × U_G(λ) → G`. Its image is
the dynamic big cell. Replacing `λ` by `-λ` exchanges the roles of the two unipotent factors.
Connectedness of `G` is not needed; for connected `G` the cell is dense.

The factors of a product are unique over every value algebra, so multiplication is a monomorphism,
over any base ring (`BialgHom.mono_specMap_bigCellCoordinateMap`). Over a field the differentials
of the source and of `G` are free of the same rank, the dimension of `G`, and a monomorphism is
unramified. Hence the map on differentials is an isomorphism and multiplication is étale; an étale
monomorphism is an open immersion.

## Main results

* `BialgHom.isOpenImmersion_specMap_bigCellCoordinateMap`: multiplication `U_G(λ) × P_G(-λ) → G`
  is an open immersion for a smooth affine group over a field.
* `BialgHom.isOpenImmersion_specMap_parabolicBigCellCoordinateMap`: so is multiplication
  `P_G(-λ) × U_G(λ) → G`, whose coordinate morphism is defined in
  `TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell`.
* `BialgHom.tripleBigCellCoordinateMap`: the coordinate morphism of the multiplication
  `U_G(-λ) × Z_G(λ) × U_G(λ) → G`, with
  `BialgHom.isOpenImmersion_specMap_tripleBigCellCoordinateMap` and
  `BialgHom.isDominant_specMap_tripleBigCellCoordinateMap`.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory WithConv

universe u

namespace BialgHom

open TauCeti TauCeti.Cocharacter TauCeti.AlgebraicGeometry

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable (l : H →ₐc[R] LaurentPolynomial R)

/-! ### Multiplication is an open immersion -/

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

/-- **Multiplication `U_G(λ) × P_G(-λ) → G` is étale** for a smooth affine group over a field. -/
theorem etale_bigCellCoordinateMap [Algebra.Smooth k H] :
    l.bigCellCoordinateMap.toRingHom.Etale := by
  have : Algebra.Smooth k ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) := .comp k
    (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) _
  have := l.bigCellCoordinateMap.epi_ofHom_of_comp_injective l.comp_bigCellCoordinateMap_injective
  exact l.bigCellCoordinateMap.etale_of_epi_of_ringKrullDim_eq l.ringKrullDim_bigCell.symm

/-- **The dynamic big cell is open.** For a cocharacter `λ` of a smooth affine group `G` over a
field, multiplication `U_G(λ) × P_G(-λ) → G` is an open immersion. -/
theorem isOpenImmersion_specMap_bigCellCoordinateMap [Algebra.Smooth k H] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  have : Etale (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) :=
    HasRingHomProperty.Spec_iff.mpr l.etale_bigCellCoordinateMap
  have := l.mono_specMap_bigCellCoordinateMap
  exact .of_flat_of_mono _

/-- **The dynamic big cell is open**, with the parabolic factor first: multiplication
`P_G(-λ) × U_G(λ) → G` is an open immersion for a smooth affine group over a field. -/
theorem isOpenImmersion_specMap_parabolicBigCellCoordinateMap [Algebra.Smooth k H] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom l.parabolicBigCellCoordinateMap.toRingHom)) := by
  let s : CommRingCat.of H ≅ CommRingCat.of H :=
    (HopfAlgebra.antipodeAlgEquiv (R := k) (A := H)).toRingEquiv.toCommRingCatIso
  have h : CommRingCat.ofHom l.parabolicBigCellCoordinateMap.toRingHom =
      s.hom ≫ CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom ≫
        l.bigCellInversionAlgEquiv.toRingEquiv.toCommRingCatIso.hom := by
    ext x
    simp only [s, CommRingCat.hom_comp, RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom,
      RingHom.comp_apply, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
      HopfAlgebra.antipodeAlgEquiv_apply]
    exact (l.bigCellInversionAlgEquiv_bigCellCoordinateMap_antipode x).symm
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  rw [h, Spec.map_comp, Spec.map_comp]
  infer_instance

end Field

/-! ### The three factors -/

/-- The coordinate ring of the product `U_G(-λ) × Z_G(λ) × U_G(λ)` of the opposite dynamic unipotent
subgroup, the dynamic Levi subgroup and the dynamic unipotent subgroup. -/
abbrev TripleBigCellRing : Type u :=
  ((H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
    (H ⧸ (leviDefiningHopfIdeal l).toIdeal)) ⊗[R] (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)

/-- The coordinate morphism for multiplication `U_G(-λ) × Z_G(λ) × U_G(λ) → G` of the opposite
dynamic unipotent subgroup, the dynamic Levi subgroup and the dynamic unipotent subgroup. -/
noncomputable def tripleBigCellCoordinateMap : H →ₐ[R] l.TripleBigCellRing :=
  (Algebra.TensorProduct.map
    (Bialgebra.productCoordinateMap R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
      (leviDefiningHopfIdeal l).toIdeal) (Ideal.Quotient.mkₐ R _)).comp (Bialgebra.comulAlgHom R H)

/-- The coordinate morphism is comultiplication, then comultiplication on the left factor, followed
by the three quotient maps. -/
theorem tripleBigCellCoordinateMap_toLinearMap :
    l.tripleBigCellCoordinateMap.toLinearMap =
      TensorProduct.map (TensorProduct.map (Ideal.Quotient.mkₐ R _).toLinearMap
          (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ Coalgebra.comul)
        (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ Coalgebra.comul := by
  rw [← Bialgebra.productCoordinateMap_toLinearMap]
  rfl

/-- Composing a point of the product with the coordinate morphism multiplies its three factors, in
the point group of the ambient group. -/
theorem toConv_comp_tripleBigCellCoordinateMap {A : Type*} [CommRing A] [Algebra R A]
    (f : l.TripleBigCellRing →ₐ[R] A) :
    toConv (f.comp l.tripleBigCellCoordinateMap) =
      toConv (((f.comp Algebra.TensorProduct.includeLeft).comp
          Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R _)) *
        toConv (((f.comp Algebra.TensorProduct.includeLeft).comp
          Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R _)) *
        toConv ((f.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R _)) := by
  rw [tripleBigCellCoordinateMap, ← AlgHom.comp_assoc, AlgHom.toConv_comp_comulAlgHom]
  simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]
  rw [← AlgHom.comp_assoc, Bialgebra.toConv_comp_productCoordinateMap]
  simp only [AlgHom.comp_assoc]

/-- The Levi decomposition `U_G(-λ) × Z_G(λ) ≃ P_G(-λ)` turns multiplication of three factors into
multiplication `P_G(-λ) × U_G(λ) → G`. -/
private theorem exists_algEquiv_parabolicBigCellCoordinateMap :
    ∃ e : (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
        (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ≃ₐ[R] l.TripleBigCellRing,
      ∀ x, e (l.parabolicBigCellCoordinateMap x) = l.tripleBigCellCoordinateMap x := by
  let c : (H ⧸ (leviDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ≃ₐ[R]
      (H ⧸ (leviDefiningHopfIdeal l).toIdeal) :=
    Ideal.quotientEquivAlgOfEq R (by rw [leviDefiningHopfIdeal_oppositeCocharacter])
  let e₁ := l.oppositeCocharacter.parabolicCoordinateAlgEquiv.trans
    (Algebra.TensorProduct.congr .refl c)
  have he₁ (x : H) : e₁ (Ideal.Quotient.mk _ x) = TensorProduct.map
      (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal).toLinearMap
      (Ideal.Quotient.mkₐ R (leviDefiningHopfIdeal l).toIdeal).toLinearMap
      (Coalgebra.comul (R := R) x) := by
    rw [AlgEquiv.trans_apply, parabolicCoordinateAlgEquiv_mk]
    generalize Coalgebra.comul (R := R) x = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [c]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨Algebra.TensorProduct.congr e₁ .refl, fun x ↦ ?_⟩
  rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply,
    parabolicBigCellCoordinateMap_toLinearMap, tripleBigCellCoordinateMap_toLinearMap,
    LinearMap.comp_apply, LinearMap.comp_apply]
  generalize Coalgebra.comul (R := R) x = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [he₁]
  | add x y hx hy => simp only [map_add, hx, hy]

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

/-- **The open cell of a cocharacter.** For a cocharacter `λ` of a smooth affine group `G` over a
field, multiplication `U_G(-λ) × Z_G(λ) × U_G(λ) → G` is an open immersion. -/
theorem isOpenImmersion_specMap_tripleBigCellCoordinateMap [Algebra.Smooth k H] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
      l.tripleBigCellCoordinateMap.toRingHom)) := by
  obtain ⟨e, he⟩ := l.exists_algEquiv_parabolicBigCellCoordinateMap
  have h : CommRingCat.ofHom (S := l.TripleBigCellRing) l.tripleBigCellCoordinateMap.toRingHom =
      CommRingCat.ofHom l.parabolicBigCellCoordinateMap.toRingHom ≫
        e.toRingEquiv.toCommRingCatIso.hom := by
    ext x
    simp only [CommRingCat.hom_comp, RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom,
      RingHom.comp_apply, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
    exact (he x).symm
  have := l.isOpenImmersion_specMap_parabolicBigCellCoordinateMap
  rw [h, Spec.map_comp]
  infer_instance

/-- For a smooth connected affine group `G` over a field, the open cell
`U_G(-λ) × Z_G(λ) × U_G(λ)` is dense in `G`. -/
theorem isDominant_specMap_tripleBigCellCoordinateMap [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    IsDominant (Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
      l.tripleBigCellCoordinateMap.toRingHom)) := by
  have := l.isOpenImmersion_specMap_tripleBigCellCoordinateMap
  have : Nontrivial (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) := Bialgebra.nontrivial k
  have : Nontrivial (H ⧸ (leviDefiningHopfIdeal l).toIdeal) := Bialgebra.nontrivial k
  have : Nontrivial (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) :=
    Bialgebra.nontrivial k
  have : Nonempty (Spec (CommRingCat.of l.TripleBigCellRing)) :=
    inferInstanceAs (Nonempty (PrimeSpectrum l.TripleBigCellRing))
  have : IrreducibleSpace (Spec (CommRingCat.of H)) :=
    (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k
      (_root_.CommHopfAlgCat.of k H)).irreducibleSpace k _
  infer_instance

end Field

section Ring

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable (l : H →ₐc[R] LaurentPolynomial R)

local notation "Q₁" => Bialgebra.Quotient.mkBialgHom
  l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
local notation "Q₂" => Bialgebra.Quotient.mkBialgHom (HopfIdeal.toIdeal (leviDefiningHopfIdeal l))
local notation "Q₃" => Bialgebra.Quotient.mkBialgHom l.unipotentDefiningHopfIdeal.toIdeal

/-- Evaluation of an exterior product on big-cell multiplication is ordered convolution. -/
theorem mulTensor_tripleBigCellCoordinateMap (μ₁ : ConvolutionDual R
    (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))
    (μ₂ : ConvolutionDual R (H ⧸ (leviDefiningHopfIdeal l).toIdeal))
    (μ₃ : ConvolutionDual R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) (a : H) :
    (mulTensor (mulTensor μ₁ μ₂) μ₃).ofConv (l.tripleBigCellCoordinateMap a) =
      ((toConv (μ₁.ofConv ∘ₗ (Q₁).toLinearMap) *
        toConv (μ₂.ofConv ∘ₗ (Q₂).toLinearMap)) *
        toConv (μ₃.ofConv ∘ₗ (Q₃).toLinearMap)).ofConv a := by
  have he := LinearMap.mulTensor_comp_map_comp_comul
    (TensorProduct.map (Ideal.Quotient.mkₐ R _).toLinearMap
      (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ Coalgebra.comul)
    (Ideal.Quotient.mkₐ R _).toLinearMap (mulTensor μ₁ μ₂) μ₃
  have hi := LinearMap.mulTensor_comp_map_comp_comul
    (Ideal.Quotient.mkₐ R _).toLinearMap (Ideal.Quotient.mkₐ R _).toLinearMap μ₁ μ₂
  rw [← AlgHom.toLinearMap_apply, tripleBigCellCoordinateMap_toLinearMap]
  rw [← LinearMap.comp_apply, he, hi]
  rw [toConv_ofConv]
  have hq (I : Ideal H) [(I.restrictScalars R).IsCoideal] :
      (Bialgebra.Quotient.mkBialgHom I).toLinearMap = (Ideal.Quotient.mkₐ R I).toLinearMap :=
    (BialgHom.toAlgHom_toLinearMap _).symm.trans
      (congrArg AlgHom.toLinearMap (Bialgebra.Quotient.mkBialgHom_toAlgHom I))
  rw [hq, hq, hq]

/-- The identity of the product maps to the identity of the group under big-cell multiplication. -/
@[simp]
theorem counitAlgHom_comp_tripleBigCellCoordinateMap :
    (Bialgebra.counitAlgHom R l.TripleBigCellRing).comp l.tripleBigCellCoordinateMap =
      Bialgebra.counitAlgHom R H := by
  ext a
  have he := l.mulTensor_tripleBigCellCoordinateMap 1 1 1 a
  have h (C : Type u) [CommRing C] [Bialgebra R C] (q : H →ₐc[R] C) :
      toConv ((1 : ConvolutionDual R C).ofConv ∘ₗ q.toLinearMap) =
        (1 : ConvolutionDual R H) :=
    map_one (q.toCoalgHom.convPrecomp (A := R))
  rw [h, h, h] at he
  simpa only [mulTensor_one_one, one_mul, LinearMap.ofConv_one_eq_counit,
    AlgHom.comp_apply, Bialgebra.counitAlgHom_apply] using he

end Ring

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

/-- The coordinate map of the dynamic big cell is étale over a field. -/
theorem etale_tripleBigCellCoordinateMap :
    @RingHom.Etale H l.TripleBigCellRing _ _ l.tripleBigCellCoordinateMap.toRingHom := by
  have := l.isOpenImmersion_specMap_tripleBigCellCoordinateMap
  have h : Etale (Spec.map (CommRingCat.ofHom (S := l.TripleBigCellRing)
      l.tripleBigCellCoordinateMap.toRingHom)) :=
    inferInstance
  simpa only [CommRingCat.hom_ofHom] using (HasRingHomProperty.Spec_iff (P := @Etale)).mp h

/-- The coordinate map of the dynamic big cell is formally étale over a field. -/
theorem formallyEtale_tripleBigCellCoordinateMap :
    @Algebra.FormallyEtale H l.TripleBigCellRing _ _
      l.tripleBigCellCoordinateMap.toRingHom.toAlgebra :=
  @Algebra.Etale.formallyEtale _ _ _ _ _ l.etale_tripleBigCellCoordinateMap

end Field

end BialgHom
