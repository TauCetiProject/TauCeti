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
import Mathlib.Algebra.Category.Ring.Epi
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Coordinate
import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Kaehler
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.RingTheory.Etale.KaehlerRank

/-!
# The dynamic big cell is open

Let `λ` be a cocharacter of a smooth affine group `G` over a field. Multiplication
`U_G(λ) × P_G(-λ) → G` is an open immersion. The Levi decomposition `P_G(-λ) = U_G(-λ) ⋊ Z_G(λ)`
turns it, after inversion, into the open immersion `U_G(-λ) × Z_G(λ) × U_G(λ) → G`. Its image is
the dynamic big cell. Replacing `λ` by `-λ` exchanges the roles of the two unipotent factors.
Connectedness of `G` is not needed; for connected `G` the cell is dense.

The factors of a product are unique over every value algebra, so multiplication is a monomorphism,
over any base ring. Over a field the differentials of the source and of `G` are free of the same
rank, the dimension of `G`, and a monomorphism is unramified. Hence the map on differentials is an
isomorphism and multiplication is étale; an étale monomorphism is an open immersion.

## Main results

* `BialgHom.mono_specMap_bigCellCoordinateMap`: multiplication `U_G(λ) × P_G(-λ) → G` is a
  monomorphism, over any base ring.
* `BialgHom.isOpenImmersion_specMap_bigCellCoordinateMap`: it is an open immersion for a smooth
  affine group over a field.
* `BialgHom.parabolicBigCellCoordinateMap`: the coordinate morphism of the multiplication
  `P_G(-λ) × U_G(λ) → G`, with
  `BialgHom.isOpenImmersion_specMap_parabolicBigCellCoordinateMap`.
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

open scoped KaehlerDifferential

/-! ### Multiplication is a monomorphism -/

/-- Ring homomorphisms out of the coordinate ring of `U_G(λ) × P_G(-λ)` are determined by their
composites with the coordinate morphism of multiplication. -/
private theorem epi_bigCellCoordinateMap :
    Epi (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom) := by
  refine ⟨fun {K} a b hab ↦ ?_⟩
  have hab (x : H) : a.hom (l.bigCellCoordinateMap x) = b.hom (l.bigCellCoordinateMap x) :=
    congr($(hab).hom x)
  let : Algebra R K := (a.hom.comp (algebraMap R _)).toAlgebra
  let a₀ : _ →ₐ[R] K := { a.hom with commutes' := fun _ ↦ rfl }
  let b₀ : _ →ₐ[R] K :=
    { b.hom with
      commutes' := fun r ↦ by
        have hr := hab (algebraMap R H r)
        rw [AlgHom.commutes] at hr
        exact hr.symm }
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom
    (l.comp_bigCellCoordinateMap_injective K (a₁ := a₀) (a₂ := b₀) (AlgHom.ext hab)))

/-- **Multiplication `U_G(λ) × P_G(-λ) → G` is a monomorphism**, over any base ring. -/
theorem mono_specMap_bigCellCoordinateMap :
    Mono (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  have := l.epi_bigCellCoordinateMap
  exact inferInstanceAs
    (Mono (Scheme.Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom).op))

/-! ### Multiplication is an open immersion -/

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

/-- The Kähler differentials of a smooth Hopf algebra over a field are free, of rank its
dimension. -/
private theorem finrank_kaehlerDifferential_eq_ringKrullDim (k H : Type u) [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] :
    (Module.finrank H Ω[H⁄k] : WithBot ℕ∞) = ringKrullDim H := by
  have : Nontrivial H := Bialgebra.nontrivial (A := H) k
  rw [(HopfAlgebra.kaehlerDifferentialEquivTensorCotangentSpace k H).finrank_eq,
    Module.finrank_baseChange, ← Derivation.finrank_eq_finrank_cotangentSpace]
  exact HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹_›

/-- An epimorphism of algebras between smooth Hopf algebras of the same dimension over a field is
étale. It need not respect the comultiplications. -/
private theorem etale_of_epi_of_ringKrullDim_eq {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [HopfAlgebra k B] [Algebra.Smooth k H] [Algebra.Smooth k B]
    (f : H →ₐ[k] B) [hf : Epi (CommRingCat.ofHom f.toRingHom)]
    (hdim : ringKrullDim H = ringKrullDim B) : f.toRingHom.Etale := by
  algebraize [f.toRingHom]
  have : IsScalarTower k H B := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : Algebra.IsEpi H B := CommRingCat.epi_iff_epi.mp hf
  have : Algebra.FormallyUnramified H B := Algebra.FormallyUnramified.iff_comp_injective.mpr
    fun _ _ _ _ _ _ _ _ ↦ AlgHom.toRingHom_injective <| Algebra.IsEpi.ringHom_ext <|
      (AlgHom.comp_algebraMap _).trans (AlgHom.comp_algebraMap _).symm
  have : Module.Free H Ω[H⁄k] :=
    .of_equiv (HopfAlgebra.kaehlerDifferentialEquivTensorCotangentSpace k H).symm
  have hrank : Module.finrank H Ω[H⁄k] = Module.finrank B Ω[B⁄k] := by
    have h : (Module.finrank H Ω[H⁄k] : WithBot ℕ∞) = Module.finrank B Ω[B⁄k] := by
      rw [finrank_kaehlerDifferential_eq_ringKrullDim k H,
        finrank_kaehlerDifferential_eq_ringKrullDim k B, hdim]
    exact_mod_cast h
  have : Algebra.FormallyEtale H B :=
    formallyEtale_of_formallyUnramified_of_finrank_le (R := k) hrank.le
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : Algebra.FiniteType H B := .of_restrictScalars_finiteType k H B
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp ‹_›⟩

/-- **Multiplication `U_G(λ) × P_G(-λ) → G` is étale** for a smooth affine group over a field. -/
theorem etale_bigCellCoordinateMap [Algebra.Smooth k H] :
    l.bigCellCoordinateMap.toRingHom.Etale := by
  let I := l.unipotentDefiningHopfIdeal
  let J := parabolicDefiningHopfIdeal l.oppositeCocharacter
  let G := FiniteTypeCommHopfAlgCat.of k H
  let : Algebra.Smooth k (H ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal (H := G) l)
  let : Algebra.Smooth k (H ⧸ J.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal (H := G) l.oppositeCocharacter)
  have : Algebra.Smooth k ((H ⧸ I.toIdeal) ⊗[k] (H ⧸ J.toIdeal)) := .comp k (H ⧸ I.toIdeal) _
  have := l.epi_bigCellCoordinateMap
  exact etale_of_epi_of_ringKrullDim_eq l.bigCellCoordinateMap l.ringKrullDim_bigCell.symm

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
    exact ((congrArg (fun y ↦ l.bigCellInversionAlgEquiv (l.bigCellCoordinateMap y))
      (HopfAlgebra.antipodeAlgEquiv_apply x)).trans
        (l.bigCellInversionAlgEquiv_bigCellCoordinateMap_antipode x)).symm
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
    ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R _) (Ideal.Quotient.mkₐ R _)).comp
      (Bialgebra.comulAlgHom R H)) (Ideal.Quotient.mkₐ R _)).comp (Bialgebra.comulAlgHom R H)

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
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, AlgHom.toConv_comp_comulAlgHom]
  simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]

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
  have he₁ (x : H) : e₁ (Ideal.Quotient.mk _ x) = Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
      (Ideal.Quotient.mkₐ R (leviDefiningHopfIdeal l).toIdeal) (Coalgebra.comul (R := R) x) := by
    rw [AlgEquiv.trans_apply, parabolicCoordinateAlgEquiv_mk]
    generalize Coalgebra.comul (R := R) x = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [c]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨Algebra.TensorProduct.congr e₁ .refl, fun x ↦ ?_⟩
  rw [tripleBigCellCoordinateMap, AlgHom.comp_apply, ← AlgHom.toLinearMap_apply,
    parabolicBigCellCoordinateMap_toLinearMap, LinearMap.comp_apply, Bialgebra.comulAlgHom_apply]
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

end BialgHom
