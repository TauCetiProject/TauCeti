/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.Bialgebra.ProductIdeal
public import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit
import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.Category.Ring.Epi
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic
import TauCeti.Topology.Irreducible

/-!
# The dynamic big cell

The multiplication of the dynamic unipotent group with the opposite dynamic parabolic has
complementary tangent directions. The two subgroups meet in the identity, so multiplication
has unique factors over every value algebra: it is a monomorphism of schemes
(`BialgHom.mono_specMap_bigCellCoordinateMap`), over any base ring. A point of the group factors
through it exactly when it is a product of points of the two subgroups
(`BialgHom.exists_comp_bigCellCoordinateMap_eq_iff`). The equality of dimensions
makes this product dominant for smooth connected affine groups over fields. The same dimension
argument applied to open subsets of the product shows that their images contain dense opens.
Distinct components of the opposite parabolic would give disjoint opens in the ambient group. This
gives geometric connectedness of the parabolic and, by the limit morphism onto the Levi, of the
Levi. When `λ` is given by a cocharacter `ψ` of a diagonalizable group `D(X)` with a homomorphism to
the ambient group, the opposite parabolic is the parabolic of `ψ⁻¹`, and the density of the big cell
takes the form `BialgHom.injective_map_parabolic_cocharacter_inv_unipotent_comp_comul`.

The product with the parabolic factor first has its own coordinate morphism
`BialgHom.parabolicBigCellCoordinateMap`; the two orders differ by inversion
(`BialgHom.bigCellInversionAlgEquiv_bigCellCoordinateMap_antipode`). A point factors through it
exactly when it is a product in that order
(`BialgHom.exists_comp_parabolicBigCellCoordinateMap_eq_iff`).

The Levi decomposition splits the parabolic factor into the opposite dynamic unipotent subgroup and
the dynamic Levi subgroup. The product with three factors has the coordinate morphism
`BialgHom.tripleBigCellCoordinateMap`, over any base ring, and `BialgHom.tripleBigCellAlgEquiv`
compares it with the product with two factors
(`BialgHom.tripleBigCellAlgEquiv_parabolicBigCellCoordinateMap`). A point factors through it exactly
when it is a product of points of the three subgroups in that order
(`BialgHom.exists_comp_tripleBigCellCoordinateMap_eq_iff`), and the three factors are unique
(`TauCeti.Cocharacter.eq_of_unipotent_mul_levi_mul_unipotent_eq`).

For formally smooth groups over any base ring all three multiplication maps are formally étale; see
`TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FormallyEtale`. For smooth groups over any base
ring all three products are open in the ambient group; see
`TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion`.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory WithConv

universe u v

namespace BialgHom

open TauCeti TauCeti.Cocharacter TauCeti.AlgebraicGeometry

variable {R : Type v} {H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable (l : H →ₐc[R] LaurentPolynomial R)

/-- The coordinate morphism for multiplication of the dynamic unipotent subgroup by
the opposite dynamic parabolic. -/
noncomputable def bigCellCoordinateMap :
    H →ₐ[R] (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) :=
  Bialgebra.productCoordinateMap R _ _

/-- The coordinate morphism is comultiplication followed by the two quotient maps. -/
theorem bigCellCoordinateMap_toLinearMap :
    l.bigCellCoordinateMap.toLinearMap =
      TensorProduct.map (Ideal.Quotient.mkₐ R _).toLinearMap
        (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ Coalgebra.comul :=
  Bialgebra.productCoordinateMap_toLinearMap R _ _

/-- Composing a point of the product with the coordinate morphism multiplies, in the point group
of the ambient group, its unipotent factor by its opposite-parabolic factor. -/
theorem toConv_comp_bigCellCoordinateMap {A : Type*} [CommRing A] [Algebra R A]
    (f : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) →ₐ[R] A) :
    toConv (f.comp l.bigCellCoordinateMap) =
      toConv ((f.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R _)) *
        toConv ((f.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R _)) :=
  Bialgebra.toConv_comp_productCoordinateMap f

open scoped Pointwise in
/-- A point of the ambient group that factors through the big cell is the product of a point of the
dynamic unipotent subgroup and a point of the opposite dynamic parabolic. -/
theorem toConv_comp_bigCellCoordinateMap_mem {A : Type*} [CommRing A] [Algebra R A]
    (f : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) →ₐ[R] A) :
    toConv (f.comp l.bigCellCoordinateMap) ∈
      (unipotent A l * parabolic A l.oppositeCocharacter : Set (WithConv (H →ₐ[R] A))) := by
  rw [toConv_comp_bigCellCoordinateMap]
  exact Set.mul_mem_mul (l.toConv_comp_mkₐ_mem_unipotent _)
    (toConv_comp_mkₐ_mem_parabolic _ _)

/-- A point of the ambient group factors through the coordinate morphism if and only if it is the
product of a point of the dynamic unipotent subgroup and a point of the opposite dynamic
parabolic. -/
theorem exists_comp_bigCellCoordinateMap_eq_iff {A : Type*} [CommRing A] [Algebra R A]
    {g : H →ₐ[R] A} :
    (∃ f : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
        (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) →ₐ[R] A,
      f.comp l.bigCellCoordinateMap = g) ↔
      ∃ u ∈ unipotent A l, ∃ p ∈ parabolic A l.oppositeCocharacter, u * p = toConv g := by
  rw [bigCellCoordinateMap, Bialgebra.exists_comp_productCoordinateMap_eq_iff]
  simp only [mem_unipotent_iff_toIdeal_le_ker, mem_parabolic_iff_toIdeal_le_ker,
    AlgHom.toRingHom_eq_coe, exists_and_left]

/-- The coordinate morphism for multiplication of the opposite dynamic parabolic by the dynamic
unipotent subgroup, the product in the other order. -/
noncomputable def parabolicBigCellCoordinateMap :
    H →ₐ[R] (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
      (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) :=
  Bialgebra.productCoordinateMap R _ _

/-- The coordinate morphism is comultiplication followed by the two quotient maps. -/
theorem parabolicBigCellCoordinateMap_toLinearMap :
    l.parabolicBigCellCoordinateMap.toLinearMap =
      TensorProduct.map (Ideal.Quotient.mkₐ R _).toLinearMap
        (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ Coalgebra.comul :=
  Bialgebra.productCoordinateMap_toLinearMap R _ _

/-- Composing a point of the product with the coordinate morphism multiplies, in the point group
of the ambient group, its opposite-parabolic factor by its unipotent factor. -/
theorem toConv_comp_parabolicBigCellCoordinateMap {A : Type*} [CommRing A] [Algebra R A]
    (f : (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
      (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) →ₐ[R] A) :
    toConv (f.comp l.parabolicBigCellCoordinateMap) =
      toConv ((f.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R _)) *
        toConv ((f.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R _)) :=
  Bialgebra.toConv_comp_productCoordinateMap f

/-- A point of the ambient group factors through the coordinate morphism if and only if it is the
product of a point of the opposite dynamic parabolic and a point of the dynamic unipotent
subgroup. -/
theorem exists_comp_parabolicBigCellCoordinateMap_eq_iff {A : Type*} [CommRing A] [Algebra R A]
    {g : H →ₐ[R] A} :
    (∃ f : (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
        (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) →ₐ[R] A,
      f.comp l.parabolicBigCellCoordinateMap = g) ↔
      ∃ p ∈ parabolic A l.oppositeCocharacter, ∃ u ∈ unipotent A l, p * u = toConv g := by
  rw [parabolicBigCellCoordinateMap, Bialgebra.exists_comp_productCoordinateMap_eq_iff]
  simp only [mem_unipotent_iff_toIdeal_le_ker, mem_parabolic_iff_toIdeal_le_ker,
    AlgHom.toRingHom_eq_coe, exists_and_left]

/-- Inversion of both factors followed by their exchange, on the coordinate rings of the products
of the dynamic unipotent subgroup and the opposite dynamic parabolic in the two orders. -/
noncomputable def bigCellInversionAlgEquiv :
    (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ≃ₐ[R]
        (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
          (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) :=
  (Algebra.TensorProduct.congr (HopfAlgebra.antipodeAlgEquiv (R := R))
    (HopfAlgebra.antipodeAlgEquiv (R := R))).trans (Algebra.TensorProduct.comm R _ _)

/-- The formula for `BialgHom.bigCellInversionAlgEquiv` on pure tensors. -/
@[simp]
theorem bigCellInversionAlgEquiv_tmul (x : H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)
    (y : H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) :
    l.bigCellInversionAlgEquiv (x ⊗ₜ y) =
      HopfAlgebra.antipode R y ⊗ₜ HopfAlgebra.antipode R x := by
  simp [bigCellInversionAlgEquiv]

/-- **The two orders of multiplication differ by inversion**: `(u p)⁻¹ = p⁻¹ u⁻¹`. -/
theorem bigCellInversionAlgEquiv_bigCellCoordinateMap_antipode (x : H) :
    l.bigCellInversionAlgEquiv (l.bigCellCoordinateMap (HopfAlgebra.antipode R x)) =
      l.parabolicBigCellCoordinateMap x := by
  -- Inversion on the factors cancels inversion on the ambient group, reversing their order.
  rw [bigCellCoordinateMap, parabolicBigCellCoordinateMap, Bialgebra.productCoordinateMap_apply,
    Bialgebra.productCoordinateMap_apply,
    HopfAlgebra.antipode_comul_antidistrib_apply]
  generalize Coalgebra.comul (R := R) x = z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      bigCellInversionAlgEquiv_tmul, Ideal.Quotient.mkₐ_eq_mk,
      ← HopfAlgebra.Quotient.antipode_mk, HopfAlgebra.antipode_antipode]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Points of the product of the dynamic unipotent subgroup and the opposite dynamic parabolic
are determined by their composites with the coordinate morphism: the factors of a product are
unique. -/
theorem comp_bigCellCoordinateMap_injective (A : Type*) [CommRing A] [Algebra R A] :
    Function.Injective fun f : _ →ₐ[R] A ↦ f.comp l.bigCellCoordinateMap := by
  intro f g h
  have hfg := congrArg toConv h
  rw [toConv_comp_bigCellCoordinateMap, toConv_comp_bigCellCoordinateMap] at hfg
  have hpair := Subgroup.mul_injective_of_disjoint
    (disjoint_unipotent_parabolic_oppositeCocharacter l)
    (a₁ := (⟨_, l.toConv_comp_mkₐ_mem_unipotent _⟩,
      ⟨_, toConv_comp_mkₐ_mem_parabolic _ _⟩))
    (a₂ := (⟨_, l.toConv_comp_mkₐ_mem_unipotent _⟩,
      ⟨_, toConv_comp_mkₐ_mem_parabolic _ _⟩)) hfg
  refine Algebra.TensorProduct.ext ?_ ?_
  · exact (AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective R _)).mp
      (toConv_injective (congrArg (fun z ↦ z.1.val) hpair))
  · exact (AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective R _)).mp
      (toConv_injective (congrArg (fun z ↦ z.2.val) hpair))

/-- **Multiplication `U_G(λ) × P_G(-λ) → G` is a monomorphism**, over any base ring. -/
theorem mono_specMap_bigCellCoordinateMap :
    Mono (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  have := l.bigCellCoordinateMap.epi_ofHom_of_comp_injective l.comp_bigCellCoordinateMap_injective
  rw [← Quiver.Hom.unop_op (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom), ← Scheme.Spec_map]
  exact Scheme.Spec.map_mono _

/-- Multiplication of the dynamic unipotent subgroup by the opposite parabolic is
universally injective. -/
theorem universallyInjective_specMap_bigCellCoordinateMap :
    UniversallyInjective (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) :=
  have := l.mono_specMap_bigCellCoordinateMap
  inferInstance

section Triple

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

/-- The Levi decomposition `U_G(-λ) × Z_G(λ) ≃ P_G(-λ)`, times `U_G(λ)`, on coordinate
rings: the coordinate ring of `P_G(-λ) × U_G(λ)` is that of `U_G(-λ) × Z_G(λ) × U_G(λ)`. -/
noncomputable def tripleBigCellAlgEquiv :
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) ⊗[R]
      (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ≃ₐ[R] l.TripleBigCellRing :=
  Algebra.TensorProduct.congr
    (l.oppositeCocharacter.parabolicCoordinateAlgEquiv.trans (Algebra.TensorProduct.congr .refl
      (Ideal.quotientEquivAlgOfEq R (by rw [leviDefiningHopfIdeal_oppositeCocharacter])))) .refl

/-- The formula for `BialgHom.tripleBigCellAlgEquiv` on pure tensors: the function `x` on the group,
restricted to `P_G(-λ)`, goes to its comultiplication restricted to `U_G(-λ) × Z_G(λ)`, and the
second factor `y` is unchanged. -/
@[simp]
theorem tripleBigCellAlgEquiv_mk_tmul (x : H) (y : H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) :
    l.tripleBigCellAlgEquiv (Ideal.Quotient.mk _ x ⊗ₜ y) =
      Bialgebra.productCoordinateMap R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
        (leviDefiningHopfIdeal l).toIdeal x ⊗ₜ y := by
  rw [tripleBigCellAlgEquiv, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  congr 1
  rw [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, parabolicCoordinateAlgEquiv_mk,
    Bialgebra.productCoordinateMap_apply]
  generalize Coalgebra.comul (R := R) x = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The Levi decomposition compares two and three factors**: it turns multiplication
`P_G(-λ) × U_G(λ) → G` into multiplication `U_G(-λ) × Z_G(λ) × U_G(λ) → G`. -/
@[simp]
theorem tripleBigCellAlgEquiv_parabolicBigCellCoordinateMap (x : H) :
    l.tripleBigCellAlgEquiv (l.parabolicBigCellCoordinateMap x) =
      l.tripleBigCellCoordinateMap x := by
  rw [parabolicBigCellCoordinateMap, Bialgebra.productCoordinateMap_apply,
    tripleBigCellCoordinateMap, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  generalize Coalgebra.comul (R := R) x = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A point of the ambient group factors through the coordinate morphism if and only if it is the
product of a point of the opposite dynamic unipotent subgroup, a point of the dynamic Levi subgroup
and a point of the dynamic unipotent subgroup. -/
theorem exists_comp_tripleBigCellCoordinateMap_eq_iff {A : Type*} [CommRing A] [Algebra R A]
    {g : H →ₐ[R] A} :
    (∃ f : l.TripleBigCellRing →ₐ[R] A, f.comp l.tripleBigCellCoordinateMap = g) ↔
      ∃ v ∈ unipotent A l.oppositeCocharacter, ∃ z ∈ levi A l, ∃ u ∈ unipotent A l,
        v * z * u = toConv g := by
  -- The Levi decomposition identifies points of the product with three and with two factors.
  have hiff : (∃ f : l.TripleBigCellRing →ₐ[R] A, f.comp l.tripleBigCellCoordinateMap = g) ↔
      ∃ f : _ →ₐ[R] A, f.comp l.parabolicBigCellCoordinateMap = g := by
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨f.comp l.tripleBigCellAlgEquiv.toAlgHom, AlgHom.ext fun x ↦ ?_⟩
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        tripleBigCellAlgEquiv_parabolicBigCellCoordinateMap]
    · rintro ⟨f, rfl⟩
      refine ⟨f.comp l.tripleBigCellAlgEquiv.symm.toAlgHom, AlgHom.ext fun x ↦ ?_⟩
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        ← tripleBigCellAlgEquiv_parabolicBigCellCoordinateMap, AlgEquiv.symm_apply_apply]
  rw [hiff, exists_comp_parabolicBigCellCoordinateMap_eq_iff]
  constructor
  · rintro ⟨p, hp, u, hu, hpu⟩
    obtain ⟨v, hv, z, hz, rfl⟩ := exists_mem_unipotent_mem_levi hp
    rw [levi_oppositeCocharacter] at hz
    exact ⟨v, hv, z, hz, u, hu, hpu⟩
  · rintro ⟨v, hv, z, hz, u, hu, hvzu⟩
    rw [← levi_oppositeCocharacter] at hz
    exact ⟨v * z, mul_mem (unipotent_le_parabolic hv) (levi_le_parabolic hz), u, hu, hvzu⟩

variable {l} in
/-- **The factors of a point of the big cell are unique**: a product of a point of the opposite
dynamic unipotent subgroup, a point of the dynamic Levi subgroup and a point of the dynamic
unipotent subgroup determines the three points. -/
theorem _root_.TauCeti.Cocharacter.eq_of_unipotent_mul_levi_mul_unipotent_eq {A : Type*}
    [CommRing A] [Algebra R A] {v₁ v₂ z₁ z₂ u₁ u₂ : WithConv (H →ₐ[R] A)}
    (hv₁ : v₁ ∈ unipotent A l.oppositeCocharacter) (hv₂ : v₂ ∈ unipotent A l.oppositeCocharacter)
    (hz₁ : z₁ ∈ levi A l) (hz₂ : z₂ ∈ levi A l) (hu₁ : u₁ ∈ unipotent A l)
    (hu₂ : u₂ ∈ unipotent A l) (h : v₁ * z₁ * u₁ = v₂ * z₂ * u₂) :
    v₁ = v₂ ∧ z₁ = z₂ ∧ u₁ = u₂ := by
  rw [← levi_oppositeCocharacter] at hz₁ hz₂
  have hp := Subgroup.mul_injective_of_disjoint
    (disjoint_unipotent_parabolic_oppositeCocharacter (A := A) l).symm
    (a₁ := (⟨v₁ * z₁, mul_mem (unipotent_le_parabolic hv₁) (levi_le_parabolic hz₁)⟩, ⟨u₁, hu₁⟩))
    (a₂ := (⟨v₂ * z₂, mul_mem (unipotent_le_parabolic hv₂) (levi_le_parabolic hz₂)⟩, ⟨u₂, hu₂⟩)) h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hp
  obtain ⟨hv, hz⟩ := eq_of_unipotent_mul_levi_eq hv₁ hv₂ hz₁ hz₂ hp.1
  exact ⟨hv, hz, hp.2⟩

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

end Triple

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
variable (l : H →ₐc[k] LaurentPolynomial k)

/-- For a smooth affine group over a field, the product of the dynamic unipotent subgroup and the
opposite dynamic parabolic has the dimension of the group: the two factors have complementary
tangent spaces. -/
theorem ringKrullDim_bigCell [Algebra.Smooth k H] :
    ringKrullDim ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) = ringKrullDim H := by
  let I := l.unipotentDefiningHopfIdeal
  let J := parabolicDefiningHopfIdeal l.oppositeCocharacter
  let : IsNoetherianRing (H ⧸ I.toIdeal) := Algebra.FiniteType.isNoetherianRing k _
  rw [ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType,
    I.ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth,
    J.ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth, ← Nat.cast_add]
  exact (congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞))
    (Submodule.finrank_add_eq_of_isCompl
      l.isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter)).trans
    (HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹Algebra.Smooth k H›)

private theorem locallyOfFiniteType_specMap_bigCellCoordinateMap [Algebra.FiniteType k H] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  rw [CommRingCat.hom_ofHom]
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k H)
  rw [AlgHom.toRingHom_eq_coe, l.bigCellCoordinateMap.comp_algebraMap]
  exact RingHom.finiteType_algebraMap.mpr (FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _)

/-- Multiplication of the dynamic unipotent subgroup with the opposite dynamic parabolic is
dominant for a smooth connected affine group of finite type over a field. -/
theorem isDominant_specMap_bigCellCoordinateMap [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    IsDominant (Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) := by
  let := l.locallyOfFiniteType_specMap_bigCellCoordinateMap
  let := l.universallyInjective_specMap_bigCellCoordinateMap
  let : IrreducibleSpace (Spec (CommRingCat.of H)) :=
    (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k
      (_root_.CommHopfAlgCat.of k H)).irreducibleSpace k _
  apply Scheme.Hom.isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le
  · rw [topologicalKrullDim_Spec]
    exact (ringKrullDim_lt_top_of_finiteType k H).ne
  · rw [topologicalKrullDim_Spec, topologicalKrullDim_Spec, l.ringKrullDim_bigCell]

/-- The coordinate map of multiplication of the dynamic unipotent subgroup with the opposite
dynamic parabolic is injective for a smooth connected affine group of finite type. -/
theorem injective_map_unipotent_parabolic_oppositeCocharacter_comp_comul [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    Function.Injective
      (TensorProduct.map
        (Ideal.Quotient.mkₐ k l.unipotentDefiningHopfIdeal.toIdeal).toLinearMap
        (Ideal.Quotient.mkₐ k
          (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul) := by
  let : IsReduced H := isReduced_of_smooth k H
  rw [← l.bigCellCoordinateMap_toLinearMap]
  exact (RingHom.denseRange_comap_iff_injective l.bigCellCoordinateMap.toRingHom).mp
    l.isDominant_specMap_bigCellCoordinateMap.denseRange

/-- The product with the opposite dynamic parabolic first is also schematically dominant. -/
theorem injective_map_parabolic_oppositeCocharacter_unipotent_comp_comul [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    Function.Injective
      (TensorProduct.map
        (Ideal.Quotient.mkₐ k
          (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal).toLinearMap
        (Ideal.Quotient.mkₐ k l.unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul) := by
  rw [← l.parabolicBigCellCoordinateMap_toLinearMap]
  have hinj := l.injective_map_unipotent_parabolic_oppositeCocharacter_comp_comul
  rw [← l.bigCellCoordinateMap_toLinearMap] at hinj
  intro x y hxy
  simp only [AlgHom.toLinearMap_apply,
    ← l.bigCellInversionAlgEquiv_bigCellCoordinateMap_antipode] at hxy
  exact (HopfAlgebra.antipodeAlgEquiv (R := k) (A := H)).injective <| by
    simpa only [HopfAlgebra.antipodeAlgEquiv_apply] using
      hinj (l.bigCellInversionAlgEquiv.injective hxy)

/-- **The big cell of a cocharacter through a diagonalizable group is dense.** Let `G = Spec H` be a
smooth connected affine group over a field, with a homomorphism `D(X) → G` whose coordinate map is
`π`, and let `λ = π.cocharacter ψ` for a cocharacter `ψ` of `D(X)`. A function on `G` is determined
by its pullback along the multiplication `P(-λ) × U(λ) → G`. Here `P(-λ)` is written as the dynamic
parabolic of the inverse cocharacter `ψ⁻¹`. -/
theorem injective_map_parabolic_cocharacter_inv_unipotent_comp_comul {X : Type*} [CommGroup X]
    (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    Function.Injective (TensorProduct.map
      (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap
      (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul) := by
  -- The quotient by the ideal of `P(-λ)` depends on the cocharacter, so substitute a variable.
  have key (m : H →ₐc[k] LaurentPolynomial k) (hm : m = (π.cocharacter ψ).oppositeCocharacter) :
      Function.Injective (TensorProduct.map
        (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal m).toIdeal).toLinearMap
        (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
          Coalgebra.comul) := by
    subst hm
    exact (π.cocharacter ψ).injective_map_parabolic_oppositeCocharacter_unipotent_comp_comul
  exact key _ (π.cocharacter_inv ψ)

/-- Over an algebraically closed field, every nonempty open of the product of the dynamic
unipotent subgroup and the opposite parabolic has image with dense interior. In particular,
this applies to the open connected components of the product. -/
theorem dense_interior_image_specMap_bigCellCoordinateMap
    [IsAlgClosed k] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (V : (Spec (CommRingCat.of ((H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)))).Opens)
    (hV : Set.Nonempty V.carrier) :
    Dense (interior
      ((Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)) '' V.carrier)) := by
  let B := (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)
  let m := Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)
  let : HopfAlgebra k B := inferInstance
  let : Algebra.FiniteType k B := FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let : JacobsonSpace (Spec (CommRingCat.of B)) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp
      (isJacobsonRing_of_finiteType (A := k) (B := B))
  obtain ⟨x, hx, hclosed⟩ := nonempty_inter_closedPoints hV V.isOpen.isLocallyClosed
  obtain ⟨q, rfl⟩ := PrimeSpectrum.exists_kernelPoint_eq_of_isClosed (k := k) x hclosed
  have hdim : ringKrullDim H ≤ topologicalKrullDim V := by
    rw [← l.ringKrullDim_bigCell, topologicalKrullDim_opens_eq_iSup_ringKrullDim_stalk]
    refine le_iSup_of_le ⟨_, hx⟩ ?_
    rw [ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight,
      AlgHom.kernelPoint_asIdeal,
      HopfAlgebra.height_kernel_eq_height_augmentation (toConv q),
      ← HopfAlgebra.ringKrullDim_eq_height_augmentation (k := k)]
  let : LocallyOfFiniteType m := l.locallyOfFiniteType_specMap_bigCellCoordinateMap
  let : UniversallyInjective m := l.universallyInjective_specMap_bigCellCoordinateMap
  let : IrreducibleSpace (Spec (CommRingCat.of H)) :=
    (geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k
      (_root_.CommHopfAlgCat.of k H)).irreducibleSpace k _
  have hdom : IsDominant (V.ι ≫ m) :=
    (V.ι ≫ m).isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le
      (by rw [topologicalKrullDim_Spec]; exact (ringKrullDim_lt_top_of_finiteType k H).ne)
      (by rwa [topologicalKrullDim_Spec])
  have hconstructible :=
    (TopologicalSpace.NoetherianSpace.isCompact V.carrier).isConstructible V.isOpen
  apply (m.isConstructible_image hconstructible).dense_interior
  have hrange : Set.range (fun x ↦ m (V.ι x)) = m '' V.carrier := by
    rw [Set.range_comp', Scheme.Opens.range_ι]
    rfl
  rw [← hrange]
  exact hdom.denseRange

private theorem connectedSpace_parabolic_oppositeCocharacter_of_isAlgClosed
    [IsAlgClosed k] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    ConnectedSpace
      (PrimeSpectrum (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) := by
  let U := H ⧸ l.unipotentDefiningHopfIdeal.toIdeal
  let P := H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal
  let X := Spec (CommRingCat.of (U ⊗[k] P))
  let m := Spec.map (CommRingCat.ofHom l.bigCellCoordinateMap.toRingHom)
  let : UniversallyInjective m := l.universallyInjective_specMap_bigCellCoordinateMap
  let : Nontrivial U := Bialgebra.nontrivial (A := U) k
  let : Nontrivial H := Bialgebra.nontrivial (A := H) k
  let : Nontrivial (U ⊗[k] P) := Bialgebra.nontrivial (A := U ⊗[k] P) k
  let : IrreducibleSpace X :=
    { toNonempty := inferInstanceAs (Nonempty (Spec (CommRingCat.of (U ⊗[k] P))))
      isPreirreducible_univ := m.injective.isPreirreducible_univ_of_dense_interior_image
        fun V hV hVne ↦
          l.dense_interior_image_specMap_bigCellCoordinateMap ⟨V, hV⟩ hVne }
  let : ConnectedSpace (PrimeSpectrum (U ⊗[k] P)) := inferInstanceAs (ConnectedSpace X)
  exact RingHom.connectedSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.includeRight : P →ₐ[k] U ⊗[k] P).toRingHom
    (Algebra.TensorProduct.includeRight_injective (algebraMap k U).injective)

/-- For a smooth connected affine group of finite type, the dynamic parabolic of any
cocharacter is geometrically connected. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    geometricallyConnectedCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (parabolicDefiningHopfIdeal l)) := by
  let K := AlgebraicClosure k
  let G := _root_.CommHopfAlgCat.of k H
  let P := _root_.CommHopfAlgCat.quotient G (parabolicDefiningHopfIdeal l)
  let lK := l.baseChangeCocharacter K
  let : Algebra.Smooth K (K ⊗[k] H) := Algebra.Smooth.baseChange k H K
  let : ConnectedSpace (PrimeSpectrum (K ⊗[k] H)) :=
    ((geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k G).baseChange k K G)
      |>.connectedSpace
  have hc := lK.oppositeCocharacter.connectedSpace_parabolic_oppositeCocharacter_of_isAlgClosed
  rw [oppositeCocharacter_oppositeCocharacter] at hc
  let e := _root_.CommHopfAlgCat.ofIso
    (CommHopfAlgCat.quotientBaseChangeIso (H := G) (K := K) (parabolicDefiningHopfIdeal l))
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := K) P)) := by
    apply (PrimeSpectrum.homeomorphOfRingEquiv e.toAlgEquiv.toRingEquiv).connectedSpace_iff.mp
    exact (congrArg (fun I : HopfIdeal K (K ⊗[k] H) ↦
      ConnectedSpace (PrimeSpectrum ((K ⊗[k] H) ⧸ I.toIdeal)))
      (baseChangeHopfIdeal_parabolicDefiningHopfIdeal (S := K) l)).mpr hc
  exact geometricallyConnectedCommHopfAlgProperty.of_baseChange k K P
    (.of_connectedSpace K _)

/-- For a smooth connected affine group of finite type, the centralizer of a cocharacter
is geometrically connected. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    geometricallyConnectedCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k H)
        (leviDefiningHopfIdeal l)) := by
  let f := (parabolicLimitToLeviCoordinateMap l).hom.toAlgHom
  exact geometricallyConnectedCommHopfAlgProperty.of_injective
    f (parabolicLimitToLeviCoordinateMap_injective l)
    l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal

end Field

end BialgHom
