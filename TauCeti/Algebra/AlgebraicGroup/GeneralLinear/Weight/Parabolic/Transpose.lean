/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Transpose
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Character
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Transposition exchanges opposite weight parabolics of `GLₙ`

Let `w` be a ranking of the indices `Fin n` in a linear order, over a commutative ring `R`. The
weight parabolic `P_w` of `GLₙ` consists of the matrices `g` with `gᵢⱼ = 0` whenever `w i < w j`.
A ranking `w'` is *opposite* to `w` when `w' i < w' j ↔ w j < w i`, for instance the ranking `w`
with values in the order dual: then `P_{w'}` is the parabolic subgroup opposite to `P_w`, the
transposes of the matrices of `P_w`. For a strictly decreasing `w` and a strictly increasing `w'`
these are the Borel subgroups `B⁺` of upper triangular and `B⁻` of lower triangular matrices.

Inverse transpose `θ(g) = (g⁻¹)ᵀ` is an involutive automorphism of `GLₙ` which exchanges `P_w`
and `P_{w'}` (`TauCeti.GeneralLinear.weightParabolicInverseTransposeIso`). When the rankings are
injective, so that both are Borel subgroups containing the diagonal torus, it inverts the diagonal
characters: `θ(b)ᵢᵢ = bᵢᵢ⁻¹`.

Transposition `τ(g) = gᵀ` is `θ` followed by inversion, an anti-automorphism of `GLₙ`. So for an
integer vector `d` and the character `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of both Borel subgroups, composition
with `τ` exchanges the functions `F` on `GLₙ` with `F(b g) = χ_d(b) F(g)` for `b` in `B_{w'}` and
the functions `f` with `f(g b) = χ_d(b) f(g)` for `b` in `B_w`
(`TauCeti.GeneralLinear.transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_iff`). The first
are the module induced from `χ_d` on `B_{w'}`, on which `GLₙ` acts by right translation, and the
second form a module under left translation. The bijection `F ↦ F ∘ τ` between them is linear; it
is not in general a morphism of comodules for these two actions, since it carries right
translation by `a` to left translation by `θ(a)`: `F((a⁻¹ g)ᵀ) = F(gᵀ θ(a))`. This file proves the
criterion for membership only.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `comapOfSurjective_inverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal`: inverse
  transpose carries a weight parabolic onto the opposite one.
* `weightParabolicInverseTransposeIso`: the induced isomorphism of the coordinate Hopf algebras of
  opposite weight parabolics.
* `weightParabolicInverseTransposeIso_symm`: its inverse is the isomorphism for the swapped
  rankings.
* `mapGroupLike_weightParabolicInverseTransposeIso_hom_weightParabolicWeightGroupLike`: it
  carries the character `χ_d` to `χ_{-d}`.
* `inverseTransposeCoordinateIso_hom_mem_rightWeightSubcomodule_iff`: `f ∘ θ` has right weight
  `χ_{-d}` for `B_w` exactly when `f` has right weight `χ_d` for `B_{w'}`.
* `transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_iff`: `F ∘ τ` has right weight `χ_d` for
  `B_w` exactly when `F` has left weight `χ_d` for `B_{w'}`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §1.16 for the
  anti-automorphism `τ`, and §2.1 for the modules induced from a Borel subgroup.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
  {w : Fin n → α} {w' : Fin n → β}

/-- **Inverse transpose exchanges opposite weight parabolics.** Let `w` and `w'` be opposite
rankings of the indices: `w' i < w' j` exactly when `w j < w i`. The inverse image of the weight
parabolic of `w` under the coordinate automorphism of `g ↦ (g⁻¹)ᵀ` is the weight parabolic of
`w'`. -/
theorem comapOfSurjective_inverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal
    (h : ∀ i j, w' i < w' j ↔ w j < w i) :
    (weightParabolicDefiningHopfIdeal R w).comapOfSurjective
        (inverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso R n).hom).2 =
      weightParabolicDefiningHopfIdeal R w' := by
  rw [HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup]
  intro A g
  -- A matrix lies in `P_{w'}` exactly when its transpose lies in `P_w`.
  rw [← pointsMulEquiv_mem_weightParabolicPoints_iff,
    ← pointsMulEquiv_mem_weightParabolicPoints_iff,
    pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso, ← inv_mem_iff,
    mem_weightParabolicPoints_iff, mem_weightParabolicPoints_iff]
  simp only [Matrix.GeneralLinearGroup.coe_inv_inverseTranspose, Matrix.transpose_apply, h]
  exact ⟨fun hg i j hij ↦ hg j i hij, fun hg i j hij ↦ hg j i hij⟩

variable {R}

/-- **Inverse transpose between opposite weight parabolics.** For opposite rankings `w` and `w'`
of the indices, the isomorphism of the coordinate Hopf algebras of the weight parabolics of `w'`
and of `w` induced by the coordinate automorphism of `g ↦ (g⁻¹)ᵀ` of `GLₙ`: inverse transpose
maps the weight parabolic of `w` isomorphically onto that of `w'`, and this is its coordinate
map. -/
noncomputable def weightParabolicInverseTransposeIso (h : ∀ i j, w' i < w' j ↔ w j < w i) :
    weightParabolicCoordinateHopfAlgebra R w' ≅ weightParabolicCoordinateHopfAlgebra R w :=
  CommHopfAlgCat.quotientIsoOfComapEq (inverseTransposeCoordinateIso R n)
    (weightParabolicDefiningHopfIdeal R w)
    (comapOfSurjective_inverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R h)

/-- Unfolding `TauCeti.GeneralLinear.weightParabolicInverseTransposeIso`: it is the isomorphism of
quotients `TauCeti.CommHopfAlgCat.quotientIsoOfComapEq` induced by inverse transpose. -/
theorem weightParabolicInverseTransposeIso_def (h : ∀ i j, w' i < w' j ↔ w j < w i) :
    weightParabolicInverseTransposeIso h =
      CommHopfAlgCat.quotientIsoOfComapEq (inverseTransposeCoordinateIso R n)
        (weightParabolicDefiningHopfIdeal R w)
        (comapOfSurjective_inverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R h) :=
  (rfl)

/-- The isomorphism between opposite weight parabolics is the restriction of inverse transpose:
it commutes with the coordinate morphisms of the two subgroups. -/
@[reassoc (attr := simp)]
theorem weightParabolicCoordinateMap_comp_weightParabolicInverseTransposeIso_hom
    (h : ∀ i j, w' i < w' j ↔ w j < w i) :
    weightParabolicCoordinateMap R w' ≫ (weightParabolicInverseTransposeIso h).hom =
      (inverseTransposeCoordinateIso R n).hom ≫ weightParabolicCoordinateMap R w := by
  rw [weightParabolicCoordinateMap_def, weightParabolicCoordinateMap_def,
    weightParabolicInverseTransposeIso_def,
    CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom]

/-- The inverse of the isomorphism between opposite weight parabolics is the restriction of
inverse transpose, which is an involution. -/
@[reassoc]
theorem weightParabolicCoordinateMap_comp_weightParabolicInverseTransposeIso_inv
    (h : ∀ i j, w' i < w' j ↔ w j < w i) :
    weightParabolicCoordinateMap R w ≫ (weightParabolicInverseTransposeIso h).inv =
      (inverseTransposeCoordinateIso R n).hom ≫ weightParabolicCoordinateMap R w' := by
  rw [weightParabolicCoordinateMap_def, weightParabolicCoordinateMap_def,
    weightParabolicInverseTransposeIso_def,
    CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_inv, ← Iso.symm_hom,
    inverseTransposeCoordinateIso_symm]

/-- **The isomorphisms between opposite weight parabolics are mutually inverse.** Inverse
transpose is an involution, so the inverse of the isomorphism from the weight parabolic of `w'` to
that of `w` is the isomorphism from the weight parabolic of `w` to that of `w'`. -/
@[simp]
theorem weightParabolicInverseTransposeIso_symm (h : ∀ i j, w' i < w' j ↔ w j < w i) :
    (weightParabolicInverseTransposeIso h).symm =
      weightParabolicInverseTransposeIso (R := R) fun i j ↦ (h j i).symm :=
  Iso.ext <| by
    have := ConcreteCategory.epi_of_surjective _ (weightParabolicCoordinateMap_surjective R w)
    rw [Iso.symm_hom, ← cancel_epi (weightParabolicCoordinateMap R w),
      weightParabolicCoordinateMap_comp_weightParabolicInverseTransposeIso_inv,
      weightParabolicCoordinateMap_comp_weightParabolicInverseTransposeIso_hom]

/-- The inverse of the isomorphism between opposite weight parabolics is the isomorphism for the
swapped rankings. -/
@[simp]
theorem weightParabolicInverseTransposeIso_inv (h : ∀ i j, w' i < w' j ↔ w j < w i) :
    (weightParabolicInverseTransposeIso h).inv =
      (weightParabolicInverseTransposeIso (R := R) fun i j ↦ (h j i).symm).hom :=
  congrArg Iso.hom (weightParabolicInverseTransposeIso_symm h)

/-- The isomorphism between opposite weight parabolics sends the restriction of a function `a`
on `GLₙ` to the restriction of `a ∘ θ`, for `θ` inverse transpose. -/
@[simp↓]
theorem weightParabolicInverseTransposeIso_hom_weightParabolicCoordinateMap
    (h : ∀ i j, w' i < w' j ↔ w j < w i) (a : coordinateHopfAlgebra R n) :
    (weightParabolicInverseTransposeIso h).hom.hom ((weightParabolicCoordinateMap R w').hom a) =
      (weightParabolicCoordinateMap R w).hom ((inverseTransposeCoordinateIso R n).hom.hom a) :=
  congr($(weightParabolicCoordinateMap_comp_weightParabolicInverseTransposeIso_hom h).hom a)

/-- The inverse of the isomorphism between opposite weight parabolics sends the restriction of a
function `a` on `GLₙ` to the restriction of `a ∘ θ`, for `θ` inverse transpose. -/
@[simp↓]
theorem weightParabolicInverseTransposeIso_inv_weightParabolicCoordinateMap
    (h : ∀ i j, w' i < w' j ↔ w j < w i) (a : coordinateHopfAlgebra R n) :
    (weightParabolicInverseTransposeIso h).inv.hom ((weightParabolicCoordinateMap R w).hom a) =
      (weightParabolicCoordinateMap R w').hom ((inverseTransposeCoordinateIso R n).hom.hom a) := by
  rw [weightParabolicInverseTransposeIso_inv,
    weightParabolicInverseTransposeIso_hom_weightParabolicCoordinateMap]

/-! ### The diagonal characters -/

/-- **Inverse transpose inverts the diagonal characters.** For opposite injective rankings `w`
and `w'`, the isomorphism between the Borel subgroups `B_{w'}` and `B_w` induced by inverse
transpose carries the `i`-th diagonal character of `B_{w'}` to the inverse of the `i`-th diagonal
character of `B_w`: the `i`-th diagonal entry of `(b⁻¹)ᵀ` is `bᵢᵢ⁻¹`. -/
theorem mapGroupLike_weightParabolicInverseTransposeIso_hom_weightParabolicDiagonalGroupLike
    (h : ∀ i j, w' i < w' j ↔ w j < w i) (hw : Function.Injective w)
    (hw' : Function.Injective w') (i : Fin n) :
    (weightParabolicInverseTransposeIso h).hom.hom.mapGroupLike
        (weightParabolicDiagonalGroupLike R hw' i) =
      (weightParabolicDiagonalGroupLike R hw i)⁻¹ := by
  refine GroupLike.val_injective ?_
  -- Inverse transpose is transposition followed by the antipode, and transposition fixes the
  -- diagonal entry `xᵢᵢ`: both sides are the restriction to `B_w` of the antipode of `xᵢᵢ`.
  rw [BialgHom.val_mapGroupLike, val_weightParabolicDiagonalGroupLike,
    weightParabolicInverseTransposeIso_hom_weightParabolicCoordinateMap, GroupLike.val_inv,
    val_weightParabolicDiagonalGroupLike, ← BialgHomClass.map_antipode,
    ← antipode_transposeCoordinateAlgEquiv, genericMatrix_apply, transposeCoordinateAlgEquiv_X]

/-- **Inverse transpose negates the weights of the diagonal characters.** For opposite injective
rankings `w` and `w'`, the isomorphism between the Borel subgroups `B_{w'}` and `B_w` induced by
inverse transpose carries the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B_{w'}` to the character
`b ↦ ∏ᵢ bᵢᵢ ^ (-dᵢ)` of `B_w`. -/
theorem mapGroupLike_weightParabolicInverseTransposeIso_hom_weightParabolicWeightGroupLike
    (h : ∀ i j, w' i < w' j ↔ w j < w i) (hw : Function.Injective w)
    (hw' : Function.Injective w') (d : Fin n → ℤ) :
    (weightParabolicInverseTransposeIso h).hom.hom.mapGroupLike
        (weightParabolicWeightGroupLike R hw' d) =
      weightParabolicWeightGroupLike R hw (-d) := by
  rw [weightParabolicWeightGroupLike_neg, weightParabolicWeightGroupLike_def,
    weightParabolicWeightGroupLike_def, map_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [map_zpow,
      mapGroupLike_weightParabolicInverseTransposeIso_hom_weightParabolicDiagonalGroupLike h hw hw',
      inv_zpow]

/-! ### Weight functions -/

/-- **Inverse transpose negates right weights.** Let `w` and `w'` be opposite injective rankings
of the indices, with Borel subgroups `B_w` and `B_{w'}` of `GLₙ`, and let
`χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` for an integer vector `d`. A function `f` on `GLₙ` satisfies
`f(g b) = χ_d(b) f(g)` for `b` in `B_{w'}` exactly when `f ∘ θ`, for `θ` inverse transpose,
satisfies the same equation for `b` in `B_w` and the character `χ_{-d}`. -/
theorem inverseTransposeCoordinateIso_hom_mem_rightWeightSubcomodule_iff
    (h : ∀ i j, w' i < w' j ↔ w j < w i) (hw : Function.Injective w)
    (hw' : Function.Injective w') {d : Fin n → ℤ} {f : coordinateHopfAlgebra R n} :
    (inverseTransposeCoordinateIso R n).hom.hom f ∈
        (weightParabolicWeightGroupLike R hw (-d)).rightWeightSubcomodule
          (weightParabolicCoordinateMap R w).hom ↔
      f ∈ (weightParabolicWeightGroupLike R hw' d).rightWeightSubcomodule
        (weightParabolicCoordinateMap R w').hom := by
  -- Inverse transpose is an involution which carries each of the two subgroups into the other.
  have h' (i j : Fin n) : w i < w j ↔ w' j < w' i := (h j i).symm
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hf' :=
      (inverseTransposeCoordinateIso R n).hom.hom.map_mem_rightWeightSubcomodule_mapGroupLike
        (weightParabolicInverseTransposeIso h').hom.hom
        (congrArg CommHopfAlgCat.Hom.hom
          (weightParabolicCoordinateMap_comp_weightParabolicInverseTransposeIso_hom h')).symm hf
    rwa [inverseTransposeCoordinateIso_hom_hom_apply_apply,
      mapGroupLike_weightParabolicInverseTransposeIso_hom_weightParabolicWeightGroupLike h' hw'
        hw, neg_neg] at hf'
  · have hf' :=
      (inverseTransposeCoordinateIso R n).hom.hom.map_mem_rightWeightSubcomodule_mapGroupLike
        (weightParabolicInverseTransposeIso h).hom.hom
        (congrArg CommHopfAlgCat.Hom.hom
          (weightParabolicCoordinateMap_comp_weightParabolicInverseTransposeIso_hom h)).symm hf
    rwa [mapGroupLike_weightParabolicInverseTransposeIso_hom_weightParabolicWeightGroupLike h hw
      hw'] at hf'

/-- **Transposition exchanges left and right weight functions of opposite Borel subgroups.** Let
`w` and `w'` be opposite injective rankings of the indices, with Borel subgroups `B_w` and
`B_{w'}` of `GLₙ`, and let `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` for an integer vector `d`. A function `F` on
`GLₙ` satisfies `F(b g) = χ_d(b) F(g)` for `b` in `B_{w'}` exactly when `f = F ∘ τ`, for `τ` the
transposition, satisfies `f(g b) = χ_d(b) f(g)` for `b` in `B_w`. -/
theorem transposeCoordinateAlgEquiv_mem_rightWeightSubcomodule_iff
    (h : ∀ i j, w' i < w' j ↔ w j < w i) (hw : Function.Injective w)
    (hw' : Function.Injective w') {d : Fin n → ℤ} {F : coordinateHopfAlgebra R n} :
    transposeCoordinateAlgEquiv R n F ∈
        (weightParabolicWeightGroupLike R hw d).rightWeightSubcomodule
          (weightParabolicCoordinateMap R w).hom ↔
      F ∈ (weightParabolicWeightGroupLike R hw' d).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w').hom.toCoalgHom := by
  -- Transposition is the antipode followed by inverse transpose. The antipode turns left weight
  -- `χ_d` for `B_{w'}` into right weight `χ_{-d}`, which inverse transpose carries to right weight
  -- `χ_d` for `B_w`.
  rw [transposeCoordinateAlgEquiv_apply, ← neg_neg d,
    inverseTransposeCoordinateIso_hom_mem_rightWeightSubcomodule_iff h hw hw',
    weightParabolicWeightGroupLike_neg, GroupLike.antipode_mem_rightWeightSubcomodule_iff,
    inv_inv, neg_neg]

end TauCeti.GeneralLinear
