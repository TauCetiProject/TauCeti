/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Character
public import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.SubgroupWeights
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Scheme
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Induced

/-!
# Highest weight vectors of `GLₙ` are semi-invariants, and highest weights are dominant

Let `B⁺ = T ⋉ U⁺` be the subgroup of invertible upper triangular matrices of `GLₙ` over a
commutative ring `R`, with `T` the diagonal torus and `U⁺` the upper unitriangular subgroup. A
*highest weight vector* of weight `x = (x₁, …, xₙ)` in a representation `V` of `GLₙ` is a vector
which has weight `x` for `T` and is fixed by `U⁺`. This file proves two facts about such vectors.

First, they are exactly the vectors on which `B⁺` acts through the character
`χ_x : b ↦ ∏ᵢ bᵢᵢ ^ xᵢ` (`UpperTriangular.mem_weightSpace_weightGroupLike_iff`). On points this is
the factorization `b = u δ` of an upper triangular matrix into a unitriangular matrix and its
diagonal part: `δ` multiplies a weight vector by `∏ᵢ δᵢᵢ ^ xᵢ`
(`endOfPoint_diagonalPoint_tmul_of_mem_weightSpace`) and `u` fixes a `U⁺`-fixed vector
(`endOfPoint_upperUnitriangular_tmul`). Conversely the universal points of `T` and of `U⁺` are
upper triangular matrices, on which `χ_x` takes the values `x` and `1`.

Second, the weight of a nonzero highest weight vector of a flat representation is *dominant*:
`x₁ ≥ x₂ ≥ ⋯ ≥ xₙ` (`toAdd_antitone_of_mem_weightSpace`). Indeed, the matrix coefficients
`g ↦ φ(g v)` of a vector `v` on which `B⁺` acts through `χ` are functions `f` on `GLₙ` with
`f(g b) = χ(b) f(g)`, and for `χ = χ_d` there is no such nonzero function unless `d` is weakly
decreasing. So a flat representation has no nonzero vector on which `B⁺` acts through `χ_d` for
`d` not weakly decreasing (`UpperTriangular.weightSpace_weightGroupLike_eq_bot_of_not_antitone`);
the general statement behind this is `GroupLike.eq_zero_of_rightWeightSubcomodule_eq_bot`. Over a
field every representation is flat, so the highest weight of a simple representation of `GLₙ` is
dominant: this is the necessity half of the classification of the simple representations by
dominant weights. The condition is sharp: over a nonzero ring the regular representation has a
nonzero vector on which `B⁺` acts through `χ_d` exactly when `d` is weakly decreasing
(`UpperTriangular.weightSpace_self_weightGroupLike_ne_bot_iff`).

The actions are computed on points with values in a commutative `R`-algebra, through
`TauCeti.Comodule.endOfPoint`; membership in a weight space is detected by the universal point,
so no hypothesis on `R` is needed.

## Main declarations

* `TauCeti.GeneralLinear.ofConv_single_one_eq_prod_diagonalTorusCoordinates`: a point of the
  diagonal torus with coordinates `t` takes the value `∏ᵢ tᵢ ^ xᵢ` at the character `x`.
* `TauCeti.GeneralLinear.endOfPoint_diagonalPoint_tmul_of_mem_weightSpace`: a diagonal matrix
  multiplies a weight vector of weight `x` by `∏ᵢ tᵢ ^ xᵢ`.
* `TauCeti.GeneralLinear.endOfPoint_upperUnitriangular_tmul`: an upper unitriangular matrix fixes a
  vector fixed by the upper unitriangular subgroup.
* `TauCeti.GeneralLinear.UpperTriangular.endOfPoint_tmul_of_mem_weightSpace`: an upper triangular
  matrix `b` multiplies a vector on which `B⁺` acts through `χ_d` by `∏ᵢ bᵢᵢ ^ dᵢ`.
* `TauCeti.GeneralLinear.UpperTriangular.mem_weightSpace_weightGroupLike_iff`: the highest weight
  vectors of weight `x` are the vectors on which `B⁺` acts through `χ_x`.
* `TauCeti.GeneralLinear.UpperTriangular.weightSpace_weightGroupLike_eq_bot_of_not_antitone`: a
  flat representation has no nonzero vector on which `B⁺` acts through `χ_d`, unless `d` is weakly
  decreasing.
* `TauCeti.GeneralLinear.UpperTriangular.weightSpace_self_weightGroupLike_ne_bot_iff`: the
  regular representation has a nonzero vector on which `B⁺` acts through `χ_d` exactly when `d`
  is weakly decreasing.
* `TauCeti.GeneralLinear.toAdd_antitone_of_mem_weightSpace`: the weight of a nonzero highest
  weight vector of a flat representation is weakly decreasing.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.1–II.2.6.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2.
-/

public section

open WithConv TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u w

variable {R : Type u} [CommRing R] {n : ℕ}
variable {A : Type w} [CommRing A] [Algebra R A]

section Points

variable {V : Type*} [AddCommMonoid V] [Module R V]
  [Comodule R (GeneralLinear.coordinateHopfAlgebra R n) V]

/-- **The value of a point of the diagonal torus at a weight.** A point `q` of the diagonal torus
of `GLₙ` with diagonal coordinates `t₁, …, tₙ` takes the value `∏ᵢ tᵢ ^ xᵢ` at the character
`x`. -/
theorem ofConv_single_one_eq_prod_diagonalTorusCoordinates
    (q : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) →ₐ[R] A))
    (x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :
    q.ofConv (MonoidAlgebra.single x 1) =
      ((∏ i, diagonalTorusCoordinates (SplitTorus.pointsMulEquiv q) i ^
        Multiplicative.toAdd x (ULift.up i) : Aˣ) : A) := by
  have h := SplitTorus.charOfPoint_weightCharacter q ⇑(Multiplicative.toAdd x)
  rw [SplitTorus.weightCharacter_coe, ofAdd_toAdd, torusCharacter_def] at h
  rw [← DiagonalizableGroup.charOfPoint_apply_coe, h]
  exact congrArg Units.val (Fintype.prod_equiv Equiv.ulift _ _ fun i ↦ by
    rw [diagonalTorusCoordinates_apply, Equiv.ulift_apply, ULift.up_down])

/-- **Diagonal matrices act on weight vectors by monomials.** If `v` has weight `x` for the
diagonal torus of `GLₙ`, then the invertible diagonal matrix with entries `t₁, …, tₙ` in a
commutative `R`-algebra `A` multiplies `v` by `∏ᵢ tᵢ ^ xᵢ`. -/
theorem endOfPoint_diagonalPoint_tmul_of_mem_weightSpace
    {x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)} {v : V}
    (hv : v ∈ weightSpace V (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom x)
    (t : Fin n → Aˣ) (a : A) :
    Comodule.endOfPoint V (diagonalPoint (R := R) t).ofConv (a ⊗ₜ[R] v) =
      (a * ((∏ i, t i ^ Multiplicative.toAdd x (ULift.up i) : Aˣ) : A)) ⊗ₜ[R] v := by
  -- The diagonal matrix is the image of the point `q` of the torus with coordinates `t`.
  obtain ⟨q, hq⟩ : ∃ q : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) →ₐ[R]
      A), diagonalTorusCoordinates (SplitTorus.pointsMulEquiv q) = t :=
    ⟨(SplitTorus.pointsMulEquiv (R := R) (A := A)).symm fun i ↦ t i.down, by
      rw [MulEquiv.apply_symm_apply]
      exact funext fun i ↦ diagonalTorusCoordinates_apply _ i⟩
  have h := mapPointsFunctor_diagonalTorusCoordinateMap_app (R := R) (N := n)
    (CommAlgCat.of R A) q
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, diagonalTorusPoints_eq_diagonalPoint, hq]
    at h
  rw [← h, ofConv_toConv, endOfPoint_tmul_of_mem_weightSpace V _ _ a hv,
    ofConv_single_one_eq_prod_diagonalTorusCoordinates, hq]

/-- **Unitriangular matrices fix the vectors fixed by the upper unitriangular subgroup.** If the
coaction of `v`, restricted to the upper unitriangular subgroup of `GLₙ`, is `v ⊗ 1`, then every
upper unitriangular matrix with entries in a commutative `R`-algebra fixes `v`. -/
theorem endOfPoint_upperUnitriangular_tmul {v : V}
    (hu : ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
          coordinateHopfAlgebra R n →ₗ[R]
            UpperUnitriangular.coordinateHopfAlgebra R (Fin n)).lTensor V (Comodule.coact v) =
        v ⊗ₜ[R] 1)
    (g : upperUnitriangularGroup (Fin n) A) (a : A) :
    Comodule.endOfPoint V
        (generalLinearToPoint (R := R) n (g : Matrix.GeneralLinearGroup (Fin n) A)).ofConv
        (a ⊗ₜ[R] v) = a ⊗ₜ[R] v := by
  rw [← UpperUnitriangular.upperUnitriangularToPoint_comp_coordinateMap, Comodule.endOfPoint_tmul,
    AlgHom.comp_toLinearMap, LinearMap.lTensor_comp, LinearMap.comp_apply]
  -- The linear map of the restriction is the same through its coalgebra or its algebra morphism.
  rw [BialgHom.toCoalgHom_toLinearMap, ← BialgHom.toAlgHom_toLinearMap,
    ← AlgHom.toLinearMap_eq_coe] at hu
  rw [hu]
  simp [TensorProduct.smul_tmul']

namespace UpperTriangular

/-- The upper triangular subgroup of `GLₙ` acts on `v` through the character `χ` exactly when the
coaction of `v`, restricted along the coordinate morphism of the subgroup, is `v ⊗ χ`. -/
theorem mem_weightSpace_iff_lTensor_coact {χ : GroupLike R (coordinateHopfAlgebra R n)} {v : V} :
    v ∈ (definingHopfIdeal R n).weightSpace V χ ↔
      ((coordinateMap R n).hom.toCoalgHom : GeneralLinear.coordinateHopfAlgebra R n →ₗ[R]
          coordinateHopfAlgebra R n).lTensor V (Comodule.coact v) = v ⊗ₜ[R] χ.val := by
  have hq : ((coordinateMap R n).hom.toCoalgHom : GeneralLinear.coordinateHopfAlgebra R n →ₗ[R]
        coordinateHopfAlgebra R n) =
      (Ideal.Quotient.mkₐ R (definingHopfIdeal R n).toIdeal).toLinearMap := by
    rw [coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_toLinearMap _ _
  rw [HopfIdeal.mem_weightSpace, hq, LinearMap.lTensor_def]

/-- In the regular representation of `GLₙ`, the vectors on which the upper triangular subgroup
acts through the character `χ` are the functions `f` with `f(g b) = χ(b) f(g)`. -/
theorem mem_weightSpace_self_iff {χ : GroupLike R (coordinateHopfAlgebra R n)}
    {f : GeneralLinear.coordinateHopfAlgebra R n} :
    f ∈ (definingHopfIdeal R n).weightSpace (GeneralLinear.coordinateHopfAlgebra R n) χ ↔
      f ∈ χ.rightWeightSubcomodule (coordinateMap R n).hom := by
  rw [mem_weightSpace_iff_lTensor_coact, GroupLike.mem_rightWeightSubcomodule,
    Comodule.instSelf_coact]

/-- **Upper triangular matrices act on semi-invariant vectors through the character.** If the
upper triangular subgroup of `GLₙ` acts on `v` through the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ`, then an
invertible upper triangular matrix `b` with entries in a commutative `R`-algebra multiplies `v` by
`∏ᵢ bᵢᵢ ^ dᵢ`. -/
theorem endOfPoint_tmul_of_mem_weightSpace {d : Fin n → ℤ} {v : V}
    (hv : v ∈ (definingHopfIdeal R n).weightSpace V (weightGroupLike R n d))
    (b : upperTriangularGroup (Fin n) A) (a : A) :
    Comodule.endOfPoint V
        (generalLinearToPoint (R := R) n (b : Matrix.GeneralLinearGroup (Fin n) A)).ofConv
        (a ⊗ₜ[R] v) =
      (a * ((∏ i, UpperTriangularGroup.diag b i ^ d i : Aˣ) : A)) ⊗ₜ[R] v := by
  have hb : (generalLinearToPoint (R := R) n (b : Matrix.GeneralLinearGroup (Fin n) A)).ofConv =
      ((pointsMulEquiv R n (A := A)).symm b).ofConv.comp
        (Ideal.Quotient.mkₐ R (definingHopfIdeal R n).toIdeal) := by
    rw [← GeneralLinear.pointsMulEquiv_symm_apply, ← quotientPointsHom_pointsMulEquiv_symm]
    exact AlgHom.ext (CommHopfAlgCat.quotientPointsHom_apply_apply _ _ _ _)
  rw [hb, HopfIdeal.endOfPoint_comp_mkₐ_tmul_of_mem_weightSpace _ a hv,
    ← GroupLike.val_characterValue, characterValue_weightGroupLike, MulEquiv.apply_symm_apply]

/-- **Highest weight vectors are semi-invariant under the upper triangular subgroup.** A vector
`v` of weight `x` for the diagonal torus of `GLₙ` which is fixed by the upper unitriangular
subgroup is acted on by the upper triangular subgroup through the character
`b ↦ ∏ᵢ bᵢᵢ ^ xᵢ`. -/
theorem mem_weightSpace_weightGroupLike
    {x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)} {v : V}
    (hv : v ∈ weightSpace V
      (GeneralLinear.diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom x)
    (hu : ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
          GeneralLinear.coordinateHopfAlgebra R n →ₗ[R]
            UpperUnitriangular.coordinateHopfAlgebra R (Fin n)).lTensor V (Comodule.coact v) =
        v ⊗ₜ[R] 1) :
    v ∈ (definingHopfIdeal R n).weightSpace V
      (weightGroupLike R n fun i ↦ Multiplicative.toAdd x (ULift.up i)) := by
  -- The universal point of the upper triangular subgroup is an upper triangular matrix `b`, at
  -- which the character takes the value `∏ᵢ bᵢᵢ ^ xᵢ`.
  obtain ⟨b, hb, hχ⟩ : ∃ b : upperTriangularGroup (Fin n) (coordinateHopfAlgebra R n),
      (generalLinearToPoint (R := R) n
          (b : Matrix.GeneralLinearGroup (Fin n) (coordinateHopfAlgebra R n))).ofConv =
        Ideal.Quotient.mkₐ R (definingHopfIdeal R n).toIdeal ∧
      Units.val (∏ i, UpperTriangularGroup.diag b i ^ Multiplicative.toAdd x (ULift.up i)) =
        (weightGroupLike R n fun i ↦ Multiplicative.toAdd x (ULift.up i)).val := by
    let h : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n)
        (CommAlgCat.of R (coordinateHopfAlgebra R n)) := toConv (AlgHom.id R _)
    refine ⟨pointsMulEquiv R n (A := coordinateHopfAlgebra R n) h, ?_, ?_⟩
    · rw [← pointsMulEquiv_coe, generalLinearToPoint_pointToGeneralLinear]
      exact AlgHom.ext (CommHopfAlgCat.quotientPointsHom_apply_apply _ _ _ h)
    · rw [← characterValue_weightGroupLike, GroupLike.val_characterValue, ofConv_toConv,
        AlgHom.id_apply]
  -- Write `b = u * δ` with `δ` the diagonal part of `b` and `u` unitriangular.
  have hmem : (b : Matrix.GeneralLinearGroup (Fin n) (coordinateHopfAlgebra R n)) *
      (Matrix.GeneralLinearGroup.diagonal (UpperTriangularGroup.diag b))⁻¹ ∈
        upperUnitriangularGroup (Fin n) (coordinateHopfAlgebra R n) :=
    (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff b _).mpr rfl
  have hdec : generalLinearToPoint (R := R) n
        (b : Matrix.GeneralLinearGroup (Fin n) (coordinateHopfAlgebra R n)) =
      generalLinearToPoint (R := R) n
          ((b : Matrix.GeneralLinearGroup (Fin n) (coordinateHopfAlgebra R n)) *
            (Matrix.GeneralLinearGroup.diagonal (UpperTriangularGroup.diag b))⁻¹) *
        diagonalPoint (R := R) (UpperTriangularGroup.diag b) := by
    rw [diagonalPoint_def, GeneralLinear.pointsMulEquiv_symm_apply, ← generalLinearToPoint_mul,
      inv_mul_cancel_right]
  rw [HopfIdeal.mem_weightSpace_iff_endOfPoint, ← hb, ← hχ, hdec, Comodule.endOfPoint_convMul,
    LinearMap.comp_apply, endOfPoint_diagonalPoint_tmul_of_mem_weightSpace hv, one_mul]
  exact endOfPoint_upperUnitriangular_tmul hu ⟨_, hmem⟩ _

/-- **Semi-invariant vectors are weight vectors.** A vector `v` on which the upper triangular
subgroup of `GLₙ` acts through the character `b ↦ ∏ᵢ bᵢᵢ ^ xᵢ` has weight `x` for the diagonal
torus. -/
theorem mem_weightSpace_of_mem_weightSpace_weightGroupLike
    {x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)} {v : V}
    (hv : v ∈ (definingHopfIdeal R n).weightSpace V
      (weightGroupLike R n fun i ↦ Multiplicative.toAdd x (ULift.up i))) :
    v ∈ weightSpace V
      (GeneralLinear.diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom x := by
  -- The universal point of the diagonal torus is a diagonal, hence upper triangular, matrix.
  let q : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) →ₐ[R]
      MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) := toConv (AlgHom.id R _)
  have h := mapPointsFunctor_diagonalTorusCoordinateMap_app (R := R) (N := n)
    (CommAlgCat.of R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))) q
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, diagonalTorusPoints_eq_diagonalPoint,
    diagonalPoint_def, GeneralLinear.pointsMulEquiv_symm_apply,
    ← UpperTriangularGroup.coe_diagonalHom] at h
  have key := endOfPoint_tmul_of_mem_weightSpace hv (UpperTriangularGroup.diagonalHom
    (diagonalTorusCoordinates (SplitTorus.pointsMulEquiv q))) 1
  rw [← h, ofConv_toConv, UpperTriangularGroup.diag_diagonalHom, one_mul,
    ← ofConv_single_one_eq_prod_diagonalTorusCoordinates] at key
  rw [mem_weightSpace_iff_endOfPoint]
  exact key

/-- A vector on which the upper triangular subgroup acts through `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ`
has weight `d` for the diagonal torus. -/
theorem mem_weightSpace_diagonalTorus_of_mem_weightSpace_weightGroupLike {d : Fin n → ℤ} {v : V}
    (hv : v ∈ (definingHopfIdeal R n).weightSpace V (weightGroupLike R n d)) :
    v ∈ weightSpace V (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom
      (SplitTorus.weightCharacter fun i : ULift.{u} (Fin n) ↦ d i.down) :=
  mem_weightSpace_of_mem_weightSpace_weightGroupLike
    (by simpa only [SplitTorus.toAdd_weightCharacter] using hv)

/-- **Semi-invariant vectors are fixed by the unipotent radical.** A vector `v` on which the upper
triangular subgroup of `GLₙ` acts through a character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` is fixed by the upper
unitriangular subgroup: its coaction, restricted to that subgroup, is `v ⊗ 1`. -/
theorem lTensor_coact_eq_tmul_one_of_mem_weightSpace {d : Fin n → ℤ} {v : V}
    (hv : v ∈ (definingHopfIdeal R n).weightSpace V (weightGroupLike R n d)) :
    ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
        GeneralLinear.coordinateHopfAlgebra R n →ₗ[R]
          UpperUnitriangular.coordinateHopfAlgebra R (Fin n)).lTensor V (Comodule.coact v) =
      v ⊗ₜ[R] 1 := by
  -- The universal point of the upper unitriangular group is an upper triangular matrix with
  -- trivial diagonal.
  obtain ⟨u, hu⟩ : ∃ u : upperUnitriangularGroup (Fin n)
      (UpperUnitriangular.coordinateHopfAlgebra R (Fin n)),
      UpperUnitriangular.upperUnitriangularToPoint R (Fin n) u = toConv (AlgHom.id R _) :=
    ⟨_, UpperUnitriangular.upperUnitriangularToPoint_pointToUpperUnitriangular R (Fin n) _⟩
  obtain ⟨b, hb, hdiag⟩ : ∃ b : upperTriangularGroup (Fin n)
      (UpperUnitriangular.coordinateHopfAlgebra R (Fin n)),
      (b : Matrix.GeneralLinearGroup (Fin n) (UpperUnitriangular.coordinateHopfAlgebra R (Fin n))) =
        u ∧ UpperTriangularGroup.diag b = 1 :=
    ⟨⟨u, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u.property⟩, rfl,
      UpperTriangularGroup.diag_eq_one_iff.mpr u.property⟩
  have key := endOfPoint_tmul_of_mem_weightSpace hv b 1
  rw [hb, ← UpperUnitriangular.upperUnitriangularToPoint_comp_coordinateMap, hu, ofConv_toConv,
    AlgHom.id_comp, hdiag, one_mul] at key
  simp only [Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one] at key
  -- The linear map of the restriction is the same through its coalgebra or its algebra morphism.
  rw [BialgHom.toCoalgHom_toLinearMap, ← BialgHom.toAlgHom_toLinearMap,
    ← AlgHom.toLinearMap_eq_coe]
  exact (Comodule.endOfPoint_one_tmul_eq_iff _ v).mp key

/-- **Highest weight vectors are the semi-invariants of the upper triangular subgroup.** The
upper triangular subgroup of `GLₙ` acts on `v` through the character `b ↦ ∏ᵢ bᵢᵢ ^ xᵢ` exactly
when `v` has weight `x` for the diagonal torus and is fixed by the upper unitriangular
subgroup. -/
theorem mem_weightSpace_weightGroupLike_iff
    {x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)} {v : V} :
    v ∈ (definingHopfIdeal R n).weightSpace V
        (weightGroupLike R n fun i ↦ Multiplicative.toAdd x (ULift.up i)) ↔
      v ∈ weightSpace V
          (GeneralLinear.diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom x ∧
        ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
            GeneralLinear.coordinateHopfAlgebra R n →ₗ[R]
              UpperUnitriangular.coordinateHopfAlgebra R (Fin n)).lTensor V (Comodule.coact v) =
          v ⊗ₜ[R] 1 :=
  ⟨fun h ↦ ⟨mem_weightSpace_of_mem_weightSpace_weightGroupLike h,
    lTensor_coact_eq_tmul_one_of_mem_weightSpace h⟩,
    fun h ↦ mem_weightSpace_weightGroupLike h.1 h.2⟩

end UpperTriangular

end Points

section Dominant

variable {V : Type*} [AddCommGroup V] [Module R V]
  [Comodule R (GeneralLinear.coordinateHopfAlgebra R n) V] [Module.Flat R V]

/-- **No semi-invariant vectors for a weight which is not weakly decreasing.** If the integers
`d₁, …, dₙ` are not weakly decreasing, a flat representation of `GLₙ` has no nonzero vector on
which the upper triangular subgroup acts through the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ`. -/
theorem UpperTriangular.weightSpace_weightGroupLike_eq_bot_of_not_antitone {d : Fin n → ℤ}
    (hd : ¬Antitone d) :
    (UpperTriangular.definingHopfIdeal R n).weightSpace V (UpperTriangular.weightGroupLike R n d) =
      ⊥ := by
  -- There is no nonzero function `f` on `GLₙ` with `f(g b) = ∏ᵢ bᵢᵢ ^ dᵢ f(g)`.
  exact eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot R).mpr
    (GroupLike.eq_zero_of_rightWeightSubcomodule_eq_bot
      (rightWeightSubcomodule_weightGroupLike_eq_bot_of_not_antitone (R := R) hd)
      (mem_weightSpace_iff_lTensor_coact.mp hv))

/-- **The dominance criterion in the regular representation.** Over a nonzero ring, the regular
representation of `GLₙ` has a nonzero vector on which the upper triangular subgroup acts through
the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` exactly when `d` is weakly decreasing. So every dominant weight is
the weight of a nonzero highest weight vector of a flat representation. -/
theorem UpperTriangular.weightSpace_self_weightGroupLike_ne_bot_iff [Nontrivial R]
    {d : Fin n → ℤ} :
    (UpperTriangular.definingHopfIdeal R n).weightSpace (GeneralLinear.coordinateHopfAlgebra R n)
        (UpperTriangular.weightGroupLike R n d) ≠ ⊥ ↔ Antitone d := by
  refine ⟨fun h ↦ by_contra fun hd ↦ h (weightSpace_weightGroupLike_eq_bot_of_not_antitone hd),
    fun hd ↦ ?_⟩
  let _ := Comodule.leftRegular R (GeneralLinear.coordinateHopfAlgebra R n)
  obtain ⟨f, hf, hf0⟩ := Subcomodule.ne_bot_iff.mp
    (rightWeightSubcomodule_weightGroupLike_ne_bot (R := R) hd)
  exact (Submodule.ne_bot_iff _).mpr ⟨f, mem_weightSpace_self_iff.mpr hf, hf0⟩

/-- **The highest weight is dominant.** If a flat representation of `GLₙ` has a nonzero vector `v`
of weight `x = (x₁, …, xₙ)` for the diagonal torus which is fixed by the upper unitriangular
subgroup, then `x₁ ≥ x₂ ≥ ⋯ ≥ xₙ`. -/
theorem toAdd_antitone_of_mem_weightSpace
    {x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)} {v : V} (hv0 : v ≠ 0)
    (hv : v ∈ weightSpace V (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom x)
    (hu : ((UpperUnitriangular.coordinateMap R n).hom.toCoalgHom :
          coordinateHopfAlgebra R n →ₗ[R]
            UpperUnitriangular.coordinateHopfAlgebra R (Fin n)).lTensor V (Comodule.coact v) =
        v ⊗ₜ[R] 1) :
    Antitone fun i : Fin n ↦ Multiplicative.toAdd x (ULift.up i) := by
  by_contra hd
  have h := UpperTriangular.mem_weightSpace_weightGroupLike hv hu
  rw [UpperTriangular.weightSpace_weightGroupLike_eq_bot_of_not_antitone hd] at h
  exact hv0 ((Submodule.mem_bot R).mp h)

end Dominant

end TauCeti.GeneralLinear
