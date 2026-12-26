/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Weight
import TauCeti.Algebra.MonoidAlgebra.Adjoin

/-!
# The diagonal torus of `GSp₂g`

The diagonal torus of the symplectic similitude group scheme `GSp₂g` consists of the matrices

```text
diag(z₁, …, z_g, t/z₁, …, t/z_g)
```

with multiplier `t`. Its coordinates `t, z₁, …, z_g` are independent units, so it is the
diagonalizable group `D(X_g)` of the weight lattice `X_g = ℤ × ℤ^g`
(`TauCeti.SymplecticSimilitude.Weight`), with coordinate Hopf algebra the group algebra
`R[X_g]`. A point of `D(X_g)` with values in `A` is a character `χ : X_g → Aˣ`; it goes to the
similitude whose diagonal entries are the values of `χ` on the `2g` letters `eᵢ` and `e_t - eᵢ`
(`TauCeti.SymplecticSimilitude.letterWeight`) and whose multiplier is `χ(e_t)`.

This file constructs this morphism `D(X_g) → GSp₂g` over every commutative ring `R`, on
algebra-valued points and on coordinate Hopf algebras. The coordinate morphism
`O(GSp₂g) → R[X_g]` sends the diagonal entries `x_{i,i}` and `x_{g+i,g+i}` of the generic
matrix to the monomials `zᵢ` and `t/zᵢ`, every off-diagonal entry to `0`, and the multiplier
coordinate to the monomial `t`. It is surjective, so the torus is a closed subgroup scheme of
`GSp₂g`; on points the torus map is injective.

Diagonal similitudes in general are described by
`TauCeti.SymplecticSimilitude.mk_diagonal_mem_pointsSubgroup_iff`: `(diag(x), c)` is a similitude
exactly when the two entries of each hyperbolic pair multiply to `c`.

## Main declarations

* `TauCeti.SymplecticSimilitude.diagonalTorusEntries`: the diagonal entries
  `(χ(e₁), …, χ(e_g), χ(e_t - e₁), …, χ(e_t - e_g))` of the torus point of a
  character `χ`.
* `TauCeti.SymplecticSimilitude.diagonalSimilitude`: the similitude
  `(diag(χ(eᵢ), χ(e_t - eᵢ)), χ(e_t))` of a character `χ`.
* `TauCeti.SymplecticSimilitude.diagonalTorusPoints`: the diagonal torus on algebra-valued
  points, natural in the value algebra
  (`TauCeti.SymplecticSimilitude.mapValue_diagonalTorusPoints`).
* `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap`: its coordinate Hopf algebra morphism
  `O(GSp₂g) → R[X_g]`, inducing `diagonalTorusPoints` on points
  (`TauCeti.SymplecticSimilitude.mapPointsFunctor_diagonalTorusCoordinateMap_app`).

## Main results

* `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap_matrixCoord` and its corollaries
  `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap_matrixCoord_castAdd`,
  `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap_matrixCoord_addNat` and
  `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap_matrixCoord_of_ne`: the generic matrix
  goes to `diag(z₁, …, z_g, t/z₁, …, t/z_g)`.
* `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap_multiplier` and
  `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap_multiplier_inv`: the multiplier
  coordinate and its inverse go to the monomials `t` and `t⁻¹`.
* `TauCeti.SymplecticSimilitude.diagonalTorusCoordinateMap_surjective`: the coordinate morphism is
  surjective; hence `TauCeti.SymplecticSimilitude.diagonalTorusPoints_injective`.

## References

* H. Yu, *Number of irreducible ℓ-adic local systems on a curve*, arXiv:1807.04659v5, §7.1,
  equation (7.1.1) and Remark 7.1.1, for the torus coordinates `t, z₁, …, z_g` of `GSp₂g`.
* J. S. Milne, *Algebraic Groups* (2017), §12.c (diagonalizable groups) and §21.e (split tori of
  the classical groups).
* The points map and its recovered coordinate morphism follow the construction of the diagonal
  torus of `Sp₂ₘ` in `TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Basic`.
-/

public section

open CategoryTheory Matrix WithConv
open scoped Pointwise
open TauCeti.ConstantFormSimilitude (coordinateMap matrixCoord multiplierCoordinateMap)

namespace TauCeti.SymplecticSimilitude

universe u v w

/-! ### Diagonal similitudes -/

section Diagonal

variable {R : Type u} [CommRing R] {g : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- **Diagonal similitudes**: `(diag(x), c)` lies in `GSp₂g(A)` exactly when the entries
`x_i` and `x_(g+i)` of each hyperbolic pair multiply to `c`. -/
theorem mk_diagonal_mem_pointsSubgroup_iff {x : Fin (g + g) → Aˣ} {c : Aˣ} :
    (GeneralLinearGroup.diagonal x, c) ∈ pointsSubgroup R g A ↔
      ∀ i : Fin g, x (Fin.castAdd g i) * x (i.addNat g) = c := by
  simp only [mem_pointsSubgroup_iff, GeneralLinearGroup.coe_diagonal_apply,
    diagonal_mul_JFin_mul_transpose_eq_smul_iff, ← Units.val_mul, Units.val_inj]

end Diagonal

/-! ### The torus point of a character -/

section Characters

variable {g : ℕ} {M : Type v} [CommMonoid M]

/-- **The diagonal entries of the torus point of a character** `χ` of the weight lattice:
`χ(eᵢ)` at the `i`-th entry of the first block and `χ(e_t - eᵢ)` at the `i`-th entry of the
second, that is, the values of `χ` on the letters `TauCeti.SymplecticSimilitude.letterWeight`
read in `Fin (g + g)` coordinates. -/
def diagonalTorusEntries : (Multiplicative (Weight g) →* M) →* (Fin (g + g) → M) where
  toFun χ k := χ (.ofAdd (letterWeight (finSumFinEquiv.symm k)))
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The diagonal entries of the torus point of `χ` are the values of `χ` on the letters. -/
theorem diagonalTorusEntries_apply (χ : Multiplicative (Weight g) →* M) (k : Fin (g + g)) :
    diagonalTorusEntries χ k = χ (.ofAdd (letterWeight (finSumFinEquiv.symm k))) :=
  (rfl)

/-- The `i`-th entry of the first block is `χ(eᵢ)`, the value of `χ` at `zᵢ`. -/
@[simp]
theorem diagonalTorusEntries_castAdd (χ : Multiplicative (Weight g) →* M) (i : Fin g) :
    diagonalTorusEntries χ (Fin.castAdd g i) = χ (.ofAdd (standardWeight i)) := by
  rw [diagonalTorusEntries_apply, finSumFinEquiv_symm_apply_castAdd, letterWeight_inl]

/-- The `i`-th entry of the second block is `χ(e_t - eᵢ)`, the value of `χ` at `t/zᵢ`. -/
@[simp]
theorem diagonalTorusEntries_addNat (χ : Multiplicative (Weight g) →* M) (i : Fin g) :
    diagonalTorusEntries χ (i.addNat g) = χ (.ofAdd (pairedWeight i)) := by
  rw [diagonalTorusEntries_apply, ← Fin.natAdd_eq_addNat, finSumFinEquiv_symm_apply_natAdd,
    letterWeight_inr]

/-- The two entries of each hyperbolic pair multiply to `χ(e_t)`: `zᵢ · t/zᵢ = t`. -/
theorem diagonalTorusEntries_castAdd_mul_addNat (χ : Multiplicative (Weight g) →* M)
    (i : Fin g) :
    diagonalTorusEntries χ (Fin.castAdd g i) * diagonalTorusEntries χ (i.addNat g) =
      χ (.ofAdd (multiplierWeight g)) := by
  rw [diagonalTorusEntries_castAdd, diagonalTorusEntries_addNat, ← map_mul, ← ofAdd_add,
    standardWeight_add_pairedWeight]

end Characters

section Similitude

variable (R : Type u) [CommRing R] {g : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- **The diagonal similitude of a character** `χ : X_g → Aˣ`: the matrix
`diag(χ(e₁), …, χ(e_g), χ(e_t - e₁), …, χ(e_t - e_g))` with multiplier `χ(e_t)`. -/
noncomputable def diagonalSimilitude :
    (Multiplicative (Weight g) →* Aˣ) →* pointsSubgroup R g A :=
  ((GeneralLinearGroup.diagonal.comp diagonalTorusEntries).prod
      (MonoidHom.eval (Multiplicative.ofAdd (multiplierWeight g)))).codRestrict _ fun χ ↦
    mk_diagonal_mem_pointsSubgroup_iff.mpr (diagonalTorusEntries_castAdd_mul_addNat χ)

variable {R}

/-- The diagonal similitude of `χ` is `(diag(χ(eᵢ), χ(e_t - eᵢ)), χ(e_t))`. -/
@[simp]
theorem coe_diagonalSimilitude (χ : Multiplicative (Weight g) →* Aˣ) :
    (diagonalSimilitude R χ : GL (Fin (g + g)) A × Aˣ) =
      (GeneralLinearGroup.diagonal (diagonalTorusEntries χ), χ (.ofAdd (multiplierWeight g))) :=
  (rfl)

/-- Mapping the diagonal similitude of `χ` along `φ : A → B` gives the diagonal similitude of
the character `Units.map φ ∘ χ`. -/
theorem pointsSubgroupMap_diagonalSimilitude {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (χ : Multiplicative (Weight g) →* Aˣ) :
    ConstantFormSimilitude.pointsSubgroupMap R (g + g) (JFin g R) φ (diagonalSimilitude R χ) =
      diagonalSimilitude R ((Units.map (φ : A →* B)).comp χ) := by
  refine Subtype.ext ?_
  rw [ConstantFormSimilitude.coe_pointsSubgroupMap, coe_diagonalSimilitude,
    coe_diagonalSimilitude]
  refine Prod.ext (Matrix.GeneralLinearGroup.ext fun i j ↦ ?_) rfl
  by_cases hij : i = j
  · subst hij
    simp [diagonalTorusEntries_apply]
  · simp [hij]

end Similitude

/-! ### Algebra-valued points -/

section Points

variable {R : Type u} [CommRing R] {g : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- **The diagonal torus of `GSp₂g` on algebra-valued points.** A point of the diagonalizable
group `D(X_g)`, that is, a character `χ : X_g → Aˣ`, goes to the similitude
`(diag(χ(eᵢ), χ(e_t - eᵢ)), χ(e_t))`. -/
noncomputable def diagonalTorusPoints :
    WithConv (MonoidAlgebra R (Multiplicative (Weight g)) →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R g →ₐ[R] A) :=
  (pointsMulEquiv R g A).symm.toMonoidHom.comp
    ((diagonalSimilitude R).comp DiagonalizableGroup.pointsMulEquiv.toMonoidHom)

/-- Reading a diagonal-torus point as a similitude gives the diagonal similitude of its
character. -/
@[simp]
theorem pointsMulEquiv_diagonalTorusPoints
    (t : WithConv (MonoidAlgebra R (Multiplicative (Weight g)) →ₐ[R] A)) :
    pointsMulEquiv R g A (diagonalTorusPoints t) =
      diagonalSimilitude R (DiagonalizableGroup.pointsMulEquiv t) := by
  simp [diagonalTorusPoints]

variable {B : Type v} [CommRing B] [Algebra R B]

/-- The diagonal-torus map is natural in the value algebra. -/
theorem mapValue_diagonalTorusPoints (φ : A →ₐ[R] B)
    (t : WithConv (MonoidAlgebra R (Multiplicative (Weight g)) →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R g) φ (diagonalTorusPoints t) =
      diagonalTorusPoints
        (AlgHom.mapValue (H := MonoidAlgebra R (Multiplicative (Weight g))) φ t) := by
  apply (pointsMulEquiv R g B).injective
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_diagonalTorusPoints,
    pointsMulEquiv_diagonalTorusPoints, DiagonalizableGroup.pointsMulEquiv_mapValue]
  exact pointsSubgroupMap_diagonalSimilitude φ _

end Points

/-! ### The coordinate morphism -/

section Coordinate

variable (R : Type u) [CommRing R] (g : ℕ)

/-- The natural transformation of group-valued points functors defined by the diagonal torus. -/
noncomputable def diagonalTorusPointsMap :
    HopfAlgebra.pointsFunctor (R := R) (H := MonoidAlgebra R (Multiplicative (Weight g))) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R g) where
  app A := GrpCat.ofHom diagonalTorusPoints
  naturality _ _ φ := by
    ext t
    exact (mapValue_diagonalTorusPoints φ.hom t).symm

/-- The component of the natural diagonal-torus map is `diagonalTorusPoints`. -/
@[simp]
theorem diagonalTorusPointsMap_app_apply (A : CommAlgCat.{w} R)
    (t : HopfAlgebra.points (R := R) (H := MonoidAlgebra R (Multiplicative (Weight g))) A) :
    (diagonalTorusPointsMap R g).app A t = diagonalTorusPoints t :=
  (rfl)

/-- **The coordinate morphism of the diagonal torus of `GSp₂g`**, `O(GSp₂g) → R[X_g]`, recovered
from the natural diagonal-torus map on points. Its direction is opposite to that of the
represented morphism `D(X_g) → GSp₂g`. -/
noncomputable def diagonalTorusCoordinateMap :
    coordinateHopfAlgebra R g ⟶
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (Weight g))) :=
  CommHopfAlgCat.homOfPointsMap (diagonalTorusPointsMap.{u, u} R g)

variable {R g}

/-- **The coordinate morphism induces the diagonal-torus map on points**, over value algebras of
every universe. -/
@[simp]
theorem mapPointsFunctor_diagonalTorusCoordinateMap_app (A : CommAlgCat.{w} R)
    (t : HopfAlgebra.points (R := R) (H := MonoidAlgebra R (Multiplicative (Weight g))) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (diagonalTorusCoordinateMap R g)).app A t =
      diagonalTorusPoints t := by
  rw [diagonalTorusCoordinateMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app,
    diagonalTorusPointsMap_app_apply, mapValue_diagonalTorusPoints]
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- The similitude of the generic point of `D(X_g)`, read through the coordinate morphism: the
diagonal similitude of the universal character `w ↦ w` of `X_g` with values in `R[X_g]`. -/
private theorem pointsMulEquiv_diagonalTorusCoordinateMap :
    pointsMulEquiv R g (MonoidAlgebra R (Multiplicative (Weight g)))
        (toConv ((diagonalTorusCoordinateMap R g).hom :
          coordinateHopfAlgebra R g →ₐ[R] MonoidAlgebra R (Multiplicative (Weight g)))) =
      diagonalSimilitude R
        (DiagonalizableGroup.pointsMulEquiv
          (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (Weight g)))))) := by
  rw [← pointsMulEquiv_diagonalTorusPoints, ← mapPointsFunctor_diagonalTorusCoordinateMap_app,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ofConv_toConv, AlgHom.id_comp]

/-- The universal character of `X_g` with values in `R[X_g]` sends `w` to the monomial at `w`. -/
private theorem coe_pointsMulEquiv_id (w : Multiplicative (Weight g)) :
    ((DiagonalizableGroup.pointsMulEquiv
        (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (Weight g))))) w :
          (MonoidAlgebra R (Multiplicative (Weight g)))ˣ) :
        MonoidAlgebra R (Multiplicative (Weight g))) =
      MonoidAlgebra.single w 1 := by
  rw [DiagonalizableGroup.pointsMulEquiv_apply, DiagonalizableGroup.charOfPoint_apply_coe,
    ofConv_toConv, AlgHom.id_apply]

/-- **The diagonal torus on the generic matrix**: the coordinate morphism sends the generic
matrix of `GSp₂g` to `diag(z₁, …, z_g, t/z₁, …, t/z_g)`, the diagonal matrix of the monomials at
the letters `eᵢ` and `e_t - eᵢ`. -/
theorem diagonalTorusCoordinateMap_matrixCoord :
    (matrixCoord R (g + g)).map
        (fun x ↦
          (diagonalTorusCoordinateMap R g).hom ((coordinateMap R (g + g) (JFin g R)).hom x)) =
      diagonal fun k ↦
        MonoidAlgebra.single (.ofAdd (letterWeight (finSumFinEquiv.symm k))) 1 := by
  let K := MonoidAlgebra R (Multiplicative (Weight g))
  have h := ConstantFormSimilitude.pointsMulEquiv_fst R (g + g) (JFin g R)
    (toConv ((diagonalTorusCoordinateMap R g).hom : coordinateHopfAlgebra R g →ₐ[R] K))
  -- `SymplecticSimilitude.pointsMulEquiv` abbreviates the constant-form points equivalence.
  change ((pointsMulEquiv R g K _ : GL (Fin (g + g)) K × Kˣ).1 :
    Matrix (Fin (g + g)) (Fin (g + g)) K) = _ at h
  rw [pointsMulEquiv_diagonalTorusCoordinateMap, coe_diagonalSimilitude,
    GeneralLinearGroup.coe_diagonal_apply] at h
  refine h.symm.trans (congrArg diagonal (funext fun k ↦ ?_))
  rw [diagonalTorusEntries_apply, coe_pointsMulEquiv_id]

/-- The `i`-th diagonal entry of the generic matrix restricts to the monomial `zᵢ`. -/
@[simp]
theorem diagonalTorusCoordinateMap_matrixCoord_castAdd (i : Fin g) :
    (diagonalTorusCoordinateMap R g).hom
        ((coordinateMap R (g + g) (JFin g R)).hom
          (matrixCoord R (g + g) (Fin.castAdd g i) (Fin.castAdd g i))) =
      MonoidAlgebra.single (.ofAdd (standardWeight i)) 1 := by
  have h := congrFun (congrFun (diagonalTorusCoordinateMap_matrixCoord (R := R) (g := g))
    (Fin.castAdd g i)) (Fin.castAdd g i)
  rwa [Matrix.map_apply, diagonal_apply_eq, finSumFinEquiv_symm_apply_castAdd,
    letterWeight_inl] at h

/-- The `(g + i)`-th diagonal entry of the generic matrix restricts to the monomial `t/zᵢ`. -/
@[simp]
theorem diagonalTorusCoordinateMap_matrixCoord_addNat (i : Fin g) :
    (diagonalTorusCoordinateMap R g).hom
        ((coordinateMap R (g + g) (JFin g R)).hom
          (matrixCoord R (g + g) (i.addNat g) (i.addNat g))) =
      MonoidAlgebra.single (.ofAdd (pairedWeight i)) 1 := by
  have h := congrFun (congrFun (diagonalTorusCoordinateMap_matrixCoord (R := R) (g := g))
    (i.addNat g)) (i.addNat g)
  rwa [Matrix.map_apply, diagonal_apply_eq, ← Fin.natAdd_eq_addNat,
    finSumFinEquiv_symm_apply_natAdd, letterWeight_inr, Fin.natAdd_eq_addNat] at h

/-- Every off-diagonal entry of the generic matrix restricts to `0` on the diagonal torus. -/
@[simp]
theorem diagonalTorusCoordinateMap_matrixCoord_of_ne {i j : Fin (g + g)} (hij : i ≠ j) :
    (diagonalTorusCoordinateMap R g).hom
        ((coordinateMap R (g + g) (JFin g R)).hom (matrixCoord R (g + g) i j)) = 0 := by
  have h := congrFun (congrFun (diagonalTorusCoordinateMap_matrixCoord (R := R) (g := g)) i) j
  rwa [Matrix.map_apply, diagonal_apply_ne _ hij] at h

/-- **The multiplier coordinate restricts to the monomial `t`** on the diagonal torus. -/
@[simp]
theorem diagonalTorusCoordinateMap_multiplier :
    (diagonalTorusCoordinateMap R g).hom
        ((multiplierCoordinateMap R (g + g) (JFin g R)).hom (LaurentPolynomial.T 1)) =
      MonoidAlgebra.single (.ofAdd (multiplierWeight g)) 1 := by
  let K := MonoidAlgebra R (Multiplicative (Weight g))
  have h := ConstantFormSimilitude.pointsMulEquiv_snd R (g + g) (JFin g R)
    (toConv ((diagonalTorusCoordinateMap R g).hom : coordinateHopfAlgebra R g →ₐ[R] K))
  -- `SymplecticSimilitude.pointsMulEquiv` abbreviates the constant-form points equivalence.
  change (((pointsMulEquiv R g K _ : GL (Fin (g + g)) K × Kˣ).2 : Kˣ) : K) = _ at h
  rw [pointsMulEquiv_diagonalTorusCoordinateMap, coe_diagonalSimilitude,
    coe_pointsMulEquiv_id] at h
  exact h.symm

/-- The weights `e_t` and `eᵢ` generate the weight lattice as a group. -/
private theorem closure_multiplierWeight_standardWeight :
    Subgroup.closure (insert (Multiplicative.ofAdd (multiplierWeight g))
      (Set.range fun i ↦ Multiplicative.ofAdd (standardWeight i))) = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_
  rw [← ofAdd_toAdd w, eq_zsmul_multiplierWeight_add_sum (Multiplicative.toAdd w), ofAdd_add,
    ofAdd_zsmul, ofAdd_sum]
  refine Subgroup.mul_mem _
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _)
    (Subgroup.prod_mem _ fun i _ ↦ ?_)
  rw [ofAdd_zsmul]
  exact Subgroup.zpow_mem _
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))) _

/-- **The inverse multiplier coordinate restricts to the monomial `t⁻¹`** on the diagonal
torus. -/
@[simp]
theorem diagonalTorusCoordinateMap_multiplier_inv :
    (diagonalTorusCoordinateMap R g).hom
        ((multiplierCoordinateMap R (g + g) (JFin g R)).hom (LaurentPolynomial.T (-1))) =
      MonoidAlgebra.single (.ofAdd (-multiplierWeight g)) 1 := by
  refine left_inv_eq_right_inv
    (a := MonoidAlgebra.single (.ofAdd (multiplierWeight g)) 1) ?_ ?_
  · rw [← diagonalTorusCoordinateMap_multiplier, ← map_mul, ← map_mul,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one, map_one]
  · rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, add_neg_cancel, ofAdd_zero, mul_one,
      MonoidAlgebra.one_def]

/-- **The coordinate morphism of the diagonal torus is surjective**: the torus is a closed
subgroup scheme of `GSp₂g`. Its image contains the monomials `t`, `t⁻¹`, `zᵢ` and
`zᵢ⁻¹ = t⁻¹ · t/zᵢ`, which generate `R[X_g]`. -/
theorem diagonalTorusCoordinateMap_surjective :
    Function.Surjective (diagonalTorusCoordinateMap R g).hom := by
  let G := Multiplicative (Weight g)
  let f : coordinateHopfAlgebra R g →ₐ[R] MonoidAlgebra R G := (diagonalTorusCoordinateMap R g).hom
  let T : Set G :=
    insert (.ofAdd (multiplierWeight g)) (Set.range fun i ↦ .ofAdd (standardWeight i))
  have hmem {w : Weight g} {x : coordinateHopfAlgebra R g}
      (hx : f x = MonoidAlgebra.single (.ofAdd w) 1) :
      MonoidAlgebra.of R G (.ofAdd w) ∈ f.range :=
    ⟨x, hx.trans (MonoidAlgebra.of_apply R G _).symm⟩
  -- The monomials at `±e_t` and `±eᵢ` lie in the image, and generate `R[X_g]`.
  have hT : Submonoid.closure (T ∪ T⁻¹) = ⊤ := by
    rw [← Subgroup.closure_toSubmonoid, closure_multiplierWeight_standardWeight,
      Subgroup.top_toSubmonoid]
  refine (AlgHom.range_eq_top f).mp (eq_top_iff.mpr ?_)
  rw [← MonoidAlgebra.adjoin_image_of_eq_top (R := R) hT, Algebra.adjoin_le_iff]
  rintro _ ⟨x, (rfl | ⟨i, rfl⟩) | hx, rfl⟩
  · exact hmem diagonalTorusCoordinateMap_multiplier
  · exact hmem (diagonalTorusCoordinateMap_matrixCoord_castAdd i)
  rcases Set.mem_inv.mp hx with hx | ⟨i, hi⟩
  · rw [← inv_inv x, hx, ← ofAdd_neg]
    exact hmem diagonalTorusCoordinateMap_multiplier_inv
  · -- `zᵢ⁻¹ = t⁻¹ · t/zᵢ`.
    have hx : x = .ofAdd (-standardWeight i) := by
      rw [ofAdd_neg, ← inv_inv x]
      exact congrArg _ hi.symm
    have hw : -multiplierWeight g + pairedWeight i = -standardWeight i := by
      rw [← standardWeight_add_pairedWeight i]
      abel
    have h := f.range.mul_mem (hmem diagonalTorusCoordinateMap_multiplier_inv)
      (hmem (diagonalTorusCoordinateMap_matrixCoord_addNat (R := R) i))
    rwa [← map_mul, ← ofAdd_add, hw, ← hx] at h

end Coordinate

/-! ### Injectivity on points -/

section Injective

variable {R : Type u} [CommRing R] {g : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- **The diagonal-torus map is injective on points**, since its coordinate morphism is
surjective. -/
theorem diagonalTorusPoints_injective :
    Function.Injective (diagonalTorusPoints (R := R) (g := g) (A := A)) := by
  intro s t h
  rw [← mapPointsFunctor_diagonalTorusCoordinateMap_app (CommAlgCat.of R A),
    ← mapPointsFunctor_diagonalTorusCoordinateMap_app (CommAlgCat.of R A),
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  exact ofConv_injective
    ((AlgHom.cancel_right diagonalTorusCoordinateMap_surjective).mp (toConv_injective h))

end Injective

end TauCeti.SymplecticSimilitude
