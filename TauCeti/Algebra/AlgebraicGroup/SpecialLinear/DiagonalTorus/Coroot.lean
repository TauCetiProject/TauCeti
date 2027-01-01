/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.OppositeRootRelation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.RootSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Maximal
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Transvection.Opposite

/-!
# Simple-coroot cocharacters of the special linear group

`SpecialLinear.diagonalTorusCoordinateMap r R` parametrizes the determinant-one diagonal torus of
`SL_{r+1}` in fundamental-weight coordinates, whose dual basis is the basis of simple coroots.
Restricting to the `i`-th torus coordinate defines `simpleCorootCocharacter r R i :
O(SL_{r+1}) →ₐc[R] R[T;T⁻¹]` over any commutative ring `R`, sending `u : Aˣ` on `A`-points to
`Matrix.SpecialLinearGroup.diag2nUnit _ u` (`pointsMulEquiv_pointsHom_simpleCorootCocharacter`) and
sending a tangent vector `d` of `𝔾ₘ` to `singleSubSingle i.castSucc i.succ _`
(`tangentMatrix_derivationComp_simpleCorootCocharacter`, `derivationComp_simpleCorootCocharacter`).
On the coordinate functions it is given by the diagonal matrix with entries `T` and `T⁻¹` in the
places `i.castSucc` and `i.succ` (`simpleCorootCocharacter_coefficientMatrix`).
For `SL₂` the value at `u` is `diag(u, u⁻¹)`
(`pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero`), and these values are exactly the points
of the diagonal torus
(`mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff_exists_pointsHom`), so the functions
vanishing on the torus are those whose restriction along this cocharacter is zero
(`mem_diagonalTorusDefiningIdeal_one_iff`). Together with the root subgroups `1 + a Eᵢ,ᵢ₊₁` and
`1 + b Eᵢ₊₁,ᵢ` it satisfies the relation between opposite root groups, with constant `1`
(`hasOppositeRootRelation_simpleCorootCocharacter`). Downstream,
`TauCeti/Algebra/AlgebraicGroup/Tangent/Lie/Sl2Triple/Cocharacter.lean` specializes `r = 1, i = 0`
to attach the neutral cocharacter `𝔾ₘ ⟶ G` to an integrated `sl₂` triple.

## References

* J. S. Milne, *Algebraic Groups* (2017), Ch. 12, 21; J. E. Humphreys, *Linear Algebraic Groups*,
  §26.3.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter WithConv
open scoped LaurentPolynomial

namespace TauCeti.SpecialLinear

universe u v

variable (r : ℕ) (R : Type u) [CommRing R]

/-- **The `i`-th simple-coroot cocharacter of `SL_{r+1}`**, restricting the `i`-th coordinate of
`diagonalTorusCoordinateMap r R`. -/
noncomputable def simpleCorootCocharacter (i : Fin r) :
    coordinateHopfAlgebra R (r + 1) →ₐc[R] LaurentPolynomial R :=
  (diagonalTorusCoordinateMap r R).hom.cocharacter
    (FunLike.evalAddMonoidHom (ULift.{u} (Fin r) →₀ ℤ) (ULift.up i)).toMultiplicative

/-- Unfolding `simpleCorootCocharacter` via `diagonalTorusCoordinateMap`. -/
theorem simpleCorootCocharacter_def (i : Fin r) : simpleCorootCocharacter r R i =
    (diagonalTorusCoordinateMap r R).hom.cocharacter
      (FunLike.evalAddMonoidHom (ULift.{u} (Fin r) →₀ ℤ) (ULift.up i)).toMultiplicative := by rfl

variable {r R}

private theorem weight_castSucc (r : ℕ) (i : Fin r) : SlStd.weight r i.castSucc i = 1 := by
  simp [(Fin.castSucc_lt_succ (i := i)).ne]

private theorem weight_succ (r : ℕ) (i : Fin r) : SlStd.weight r i.succ i = -1 := by
  simp [(Fin.castSucc_lt_succ (i := i)).ne']

private theorem weight_of_ne {r : ℕ} {a : Fin (r + 1)} {i : Fin r}
    (h1 : a ≠ i.castSucc) (h2 : a ≠ i.succ) : SlStd.weight r a i = 0 := by
  simp [h1, h2]

private theorem weight_eq_ite (r : ℕ) (a : Fin (r + 1)) (i : Fin r) :
    SlStd.weight r a i = if a = i.castSucc then 1 else if a = i.succ then -1 else 0 := by
  split_ifs with h1 h2
  · subst h1; exact weight_castSucc r i
  · subst h2; exact weight_succ r i
  · exact weight_of_ne h1 h2

/-- On `A`-points, `simpleCorootCocharacter r R i` sends `u : Aˣ` to `diag2nUnit _ u`. -/
@[simp] theorem pointsMulEquiv_pointsHom_simpleCorootCocharacter {A : Type v} [CommRing A]
    [Algebra R A] (i : Fin r) (u : Aˣ) : pointsMulEquiv (R := R) (A := A) (r + 1)
      (Cocharacter.pointsHom A (simpleCorootCocharacter r R i) u) =
      Matrix.SpecialLinearGroup.diag2nUnit (Fin.castSucc_lt_succ (i := i)).ne u := by
  let ψ := (FunLike.evalAddMonoidHom (ULift.{u} (Fin r) →₀ ℤ) (ULift.up.{u} i)).toMultiplicative
  let q := DiagonalizableGroup.cocharPoints ψ
    ((DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).symm (zpowersHom Aˣ u))
  have hmap : BialgHom.mapDomain (diagonalTorusCoordinateMap r R).hom q =
      diagonalTorusPoints r R A q := by
    rw [BialgHom.mapDomain_apply, diagonalTorusPoints_apply,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  apply Matrix.SpecialLinearGroup.ext
  have hGL : Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := A) (r + 1)
        (Cocharacter.pointsHom A (simpleCorootCocharacter r R i) u)) =
      Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.diag2nUnit (Fin.castSucc_lt_succ (i := i)).ne u) := by
    rw [simpleCorootCocharacter, BialgHom.pointsHom_cocharacter, hmap,
      toGL_pointsMulEquiv_diagonalTorusPoints, Matrix.SpecialLinearGroup.toGL_diag2nUnit]
    congr 1; funext a; rw [torusCharacter_diagonalTorusWeight, torusCharacter_def]
    have hcoord (j : Fin r) : SplitTorus.pointsMulEquiv q (ULift.up j) =
        u ^ (if i = j then (1 : ℤ) else 0) := by
      rw [SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
        DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom,
        DiagonalizableGroup.pairing_def]
      congr 1; simp only [ψ, AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd,
        FunLike.evalAddMonoidHom_apply, Finsupp.single_apply, ULift.up.injEq]
    simp_rw [hcoord, ← zpow_mul]
    rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      fun h ↦ absurd (Finset.mem_univ i) h]
    simp only [↓reduceIte, one_mul]; rw [weight_eq_ite]; split_ifs <;> simp
  exact fun a b ↦ congr_fun (congr_fun (congrArg (Units.val : GL (Fin (r + 1)) A → _) hGL) a) b

/-- **Opposite simple root subgroups of `SL_{r+1}`.** The root subgroups `x(a) = 1 + a Eᵢ,ᵢ₊₁` and
`y(b) = 1 + b Eᵢ₊₁,ᵢ` and the `i`-th simple coroot `l` satisfy
`x(a) y(b) = y(b / p) l(p) x(a / p)` whenever `p = 1 + a b` is a unit. -/
theorem hasOppositeRootRelation_simpleCorootCocharacter (i : Fin r) (A : Type v) [CommRing A]
    [Algebra R A] :
    (rootSubgroupCoordinateMap (R := R) (Fin.castSucc_lt_succ (i := i)).ne).hom
      |>.HasOppositeRootRelation (rootSubgroupCoordinateMap (Fin.castSucc_lt_succ (i := i)).ne').hom
        (simpleCorootCocharacter r R i) (1 : A) := by
  refine BialgHom.hasOppositeRootRelation_one_iff.mpr fun a b p hp ↦ ?_
  apply (pointsMulEquiv (R := R) (A := A) (r + 1)).injective
  simp only [↓map_mul, ↓pointsMulEquiv_pointsHom_simpleCorootCocharacter]
  -- `simp only` does not match this lemma here, since the coordinate algebra of `𝔾ₐ` occurs in the
  -- goal as `SymmetricAlgebra R R` and in the lemma as the carrier of a bundled Hopf algebra.
  iterate 4 rw [pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap]
  refine Subtype.ext ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.SpecialLinearGroup.diag2nUnit_coe]
  exact Matrix.transvection_mul_transvection_eq_mul_diagonal_mul (Fin.castSucc_lt_succ (i := i)).ne
    a b p ↑p⁻¹ hp p.mul_inv _ (by simp) (by simp [(Fin.castSucc_lt_succ (i := i)).ne'])
    fun k h h' ↦ by simp [h, h']

attribute [local instance] standardComodule in
-- `simp↓`: as for `frobeniusBialgHom_coefficientMatrix`, `simp` would otherwise first unfold the
-- coefficient matrix in the argument.
/-- `simpleCorootCocharacter r R i` sends the coordinate matrix of `SL_{r+1}`, the coefficient
matrix of the standard representation, to the diagonal matrix with entries `T` and `T⁻¹` in the
places `i.castSucc` and `i.succ`, and `1` in the others. -/
@[simp↓] theorem simpleCorootCocharacter_coefficientMatrix (i : Fin r) (a b : Fin (r + 1)) :
    simpleCorootCocharacter r R i (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R (r + 1))
        (Pi.basisFun R (Fin (r + 1))) a b) =
      Matrix.diagonal (fun c ↦ if c = i.castSucc then LaurentPolynomial.T 1 else
        if c = i.succ then LaurentPolynomial.T (-1) else 1) a b := by
  have h := ofConv_coefficientMatrix
    (Cocharacter.pointsHom _ (simpleCorootCocharacter r R i) (LaurentPolynomial.genericUnit R)) a b
  rw [pointsMulEquiv_pointsHom_simpleCorootCocharacter, ← Cocharacter.genericPoint_eq_pointsHom,
    BialgHom.genericPoint_self, ofConv_toConv, BialgHom.coe_toAlgHom,
    Matrix.SpecialLinearGroup.diag2nUnit_coe, LaurentPolynomial.genericUnit_val,
    LaurentPolynomial.genericUnit_inv] at h
  exact h

/-- The points of the diagonal torus of `SL₂` are the values `diag(s, s⁻¹)` of the coroot
cocharacter. -/
theorem mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff_exists_pointsHom
    {A : Type v} [CommRing A] [Algebra R A]
    {g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) (CommAlgCat.of R A)} :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R 2)
        (diagonalTorusDefiningIdeal 1 R) (CommAlgCat.of R A) ↔
      ∃ s : Aˣ, g = Cocharacter.pointsHom A (simpleCorootCocharacter 1 R 0) s := by
  rw [mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff]
  constructor
  · intro hg
    let M := pointsMulEquiv (R := R) (A := A) 2 g
    have hdet : M 0 0 * M 1 1 = 1 := by
      linear_combination Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M + M 1 0 * hg.1
    refine ⟨⟨M 0 0, M 1 1, hdet, by rw [mul_comm, hdet]⟩,
      (pointsMulEquiv (R := R) (A := A) 2).injective ?_⟩
    rw [pointsMulEquiv_pointsHom_simpleCorootCocharacter]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, hg.1, hg.2]
  · rintro ⟨s, rfl⟩
    rw [pointsMulEquiv_pointsHom_simpleCorootCocharacter]
    simp

/-- **A function vanishes on the diagonal torus of `SL₂`** exactly when its restriction along the
coroot cocharacter `t ↦ diag(t, t⁻¹)` is zero. -/
theorem mem_diagonalTorusDefiningIdeal_one_iff {x : coordinateHopfAlgebra R 2} :
    x ∈ diagonalTorusDefiningIdeal 1 R ↔ simpleCorootCocharacter 1 R 0 x = 0 := by
  constructor
  · intro hx
    have h := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp
      (mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff_exists_pointsHom.mpr
        ⟨LaurentPolynomial.genericUnit R, rfl⟩) x hx
    rwa [← Cocharacter.genericPoint_eq_pointsHom, BialgHom.genericPoint_self, ofConv_toConv,
      BialgHom.coe_toAlgHom] at h
  · intro hx
    obtain ⟨s, hs⟩ :=
      mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_one_iff_exists_pointsHom.mp
        (CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup _
          (diagonalTorusDefiningIdeal 1 R))
    rw [← CommHopfAlgCat.universalPoint_apply_eq_zero_iff, hs, Cocharacter.pointsHom_apply]
    simp [hx]

/-- Differential of `simpleCorootCocharacter r R i` on tangent vectors of `𝔾ₘ`. -/
@[simp] theorem tangentMatrix_derivationComp_simpleCorootCocharacter {B : Type v} [CommRing B]
    [Algebra R B] (i : Fin r)
    (d : Derivation R (LaurentPolynomial R) (Bialgebra.CounitAlgebra R (LaurentPolynomial R) B)) :
    tangentMatrix (r + 1) (derivationComp (B := B) (simpleCorootCocharacter r R i) d) =
      LieAlgebra.SpecialLinear.singleSubSingle i.castSucc i.succ
        (MultiplicativeGroup.tangentLinearEquiv d) := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.val_singleSubSingle, tangentMatrix_apply_coe,
    HopfIdeal.quotientLieHom_apply, ← CommHopfAlgCat.hom_mkQuotient, ← coordinateMap,
    simpleCorootCocharacter, GeneralLinear.tangentMatrix_derivationComp_cocharacter_of_weightTorus
      (coordinateMap R (r + 1)).hom (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusWeight.{u} r) (hom_diagonalTorusCoordinateMap_comp_hom_coordinateMap r R) _ d]
  ext a b; rw [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, and_self, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
      toAdd_ofAdd, FunLike.evalAddMonoidHom_apply, Finsupp.coe_equivFunOnFinite_symm,
      diagonalTorusWeight_apply, weight_eq_ite]
    rcases eq_or_ne a i.castSucc with rfl | h1
    · simp only [↓reduceIte, (Fin.castSucc_lt_succ (i := i)).ne', sub_zero, one_zsmul]
    · rcases eq_or_ne a i.succ with rfl | h2
      · simp only [↓reduceIte, h1, (Fin.castSucc_lt_succ (i := i)).ne, zero_sub, neg_one_zsmul]
      · simp only [↓reduceIte, h1, h2, h1.symm, h2.symm, sub_zero, zero_zsmul]
  · have hno (x) : ¬(x = a ∧ x = b) := fun ⟨ha, hb⟩ ↦ hab (ha.symm.trans hb)
    simp only [hab, hno i.castSucc, hno i.succ, ↓reduceIte, sub_zero]

/-- On `A`-points, the simple coroot of `SL₂` sends `u : Aˣ` to `diag(u, u⁻¹)`: the form of
`pointsMulEquiv_pointsHom_simpleCorootCocharacter` with the indices `0` and `1` of `Fin 2`. -/
theorem pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero {A : Type v} [CommRing A]
    [Algebra R A] (u : Aˣ) : pointsMulEquiv (R := R) (A := A) 2
      (Cocharacter.pointsHom A (simpleCorootCocharacter 1 R 0) u) =
      Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one u := by
  simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one] using
    pointsMulEquiv_pointsHom_simpleCorootCocharacter (R := R) (0 : Fin 1) u

/-- The differential of `simpleCorootCocharacter r R i` sends a tangent vector of `𝔾ₘ` with
parameter `c` to `c` times the tangent vector of `SL_{r+1}` with matrix
`singleSubSingle i.castSucc i.succ 1`. -/
theorem derivationComp_simpleCorootCocharacter {B : Type v} [CommRing B] [Algebra R B] (i : Fin r)
    (d : Derivation R (LaurentPolynomial R) (Bialgebra.CounitAlgebra R (LaurentPolynomial R) B)) :
    derivationComp (B := B) (simpleCorootCocharacter r R i) d =
      MultiplicativeGroup.tangentLinearEquiv d • (tangentLieEquivSl (R := R) (B := B) (r + 1)).symm
        (LieAlgebra.SpecialLinear.singleSubSingle i.castSucc i.succ 1) := by
  rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, LieEquiv.eq_symm_apply, tangentLieEquivSl_apply,
    tangentMatrix_derivationComp_simpleCorootCocharacter]

end TauCeti.SpecialLinear
