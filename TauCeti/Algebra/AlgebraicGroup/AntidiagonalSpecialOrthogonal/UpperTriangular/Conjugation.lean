/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Flag
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.IsotropicBasis
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalIsotropic
import TauCeti.Algebra.Coalgebra.Comodule.Flag.Extension
import TauCeti.Data.Fin.Rev

/-!
# Conjugating connected solvable subgroups of `SO_l^J` into the upper triangular subgroup

Let `J_l` be the antidiagonal matrix and `SO_l^J = {g ∈ SL_l : g J_l gᵀ = J_l}`
(`TauCeti.AntidiagonalSpecialOrthogonal`). Over an algebraically closed field in which `2` is
invertible, every reduced, connected, solvable closed subgroup of `GL_l` contained in `SO_l^J` is
contained in a conjugate, by a rational point of `SO_l^J`, of the upper triangular subgroup of
`SO_l^J` (`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.definingHopfIdeal`). In Hopf
coordinates containment of closed subgroups is reversed, so the conclusion reads
`(definingHopfIdeal k l).conjugate g ≤ I`. This is the conjugation step in the proof that the
upper triangular subgroup is a Borel subgroup of `SO_l^J`.

The proof restricts the standard representation `k^l` to the subgroup. The symmetric form
`x ↦ y ↦ xᵀ J_l y` is invariant, so the subgroup preserves a totally isotropic subspace `N` of
dimension `l / 2` (`LinearMap.BilinForm.IsRefl.exists_maximal_isotropic_subcomodule_of_isSolvable`),
and the Lie--Kolchin theorem gives a basis of `N` in which the subgroup acts by upper triangular
matrices. That basis extends to a basis of `k^l` in which the form has Gram matrix `J_l`
(`TauCeti.AntidiagonalSpecialOrthogonal.exists_basis_toMatrix_eq_formMatrix_castLE_eq`). In the
extended basis the generic point of the subgroup has upper triangular first `l / 2` columns, and
a matrix of `O_l^J` of this shape is upper triangular
(`TauCeti.AntidiagonalSpecialOrthogonal.isUpperTriangular_iff_of_mul_formMatrix_mul_transpose`).

The change of basis matrix `P` lies in `O_l^J`, so its determinant is `±1`. If it is `-1`, it is
corrected to a point of `SO_l^J` without leaving the upper triangular subgroup: for odd `l`
replace `P` by `-P`, which acts trivially by conjugation; for even `l ≥ 2` compose with the swap
of the two middle basis vectors, which lies in `O_l^J`, has determinant `-1`, and normalizes the
upper triangular subgroup of `SO_l^J`
(`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.conj_swap_mem_pointsSubgroup`).

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular`:

* `exists_map_inv_mul_mul_map_mem_pointsSubgroup` (Lie--Kolchin for `SO_l^J`-valued points): a
  point of `SO_l^J` with values in the coordinate algebra of a reduced connected solvable group is
  conjugated into the upper triangular subgroup by a rational point of `SO_l^J`.
* `exists_conj_mem_pointsSubgroup_of_mem_constantForm`: a conjugation by a point of `O_l^J`
  into the upper triangular subgroup of `SO_l^J` can be replaced by one by a point of `SO_l^J`.
* `exists_conjugate_definingHopfIdeal_le`: a reduced, connected, solvable closed subgroup of
  `GL_l` contained in `SO_l^J` is contained in a conjugate of the upper triangular subgroup of
  `SO_l^J` by a rational point of `SO_l^J`.

## References

The argument follows the symplectic case in
`TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Borel`.
-/

public section

open CategoryTheory WithConv Module
open scoped Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular

universe u v

noncomputable section

variable {k : Type u} [Field k] {l : ℕ}

/-! ### The invariant symmetric form -/

section Form

/-- The form `x ↦ y ↦ xᵀ J_l y` is nondegenerate. -/
private theorem nondegenerate_toBilin'_formMatrix :
    (Matrix.toBilin' (formMatrix k l)).Nondegenerate :=
  (Matrix.Nondegenerate.of_det_ne_zero isUnit_det_formMatrix.ne_zero).toBilin'

/-- A matrix with `g J_l gᵀ = J_l` also satisfies `gᵀ J_l g = J_l`, so it is an isometry of the
form `x ↦ y ↦ xᵀ J_l y` acting on column vectors. -/
private theorem toBilin'_formMatrix_mulVec {g : Matrix (Fin l) (Fin l) k}
    (hg : g * formMatrix k l * gᵀ = formMatrix k l) (x y : Fin l → k) :
    Matrix.toBilin' (formMatrix k l) (g *ᵥ x) (g *ᵥ y) =
      Matrix.toBilin' (formMatrix k l) x y := by
  rw [mul_formMatrix_mul_transpose_eq_iff, ← transpose_mul_formMatrix_mul_eq_iff] at hg
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', ← Matrix.vecMul_transpose g x,
    Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    hg]

variable {Q : Type v} [CommRing Q] [HopfAlgebra k Q]

/-- If the `Q`-valued point `π` of `GL_l` lies in `SO_l^J`, the form `x ↦ y ↦ xᵀ J_l y` is
invariant under the rational points of `Q` acting on the standard representation corestricted
along `π`. -/
private theorem isInvariantForm_toBilin'_formMatrix
    (π : GeneralLinear.coordinateHopfAlgebra k l →ₐc[k] Q)
    (hπ : GeneralLinear.pointsMulEquiv l
      (toConv (π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q)) ∈
        AntidiagonalSpecialOrthogonal.pointsSubgroup l Q) :
    let _ := GeneralLinear.corestrictStandardComodule k l π
    Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := Q) (Fin l → k))
      (Matrix.toBilin' (formMatrix k l)) := by
  let _ := GeneralLinear.corestrictStandardComodule k l π
  dsimp only
  rw [Representation.isInvariantForm_iff]
  intro g x y
  let S := GeneralLinear.pointsMulEquiv l (A := k) (BialgHom.mapDomain π g)
  have hS : S = Matrix.GeneralLinearGroup.map (g.ofConv : Q →+* k)
      (GeneralLinear.pointsMulEquiv l
        (toConv (π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q))) := by
    rw [← GeneralLinear.pointsMulEquiv_mapValue]
    simp only [S, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]
  have hSmem : S ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l k := by
    rw [hS]
    exact AntidiagonalSpecialOrthogonal.map_mem_pointsSubgroup _ hπ
  have hact (w : Fin l → k) :
      Comodule.basePointsRepresentation (H := Q) (Fin l → k) g w =
        (S : Matrix (Fin l) (Fin l) k) *ᵥ w := by
    let _ := GeneralLinear.standardComodule k l
    rw [Comodule.basePointsRepresentation_corestrict,
      GeneralLinear.basePointsRepresentation_eq_mulVec, ← GeneralLinear.pointsMulEquiv_apply]
  rw [hact, hact]
  exact toBilin'_formMatrix_mulVec
    ((AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff S).mp hSmem).2 x y

end Form

/-! ### Triangularization -/

section Triangularization

variable {Q : Type v} [CommRing Q] [HopfAlgebra k Q]

/-- The matrix whose columns form a basis of `k^l` in which the form `x ↦ y ↦ xᵀ J_l y` has Gram
matrix `J_l` lies in `O_l^J`. -/
private theorem toMatrix_mem_constantForm_pointsSubgroup (b : Basis (Fin l) k (Fin l → k))
    (hb : LinearMap.BilinForm.toMatrix b (Matrix.toBilin' (formMatrix k l)) = formMatrix k l)
    [Invertible ((Pi.basisFun k (Fin l)).toMatrix b)] :
    unitOfInvertible ((Pi.basisFun k (Fin l)).toMatrix b) ∈
      ConstantForm.pointsSubgroup (formMatrix k l) := by
  have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun k (Fin l)) b
    (Matrix.toBilin' (formMatrix k l))
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin', hb,
    transpose_mul_formMatrix_mul_eq_iff, ← mul_formMatrix_mul_transpose_eq_iff] at h
  rwa [ConstantForm.mem_pointsSubgroup_iff, val_unitOfInvertible]

/-- **Correcting the determinant.** Let `2` be invertible in `k`. If conjugation by a rational
point `P₀` of `O_l^J` takes a `Q`-valued matrix `x` into the upper triangular subgroup of
`SO_l^J`, so does conjugation by some rational point of `SO_l^J`. The determinant of `P₀` is
`±1`; if it is `-1`, replace `P₀` by `-P₀` for odd `l`, and compose it with the swap of the two
middle basis vectors for even `l`. -/
theorem exists_conj_mem_pointsSubgroup_of_mem_constantForm [Invertible (2 : k)]
    {A : Type*} [CommRing A] [Algebra k A] {P₀ : GL (Fin l) k}
    (hP₀ : P₀ ∈ ConstantForm.pointsSubgroup (formMatrix k l)) {x : GL (Fin l) A}
    (hx : Matrix.GeneralLinearGroup.map (algebraMap k A) P₀⁻¹ * x *
      Matrix.GeneralLinearGroup.map (algebraMap k A) P₀ ∈ pointsSubgroup l A) :
    ∃ P ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l k,
      Matrix.GeneralLinearGroup.map (algebraMap k A) P⁻¹ * x *
        Matrix.GeneralLinearGroup.map (algebraMap k A) P ∈ pointsSubgroup l A := by
  have hP₀J := (ConstantForm.mem_pointsSubgroup_iff P₀).mp hP₀
  have hdet : (P₀ : Matrix (Fin l) (Fin l) k).det * (P₀ : Matrix (Fin l) (Fin l) k).det = 1 := by
    have h := congrArg Matrix.det hP₀J
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm] at h
    exact (isUnit_det_formMatrix.mul_eq_right).mp h
  rcases mul_self_eq_one_iff.mp hdet with h1 | h1
  · exact ⟨P₀, (AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff P₀).mpr ⟨h1, hP₀J⟩,
      hx⟩
  have hl : l ≠ 0 := by
    rintro rfl
    rw [Matrix.det_isEmpty] at h1
    have h2 : (2 : k) = 0 := by linear_combination h1
    exact two_ne_zero' k h2
  have h2 : IsUnit (2 : A) := by
    have := (isUnit_of_invertible (2 : k)).map (algebraMap k A)
    rwa [map_ofNat] at this
  rcases Nat.even_or_odd l with ⟨n, hn⟩ | hodd
  · -- For even `l`, compose with the swap of the two middle basis vectors.
    let a : Fin l := ⟨n - 1, by omega⟩
    have ha : (Fin.rev a : ℕ) = a + 1 := by simp only [Fin.val_rev, a]; omega
    have hne : a ≠ Fin.rev a := fun h ↦ by rw [← h] at ha; omega
    let D : GL (Fin l) k := permutationGL (Equiv.swap a (Fin.rev a))
    have hD : D ∈ ConstantForm.pointsSubgroup (formMatrix k l) :=
      permutationGL_mem_constantForm_pointsSubgroup (Fin.rev_swap_rev_apply a)
    have hDdet : (D : Matrix (Fin l) (Fin l) k).det = -1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, det_permutationGL,
        Equiv.Perm.sign_swap hne]
      simp
    refine ⟨P₀ * D, (AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff _).mpr
      ⟨?_, (ConstantForm.mem_pointsSubgroup_iff _).mp (mul_mem hP₀ hD)⟩, ?_⟩
    · rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, h1, hDdet, neg_one_mul, neg_neg]
    · convert conj_swap_mem_pointsSubgroup h2 ha hx using 1
      rw [mul_inv_rev, map_mul, map_mul,
        map_inv (Matrix.GeneralLinearGroup.map (algebraMap k A)) D,
        map_permutationGL,
        permutationGL_swap_inv]
      simp only [mul_assoc]
  · -- For odd `l`, replace `P₀` by `-P₀`, which acts trivially by conjugation.
    have hneg : Matrix.GeneralLinearGroup.map (algebraMap k A) (-P₀) =
        -Matrix.GeneralLinearGroup.map (algebraMap k A) P₀ := by
      ext i j
      simp
    refine ⟨-P₀, (AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff _).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Units.val_neg, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow, h1, neg_one_mul,
        neg_neg]
    · simp only [Units.val_neg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        hP₀J]
    · rw [map_inv, hneg, inv_neg, ← map_inv]
      simp only [neg_mul, mul_neg, neg_neg]
      exact hx

/-- **Adapted bases.** Let `π` be a `Q`-valued point of `SO_l^J`, where `Q` is the coordinate
algebra of a reduced, geometrically connected, geometrically solvable group over an algebraically
closed field in which `2` is invertible. The standard representation corestricted along `π` has a
basis `b` with Gram matrix `J_l` whose first `l / 2` vectors are a Lie--Kolchin basis `e` of an
invariant totally isotropic subspace `N`. -/
private theorem exists_basis_castLE_eq [IsAlgClosed k] [Invertible (2 : k)]
    [Algebra.FiniteType k Q] [IsReduced Q]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k Q))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k Q))
    (π : GeneralLinear.coordinateHopfAlgebra k l →ₐc[k] Q)
    (hπ : GeneralLinear.pointsMulEquiv l
      (toConv (π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q)) ∈
        AntidiagonalSpecialOrthogonal.pointsSubgroup l Q) :
    let _ := GeneralLinear.corestrictStandardComodule k l π
    ∃ (N : Subcomodule k Q (Fin l → k)) (e : Basis (Fin (l / 2)) k N)
      (b : Basis (Fin l) k (Fin l → k)),
      (Comodule.coefficientMatrix (C := Q) e).IsUpperTriangular ∧
        (∀ j, b (Fin.castLE (Nat.div_le_self l 2) j) = e j) ∧
        LinearMap.BilinForm.toMatrix b (Matrix.toBilin' (formMatrix k l)) = formMatrix k l := by
  let _ := GeneralLinear.corestrictStandardComodule k l π
  dsimp only
  have hsymm : (Matrix.toBilin' (formMatrix k l)).IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mpr (transpose_formMatrix k l)
  let _ : ConnectedSpace (PrimeSpectrum Q) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mp hconn
  let _ : Group.IsSolvable (WithConv (Q →ₐ[k] AlgebraicClosure k)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_iff k _).mp hsolv
  let _ : Group.IsSolvable (WithConv (Q →ₐ[k] k)) :=
    Group.isSolvable_of_isSolvable_injective
      (AlgHom.mapValue_injective (Algebra.ofId k (AlgebraicClosure k)).injective)
  obtain ⟨N, hN, hdim⟩ :=
    hsymm.isRefl.exists_maximal_isotropic_subcomodule_of_isSolvable
      nondegenerate_toBilin'_formMatrix (isInvariantForm_toBilin'_formMatrix π hπ)
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k N := N.finite
  obtain ⟨r, e, he, -⟩ :=
    Comodule.exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallySolvable
      (k := k) (H := Q) (M := N) hconn hsolv
  have hr : r = finrank k N.toSubmodule := by
    rw [← N.toSubmoduleEquiv.finrank_eq, finrank_eq_card_basis e, Fintype.card_fin]
  -- Isotropy bounds the dimension of `N` by half the dimension of `k^l`.
  have hiso := (Matrix.toBilin' (formMatrix k l)).finrank_orthogonal
    nondegenerate_toBilin'_formMatrix N.toSubmodule
  have hle := Submodule.finrank_mono hN
  simp only [Module.finrank_fin_fun] at hdim hiso
  obtain rfl : r = l / 2 := by omega
  obtain ⟨b, hbJ, hbe⟩ := exists_basis_toMatrix_eq_formMatrix_castLE_eq
    (fun a ↦ IsAlgClosed.isSquare a) hsymm nondegenerate_toBilin'_formMatrix
    (Module.finrank_fin_fun k) hN (e.map N.toSubmoduleEquiv)
  refine ⟨N, e, b, he, fun j ↦ ?_, hbJ⟩
  rw [hbe, Basis.map_apply]
  exact N.coe_toSubmoduleEquiv_apply (e j)

/-- **Lie--Kolchin for `SO_l^J`-valued points.**

Let `Q` be the coordinate algebra of a reduced, geometrically connected, geometrically solvable
affine group of finite type over an algebraically closed field `k` in which `2` is invertible. For
every bialgebra morphism `π : O(GL_l) → Q` whose `Q`-valued point lies in `SO_l^J`, some rational
point `P` of `SO_l^J` conjugates it into the upper triangular subgroup of `SO_l^J`. -/
theorem exists_map_inv_mul_mul_map_mem_pointsSubgroup [IsAlgClosed k] [Invertible (2 : k)]
    [Algebra.FiniteType k Q] [IsReduced Q]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k Q))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k Q))
    (π : GeneralLinear.coordinateHopfAlgebra k l →ₐc[k] Q)
    (hπ : GeneralLinear.pointsMulEquiv l
      (toConv (π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q)) ∈
        AntidiagonalSpecialOrthogonal.pointsSubgroup l Q) :
    ∃ P ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l k,
      Matrix.GeneralLinearGroup.map (algebraMap k Q) P⁻¹ *
          GeneralLinear.pointsMulEquiv l
            (toConv (π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q)) *
          Matrix.GeneralLinearGroup.map (algebraMap k Q) P ∈ pointsSubgroup l Q := by
  let _ := GeneralLinear.corestrictStandardComodule k l π
  obtain ⟨N, e, b, he, hbe, hbJ⟩ := exists_basis_castLE_eq hconn hsolv π hπ
  let _ := (Pi.basisFun k (Fin l)).invertibleToMatrix b
  let P₀ : GL (Fin l) k := unitOfInvertible ((Pi.basisFun k (Fin l)).toMatrix b)
  have hP₀ : P₀ ∈ ConstantForm.pointsSubgroup (formMatrix k l) :=
    toMatrix_mem_constantForm_pointsSubgroup b hbJ
  let x := GeneralLinear.pointsMulEquiv l
    (toConv (π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q))
  -- Conjugating the generic point by the change-of-basis matrix gives the coefficient matrix
  -- of `b`.
  let U := Matrix.GeneralLinearGroup.mk'' (Comodule.coefficientMatrix (C := Q) b)
    (Comodule.isUnit_det_coefficientMatrix b)
  have hmat : x * Matrix.GeneralLinearGroup.map (algebraMap k Q) P₀ =
      Matrix.GeneralLinearGroup.map (algebraMap k Q) P₀ * U := by
    ext : 1
    simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.val_map_apply,
      val_unitOfInvertible, Matrix.GeneralLinearGroup.val_mk'', P₀, U, x,
      GeneralLinear.pointsMulEquiv_apply] using
      GeneralLinear.pointToGeneralLinear_mul_map_toMatrix k l π b
  have hU : Matrix.GeneralLinearGroup.map (algebraMap k Q) P₀⁻¹ * x *
      Matrix.GeneralLinearGroup.map (algebraMap k Q) P₀ = U := by
    rw [map_inv, mul_assoc, hmat, inv_mul_cancel_left]
  -- The coefficient matrix of `b` is upper triangular on the first `l / 2` columns, hence
  -- upper triangular, as it lies in `O_l^J`.
  have hP₀Q : Matrix.GeneralLinearGroup.map (algebraMap k Q) P₀ ∈
      ConstantForm.pointsSubgroup (formMatrix Q l) := by
    have := ConstantForm.map_mem_pointsSubgroup (algebraMap k Q) hP₀
    rwa [map_formMatrix k l _ (map_zero _) (map_one _)] at this
  have hUSO : U ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l Q := by
    rw [← hU, map_inv]
    simpa only [inv_inv] using mul_mul_inv_mem_pointsSubgroup
      (h := (Matrix.GeneralLinearGroup.map (algebraMap k Q) P₀)⁻¹) (inv_mem hP₀Q) hπ
  have hUmem : U ∈ pointsSubgroup l Q := by
    rw [mem_pointsSubgroup_iff_of_mem hUSO]
    intro i j hj hji
    let j' : Fin (l / 2) := ⟨j, hj⟩
    have hjj' : Fin.castLE (Nat.div_le_self l 2) j' = j := Fin.ext rfl
    rw [Matrix.GeneralLinearGroup.val_mk'', ← hjj']
    by_cases hi : (i : ℕ) < l / 2
    · let i' : Fin (l / 2) := ⟨i, hi⟩
      have hii' : Fin.castLE (Nat.div_le_self l 2) i' = i := Fin.ext rfl
      rw [← hii', Comodule.coefficientMatrix_apply_of_comp_eq N e b (Fin.castLE_injective _) hbe]
      exact he (Fin.lt_def.mpr (Fin.lt_def.mp hji))
    · exact Comodule.coefficientMatrix_eq_zero_of_comp_eq N e b hbe
        (fun j₀ h ↦ hi (by rw [← h]; exact j₀.isLt)) j'
  exact exists_conj_mem_pointsSubgroup_of_mem_constantForm hP₀ (hU ▸ hUmem)

/-- A general-linear point lies in the closed subgroup cut out by a Hopf ideal `J` exactly when
its matrix lies in the matrix subgroup cut out by `J`. -/
private theorem mem_quotientPointsSubgroup_iff_pointsMulEquiv_mem {A : Type*} [CommRing A]
    [Algebra k A] (J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l))
    (x : WithConv (GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] A)) :
    x ∈ CommHopfAlgCat.quotientPointsSubgroup (GeneralLinear.coordinateHopfAlgebra k l) J
        (CommAlgCat.of k A) ↔
      GeneralLinear.pointsMulEquiv l x ∈ GeneralLinear.hopfIdealPointsSubgroup l J A := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, GeneralLinear.mem_hopfIdealPointsSubgroup_iff,
    MulEquiv.symm_apply_apply]

/-- **Every reduced, connected, solvable closed subgroup of `SO_l^J` is contained in a conjugate
of the upper triangular subgroup** by a rational point of `SO_l^J`, over an algebraically closed
field in which `2` is invertible. Closed subgroups are given by Hopf ideals of `GL_l`: the
hypothesis `definingHopfIdeal k l ≤ I` of `SO_l^J` says that the subgroup cut out by `I` lies in
`SO_l^J`, and the conclusion reverses subgroup containment in the same way. -/
theorem exists_conjugate_definingHopfIdeal_le [IsAlgClosed k] [Invertible (2 : k)]
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l))
    (hI : AntidiagonalSpecialOrthogonal.definingHopfIdeal k l ≤ I)
    [IsReduced (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) I)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) I))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) I)) :
    ∃ g : WithConv (GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] k),
      GeneralLinear.pointsMulEquiv l g ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l k ∧
        (definingHopfIdeal k l).conjugate g ≤ I := by
  let Q := CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) I
  let π : GeneralLinear.coordinateHopfAlgebra k l →ₐc[k] Q :=
    (CommHopfAlgCat.mkQuotient _ I).hom
  -- The generic point of the subgroup cut out by `I` lies in `SO_l^J`.
  have hπ : GeneralLinear.pointsMulEquiv l
      (toConv (π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q)) ∈
        AntidiagonalSpecialOrthogonal.pointsSubgroup l Q := by
    rw [← AntidiagonalSpecialOrthogonal.hopfIdealPointsSubgroup_definingHopfIdeal k l,
      ← mem_quotientPointsSubgroup_iff_pointsMulEquiv_mem,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro y hy
    change (CommHopfAlgCat.mkQuotient _ I).hom y = 0
    rw [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hI hy
  obtain ⟨P, hPSO, hP⟩ := exists_map_inv_mul_mul_map_mem_pointsSubgroup hconn hsolv π hπ
  let g : WithConv (GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] k) :=
    (GeneralLinear.pointsMulEquiv (R := k) (A := k) l).symm P⁻¹
  -- Conjugating the generic point by `g` is ordinary matrix conjugation by `P`.
  have hkey : GeneralLinear.pointsMulEquiv l
      (toConv ((π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q).comp
        (HopfAlgebra.pointConjugationAlgHom g))) =
      Matrix.GeneralLinearGroup.map (algebraMap k Q) P⁻¹ *
        GeneralLinear.pointsMulEquiv l
          (toConv (π : GeneralLinear.coordinateHopfAlgebra k l →ₐ[k] Q)) *
        Matrix.GeneralLinearGroup.map (algebraMap k Q) P := by
    rw [GeneralLinear.pointsMulEquiv_toConv_comp_pointConjugationAlgHom, map_inv, inv_inv]
  refine ⟨g⁻¹, ?_, HopfIdeal.conjugate_inv_le_of_mem_quotientPointsSubgroup_mkQuotient
    I (definingHopfIdeal k l) g ?_⟩
  · rwa [map_inv, MulEquiv.apply_symm_apply, inv_inv]
  · refine (mem_quotientPointsSubgroup_iff_pointsMulEquiv_mem (definingHopfIdeal k l) _).mpr ?_
    rw [hopfIdealPointsSubgroup_definingHopfIdeal]
    exact hkey ▸ hP

end Triangularization

end

end TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular
