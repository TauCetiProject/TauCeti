/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Root.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootLine
import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Differential

/-!
# The Lie algebra of `GSp₂ₘ`

A tangent vector at the identity of `GSp₂ₘ` is given by a matrix `M` and a scalar `μ` with
`M J + J Mᵀ = μ J`. In blocks, `M = [[A, B], [C, μ - Aᵀ]]` with `B` and `C` symmetric. Hence every
tangent vector is the sum of one tangent vector of the diagonal torus and one tangent vector of
every root subgroup: off the diagonal `M` is the sum of its root components, by
`TauCeti.Symplectic.sum_tangentMatrix_coefficient_apply`. This holds over every commutative ring, in
characteristic two as well.

## Main declarations

* `TauCeti.SymplecticSimilitude.submatrix_tangentMatrix_rootSubgroup` and
  `TauCeti.SymplecticSimilitude.submatrix_tangentMatrix_splitTorus`: the differentials of the root
  subgroups and of the diagonal torus.
* `TauCeti.SymplecticSimilitude.derivation_eq_splitTorus_add_sum_rootSubgroup`: the decomposition
  of a tangent vector.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24.6, for the root space decomposition of `Sp₂ₘ`.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.GLSymplecticFin (RootSubgroupIndex)

namespace TauCeti

universe u v

namespace SymplecticSimilitude

variable {R : Type u} [CommRing R] {m : ℕ} {B : Type v} [CommRing B] [Algebra R B]

local notation "𝔤" => Derivation R (coordinateHopfAlgebra R m)
  (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B)

-- The matrix and the scalar of a tangent vector, with every implicit argument given.
local notation "tM" => @ConstantFormSimilitude.tangentMatrix R _ (m + m) (JFin m R) B _ _
local notation "tμ" => @ConstantFormSimilitude.tangentMultiplier R _ (m + m) (JFin m R) B _ _

/-! ### The symmetries of a tangent matrix -/

section Symmetry

/-- The relation `M J + J Mᵀ = μ J` of a tangent vector, in the coordinates `Fin m ⊕ Fin m`. -/
private theorem submatrix_tangentMatrix_mul_J_add (d : 𝔤) :
    (tM d).submatrix finSumFinEquiv finSumFinEquiv * J (Fin m) B +
        J (Fin m) B * ((tM d).submatrix finSumFinEquiv finSumFinEquiv)ᵀ =
      tμ d • J (Fin m) B := by
  have h := congrArg (fun M ↦ M.submatrix (finSumFinEquiv (m := m) (n := m)) finSumFinEquiv)
    (ConstantFormSimilitude.tangentMatrix_mul_add_mul_transpose d)
  simpa only [JFin_map, Matrix.submatrix_add, Pi.add_apply, Matrix.submatrix_smul, Pi.smul_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv _, Matrix.transpose_submatrix,
    JFin_submatrix] using h

/-- The upper right block of a tangent matrix of `GSp₂ₘ` is symmetric. -/
theorem tangentMatrix_inl_inr_comm (d : 𝔤) (i j : Fin m) :
    tM d (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) =
      tM d (finSumFinEquiv (.inl j)) (finSumFinEquiv (.inr i)) := by
  have h := congrFun (congrFun (submatrix_tangentMatrix_mul_J_add d) (.inl i)) (.inl j)
  simp [Matrix.J, Matrix.mul_apply, Matrix.one_apply, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right] at h
  linear_combination h

/-- The lower left block of a tangent matrix of `GSp₂ₘ` is symmetric. -/
theorem tangentMatrix_inr_inl_comm (d : 𝔤) (i j : Fin m) :
    tM d (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) =
      tM d (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inl i)) := by
  have h := congrFun (congrFun (submatrix_tangentMatrix_mul_J_add d) (.inr i)) (.inr j)
  simp [Matrix.J, Matrix.mul_apply, Matrix.one_apply, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right] at h
  linear_combination -h

/-- The lower right block of a tangent matrix of `GSp₂ₘ` is `μ - Aᵀ`, for the upper left block `A`
and the scalar `μ`. -/
theorem tangentMatrix_inr_inr (d : 𝔤) (i j : Fin m) :
    tM d (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) =
      (if i = j then tμ d else 0) -
        tM d (finSumFinEquiv (.inl j)) (finSumFinEquiv (.inl i)) := by
  have h := congrFun (congrFun (submatrix_tangentMatrix_mul_J_add d) (.inr i)) (.inl j)
  simp [Matrix.J, Matrix.mul_apply, Matrix.one_apply, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right] at h
  linear_combination h

end Symmetry

/-! ### The differential of a root subgroup -/

section RootSubgroup

variable (root : RootSubgroupIndex m)
  (d : Derivation R (AdditiveGroup.coordinateHopfAlgebra R)
    (Bialgebra.CounitAlgebra R (AdditiveGroup.coordinateHopfAlgebra R) B))

/-- **The differential of a root subgroup of `GSp₂ₘ`** has the standard root matrix. -/
theorem submatrix_tangentMatrix_rootSubgroup :
    (tM (derivationComp (B := B) (rootSubgroupCoordinateMap R root).hom d)).submatrix
        finSumFinEquiv finSumFinEquiv =
      root.tangentMatrix (AdditiveGroup.gaTangentLinearEquiv d) := by
  ext a b
  have hcoord := congrFun (congrFun ((congrArg (fun M ↦ M.submatrix finSumFinEquiv finSumFinEquiv)
    (rootSubgroupCoordinateMap_matrixCoord R root)).trans (root.hom_apply_matrix _)) a) b
  rw [Matrix.submatrix_apply, Matrix.map_apply, ConstantFormSimilitude.matrixCoord_def,
    Matrix.map_apply] at hcoord
  rw [Matrix.submatrix_apply, ConstantFormSimilitude.tangentMatrix_apply,
    algEquivSelf_derivationComp_apply]
  refine (congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R
    (AdditiveGroup.coordinateHopfAlgebra R) B (d x)) hcoord).trans ?_
  exact Symplectic.algEquivSelf_derivation_one_add_tangentMatrix_apply root d a b

/-- The differential of a root subgroup of `GSp₂ₘ` has scalar zero. -/
theorem tangentMultiplier_rootSubgroup :
    tμ (derivationComp (B := B) (rootSubgroupCoordinateMap R root).hom d) = 0 := by
  rw [ConstantFormSimilitude.tangentMultiplier_apply, algEquivSelf_derivationComp_apply]
  refine (congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R
    (AdditiveGroup.coordinateHopfAlgebra R) B (d x))
      (rootSubgroupCoordinateMap_multiplierCoord R root)).trans ?_
  rw [Derivation.map_one_eq_zero, map_zero]

end RootSubgroup

/-! ### The differential of the diagonal torus -/

section Torus

variable (v : ULift.{u} (Fin (m + 1)) → B)

/-- **The differential of the diagonal torus of `GSp₂ₘ`.** The tangent vector with coordinates
`(v₀, v₁, …, vₘ)` goes to `diag(v₁, …, vₘ, v₀ - v₁, …, v₀ - vₘ)`. -/
theorem submatrix_tangentMatrix_splitTorus :
    (tM (derivationComp (B := B) (splitTorusCoordinateMap R m).hom
      ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v))).submatrix
        finSumFinEquiv finSumFinEquiv =
      Matrix.diagonal (Sum.elim (fun i ↦ v (ULift.up i.succ))
        fun i ↦ v (ULift.up 0) - v (ULift.up i.succ)) := by
  ext a b
  have hcoord := congrFun (congrFun (splitTorusCoordinateMap_matrixCoord (R := R) (m := m))
    (finSumFinEquiv a)) (finSumFinEquiv b)
  rw [Matrix.map_apply, ConstantFormSimilitude.matrixCoord_def, Matrix.map_apply] at hcoord
  rw [Matrix.submatrix_apply, ConstantFormSimilitude.tangentMatrix_apply,
    algEquivSelf_derivationComp_apply]
  refine (congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R _ B
    ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v x)) hcoord).trans ?_
  obtain rfl | hab := eq_or_ne a b
  · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply,
      SplitTorus.algEquivSelf_tangentLinearEquiv_symm_single, toAdd_ofAdd]
    rcases a with i | i
    · simp [weightEquiv_standardWeight]
    · rw [letterWeight_inr, weightEquiv_pairedWeight,
        Finsupp.sum_sub_index fun _ _ _ ↦ sub_smul _ _ _]
      simp
  · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _
      (finSumFinEquiv.injective.ne hab), map_zero, map_zero]

/-- The differential of the diagonal torus of `GSp₂ₘ` has as scalar the coordinate `v₀`. -/
theorem tangentMultiplier_splitTorus :
    tμ (derivationComp (B := B) (splitTorusCoordinateMap R m).hom
      ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v)) = v (ULift.up 0) := by
  rw [ConstantFormSimilitude.tangentMultiplier_apply, algEquivSelf_derivationComp_apply]
  refine (congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R _ B
    ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v x))
      splitTorusCoordinateMap_multiplierCoord).trans ?_
  rw [SplitTorus.algEquivSelf_tangentLinearEquiv_symm_single, toAdd_ofAdd,
    weightEquiv_multiplierWeight]
  simp

end Torus

/-! ### The decomposition of a tangent vector -/

/-- **Every tangent vector of `GSp₂ₘ` is the sum of a tangent vector of the diagonal torus and of
tangent vectors of the root subgroups.** The coordinates on the torus are the scalar and the first
`m` diagonal entries, and those on the root subgroups are the matrix entries `coefficient`. -/
theorem derivation_eq_splitTorus_add_sum_rootSubgroup [Fintype (RootSubgroupIndex m)] (d : 𝔤) :
    d = derivationComp (B := B) (splitTorusCoordinateMap R m).hom
        ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm fun k ↦
          (Fin.cons (tμ d) (fun i ↦ tM d (finSumFinEquiv (.inl i))
            (finSumFinEquiv (.inl i))) : Fin (m + 1) → B) k.down) +
      ∑ root : RootSubgroupIndex m, derivationComp (B := B) (rootSubgroupCoordinateMap R root).hom
        ((AdditiveGroup.gaTangentLinearEquiv (R := R) (B := B)).symm
          (root.coefficient ((tM d).submatrix finSumFinEquiv finSumFinEquiv))) := by
  apply ConstantFormSimilitude.derivation_ext
  · apply (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
    ext x y
    simp only [Matrix.reindex_apply, Equiv.symm_symm, map_add, map_sum, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.sum_apply]
    have ht := congrFun (congrFun (submatrix_tangentMatrix_splitTorus (R := R) fun k ↦
      (Fin.cons (tμ d) (fun i ↦ tM d (finSumFinEquiv (.inl i))
        (finSumFinEquiv (.inl i))) : Fin (m + 1) → B) k.down) x) y
    rw [Matrix.submatrix_apply] at ht
    have hr (root : RootSubgroupIndex m) (c : B) :
        tM (derivationComp (B := B) (rootSubgroupCoordinateMap R root).hom
          ((AdditiveGroup.gaTangentLinearEquiv (R := R) (B := B)).symm c))
            (finSumFinEquiv x) (finSumFinEquiv y) = root.tangentMatrix c x y := by
      have h := congrFun (congrFun (submatrix_tangentMatrix_rootSubgroup (R := R) root
        ((AdditiveGroup.gaTangentLinearEquiv (R := R) (B := B)).symm c)) x) y
      rwa [Matrix.submatrix_apply, LinearEquiv.apply_symm_apply] at h
    rw [ht, Finset.sum_congr rfl fun root _ ↦ hr root _]
    obtain rfl | hxy := eq_or_ne x y
    · rw [Finset.sum_eq_zero fun root _ ↦ root.tangentMatrix_apply_self _ _, add_zero,
        Matrix.diagonal_apply_eq]
      rcases x with i | i
      · simp
      · rw [tangentMatrix_inr_inr, ite_eq_left rfl]
        simp
    · rw [Matrix.diagonal_apply_ne _ hxy, zero_add,
        Symplectic.sum_tangentMatrix_coefficient_apply (fun i j ↦ ?_) (fun i j ↦ ?_)
          (fun i j hij ↦ ?_) hxy, Matrix.submatrix_apply]
      · exact tangentMatrix_inl_inr_comm d i j
      · exact tangentMatrix_inr_inl_comm d i j
      · rw [Matrix.submatrix_apply, Matrix.submatrix_apply, tangentMatrix_inr_inr, ite_eq_right hij,
          zero_sub]
  · rw [map_add, map_sum, tangentMultiplier_splitTorus,
      Finset.sum_eq_zero fun root _ ↦ tangentMultiplier_rootSubgroup root _, add_zero]
    simp

variable (R m) in
/-- **The Lie algebra of `GSp₂ₘ` is spanned by those of the diagonal torus and of the root
subgroups**, over every commutative ring. -/
theorem range_splitTorus_sup_iSup_range_rootSubgroup_eq_top :
    LinearMap.range (Derivation.dualCotangentMap (splitTorusCoordinateMap R m).hom) ⊔
      ⨆ root : RootSubgroupIndex m,
        LinearMap.range (Derivation.dualCotangentMap (rootSubgroupCoordinateMap R root).hom) =
      ⊤ := by
  classical
  let := Fintype.ofFinite (RootSubgroupIndex m)
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have h := congrArg (Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
    (derivation_eq_splitTorus_add_sum_rootSubgroup
      (Derivation.cotangentLinearEquiv (R := R) (B := R) y))
  rw [LinearEquiv.symm_apply_apply, map_add, map_sum] at h
  rw [h]
  refine Submodule.add_mem_sup ?_ (Submodule.sum_mem _ fun root _ ↦
    Submodule.mem_iSup_of_mem root ?_)
  · rw [← Derivation.dualCotangentMap_cotangentLinearEquiv_symm]
    exact LinearMap.mem_range_self _ _
  · rw [← Derivation.dualCotangentMap_cotangentLinearEquiv_symm]
    exact LinearMap.mem_range_self _ _

end SymplecticSimilitude

end TauCeti
