/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.RootSubgroup
import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootLine

/-!
# The Lie algebra of `GSp₂ₘ`

A tangent vector at the identity of `GSp₂ₘ` is given by a matrix `M` and a scalar `μ` with
`M J + J Mᵀ = μ J`. In blocks, `M = [[A, B], [C, μ - Aᵀ]]` with `B` and `C` symmetric. Hence every
tangent vector is the sum of one tangent vector of the diagonal torus and one tangent vector of
every root subgroup. This holds over every commutative ring, in characteristic two as well.

## Main declarations

* `TauCeti.GLSymplecticFin.RootSubgroupIndex.sum_tangentMatrix_coefficient_apply`: off the diagonal,
  a matrix with the symmetries above is the sum of its root components.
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

/-! ### The root components of a matrix -/

namespace GLSymplecticFin.RootSubgroupIndex

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The coefficient of a root in a matrix: its entry at the place where the root matrix has its
parameter. -/
def coefficient (N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) : RootSubgroupIndex m → R
  | .positiveLong i => N (.inl i) (.inr i)
  | .negativeLong i => N (.inr i) (.inl i)
  | .difference i j _ => N (.inl i) (.inl j)
  | .positiveSum i j _ => N (.inl i) (.inr j)
  | .negativeSum i j _ => N (.inr i) (.inl j)

/-- A root matrix has zero diagonal. -/
theorem tangentMatrix_apply_self (root : RootSubgroupIndex m) (c : R) (x : Fin m ⊕ Fin m) :
    root.tangentMatrix c x x = 0 := by
  cases root <;> cases x <;> simp [Matrix.single_apply] <;> grind

/-- An entry which vanishes for the integral root matrix vanishes for every parameter. -/
private theorem tangentMatrix_apply_eq_zero {root : RootSubgroupIndex m} {x y : Fin m ⊕ Fin m}
    (h : root.tangentMatrix (1 : ℤ) x y = 0) (c : R) : root.tangentMatrix c x y = 0 := by
  have h₁ : root.tangentMatrix (1 : R) x y = 0 := by
    have h' := congrFun (congrFun (root.map_tangentMatrix (Int.castAddHom R) 1) x) y
    rw [Matrix.map_apply, h, map_zero] at h'
    simpa using h'.symm
  have h₂ : root.tangentMatrix c = c • root.tangentMatrix (1 : R) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h₂, Matrix.smul_apply, h₁, smul_zero]

/-- **Off the diagonal, a matrix `[[A, B], [C, D]]` with `B` and `C` symmetric and with `D` equal to
`-Aᵀ` off the diagonal is the sum of its root components.** -/
theorem sum_tangentMatrix_coefficient_apply [Fintype (RootSubgroupIndex m)]
    {N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R}
    (hB : ∀ i j, N (.inl i) (.inr j) = N (.inl j) (.inr i))
    (hC : ∀ i j, N (.inr i) (.inl j) = N (.inr j) (.inl i))
    (hD : ∀ i j, i ≠ j → N (.inr i) (.inr j) = -N (.inl j) (.inl i))
    {x y : Fin m ⊕ Fin m} (hxy : x ≠ y) :
    ∑ root : RootSubgroupIndex m, root.tangentMatrix (coefficient N root) x y = N x y := by
  -- Exactly one root occupies the place `(x, y)`.
  obtain ⟨root, hne, hroot⟩ : ∃ root : RootSubgroupIndex m, root.tangentMatrix (1 : ℤ) x y ≠ 0 ∧
      root.tangentMatrix (coefficient N root) x y = N x y := by
    rcases x with i | i <;> rcases y with j | j
    · have hij : i ≠ j := fun h ↦ hxy (congrArg _ h)
      exact ⟨.difference i j hij, by simp [coefficient]⟩
    · rcases lt_trichotomy i j with h | rfl | h
      · exact ⟨.positiveSum i j h, by simp [coefficient, h.ne]⟩
      · exact ⟨.positiveLong i, by simp [coefficient]⟩
      · exact ⟨.positiveSum j i h, by simp [coefficient, h.ne, hB i j]⟩
    · rcases lt_trichotomy i j with h | rfl | h
      · exact ⟨.negativeSum i j h, by simp [coefficient, h.ne]⟩
      · exact ⟨.negativeLong i, by simp [coefficient]⟩
      · exact ⟨.negativeSum j i h, by simp [coefficient, h.ne, hC i j]⟩
    · have hij : i ≠ j := fun h ↦ hxy (congrArg _ h)
      exact ⟨.difference j i hij.symm, by simp [coefficient, hD i j hij]⟩
  rw [Finset.sum_eq_single root (fun root' _ h ↦ tangentMatrix_apply_eq_zero ?_ _)
    (fun h ↦ absurd (Finset.mem_univ _) h), hroot]
  by_contra hne'
  exact h ((Symplectic.diagonalRootDatum.{0} m).root.injective
    (((Symplectic.tangentMatrix_apply_ne_zero_iff_root_eq root' x y).mp hne').trans
      ((Symplectic.tangentMatrix_apply_ne_zero_iff_root_eq root x y).mp hne).symm))

end GLSymplecticFin.RootSubgroupIndex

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

variable (R) (root : RootSubgroupIndex m)

/-- A root subgroup sends the matrix coordinates to the entries of the root matrix with the
coordinate of `𝔾ₐ` as parameter. -/
private theorem rootSubgroupCoordinateMap_matrixCoord :
    (ConstantFormSimilitude.matrixCoord R (m + m)).map (fun x ↦
      (rootSubgroupCoordinateMap R root).hom
        ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom x)) =
      (((root.hom (R := AdditiveGroup.coordinateHopfAlgebra R)
        (.ofAdd (SymmetricAlgebra.ι R R 1)) : GLSymplecticFin m _) :
          GL (Fin (m + m)) (AdditiveGroup.coordinateHopfAlgebra R)) : Matrix _ _ _) := by
  have h := coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap (R := R) root
    (toConv (AlgHom.id R (AdditiveGroup.coordinateHopfAlgebra R)))
  have hga : AdditiveGroup.gaPointsMulEquiv (R := R)
      (toConv (AlgHom.id R (AdditiveGroup.coordinateHopfAlgebra R))) =
        .ofAdd (SymmetricAlgebra.ι R R 1) := by
    apply Multiplicative.toAdd.injective
    rw [AdditiveGroup.toAdd_gaPointsMulEquiv]
    rfl
  rw [hga] at h
  have h₁ := (ConstantFormSimilitude.pointsMulEquiv_fst R (m + m) (JFin m R) _).symm.trans
    (congrArg (fun p ↦ p.1.val) h)
  simp only [BialgHom.mapDomain_apply_apply] at h₁
  exact h₁

/-- A root subgroup sends the multiplier to `1`. -/
private theorem rootSubgroupCoordinateMap_multiplierCoord :
    (rootSubgroupCoordinateMap R root).hom
      ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom
        (ConstantFormSimilitude.multiplierCoord R (m + m))) = 1 := by
  have h := coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap (R := R) root
    (toConv (AlgHom.id R (AdditiveGroup.coordinateHopfAlgebra R)))
  have h₂ := congrArg (fun p ↦ (p.2 : AdditiveGroup.coordinateHopfAlgebra R)) h
  have h₃ := (ConstantFormSimilitude.pointsMulEquiv_snd R (m + m) (JFin m R) _).symm.trans h₂
  rw [ConstantFormSimilitude.multiplierCoordinateMap_def, BialgHom.mapDomain_apply_apply] at h₃
  rw [ConstantFormSimilitude.multiplierCoord_def]
  exact h₃.trans Units.val_one

variable {R} (d : Derivation R (AdditiveGroup.coordinateHopfAlgebra R)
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
  have hconst : d ((1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m)
      (AdditiveGroup.coordinateHopfAlgebra R)) a b) = 0 := by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  rw [Matrix.add_apply, map_add, hconst, zero_add]
  let f : AdditiveGroup.coordinateHopfAlgebra R →+ B :=
    ((Bialgebra.CounitAlgebra.algEquivSelf R
      (AdditiveGroup.coordinateHopfAlgebra R) B).toAddMonoidHom).comp
        d.toLinearMap.toAddMonoidHom
  have hf := congrFun (congrFun (root.map_tangentMatrix f (SymmetricAlgebra.ι R R 1)) a) b
  rw [AdditiveGroup.gaTangentLinearEquiv_apply]
  exact hf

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

variable (R m) in
/-- The coordinate ring of the split torus of rank `m + 1`. -/
private abbrev TorusRing := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ))

variable (R m) in
/-- The generic point of the split torus. -/
private noncomputable def genericTorusPoint : WithConv (TorusRing R m →ₐ[R] TorusRing R m) :=
  toConv (AlgHom.id R (TorusRing R m))

private theorem torusCharacter_genericTorusPoint (wt : Weight m) :
    ((torusCharacter (SplitTorus.pointsMulEquiv (genericTorusPoint R m)) (weightEquiv.{u} m wt) :
      (TorusRing R m)ˣ) : TorusRing R m) =
      MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m wt)) 1 := by
  rw [← pointsMulEquiv_mapDomain_weightCoordinateIso,
    coe_pointsMulEquiv_mapDomain_weightCoordinateIso, genericTorusPoint]
  rfl

/-- The diagonal torus sends the matrix coordinates to the entries of the diagonal matrix of the
characters `letterWeight`. -/
private theorem splitTorusCoordinateMap_matrixCoord :
    (ConstantFormSimilitude.matrixCoord R (m + m)).map (fun x ↦
      (splitTorusCoordinateMap R m).hom
        ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom x)) =
      Matrix.diagonal fun k ↦ (MonoidAlgebra.single
        (.ofAdd (weightEquiv.{u} m (letterWeight (finSumFinEquiv.symm k)))) 1 : TorusRing R m) := by
  have h := (ConstantFormSimilitude.pointsMulEquiv_fst R (m + m) (JFin m R) _).symm.trans
    (congrArg (fun g ↦ g.val)
      (fst_pointsMulEquiv_mapDomain_splitTorusCoordinateMap (genericTorusPoint R m)))
  simp only [BialgHom.mapDomain_apply_apply, GeneralLinearGroup.coe_diagonal_apply,
    torusCharacter_genericTorusPoint] at h
  exact h

/-- The diagonal torus sends the multiplier to the character `e_t`. -/
private theorem splitTorusCoordinateMap_multiplierCoord :
    (splitTorusCoordinateMap R m).hom
      ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom
        (ConstantFormSimilitude.multiplierCoord R (m + m))) =
      (MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m (multiplierWeight m))) 1 :
        TorusRing R m) := by
  have h := congrArg (fun p ↦ (p.2 : TorusRing R m))
    (coe_pointsMulEquiv_mapDomain_splitTorusCoordinateMap (genericTorusPoint R m))
  have h₃ := (ConstantFormSimilitude.pointsMulEquiv_snd R (m + m) (JFin m R) _).symm.trans h
  rw [ConstantFormSimilitude.multiplierCoordinateMap_def, BialgHom.mapDomain_apply_apply] at h₃
  rw [ConstantFormSimilitude.multiplierCoord_def, ← torusCharacter_genericTorusPoint,
    torusCharacter_weightEquiv_multiplierWeight]
  exact h₃

/-- The value of a tangent vector of the split torus on a character. -/
private noncomputable def characterValue
    (d : Derivation R (TorusRing R m) (Bialgebra.CounitAlgebra R (TorusRing R m) B))
    (wt : Weight m) : B :=
  Bialgebra.CounitAlgebra.algEquivSelf R (TorusRing R m) B
    (d (MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m wt)) 1))

private theorem characterValue_add
    (d : Derivation R (TorusRing R m) (Bialgebra.CounitAlgebra R (TorusRing R m) B))
    (wt wt' : Weight m) :
    characterValue d (wt + wt') = characterValue d wt + characterValue d wt' := by
  have hs : (MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m (wt + wt'))) 1 : TorusRing R m) =
      MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m wt)) 1 *
        MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m wt')) 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_one, map_add, ofAdd_add]
  rw [characterValue, characterValue, characterValue, hs,
    Bialgebra.CounitAlgebra.algEquivSelf_apply_mul, MonoidAlgebra.counit_single,
    MonoidAlgebra.counit_single, Bialgebra.counit_one, map_one, one_mul, one_mul, add_comm]

variable (v : ULift.{u} (Fin (m + 1)) → B)

private theorem weightEquiv_multiplierWeight :
    weightEquiv.{u} m (multiplierWeight m) = Finsupp.single (ULift.up 0) 1 :=
  DFunLike.coe_injective ((coe_weightEquiv_multiplierWeight).trans
    (Finsupp.coe_single _ _).symm)

private theorem weightEquiv_standardWeight (i : Fin m) :
    weightEquiv.{u} m (standardWeight i) = Finsupp.single (ULift.up i.succ) 1 :=
  DFunLike.coe_injective ((coe_weightEquiv_standardWeight i).trans
    (Finsupp.coe_single _ _).symm)

private theorem characterValue_multiplierWeight :
    characterValue ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v)
      (multiplierWeight m) = v (ULift.up 0) := by
  rw [characterValue, weightEquiv_multiplierWeight, ← SplitTorus.tangentLinearEquiv_apply,
    LinearEquiv.apply_symm_apply]

private theorem characterValue_standardWeight (i : Fin m) :
    characterValue ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v)
      (standardWeight i) = v (ULift.up i.succ) := by
  rw [characterValue, weightEquiv_standardWeight, ← SplitTorus.tangentLinearEquiv_apply,
    LinearEquiv.apply_symm_apply]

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
  refine (congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R (TorusRing R m) B
    ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v x)) hcoord).trans ?_
  obtain rfl | hab := eq_or_ne a b
  · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply]
    refine (?_ : characterValue ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v)
      (letterWeight a) = _)
    rcases a with i | i
    · rw [letterWeight_inl, characterValue_standardWeight, Sum.elim_inl]
    · rw [letterWeight_inr, Sum.elim_inr, eq_sub_iff_add_eq,
        ← characterValue_standardWeight (R := R) v i,
        ← characterValue_add, add_comm (pairedWeight i), standardWeight_add_pairedWeight,
        characterValue_multiplierWeight]
  · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _
      (finSumFinEquiv.injective.ne hab), map_zero, map_zero]

/-- The differential of the diagonal torus of `GSp₂ₘ` has as scalar the coordinate `v₀`. -/
theorem tangentMultiplier_splitTorus :
    tμ (derivationComp (B := B) (splitTorusCoordinateMap R m).hom
      ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v)) = v (ULift.up 0) := by
  rw [ConstantFormSimilitude.tangentMultiplier_apply, algEquivSelf_derivationComp_apply]
  exact (congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf R (TorusRing R m) B
    ((SplitTorus.tangentLinearEquiv (R := R) (B := B)).symm v x))
      splitTorusCoordinateMap_multiplierCoord).trans (characterValue_multiplierWeight v)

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
        RootSubgroupIndex.sum_tangentMatrix_coefficient_apply (fun i j ↦ ?_) (fun i j ↦ ?_)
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
