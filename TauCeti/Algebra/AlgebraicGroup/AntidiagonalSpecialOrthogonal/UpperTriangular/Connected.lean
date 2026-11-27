/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Ring.CayleyChart
import TauCeti.Algebra.Ring.Invertible
import TauCeti.LinearAlgebra.Matrix.Antitranspose.Cayley
import TauCeti.LinearAlgebra.Matrix.Triangular.Cayley
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Geometric connectedness of the upper triangular subgroup of `SO_l^J`

Let `J_l` be the antidiagonal matrix and `B ⊆ SO_l^J` the subgroup of upper triangular matrices
`g` of determinant one with `g J_l gᵀ = J_l`
(`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular`). Over a field `k` of characteristic not
two, `B` is geometrically connected.

The proof writes the coordinate algebra of `B` over any field `K` with `2 ≠ 0` as a retract of a
domain, a localized polynomial ring. A point `g` of `B` factors as `g = diag(t) · u` with `t` in
the diagonal torus (`t_i t_{l-1-i} = 1`, and `1` in the middle: the entries are the characters
`TauCeti.torusCharacter s (TauCeti.AntidiagonalSpecialOrthogonal.diagonalTorusWeight l i)` of
units `s_k`, `k < l / 2`) and `u` upper unitriangular. The
Cayley coordinate `TauCeti.cayleyCoord 1`, `x ↦ (1 - x)(1 + x)⁻¹`, is an involution when `2` is
invertible, so the unipotent factor is `u = (1 - Y)(1 + Y)⁻¹` for the strictly upper triangular
`Y = (1 - u)(1 + u)⁻¹`, which satisfies `J_l Yᵀ J_l = -Y`, that is `Yᴬ = -Y` for the
antitranspose `Matrix.antitranspose` (`Matrix.antitranspose_cayleyCoord_one`); since `Y` is
nilpotent, `u` is a
polynomial in `Y` (`TauCeti.cayleyCoord_one_eq_mul_geom_sum`). The matrix `Y` is free in
its entries `(i, j)` with `i < j` and `i + j < l - 1`; the others are determined by
`Yᴬ = -Y`, which forces the antidiagonal entries to vanish when `2` is invertible.
Polynomial coordinates for the torus units `s_k` and these entries of `Y`, with the `s_k`
inverted, give the parameter ring; the universal point of `B` evaluates the coordinates and
recovers itself, so the coordinate algebra embeds in the parameter ring, whose spectrum is
irreducible.

The argument follows `TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Connected`, with
the Cayley coordinate of `TauCeti.Algebra.Ring.CayleyChart` in place of the symmetric block.

## Main declarations

* `geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra` (in the namespace
  `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular`): the upper triangular subgroup of
  `SO_l^J` is geometrically connected over a field of characteristic not two.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33, for the decomposition of a trigonalizable
  group as its unipotent part and a torus.
-/

public section

open Matrix Polynomial WithConv CategoryTheory

namespace TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular

/-! ### Parameters -/

section Parameters

variable {l : ℕ} {A : Type*} [CommRing A]

/-- The matrix with `x (i, j)` at `i < j`, `i + j < l - 1`, and the entries forced by
`Yᴬ = -Y` elsewhere above the diagonal. -/
private def nilMatrix (x : Fin l × Fin l → A) : Matrix (Fin l) (Fin l) A :=
  fun i j ↦ if i < j then
    if (i : ℕ) + j < l - 1 then x (i, j)
    else if l - 1 < (i : ℕ) + j then -x (Fin.rev j, Fin.rev i) else 0
  else 0

private theorem isUpperTriangular_nilMatrix (x : Fin l × Fin l → A) :
    (nilMatrix x).IsUpperTriangular := fun i j hij ↦ by
  have h : ¬ i < j := not_lt_of_gt hij
  simp [nilMatrix, h]

private theorem nilMatrix_apply_self (x : Fin l × Fin l → A) (i : Fin l) : nilMatrix x i i = 0 := by
  simp [nilMatrix]

private theorem antitranspose_nilMatrix (x : Fin l × Fin l → A) :
    (nilMatrix x).antitranspose = -nilMatrix x := by
  ext i j
  rw [antitranspose_apply, Matrix.neg_apply, nilMatrix, nilMatrix]
  simp only [Fin.rev_lt_rev, Fin.val_rev, Fin.rev_rev]
  split_ifs <;> rw [Fin.lt_def] at * <;> first | (exfalso; omega) | simp

private theorem eq_nilMatrix [Invertible (2 : A)] {Y : Matrix (Fin l) (Fin l) A}
    (hY : Y.IsUpperTriangular) (hd : ∀ i, Y i i = 0) (hadj : Y.antitranspose = -Y) :
    Y = nilMatrix fun p ↦ Y p.1 p.2 := by
  ext i j
  have h := congrFun (congrFun hadj i) j
  rw [antitranspose_apply, Matrix.neg_apply] at h
  rw [nilMatrix]
  split_ifs with h1 h2 h3
  · rfl
  · dsimp only; rw [h, neg_neg]
  · have hj : j = Fin.rev i := by
      ext; simp only [Fin.val_rev]; omega
    subst hj
    rw [Fin.rev_rev] at h
    exact (isUnit_of_invertible (2 : A)).eq_zero_of_add_self_eq_zero _
      (eq_neg_iff_add_eq_zero.mp h)
  · rcases (not_lt.mp h1).lt_or_eq with h4 | h4
    · exact hY h4
    · rw [h4, hd]

/-- Mirror-image diagonal entries of a diagonal-torus point are inverse to each other. -/
private theorem torusCharacter_mul_rev (s : ULift.{0} (Fin (l / 2)) → Aˣ) (i : Fin l) :
    (torusCharacter s (diagonalTorusWeight l i) : A) *
        torusCharacter s (diagonalTorusWeight l (Fin.rev i)) = 1 := by
  rw [diagonalTorusWeight_rev, torusCharacter_neg, Units.mul_inv]

/-- The diagonal entries of a diagonal-torus point multiply to `1`. -/
private theorem prod_torusCharacter (s : ULift.{0} (Fin (l / 2)) → Aˣ) :
    ∏ i, (torusCharacter s (diagonalTorusWeight l i) : A) = 1 := by
  rw [← Units.coe_prod, ← torusCharacter_sum, sum_diagonalTorusWeight_eq_zero, torusCharacter_zero,
    Units.val_one]

/-- The diagonal entries of the inverse point invert the entries. -/
private theorem torusCharacter_inv_mul (s : ULift.{0} (Fin (l / 2)) → Aˣ) (i : Fin l) :
    (torusCharacter s⁻¹ (diagonalTorusWeight l i) : A) *
        torusCharacter s (diagonalTorusWeight l i) = 1 := by
  rw [← Units.val_mul, ← torusCharacter_mul, inv_mul_cancel, torusCharacter_one, Units.val_one]

/-- The diagonal matrix of a diagonal-torus point preserves `J_l`. -/
private theorem diagonal_torusCharacter_mul_formMatrix_mul_transpose
    (s : ULift.{0} (Fin (l / 2)) → Aˣ) :
    diagonal (fun i ↦ (torusCharacter s (diagonalTorusWeight l i) : A)) * formMatrix A l *
        (diagonal fun i ↦ (torusCharacter s (diagonalTorusWeight l i) : A))ᵀ =
      formMatrix A l :=
  (diagonal_mul_formMatrix_mul_transpose_diagonal_eq_iff _).mpr (torusCharacter_mul_rev s)

section Decomposition

variable {g : Matrix (Fin l) (Fin l) A} (hg : g.IsUpperTriangular)
  (hform : g * formMatrix A l * gᵀ = formMatrix A l)

include hg hform

private theorem mul_apply_rev_eq_one (i : Fin l) : g i i * g (Fin.rev i) (Fin.rev i) = 1 := by
  rw [← mul_formMatrix_mul_transpose_apply_rev hg, hform, formMatrix_apply]
  simp

/-- The diagonal entries of an upper triangular point of `SO_l^J`, as units. -/
private def diagUnits (i : Fin l) : Aˣ :=
  Units.mkOfMulEqOne _ _ (mul_apply_rev_eq_one hg hform i)

private theorem val_diagUnits (i : Fin l) : (diagUnits hg hform i : A) = g i i :=
  Units.val_mkOfMulEqOne _

private theorem val_inv_diagUnits (i : Fin l) :
    ((diagUnits hg hform i)⁻¹ : Aˣ) = g (Fin.rev i) (Fin.rev i) :=
  Units.inv_eq_of_mul_eq_one_right (by rw [val_diagUnits, mul_apply_rev_eq_one hg hform])

/-- The diagonal-torus point of `g`: the units `g k k` for `k < l / 2`. -/
private def torusPoint (k : ULift.{0} (Fin (l / 2))) : Aˣ :=
  diagUnits hg hform (Fin.castLE (Nat.div_le_self l 2) k.down)

private theorem apply_self_eq_torusCharacter (hdet : g.det = 1) (i : Fin l) :
    g i i = torusCharacter (torusPoint hg hform) (diagonalTorusWeight l i) := by
  have hoff (j : Fin l) (hj : (j : ℕ) ≠ Fin.rev j) :
      g j j = torusCharacter (torusPoint hg hform) (diagonalTorusWeight l j) := by
    rcases lt_or_gt_of_ne hj with h | h
    · obtain ⟨k, rfl⟩ : ∃ k : Fin (l / 2), Fin.castLE (Nat.div_le_self l 2) k = j :=
        ⟨⟨j, by rw [Fin.val_rev] at h; omega⟩, rfl⟩
      rw [torusCharacter_diagonalTorusWeight_castLE, torusPoint, val_diagUnits]
    · obtain ⟨k, hk⟩ : ∃ k : Fin (l / 2), Fin.castLE (Nat.div_le_self l 2) k = Fin.rev j :=
        ⟨⟨Fin.rev j, by rw [Fin.val_rev] at h ⊢; omega⟩, rfl⟩
      rw [← Fin.rev_rev j, ← hk, torusCharacter_diagonalTorusWeight_rev_castLE, torusPoint,
        val_inv_diagUnits]
  by_cases hi : (i : ℕ) = Fin.rev i
  · -- The middle entry: the determinant is the product of the diagonal entries, and the others
    -- multiply to `1` in mirror-image pairs.
    have hrest : ∏ j ∈ Finset.univ.erase i, g j j =
        ∏ j ∈ Finset.univ.erase i,
          (torusCharacter (torusPoint hg hform) (diagonalTorusWeight l j) : A) :=
      Finset.prod_congr rfl fun j hj ↦ hoff j fun hj' ↦ Finset.ne_of_mem_erase hj
        (Fin.ext (by simp only [Fin.val_rev] at hi hj' ⊢; omega))
    have hmid : (torusCharacter (torusPoint hg hform) (diagonalTorusWeight l i) : A) = 1 := by
      rw [diagonalTorusWeight_eq_zero_of_rev_eq (Fin.ext hi.symm), torusCharacter_zero,
        Units.val_one]
    have h1 := Finset.mul_prod_erase Finset.univ (fun j ↦ g j j) (Finset.mem_univ i)
    have h2 := Finset.mul_prod_erase Finset.univ
      (fun j ↦ (torusCharacter (torusPoint hg hform) (diagonalTorusWeight l j) : A))
      (Finset.mem_univ i)
    rw [hmid, one_mul, prod_torusCharacter] at h2
    rw [← det_of_isUpperTriangular hg, hdet, hrest, h2, mul_one] at h1
    rw [hmid, h1]
  · exact hoff i hi

/-- The unipotent part `diag(t)⁻¹ g` of an upper triangular point `g` of `SO_l^J`. -/
private def unipotentPart : Matrix (Fin l) (Fin l) A :=
  diagonal (fun i ↦ (torusCharacter (torusPoint hg hform)⁻¹ (diagonalTorusWeight l i) : A)) * g

private theorem diagonal_torusCharacter_mul_unipotentPart :
    diagonal (fun i ↦ (torusCharacter (torusPoint hg hform) (diagonalTorusWeight l i) : A)) *
      unipotentPart hg hform = g := by
  rw [unipotentPart, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  convert Matrix.one_mul g
  rw [← diagonal_one]
  congr 1
  ext i
  rw [mul_comm, torusCharacter_inv_mul]

private theorem isUpperUnitriangular_unipotentPart (hdet : g.det = 1) :
    (unipotentPart hg hform).IsUpperUnitriangular := by
  refine (isUpperUnitriangular_iff _).mpr ⟨(blockTriangular_diagonal _).mul hg, fun i ↦ ?_⟩
  rw [unipotentPart, diagonal_mul, apply_self_eq_torusCharacter hg hform hdet,
    torusCharacter_inv_mul]

private theorem unipotentPart_mul_antitranspose :
    unipotentPart hg hform * (unipotentPart hg hform).antitranspose = 1 :=
  (mul_formMatrix_mul_transpose_eq_iff _).mp <| mul_mul_formMatrix_mul_transpose_mul
    (diagonal_torusCharacter_mul_formMatrix_mul_transpose _) hform

/-- **An upper triangular point of `SO_l^J` is `diag(t) · cayleyCoord 1 Y`** for the diagonal
units `t` and the strictly upper triangular `Y = cayleyCoord 1 (diag(t)⁻¹ g)`, when `2` is
invertible. -/
private theorem diagonal_mul_cayleyCoord_one_nilMatrix [Invertible (2 : A)] (hdet : g.det = 1) :
    diagonal (fun i ↦ (torusCharacter (torusPoint hg hform) (diagonalTorusWeight l i) : A)) *
        cayleyCoord 1 (nilMatrix fun p ↦ cayleyCoord 1 (unipotentPart hg hform) p.1 p.2) = g := by
  have hu := isUpperUnitriangular_unipotentPart hg hform hdet
  have h2 : IsUnit (2 : A) := isUnit_of_invertible 2
  have hU := hu.isUnit_one_add h2
  rw [← eq_nilMatrix (hu.isUpperTriangular_cayleyCoord_one h2) (hu.cayleyCoord_one_apply_diag h2)
      (antitranspose_cayleyCoord_one hU (unipotentPart_mul_antitranspose hg hform)),
    cayleyCoord_one_cayleyCoord_one h2.ofNat_of_algebra hU,
    diagonal_torusCharacter_mul_unipotentPart]

end Decomposition

end Parameters

/-! ### Maps of matrices -/

section Map

variable {l : ℕ} {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
  (f : F)

private theorem map_nilMatrix (x : Fin l × Fin l → A) :
    (nilMatrix x).map f = nilMatrix (f ∘ x) := by
  ext i j
  simp only [nilMatrix, Matrix.map_apply, Function.comp_apply]
  split_ifs <;> simp

end Map

/-! ### The parameter point -/

section ParameterPoint

variable {l : ℕ} {A : Type*} [CommRing A]

private theorem isUpperUnitriangular_cayleyCoord_one_nilMatrix (x : Fin l × Fin l → A) :
    (cayleyCoord 1 (nilMatrix x)).IsUpperUnitriangular :=
  isUpperUnitriangular_cayleyCoord_one_of_isUpperTriangular_of_diag_eq_zero
    (isUpperTriangular_nilMatrix x) (nilMatrix_apply_self x)

/-- The matrix `diag(t) · cayleyCoord 1 Y` built from torus parameters `s`, with `t` the diagonal
entries of the diagonal-torus point `s`, and nilpotent parameters `x`. -/
private noncomputable def paramMatrix (s : ULift.{0} (Fin (l / 2)) → Aˣ)
    (x : Fin l × Fin l → A) : Matrix (Fin l) (Fin l) A :=
  diagonal (fun i ↦ (torusCharacter s (diagonalTorusWeight l i) : A)) *
    cayleyCoord 1 (nilMatrix x)

private theorem det_paramMatrix (s : ULift.{0} (Fin (l / 2)) → Aˣ) (x : Fin l × Fin l → A) :
    (paramMatrix s x).det = 1 := by
  rw [paramMatrix, det_mul, det_diagonal, prod_torusCharacter,
    (isUpperUnitriangular_cayleyCoord_one_nilMatrix x).det_eq_one, one_mul]

private theorem paramMatrix_mem (s : ULift.{0} (Fin (l / 2)) → Aˣ) (x : Fin l × Fin l → A) :
    paramMatrix s x * formMatrix A l * (paramMatrix s x)ᵀ = formMatrix A l ∧
      (paramMatrix s x).IsUpperTriangular := by
  have hC := (mul_formMatrix_mul_transpose_eq_iff _).mpr
    (cayleyCoord_one_mul_antitranspose_cayleyCoord_one
      (isNilpotent_of_isUpperTriangular_of_diag_eq_zero (isUpperTriangular_nilMatrix x)
        (nilMatrix_apply_self x))
      (antitranspose_nilMatrix x))
  exact ⟨mul_mul_formMatrix_mul_transpose_mul
    (diagonal_torusCharacter_mul_formMatrix_mul_transpose s) hC,
    (blockTriangular_diagonal _).mul
      (isUpperUnitriangular_cayleyCoord_one_nilMatrix x).isUpperTriangular⟩

end ParameterPoint

/-! ### The coordinate ring is a retract of a localized polynomial ring -/

section Retract

universe u

variable (K : Type u) [CommRing K] (l : ℕ)

/-- Polynomial parameters: torus coordinates `s k` and nilpotent coordinates `x (i, j)`. -/
private abbrev Parameters := MvPolynomial (ULift.{0} (Fin (l / 2)) ⊕ Fin l × Fin l) K

/-- The product of the torus coordinates. -/
private noncomputable def prodVars : Parameters K l :=
  ∏ k : ULift.{0} (Fin (l / 2)), MvPolynomial.X (Sum.inl k)

/-- The parameter ring, with the torus coordinates inverted. -/
private abbrev ParameterRing := Localization.Away (prodVars K l)

/-- The torus coordinates as units of the parameter ring. -/
private noncomputable def paramUnit (k : ULift.{0} (Fin (l / 2))) : (ParameterRing K l)ˣ :=
  (isUnit_of_dvd_unit (_root_.map_dvd (algebraMap (Parameters K l) (ParameterRing K l))
    (Finset.dvd_prod_of_mem (fun j ↦ MvPolynomial.X (Sum.inl j)) (Finset.mem_univ k)))
    (IsLocalization.Away.algebraMap_isUnit (prodVars K l))).unit

/-- The nilpotent coordinates in the parameter ring. -/
private noncomputable def paramNil (p : Fin l × Fin l) : ParameterRing K l :=
  algebraMap (Parameters K l) (ParameterRing K l) (MvPolynomial.X (Sum.inr p))

/-- The universal parameter point `diag(t) · cayleyCoord 1 (Y(x))`. -/
private noncomputable def parameterPoint : pointsSubgroup l (ParameterRing K l) :=
  ⟨Matrix.GeneralLinearGroup.mk'' (paramMatrix (paramUnit K l) (paramNil K l))
      (by rw [det_paramMatrix]; exact isUnit_one), by
    rw [mem_pointsSubgroup_iff, AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff]
    exact ⟨⟨det_paramMatrix _ _, (paramMatrix_mem _ _).1⟩, (paramMatrix_mem _ _).2⟩⟩

/-- The map induced by the universal parameter point. -/
private noncomputable def parameterAlgHom : coordinateHopfAlgebra K l →ₐ[K] ParameterRing K l :=
  ((pointsMulEquiv K l (A := ParameterRing K l)).symm (parameterPoint K l)).ofConv

/-- The universal upper triangular point of `SO_l^J`. -/
private noncomputable abbrev genericPoint : pointsSubgroup l (coordinateHopfAlgebra K l) :=
  pointsMulEquiv K l (A := coordinateHopfAlgebra K l)
    (toConv (AlgHom.id K (coordinateHopfAlgebra K l)))

/-- The universal matrix. -/
private noncomputable abbrev genericMatrix : Matrix (Fin l) (Fin l) (coordinateHopfAlgebra K l) :=
  ((genericPoint K l : GL (Fin l) (coordinateHopfAlgebra K l)) :
    Matrix (Fin l) (Fin l) (coordinateHopfAlgebra K l))

private theorem genericMatrix_prop :
    (genericMatrix K l).det = 1 ∧
      genericMatrix K l * formMatrix _ l * (genericMatrix K l)ᵀ = formMatrix _ l ∧
      (genericMatrix K l).IsUpperTriangular := by
  have h := (genericPoint K l).property
  rw [mem_pointsSubgroup_iff, AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Evaluate the parameters at the universal point: `s k ↦ g k k` and `x ↦ cayleyCoord 1 u`. -/
private noncomputable def evaluateParameters : Parameters K l →ₐ[K] coordinateHopfAlgebra K l :=
  MvPolynomial.aeval (Sum.elim
    (fun k ↦ (torusPoint (genericMatrix_prop K l).2.2 (genericMatrix_prop K l).2.1 k : _))
    (fun p ↦ cayleyCoord 1
      (unipotentPart (genericMatrix_prop K l).2.2 (genericMatrix_prop K l).2.1) p.1 p.2))

private theorem isUnit_evaluateParameters_prodVars :
    IsUnit (evaluateParameters K l (prodVars K l)) := by
  rw [prodVars, map_prod]
  simp only [evaluateParameters, MvPolynomial.aeval_X, Sum.elim_inl, ← Units.coe_prod]
  exact Units.isUnit _

/-- Evaluation of the localized parameters at the universal point. -/
private noncomputable def evaluateParameterRing :
    ParameterRing K l →ₐ[K] coordinateHopfAlgebra K l :=
  IsLocalization.Away.liftAlgHom (prodVars K l) (isUnit_evaluateParameters_prodVars K l)

private theorem evaluateParameterRing_algebraMap (p : Parameters K l) :
    evaluateParameterRing K l (algebraMap (Parameters K l) (ParameterRing K l) p) =
      evaluateParameters K l p :=
  IsLocalization.Away.lift_eq _ (isUnit_evaluateParameters_prodVars K l) _

/-- The torus parameters evaluate to the diagonal entries of the universal point. -/
private theorem evaluateParameterRing_torusCharacter_paramUnit :
    (fun i ↦ evaluateParameterRing K l
        (torusCharacter (paramUnit K l) (diagonalTorusWeight l i) : ParameterRing K l)) =
      fun i ↦ (torusCharacter (torusPoint (genericMatrix_prop K l).2.2 (genericMatrix_prop K l).2.1)
        (diagonalTorusWeight l i) : coordinateHopfAlgebra K l) := by
  have h : (fun k ↦ Units.map
        ((evaluateParameterRing K l : ParameterRing K l →+* coordinateHopfAlgebra K l) :
          ParameterRing K l →* coordinateHopfAlgebra K l) (paramUnit K l k)) =
      torusPoint (genericMatrix_prop K l).2.2 (genericMatrix_prop K l).2.1 := by
    ext k
    rw [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe, paramUnit, IsUnit.unit_spec,
      evaluateParameterRing_algebraMap, evaluateParameters, MvPolynomial.aeval_X, Sum.elim_inl]
  ext i
  rw [← h, ← map_torusCharacter, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe]

/-- The nilpotent parameters evaluate to the Cayley coordinates of the unipotent part of the
universal point. -/
private theorem evaluateParameterRing_comp_paramNil :
    evaluateParameterRing K l ∘ paramNil K l = fun p ↦
      cayleyCoord 1
        (unipotentPart (genericMatrix_prop K l).2.2 (genericMatrix_prop K l).2.1) p.1 p.2 := by
  ext p
  rw [Function.comp_apply, paramNil, evaluateParameterRing_algebraMap, evaluateParameters,
    MvPolynomial.aeval_X, Sum.elim_inr]

variable [Invertible (2 : K)]

/-- `2` is invertible in the coordinate algebra when it is in `K`. -/
@[instance_reducible]
private noncomputable def invertibleTwo : Invertible (2 : coordinateHopfAlgebra K l) :=
  (Invertible.map (algebraMap K (coordinateHopfAlgebra K l)) 2).copy _
    (map_ofNat _ 2).symm

attribute [local instance] invertibleTwo

private theorem map_paramMatrix_evaluateParameterRing :
    (paramMatrix (paramUnit K l) (paramNil K l)).map (evaluateParameterRing K l) =
      genericMatrix K l := by
  conv_rhs => rw [← diagonal_mul_cayleyCoord_one_nilMatrix (genericMatrix_prop K l).2.2
    (genericMatrix_prop K l).2.1 (genericMatrix_prop K l).1]
  rw [paramMatrix, ← AlgHom.mapMatrix_apply, map_mul,
    map_cayleyCoord_of_isUnit _ (isNilpotent_of_isUpperTriangular_of_diag_eq_zero
      (isUpperTriangular_nilMatrix _) (nilMatrix_apply_self _)).isUnit_one_add,
    map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, map_nilMatrix,
    diagonal_map (map_zero _), evaluateParameterRing_torusCharacter_paramUnit,
    evaluateParameterRing_comp_paramNil]

private theorem evaluateParameterRing_point :
    pointsSubgroupMap (evaluateParameterRing K l : ParameterRing K l →+* _) (parameterPoint K l) =
      genericPoint K l := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [coe_pointsSubgroupMap, Matrix.GeneralLinearGroup.map_apply]
  exact congrFun (congrFun (map_paramMatrix_evaluateParameterRing K l) i) j

private theorem evaluateParameterRing_comp_parameterAlgHom :
    (evaluateParameterRing K l).comp (parameterAlgHom K l) =
      AlgHom.id K (coordinateHopfAlgebra K l) := by
  apply toConv_injective
  apply (pointsMulEquiv K l (A := coordinateHopfAlgebra K l)).injective
  rw [← AlgHom.mapValue_apply, pointsMulEquiv_mapValue]
  simp only [parameterAlgHom, toConv_ofConv, MulEquiv.apply_symm_apply]
  exact evaluateParameterRing_point K l

private theorem parameterAlgHom_injective : Function.Injective (parameterAlgHom K l) :=
  Function.LeftInverse.injective (g := evaluateParameterRing K l) fun x ↦
    DFunLike.congr_fun (evaluateParameterRing_comp_parameterAlgHom K l) x
end Retract

/-! ### Geometric connectedness -/

universe u

variable (l : ℕ)

private theorem prodVars_ne_zero (K : Type u) [Field K] : prodVars K l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _

/-- **The upper triangular subgroup of `SO_l^J` is geometrically connected** over every field of
characteristic not two. -/
theorem geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
    (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    geometricallyConnectedCommHopfAlgProperty k (coordinateHopfAlgebra k l) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro K _ _
  have h2K : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap k K) 2]
    exact (map_ne_zero (algebraMap k K)).mpr h2
  let _ : Invertible (2 : K) := invertibleOfNonzero h2K
  let _ : IsDomain (ParameterRing K l) := Localization.Away.isDomain (prodVars_ne_zero l K)
  have hconnected : ConnectedSpace (PrimeSpectrum (coordinateHopfAlgebra K l)) :=
    RingHom.connectedSpace_primeSpectrum_of_injective (parameterAlgHom K l).toRingHom
      (parameterAlgHom_injective K l)
  let e := (Algebra.TensorProduct.comm k (coordinateHopfAlgebra k l) K).toRingEquiv.trans
    (CommHopfAlgCat.ofIso (coordinateHopfAlgebraBaseChangeIso k l K)).toAlgEquiv.toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mpr hconnected

end TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular
