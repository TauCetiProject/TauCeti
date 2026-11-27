/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Ring.CayleyChart
import TauCeti.Algebra.Ring.Invertible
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
the diagonal torus (`t_i t_{l-1-i} = 1`, and `1` in the middle;
`TauCeti.AntidiagonalSpecialOrthogonal.diagonalTorusEntry`) and `u` upper unitriangular. The
Cayley coordinate `TauCeti.cayleyCoord 1`, `x ↦ (1 - x)(1 + x)⁻¹`, is an involution when `2` is
invertible, so the unipotent factor is `u = (1 - Y)(1 + Y)⁻¹` for the strictly upper triangular
`Y = (1 - u)(1 + u)⁻¹`, which satisfies `J_l Yᵀ J_l = -Y`
(`TauCeti.AntidiagonalSpecialOrthogonal.formAdjoint`); since `Y` is nilpotent, `u` is a
polynomial in `Y` (`TauCeti.cayleyCoord_one_eq_mul_geom_sum`). The matrix `Y` is free in
its entries `(i, j)` with `i < j` and `i + j < l - 1`; the others are determined by
`J_l Yᵀ J_l = -Y`, which forces the antidiagonal entries to vanish when `2` is invertible.
Polynomial coordinates for the torus entries `t_i` and these entries of `Y`, with the `t_i`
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

* J. S. Milne, *Algebraic Groups* (2017), §21, for the decomposition of a trigonalizable group as
  a torus times its unipotent part.
-/

public section

open Matrix Polynomial WithConv CategoryTheory

namespace TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular

/-! ### The Cayley coordinate and the form `J_l` -/

section Cayley

variable {S : Type*} [CommRing S] {l : ℕ}

open Finset in
/-- For `Y` with `Y ^ l = 0` and `J_l Yᵀ J_l = -Y`, the Cayley coordinate `(1 - Y)(1 + Y)⁻¹`
preserves `J_l`. -/
private theorem cayleyCoord_one_mul_formAdjoint {Y : Matrix (Fin l) (Fin l) S} (hY : Y ^ l = 0)
    (hadj : formAdjoint Y = -Y) : cayleyCoord 1 Y * formAdjoint (cayleyCoord 1 Y) = 1 := by
  have hc : cayleyCoord 1 Y = aeval Y ((1 - X) * ∑ i ∈ range l, (-X : S[X]) ^ i) := by
    simp [cayleyCoord_one_eq_mul_geom_sum hY, map_sum]
  have h3 : aeval (-Y) ((1 - X) * ∑ i ∈ range l, (-X : S[X]) ^ i) =
      aeval Y ((1 + X) * ∑ i ∈ range l, (X : S[X]) ^ i) := by
    simp [map_sum]
  have h4 : ((1 - X) * ∑ i ∈ range l, (-X : S[X]) ^ i) *
      ((1 + X) * ∑ i ∈ range l, (X : S[X]) ^ i) = (1 - (-X) ^ l) * (1 - X ^ l) := by
    rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]; ring
  rw [hc, formAdjoint_aeval, hadj, h3, ← map_mul, h4]
  simp [neg_pow Y, hY]

/-- The Cayley coordinate `Y = (1 - u)(1 + u)⁻¹` of a matrix `u` preserving `J_l`, with `1 + u`
invertible, satisfies `J_l Yᵀ J_l = -Y`. -/
private theorem formAdjoint_cayleyCoord_one {u : Matrix (Fin l) (Fin l) S} (hu : IsUnit (1 + u))
    (hadj : u * formAdjoint u = 1) :
    formAdjoint (cayleyCoord 1 u) = -cayleyCoord 1 u := by
  set Y := cayleyCoord 1 u
  have h2 := congrArg formAdjoint (cayleyCoord_mul_add hu)
  rw [formAdjoint_mul, formAdjoint_add, formAdjoint_one, sub_eq_add_neg, formAdjoint_add,
    formAdjoint_neg, formAdjoint_one] at h2
  have h3 : (1 + u) * formAdjoint Y = u - 1 := by
    calc (1 + u) * formAdjoint Y = u * ((1 + formAdjoint u) * formAdjoint Y) := by
          rw [← mul_assoc, mul_add, hadj, mul_one, add_comm]
      _ = u - 1 := by rw [h2, mul_add, mul_one, mul_neg, hadj, ← sub_eq_add_neg]
  have h5 : (1 + u) * (formAdjoint Y + Y) = 0 := by
    rw [mul_add, h3, one_add_mul_cayleyCoord_one hu]
    abel
  exact eq_neg_of_add_eq_zero_left (hu.mul_right_eq_zero.mp h5)

end Cayley

/-! ### Parameters -/

section Parameters

variable {l : ℕ} {A : Type*} [CommRing A]

/-- The matrix with `x (i, j)` at `i < j`, `i + j < l - 1`, and the entries forced by
`formAdjoint Y = -Y` elsewhere above the diagonal. -/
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

private theorem formAdjoint_nilMatrix (x : Fin l × Fin l → A) :
    formAdjoint (nilMatrix x) = -nilMatrix x := by
  ext i j
  rw [formAdjoint_apply, Matrix.neg_apply, nilMatrix, nilMatrix]
  simp only [Fin.rev_lt_rev, Fin.val_rev, Fin.rev_rev]
  split_ifs <;> rw [Fin.lt_def] at * <;> first | (exfalso; omega) | simp

private theorem eq_nilMatrix [Invertible (2 : A)] {Y : Matrix (Fin l) (Fin l) A}
    (hY : Y.IsUpperTriangular) (hd : ∀ i, Y i i = 0) (hadj : formAdjoint Y = -Y) :
    Y = nilMatrix fun p ↦ Y p.1 p.2 := by
  ext i j
  have h := congrFun (congrFun hadj i) j
  rw [formAdjoint_apply, Matrix.neg_apply] at h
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

private theorem apply_self_eq_diagonalTorusEntry (hdet : g.det = 1) (i : Fin l) :
    g i i = diagonalTorusEntry (diagUnits hg hform) i := by
  have hoff (j : Fin l) (hj : (j : ℕ) ≠ Fin.rev j) :
      g j j = diagonalTorusEntry (diagUnits hg hform) j := by
    rcases lt_or_gt_of_ne hj with h | h
    · rw [diagonalTorusEntry_of_lt _ h, val_diagUnits]
    · rw [diagonalTorusEntry_of_rev_lt _ h, val_inv_diagUnits, Fin.rev_rev]
  by_cases hi : (i : ℕ) = Fin.rev i
  · -- The middle entry: the determinant is the product of the diagonal entries, and the others
    -- multiply to `1` in mirror-image pairs.
    have hrest : ∏ j ∈ Finset.univ.erase i, g j j =
        ∏ j ∈ Finset.univ.erase i, diagonalTorusEntry (diagUnits hg hform) j :=
      Finset.prod_congr rfl fun j hj ↦ hoff j fun hj' ↦ Finset.ne_of_mem_erase hj
        (Fin.ext (by simp only [Fin.val_rev] at hi hj' ⊢; omega))
    have h1 := Finset.mul_prod_erase Finset.univ (fun j ↦ g j j) (Finset.mem_univ i)
    have h2 := Finset.mul_prod_erase Finset.univ (diagonalTorusEntry (diagUnits hg hform))
      (Finset.mem_univ i)
    rw [diagonalTorusEntry_of_val_eq_rev _ hi, one_mul, prod_diagonalTorusEntry] at h2
    rw [← det_of_isUpperTriangular hg, hdet, hrest, h2, mul_one] at h1
    rw [diagonalTorusEntry_of_val_eq_rev _ hi, h1]
  · exact hoff i hi

/-- The unipotent part `diag(t)⁻¹ g` of an upper triangular point `g` of `SO_l^J`. -/
private def unipotentPart : Matrix (Fin l) (Fin l) A :=
  diagonal (diagonalTorusEntry fun i ↦ (diagUnits hg hform i)⁻¹) * g

private theorem diagonal_diagonalTorusEntry_mul_unipotentPart :
    diagonal (diagonalTorusEntry (diagUnits hg hform)) * unipotentPart hg hform = g := by
  rw [unipotentPart, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  convert Matrix.one_mul g
  rw [← diagonal_one]
  congr 1
  ext i
  rw [mul_comm, diagonalTorusEntry_inv_mul]

private theorem isUpperUnitriangular_unipotentPart (hdet : g.det = 1) :
    (unipotentPart hg hform).IsUpperUnitriangular := by
  refine (isUpperUnitriangular_iff _).mpr ⟨(blockTriangular_diagonal _).mul hg, fun i ↦ ?_⟩
  rw [unipotentPart, diagonal_mul, apply_self_eq_diagonalTorusEntry hg hform hdet,
    diagonalTorusEntry_inv_mul]

private theorem unipotentPart_mul_formAdjoint :
    unipotentPart hg hform * formAdjoint (unipotentPart hg hform) = 1 := by
  rw [← mul_formMatrix_mul_transpose_eq_iff, unipotentPart, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (formMatrix A l), ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc g, hform, ← Matrix.mul_assoc]
  exact diagonal_diagonalTorusEntry_mul_formMatrix_mul_transpose _

/-- **An upper triangular point of `SO_l^J` is `diag(t) · cayleyCoord 1 Y`** for the diagonal
units `t` and the strictly upper triangular `Y = cayleyCoord 1 (diag(t)⁻¹ g)`, when `2` is
invertible. -/
private theorem diagonal_mul_cayleyCoord_one_nilMatrix [Invertible (2 : A)] (hdet : g.det = 1) :
    diagonal (diagonalTorusEntry (diagUnits hg hform)) *
        cayleyCoord 1 (nilMatrix fun p ↦ cayleyCoord 1 (unipotentPart hg hform) p.1 p.2) = g := by
  have hu := isUpperUnitriangular_unipotentPart hg hform hdet
  have h2 : IsUnit (2 : A) := isUnit_of_invertible 2
  have h2' : IsUnit (2 : Matrix (Fin l) (Fin l) A) := by
    rw [← map_ofNat (algebraMap A (Matrix (Fin l) (Fin l) A)) 2]
    exact h2.map _
  have hU := hu.isUnit_one_add h2
  rw [← eq_nilMatrix (hu.isUpperTriangular_cayleyCoord_one h2) (hu.cayleyCoord_one_apply_diag h2)
      (formAdjoint_cayleyCoord_one hU (unipotentPart_mul_formAdjoint hg hform)),
    cayleyCoord_one_cayleyCoord_one h2' hU, diagonal_diagonalTorusEntry_mul_unipotentPart]

end Decomposition

end Parameters

/-! ### Maps of matrices -/

section Map

variable {l : ℕ} {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

private theorem map_cayleyCoord_one {Y : Matrix (Fin l) (Fin l) A} (hY : Y ^ l = 0) :
    (cayleyCoord 1 Y).map f = cayleyCoord 1 (Y.map f) := by
  have hY' : Y.map f ^ l = 0 := by rw [← f.mapMatrix_apply, ← map_pow, hY, map_zero]
  rw [cayleyCoord_one_eq_mul_geom_sum hY, cayleyCoord_one_eq_mul_geom_sum hY']
  simp only [← f.mapMatrix_apply, map_mul, map_sub, map_one, map_sum, map_pow, map_neg]

private theorem map_nilMatrix (x : Fin l × Fin l → A) :
    (nilMatrix x).map f = nilMatrix (f ∘ x) := by
  ext i j
  simp only [nilMatrix, Matrix.map_apply, Function.comp_apply]
  split_ifs <;> simp

end Map

/-! ### The parameter point -/

section ParameterPoint

variable {l : ℕ} {A : Type*} [CommRing A]

private theorem pow_nilMatrix (x : Fin l × Fin l → A) : nilMatrix x ^ l = 0 := by
  simpa using pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
    (isUpperTriangular_nilMatrix x) (nilMatrix_apply_self x)

private theorem isUpperUnitriangular_cayleyCoord_one_nilMatrix (x : Fin l × Fin l → A) :
    (cayleyCoord 1 (nilMatrix x)).IsUpperUnitriangular :=
  isUpperUnitriangular_cayleyCoord_one_of_isUpperTriangular_of_diag_eq_zero
    (isUpperTriangular_nilMatrix x) (nilMatrix_apply_self x)

/-- The matrix `diag(t) · cayleyCoord 1 Y` built from torus parameters `t` and nilpotent
parameters `x`. -/
private noncomputable def paramMatrix (t : Fin l → Aˣ) (x : Fin l × Fin l → A) :
    Matrix (Fin l) (Fin l) A :=
  diagonal (diagonalTorusEntry t) * cayleyCoord 1 (nilMatrix x)

private theorem det_paramMatrix (t : Fin l → Aˣ) (x : Fin l × Fin l → A) :
    (paramMatrix t x).det = 1 := by
  rw [paramMatrix, det_mul, det_diagonal_diagonalTorusEntry,
    (isUpperUnitriangular_cayleyCoord_one_nilMatrix x).det_eq_one, one_mul]

private theorem paramMatrix_mem (t : Fin l → Aˣ) (x : Fin l × Fin l → A) :
    paramMatrix t x * formMatrix A l * (paramMatrix t x)ᵀ = formMatrix A l ∧
      (paramMatrix t x).IsUpperTriangular := by
  have hC := (mul_formMatrix_mul_transpose_eq_iff _).mpr
    (cayleyCoord_one_mul_formAdjoint (pow_nilMatrix x) (formAdjoint_nilMatrix x))
  refine ⟨?_, (blockTriangular_diagonal _).mul
    (isUpperUnitriangular_cayleyCoord_one_nilMatrix x).isUpperTriangular⟩
  rw [paramMatrix, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (formMatrix A l), ← Matrix.mul_assoc (cayleyCoord 1 _),
    ← Matrix.mul_assoc (cayleyCoord 1 _), hC, ← Matrix.mul_assoc]
  exact diagonal_diagonalTorusEntry_mul_formMatrix_mul_transpose t

end ParameterPoint

/-! ### The coordinate ring is a retract of a localized polynomial ring -/

section Retract

universe u

variable (K : Type u) [CommRing K] (l : ℕ)

/-- Polynomial parameters: torus coordinates `t i` and nilpotent coordinates `x (i, j)`. -/
private abbrev Parameters := MvPolynomial (Fin l ⊕ Fin l × Fin l) K

/-- The product of the torus coordinates. -/
private noncomputable def prodVars : Parameters K l := ∏ i : Fin l, MvPolynomial.X (Sum.inl i)

/-- The parameter ring, with the torus coordinates inverted. -/
private abbrev ParameterRing := Localization.Away (prodVars K l)

/-- The torus coordinates as units of the parameter ring. -/
private noncomputable def paramUnit (i : Fin l) : (ParameterRing K l)ˣ :=
  (isUnit_of_dvd_unit (_root_.map_dvd (algebraMap (Parameters K l) (ParameterRing K l))
    (Finset.dvd_prod_of_mem (fun j ↦ MvPolynomial.X (Sum.inl j)) (Finset.mem_univ i)))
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

/-- Evaluate the parameters at the universal point: `t i ↦ g i i` and `x ↦ cayleyCoord 1 u`. -/
private noncomputable def evaluateParameters : Parameters K l →ₐ[K] coordinateHopfAlgebra K l :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ genericMatrix K l i i)
    (fun p ↦ cayleyCoord 1
      (unipotentPart (genericMatrix_prop K l).2.2 (genericMatrix_prop K l).2.1) p.1 p.2))

private theorem evaluateParameters_prodVars : evaluateParameters K l (prodVars K l) = 1 := by
  rw [prodVars, map_prod]
  simp only [evaluateParameters, MvPolynomial.aeval_X, Sum.elim_inl]
  rw [← det_of_isUpperTriangular (genericMatrix_prop K l).2.2, (genericMatrix_prop K l).1]

private theorem isUnit_evaluateParameters_prodVars :
    IsUnit (evaluateParameters K l (prodVars K l)) := by
  rw [evaluateParameters_prodVars]; exact isUnit_one

/-- Evaluation of the localized parameters at the universal point. -/
private noncomputable def evaluateParameterRing :
    ParameterRing K l →ₐ[K] coordinateHopfAlgebra K l :=
  IsLocalization.Away.liftAlgHom (prodVars K l) (isUnit_evaluateParameters_prodVars K l)

private theorem evaluateParameterRing_algebraMap (p : Parameters K l) :
    evaluateParameterRing K l (algebraMap (Parameters K l) (ParameterRing K l) p) =
      evaluateParameters K l p :=
  IsLocalization.Away.lift_eq _ (isUnit_evaluateParameters_prodVars K l) _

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
  obtain ⟨hdet, hform, hg⟩ := genericMatrix_prop K l
  conv_rhs => rw [← diagonal_mul_cayleyCoord_one_nilMatrix hg hform hdet]
  rw [← AlgHom.coe_toRingHom, paramMatrix, ← RingHom.mapMatrix_apply, map_mul,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_cayleyCoord_one _ (pow_nilMatrix _),
    map_nilMatrix, diagonal_map (map_zero _)]
  congr 3
  · ext k
    rw [map_diagonalTorusEntry]
    congr 1
    ext m
    simp only [Units.coe_map, MonoidHom.coe_ofClass, paramUnit, IsUnit.unit_spec]
    exact (evaluateParameterRing_algebraMap K l _).trans
      (by simp [evaluateParameters, val_diagUnits])
  · ext p
    simp only [Function.comp_apply, RingHom.coe_coe, paramNil]
    exact (evaluateParameterRing_algebraMap K l _).trans (by simp [evaluateParameters])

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
