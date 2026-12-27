/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.GroupExtension.ConjClasses
public import TauCeti.RingTheory.Norm.Units
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.End.Regular
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Descent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Conjugacy classes of `SL(n)` inside a conjugacy class of `GL(n)`

For `γ ∈ SL(n, R)`, `GroupExtension.conjClassesFiberEquiv` and the extension
`Matrix.SpecialLinearGroup.groupExtension` of `Rˣ` by `SL(n, R)` identify the `SL(n, R)`-classes in
the `GL(n, R)`-class of `γ` with the cosets in `Rˣ` of the determinants of the centralizer of `γ`.
This file computes these determinants for a regular `γ` over a field.

## Main results

* `Matrix.GeneralLinearGroup.map_det_centralizer_eq_normGroup`: if the minimal polynomial of `g` is
  its characteristic polynomial `χ`, the determinants of the centralizer are the norms of the units
  of `F[X] / (χ)`.
* `Matrix.SpecialLinearGroup.map_mk_eq_iff_map_toGL_mk_eq`: two elements of `SL(n, F)` are conjugate
  over an algebraically closed extension of `F` exactly when they are conjugate in `GL(n, F)`.
* `Matrix.SpecialLinearGroup.natCard_conjClasses_map_eq_index_normGroup`: the number of classes of
  `SL(n, F)` in the class of a regular `γ` over an algebraically closed extension.
-/

public section

open Polynomial TauCeti

namespace Matrix

variable {n R F : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Field F]

/-- The determinant of a polynomial `p(A)` in a square matrix `A` is the norm of the class of `p` in
`R[X] / (χ_A)`, where `χ_A` is the characteristic polynomial. -/
theorem det_aeval_eq_norm_mk (A : Matrix n n R) (p : R[X]) :
    (aeval A p).det = Algebra.norm R (AdjoinRoot.mk A.charpoly p) := by
  nontriviality R
  rw [det_aeval_eq_resultant A p le_rfl, AdjoinRoot.norm_mk_eq_resultant A.charpoly_monic,
    charpoly_natDegree_eq_dim]

namespace GeneralLinearGroup

/-- **The determinants of the centralizer of a regular matrix are norms.** If the minimal polynomial
of an invertible matrix `g` over a field `F` is its characteristic polynomial `χ`, then the
determinants of the invertible matrices that commute with `g` form the norm group of
`F[X] / (χ)`. -/
theorem map_det_centralizer_eq_normGroup {g : GL n F}
    (h : minpoly F (g : Matrix n n F) = (g : Matrix n n F).charpoly) :
    (Subgroup.centralizer {g}).map det = normGroup F (AdjoinRoot (g : Matrix n n F).charpoly) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    have hcomm : Commute (g : Matrix n n F) c :=
      (Commute.units_val (Subgroup.mem_centralizer_singleton_iff.1 hc)).symm
    have hreg : minpoly F (toLinAlgEquiv' (g : Matrix n n F)) =
        (toLinAlgEquiv' (g : Matrix n n F)).charpoly := by
      -- `toLinAlgEquiv' A` unfolds to `A.mulVecLin`
      rw [minpoly.algEquiv_eq, h]
      exact (charpoly_mulVecLin _).symm
    have hmem := Module.End.mem_adjoin_singleton_of_commute hreg (hcomm.map toLinAlgEquiv')
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hp⟩ := hmem
    have hp' : aeval (g : Matrix n n F) p = c :=
      toLinAlgEquiv'.injective ((aeval_algHom_apply toLinAlgEquiv' _ _).symm.trans hp)
    exact mem_normGroup_of_norm_eq (x := AdjoinRoot.mk _ p)
      (by rw [← det_aeval_eq_norm_mk, hp', val_det_apply])
  · intro x hx
    rw [normGroup_def] at hx
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot (g : Matrix n n F).charpoly)
    have hdet : (aeval (g : Matrix n n F) p).det = (Algebra.normUnits F u : F) := by
      rw [det_aeval_eq_norm_mk, hp, Algebra.coe_normUnits]
    obtain ⟨c, hc⟩ : IsUnit (aeval (g : Matrix n n F) p) :=
      (isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact Units.isUnit _)
    refine ⟨c, Subgroup.mem_centralizer_singleton_iff.2 (Commute.units_of_val ?_), Units.ext ?_⟩
    · rw [hc]
      simpa using (Commute.all p X).map (aeval (g : Matrix n n F))
    · rw [val_det_apply, hc, hdet]

end GeneralLinearGroup

namespace SpecialLinearGroup

variable (n R) in
/-- The extension `1 → SL(n, R) → GL(n, R) → Rˣ → 1` given by the determinant. -/
noncomputable def groupExtension [Nonempty n] :
    GroupExtension (SpecialLinearGroup n R) (GL n R) Rˣ where
  inl := toGL
  rightHom := GeneralLinearGroup.det
  inl_injective := toGL_injective
  range_inl_eq_ker_rightHom := range_toGL_eq_ker_det
  rightHom_surjective := GeneralLinearGroup.det_surjective

/-- The inclusion of `groupExtension n R` is `toGL`. -/
@[simp]
theorem groupExtension_inl [Nonempty n] : (groupExtension n R).inl = toGL := (rfl)

/-- The projection of `groupExtension n R` is the determinant. -/
@[simp]
theorem groupExtension_rightHom [Nonempty n] :
    (groupExtension n R).rightHom = GeneralLinearGroup.det := (rfl)

/-- Over an algebraically closed field, two elements of `SL(n, K)` are conjugate in `GL(n, K)`
exactly when they are conjugate in `SL(n, K)`. -/
theorem isConj_toGL_iff {K : Type*} [Field K] [IsAlgClosed K] {γ δ : SpecialLinearGroup n K} :
    IsConj (toGL γ) (toGL δ) ↔ IsConj γ δ := by
  refine ⟨fun h ↦ ?_, toGL.map_isConj⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  obtain ⟨s, z, rfl⟩ := GeneralLinearGroup.exists_toGL_mul_scalar_eq g
  refine isConj_iff.2 ⟨s, toGL_injective ?_⟩
  have hz : toGL s * GeneralLinearGroup.scalar n z * toGL γ =
      toGL s * toGL γ * GeneralLinearGroup.scalar n z := by
    rw [_root_.mul_assoc, ← Subgroup.mem_center_iff.1 (scalar_mem_center z), _root_.mul_assoc]
  rw [← hg, hz, map_mul, map_mul, map_inv]
  simp only [_root_.mul_inv_rev, _root_.mul_assoc, _root_.mul_inv_cancel_left]

/-- **Stable conjugacy in `SL(n)`.** Let `K` be an algebraically closed extension of `F`. A
conjugacy class of `SL(n, F)` lies in the class of `γ` over `K` exactly when it lies in the
`GL(n, F)`-conjugacy class of `γ`. -/
theorem map_mk_eq_iff_map_toGL_mk_eq (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K]
    {c : ConjClasses (SpecialLinearGroup n F)} {γ : SpecialLinearGroup n F} :
    c.map (map (algebraMap F K)) = ConjClasses.mk (map (algebraMap F K) γ) ↔
      c.map toGL = ConjClasses.mk (toGL γ) := by
  obtain ⟨δ, rfl⟩ := ConjClasses.exists_rep c
  rw [ConjClasses.map_mk, ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj,
    ConjClasses.mk_eq_mk_iff_isConj, ← isConj_toGL_iff, toGL_map, toGL_map,
    GeneralLinearGroup.isConj_map_iff]

/-- Let the minimal polynomial of `γ ∈ SL(n, F)` be its characteristic polynomial `χ`, and let `K`
be an algebraically closed extension of `F`. The number of conjugacy classes of `SL(n, F)` in the
conjugacy class of `γ` in `SL(n, K)` is the index in `Fˣ` of the norm group of `F[X] / (χ)`. -/
theorem natCard_conjClasses_map_eq_index_normGroup [Nonempty n] (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra F K] {γ : SpecialLinearGroup n F}
    (hγ : minpoly F (γ : Matrix n n F) = (γ : Matrix n n F).charpoly) :
    Nat.card {c : ConjClasses (SpecialLinearGroup n F) //
      c.map (map (algebraMap F K)) = ConjClasses.mk (map (algebraMap F K) γ)} =
        (normGroup F (AdjoinRoot (γ : Matrix n n F).charpoly)).index := by
  have hdet := GeneralLinearGroup.map_det_centralizer_eq_normGroup (g := toGL γ)
    (by rw [coe_GL_coe_matrix]; exact hγ)
  rw [coe_GL_coe_matrix] at hdet
  have hcard := Nat.card_congr ((groupExtension n F).conjClassesFiberEquiv γ)
  rw [groupExtension_inl, groupExtension_rightHom, ← Subgroup.index_eq_card, hdet] at hcard
  exact (Nat.card_congr (.subtypeEquivRight fun _ ↦ map_mk_eq_iff_map_toGL_mk_eq K)).trans hcard

end SpecialLinearGroup

end Matrix
