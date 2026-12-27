/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Fuchsian.RealSplitting
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Quaternion.Definite

/-!
# Positive units of a quaternion algebra with a real splitting

The orientation character of the matrix of a quaternion unit detects the sign of its
reduced norm at the split place. At every other real place the norm is already positive.
Thus the units of totally positive norm form an index-two subgroup. Its projective
representation in `PSL(2, ℝ)` kills exactly the scalar units, allowing positive normalizers
of orders to be studied modulo scalars.

We use `RealSplitting.det_splitting` and the determinant normalization `Matrix.GLPos.toPSL`.
For the number field construction see John Voight, *Quaternion Algebras*, §38.2.6,
equations (38.2.7)–(38.2.10).
-/

public noncomputable section

open Matrix QuaternionAlgebra
open scoped Quaternion MatrixGroups

namespace TauCeti.RealSplitting

variable {k : Type*} [Field k] {a b : k} (S : RealSplitting k a b)

/-- Units of positive reduced norm at the distinguished place. -/
def posUnits : Subgroup ℍ[k,a,b]ˣ :=
  (GLPos (Fin 2) ℝ).comap S.toGL

theorem posUnits_eq_comap : S.posUnits = (GLPos (Fin 2) ℝ).comap S.toGL := (rfl)

@[simp]
theorem mem_posUnits_iff {g : ℍ[k,a,b]ˣ} :
    g ∈ S.posUnits ↔ 0 < S.place (normForm a 0 b g) := by
  simp [posUnits_eq_comap, mem_glpos]

/-- Positivity at the split place is equivalent to total positivity of the reduced norm. -/
theorem mem_posUnits_iff_isTotallyPositive {g : ℍ[k,a,b]ˣ} :
    g ∈ S.posUnits ↔ NumberField.IsTotallyPositive (normForm a 0 b g) := by
  rw [mem_posUnits_iff, NumberField.isTotallyPositive_iff]
  constructor
  · intro hg w hw
    by_cases h : NumberField.InfinitePlace.embedding_of_isReal hw = S.place
    · rwa [h]
    exact S.map_normForm_pos_of_ne h g.ne_zero
  · intro h
    obtain ⟨w, hw, he⟩ := NumberField.InfinitePlace.exists_embedding_of_isReal_eq S.place
    rw [← he]
    exact h w hw

/-- The orientation character of the group of quaternion units. -/
def normSign : ℍ[k,a,b]ˣ →* ℤˣ :=
  (Units.signEquiv ℝ).toMonoidHom.comp ((QuotientGroup.mk' (Units.posSubgroup ℝ)).comp
    (GeneralLinearGroup.det.comp S.toGL))

theorem normSign_apply (g : ℍ[k,a,b]ˣ) :
    S.normSign g = Units.signEquiv ℝ (QuotientGroup.mk ((S.toGL g).det)) := (rfl)

@[simp]
theorem normSign_eq_one_iff {g : ℍ[k,a,b]ˣ} :
    S.normSign g = 1 ↔ 0 < S.place (normForm a 0 b g) := by
  simp [normSign_apply]

@[simp]
theorem normSign_eq_neg_one_iff {g : ℍ[k,a,b]ˣ} :
    S.normSign g = -1 ↔ S.place (normForm a 0 b g) < 0 := by
  simp [normSign_apply]

/-- The orientation-preserving units are precisely the positive units. -/
@[simp]
theorem ker_normSign : S.normSign.ker = S.posUnits := by
  ext g
  simp

/-- Both signs occur, since one of the two quaternion generators has negative norm. -/
theorem normSign_surjective : Function.Surjective S.normSign := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  obtain ⟨x, hx⟩ := S.place.exists_map_normForm_neg_of_pos_or_pos (c₂ := 0)
    S.place_a_pos_or_place_b_pos
  have hu : IsUnit x := (isUnit_iff_normForm_isUnit a 0 b x).mpr
    (isUnit_iff_ne_zero.mpr fun h ↦ hx.ne (by rw [h, map_zero]))
  exact ⟨hu.unit, S.normSign_eq_neg_one_iff.mpr (by rwa [hu.unit_spec])⟩

/-- The positive units have index two in the full unit group. -/
theorem index_posUnits : S.posUnits.index = 2 := by
  rw [← S.ker_normSign, Subgroup.index_ker, MonoidHom.range_eq_top.mpr S.normSign_surjective,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

instance : S.posUnits.Normal := by rw [← S.ker_normSign]; infer_instance

instance : S.posUnits.FiniteIndex := ⟨by rw [S.index_posUnits]; decide⟩

/-- Scalar units are positive at the split place since their reduced norms are squares. -/
def scalarUnits : kˣ →* S.posUnits :=
  (Units.map (algebraMap k ℍ[k,a,b]).toMonoidHom).codRestrict S.posUnits fun c ↦ by
    -- Quaternion scalar coercion is the algebra map underlying the map on units.
    rw [mem_posUnits_iff, Units.coe_map]
    have he : (algebraMap k ℍ[k,a,b]).toMonoidHom c = ((c : k) : ℍ[k,a,b]) := rfl
    rw [he, normForm_coe, map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero _).mpr c.ne_zero)

@[simp]
theorem coe_scalarUnits_apply (c : kˣ) :
    ((S.scalarUnits c : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) = ((c : k) : ℍ[k,a,b]) := (rfl)

theorem scalarUnits_injective : Function.Injective S.scalarUnits :=
  (MonoidHom.injective_codRestrict _ _ _).mpr
    (Units.map_injective (f := (algebraMap k ℍ[k,a,b]).toMonoidHom)
      _root_.QuaternionAlgebra.algebraMap_injective)

/-- The projective real representation of the positive units. -/
def toPSL : S.posUnits →* PSL(2, ℝ) :=
  GLPos.toPSL.comp (S.toGL.subgroupComap (GLPos (Fin 2) ℝ))

theorem toPSL_apply (g : S.posUnits) :
    S.toPSL g = GLPos.toPSL ⟨S.toGL g, S.posUnits_eq_comap.le g.property⟩ := (rfl)

/-- In the projective general linear group, normalization does not change the class. -/
@[simp]
theorem toPGL_toPSL (g : S.posUnits) :
    ProjectiveSpecialLinearGroup.toPGL (S.toPSL g) = ProjGenLinGroup.mk (S.toGL g) :=
  by rw [toPSL_apply, GLPos.toPGL_toPSL]

/-- The projective representation kills exactly the scalar units. -/
theorem ker_toPSL : S.toPSL.ker = S.scalarUnits.range := by
  ext g
  rw [MonoidHom.mem_ker, ← ProjectiveSpecialLinearGroup.toPGL_injective.eq_iff]
  rw [toPGL_toPSL, map_one, ProjGenLinGroup.mk_eq_one]
  rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, coe_toGL_apply,
    splitting_mem_range_scalar_iff]
  simp only [MonoidHom.mem_range, Subtype.ext_iff]
  exact TauCeti.mem_range_iff_exists_units_map_eq (algebraMap k ℍ[k,a,b]) (g : ℍ[k,a,b]ˣ)

instance : S.scalarUnits.range.Normal := by rw [← S.ker_toPSL]; infer_instance

/-- The faithful projective representation of positive units modulo scalar units. -/
def quotientToPSL : S.posUnits ⧸ S.scalarUnits.range →* PSL(2, ℝ) :=
  QuotientGroup.lift _ S.toPSL S.ker_toPSL.ge

@[simp]
theorem quotientToPSL_mk (g : S.posUnits) :
    S.quotientToPSL (QuotientGroup.mk g) = S.toPSL g :=
  QuotientGroup.lift_mk _ _ _

/-- The projective representation is injective on positive units modulo scalar units. -/
theorem quotientToPSL_injective : Function.Injective S.quotientToPSL :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr S.ker_toPSL.symm

@[simp]
theorem toPSL_scalarUnits (c : kˣ) : S.toPSL (S.scalarUnits c) = 1 :=
  MonoidHom.mem_ker.mp (S.ker_toPSL.ge ⟨c, rfl⟩)

/-- Any two real splittings select the same units, since both test total positivity. -/
theorem posUnits_eq (T : RealSplitting k a b) : S.posUnits = T.posUnits := by
  ext g
  rw [mem_posUnits_iff_isTotallyPositive, mem_posUnits_iff_isTotallyPositive]

/-- The norm-one group embeds into the positive units. -/
def unitaryToPosUnits : unitary ℍ[k,a,b] →* S.posUnits :=
  Unitary.toUnits.codRestrict _ fun x ↦ by
    rw [mem_posUnits_iff, Unitary.val_toUnits_apply,
      (mem_unitary_iff_normForm_eq_one a 0 b _).mp x.property, map_one]
    exact zero_lt_one

@[simp]
theorem coe_unitaryToPosUnits_apply (x : unitary ℍ[k,a,b]) :
    (S.unitaryToPosUnits x : ℍ[k,a,b]ˣ) = Unitary.toUnits x := (rfl)

theorem unitaryToPosUnits_injective : Function.Injective S.unitaryToPosUnits :=
  (MonoidHom.injective_codRestrict _ _ _).mpr Unitary.toUnits_injective

/-- On norm-one elements the projective representation agrees with the projection
of the original determinant-one matrix. -/
@[simp]
theorem toPSL_unitaryToPosUnits (x : unitary ℍ[k,a,b]) :
    S.toPSL (S.unitaryToPosUnits x) = QuotientGroup.mk (S.unitaryToSpecialLinear x) := by
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [toPGL_toPSL, ProjectiveSpecialLinearGroup.toPGL_mk]
  congr 1
  apply Units.ext
  rw [coe_toGL_apply, coe_unitaryToPosUnits_apply, Unitary.val_toUnits_apply,
    SpecialLinearGroup.coe_GL_coe_matrix]
  exact (S.coe_unitaryToSpecialLinear_apply x).symm

end TauCeti.RealSplitting
