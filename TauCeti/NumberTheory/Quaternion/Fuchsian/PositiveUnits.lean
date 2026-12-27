/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Fuchsian.RealSplitting
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.Algebra.Order.Ring.Units
import TauCeti.Algebra.Quaternion.Definite
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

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

/-- The real matrix representation of the quaternion unit group. -/
def toGL : ℍ[k,a,b]ˣ →* GL (Fin 2) ℝ :=
  Units.map S.splitting.toMonoidHom

@[simp]
theorem coe_toGL_apply (g : ℍ[k,a,b]ˣ) :
    (S.toGL g : Matrix (Fin 2) (Fin 2) ℝ) = S.splitting g := (rfl)

theorem toGL_injective : Function.Injective S.toGL :=
  Units.map_injective (f := S.splitting.toMonoidHom) S.splitting_injective

/-- Units of positive reduced norm at the distinguished place. -/
def posUnits : Subgroup ℍ[k,a,b]ˣ :=
  (GLPos (Fin 2) ℝ).comap S.toGL

theorem posUnits_eq_comap : S.posUnits = (GLPos (Fin 2) ℝ).comap S.toGL := (rfl)

@[simp]
theorem mem_posUnits_iff {g : ℍ[k,a,b]ˣ} :
    g ∈ S.posUnits ↔ 0 < S.place (normForm a 0 b g) := by
  simp [posUnits_eq_comap, mem_glpos]

/-- At every other real embedding the norm of any nonzero quaternion is positive. -/
theorem map_normForm_pos_of_ne {σ : k →+* ℝ} (hσ : σ ≠ S.place) {x : ℍ[k,a,b]} (hx : x ≠ 0) :
    0 < σ (normForm a 0 b x) := by
  obtain ⟨ha, hb⟩ := S.ramified σ hσ
  exact QuaternionAlgebra.map_normForm_pos_of_neg σ ha hb hx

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

/-- A scalar matrix in the image comes from a scalar in the original field. -/
theorem splitting_mem_range_scalar_iff {x : ℍ[k,a,b]} :
    S.splitting x ∈ Set.range (Matrix.scalar (Fin 2)) ↔ ∃ c : k, (c : ℍ[k,a,b]) = x := by
  constructor
  · rintro ⟨r, hr⟩
    -- The matrix algebra map over its coefficient field is the scalar matrix map.
    have h : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r = S.splitting x := hr
    rw [← S.realAlgEquiv_map, ← S.realAlgEquiv.commutes, S.realAlgEquiv.injective.eq_iff] at h
    rw [_root_.QuaternionAlgebra.ext_iff] at h
    have him : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
      simpa [_root_.QuaternionAlgebra.algebraMap_eq, eq_comm (a := (0 : ℝ))] using h.2
    exact ⟨x.re, by ext <;> simp [him.1, him.2.1, him.2.2]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨S.place c, (S.splitting_coe c).symm⟩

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

theorem scalarUnits_injective : Function.Injective S.scalarUnits := by
  intro c d h
  have he := congrArg (fun u : S.posUnits ↦ ((u : ℍ[k,a,b]ˣ) : ℍ[k,a,b])) h
  simpa only [coe_scalarUnits_apply, coe_inj, Units.val_inj] using he

/-- The projective real representation of the positive units. -/
def toPSL : S.posUnits →* PSL(2, ℝ) :=
  GLPos.toPSL.comp ((S.toGL.comp S.posUnits.subtype).codRestrict (GLPos (Fin 2) ℝ)
    fun g ↦ S.posUnits_eq_comap.le g.property)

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
  constructor
  · rintro ⟨c, hc⟩
    have h : c ≠ 0 := by
      rintro rfl
      exact (g : ℍ[k,a,b]ˣ).ne_zero (by simpa using hc.symm)
    exact ⟨Units.mk0 c h, Subtype.ext (Units.ext (by rw [coe_scalarUnits_apply]; exact hc))⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (S.coe_scalarUnits_apply c).symm⟩

instance : S.scalarUnits.range.Normal := by rw [← S.ker_toPSL]; infer_instance

/-- The faithful projective representation of positive units modulo scalar units. -/
def quotientToPSL : S.posUnits ⧸ S.scalarUnits.range →* PSL(2, ℝ) :=
  QuotientGroup.lift _ S.toPSL S.ker_toPSL.ge

@[simp]
theorem quotientToPSL_mk (g : S.posUnits) :
    S.quotientToPSL (QuotientGroup.mk g) = S.toPSL g :=
  QuotientGroup.lift_mk _ _ _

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
  fun _ _ h ↦ Unitary.toUnits_injective (by
    simpa only [coe_unitaryToPosUnits_apply] using congrArg (fun g : S.posUnits ↦ g.val) h)

/-- On norm-one elements the projective representation agrees with the projection
of the original determinant-one matrix. -/
@[simp]
theorem toPSL_unitaryToPosUnits (x : unitary ℍ[k,a,b]) :
    S.toPSL (S.unitaryToPosUnits x) = QuotientGroup.mk (S.unitaryToSpecialLinear x) := by
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [toPGL_toPSL, ProjectiveSpecialLinearGroup.toPGL_mk]
  congr 1
  apply Units.ext
  rw [coe_toGL_apply, coe_unitaryToPosUnits_apply, Unitary.val_toUnits_apply]
  exact (S.coe_unitaryToSpecialLinear_apply x).symm

end TauCeti.RealSplitting
