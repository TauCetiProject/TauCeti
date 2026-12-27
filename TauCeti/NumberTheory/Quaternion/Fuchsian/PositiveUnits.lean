/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.NumberTheory.Quaternion.Fuchsian.RealSplitting
import TauCeti.Algebra.Quaternion.Definite

/-!
# The positive unit group of a real splitting

Let `S` be a real splitting of `B = ℍ[k,a,b]` at the place `place : k →+* ℝ`. A unit `g` of `B`
acts on the upper half-plane through the matrix `S(g) ∈ GL(2, ℝ)`, by a Möbius transformation
exactly when `det S(g) = place (Nrd g)` is positive. These units form the **positive unit group**
`B^×₊`, `RealSplitting.posUnits`: the preimage of `GL(2, ℝ)⁺` under the splitting. Since `B`
ramifies at every other real place, the reduced norm of a nonzero quaternion is positive there, so
`B^×₊` is also the group of units whose reduced norm is positive under every ring homomorphism
`k → ℝ`; over a number field this says that the reduced norm is totally positive. It contains the
scalars `k^×` and has index two in `B^×`: it is the kernel of the sign of the reduced norm at the
place, `RealSplitting.normSign`, and the norm of `i` or of `j` is negative there.

Rescaling `S(g)` to determinant one and passing to `PSL(2, ℝ)` gives the homomorphism
`RealSplitting.toPSL : B^×₊ →* PSL(2, ℝ)`. Its kernel is the group of scalars `k^×`, so it induces
an embedding `RealSplitting.quotientToPSL` of `B^×₊ / k^×` into `PSL(2, ℝ)`, which allows positive
normalizers of orders to be studied modulo scalars. On the reduced-norm-one group it is the
projectivization of `RealSplitting.unitaryToSpecialLinear`, through which the groups `Γ(O)` of
quaternion orders are defined.

## Main definitions

* `TauCeti.RealSplitting.unitsToGL`: the splitting on units, `B^× →* GL(2, ℝ)`.
* `TauCeti.RealSplitting.posUnits`: the positive unit group `B^×₊`.
* `TauCeti.RealSplitting.normSign`: the sign of the reduced norm at the place, `B^× →* ℤˣ`.
* `TauCeti.RealSplitting.scalarUnits`: the inclusion of the scalars `k^×` in `B^×₊`.
* `TauCeti.RealSplitting.toPSL`: the homomorphism `B^×₊ →* PSL(2, ℝ)`.
* `TauCeti.RealSplitting.quotientToPSL`: the induced homomorphism `B^×₊ / k^× →* PSL(2, ℝ)`.
* `TauCeti.RealSplitting.unitaryToPosUnits`: the inclusion of the reduced-norm-one group in
  `B^×₊`.

## Main results

* `TauCeti.RealSplitting.mem_posUnits_iff_forall_ringHom` and
  `TauCeti.RealSplitting.mem_posUnits_iff_isTotallyPositive`: positivity at the place is
  positivity at every real place.
* `TauCeti.RealSplitting.posUnits_eq`: `B^×₊` does not depend on the real splitting.
* `TauCeti.RealSplitting.ker_normSign` and `TauCeti.RealSplitting.normSign_surjective`: the sign
  of the reduced norm is surjective with kernel `B^×₊`.
* `TauCeti.RealSplitting.index_posUnits`: `B^×₊` has index two in `B^×`.
* `TauCeti.RealSplitting.toPGL_toPSL`: the class of `toPSL g` in `PGL(2, ℝ)` is that of `S(g)`.
* `TauCeti.RealSplitting.ker_toPSL`: the kernel of `toPSL` is `k^×`.
* `TauCeti.RealSplitting.quotientToPSL_injective`: `B^×₊ / k^×` embeds in `PSL(2, ℝ)`.
* `TauCeti.RealSplitting.toPSL_comp_unitaryToPosUnits`: on reduced-norm-one elements, `toPSL` is
  the class of `unitaryToSpecialLinear`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021: 38.2.6,
  (38.2.7) and (38.2.8)–(38.2.10).
-/

public noncomputable section

open Matrix
open scoped Quaternion MatrixGroups

namespace TauCeti.RealSplitting

variable {k : Type*} [Field k] {a b : k} (S : RealSplitting k a b)

/-- The splitting on units, with values in `GL(2, ℝ)`. -/
def unitsToGL : ℍ[k,a,b]ˣ →* GL (Fin 2) ℝ :=
  Units.map (S.splitting : ℍ[k,a,b] →* Matrix (Fin 2) (Fin 2) ℝ)

/-- The matrix of `unitsToGL g` is the image of `g` under the splitting. -/
@[simp]
theorem coe_unitsToGL_apply (g : ℍ[k,a,b]ˣ) :
    (S.unitsToGL g : Matrix (Fin 2) (Fin 2) ℝ) = S.splitting g :=
  (rfl)

/-- The splitting on units is injective, as the splitting is. -/
theorem unitsToGL_injective : Function.Injective S.unitsToGL :=
  Units.map_injective S.splitting_injective

/-- The **positive unit group** `B^×₊` of a real splitting: the units of `ℍ[k,a,b]` whose image
under the splitting has positive determinant, that is, whose reduced norm is positive at the
place (`RealSplitting.mem_posUnits_iff`). -/
def posUnits : Subgroup ℍ[k,a,b]ˣ :=
  (GLPos (Fin 2) ℝ).comap S.unitsToGL

/-- The positive unit group is the preimage of `GL(2, ℝ)⁺` under the splitting on units. -/
theorem posUnits_eq_comap : S.posUnits = (GLPos (Fin 2) ℝ).comap S.unitsToGL :=
  (rfl)

/-- A unit lies in the positive unit group exactly when its reduced norm is positive at the
place. -/
@[simp]
theorem mem_posUnits_iff {g : ℍ[k,a,b]ˣ} :
    g ∈ S.posUnits ↔ 0 < S.place (_root_.QuaternionAlgebra.normForm a 0 b g) := by
  rw [posUnits, Subgroup.mem_comap, mem_glpos, GeneralLinearGroup.val_det_apply,
    coe_unitsToGL_apply, det_splitting]

/-- **Positivity at every real place.** A unit lies in the positive unit group exactly when its
reduced norm is positive under every ring homomorphism `k → ℝ`: at the places other than the
distinguished one, the algebra ramifies and the reduced norm of a nonzero quaternion is
positive. -/
theorem mem_posUnits_iff_forall_ringHom {g : ℍ[k,a,b]ˣ} :
    g ∈ S.posUnits ↔ ∀ σ : k →+* ℝ, 0 < σ (_root_.QuaternionAlgebra.normForm a 0 b g) := by
  refine ⟨fun hg σ ↦ ?_, fun hg ↦ S.mem_posUnits_iff.mpr (hg S.place)⟩
  rcases eq_or_ne σ S.place with rfl | hσ
  · exact S.mem_posUnits_iff.mp hg
  · exact S.map_normForm_pos_of_ne hσ g.ne_zero

/-- A unit lies in the positive unit group exactly when its reduced norm is totally positive, that
is, positive at every real place of `k`. -/
theorem mem_posUnits_iff_isTotallyPositive {g : ℍ[k,a,b]ˣ} :
    g ∈ S.posUnits ↔
      NumberField.IsTotallyPositive (_root_.QuaternionAlgebra.normForm a 0 b g) := by
  rw [mem_posUnits_iff_forall_ringHom, NumberField.isTotallyPositive_iff_forall_ringHom]

/-- Any two real splittings of the same algebra have the same positive unit group, since both test
total positivity of the reduced norm. -/
theorem posUnits_eq (T : RealSplitting k a b) : S.posUnits = T.posUnits := by
  ext g
  rw [mem_posUnits_iff_isTotallyPositive, mem_posUnits_iff_isTotallyPositive]

/-- The nonzero scalars lie in the positive unit group: the reduced norm of `c` is `c ^ 2`. -/
theorem units_map_algebraMap_mem_posUnits (c : kˣ) :
    Units.map (algebraMap k ℍ[k,a,b] : k →* ℍ[k,a,b]) c ∈ S.posUnits := by
  have hc : ((Units.map (algebraMap k ℍ[k,a,b] : k →* ℍ[k,a,b]) c : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) =
      ((c : k) : ℍ[k,a,b]) := by
    simp [_root_.QuaternionAlgebra.coe_algebraMap]
  rw [mem_posUnits_iff, hc, _root_.QuaternionAlgebra.normForm_coe, map_pow]
  exact sq_pos_of_ne_zero ((map_ne_zero S.place).mpr c.ne_zero)

/-- The inclusion of the scalars `k^×` in the positive unit group. -/
def scalarUnits : kˣ →* S.posUnits :=
  (Units.map (algebraMap k ℍ[k,a,b] : k →* ℍ[k,a,b])).codRestrict S.posUnits
    S.units_map_algebraMap_mem_posUnits

/-- The underlying quaternion of `scalarUnits c` is the scalar `c`. -/
@[simp]
theorem coe_scalarUnits_apply (c : kˣ) :
    ((S.scalarUnits c : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) = ((c : k) : ℍ[k,a,b]) :=
  (rfl)

/-- The inclusion of the scalars in the positive unit group is injective. -/
theorem scalarUnits_injective : Function.Injective S.scalarUnits :=
  (MonoidHom.injective_codRestrict _ _ _).mpr
    (Units.map_injective (f := (algebraMap k ℍ[k,a,b] : k →* ℍ[k,a,b]))
      _root_.QuaternionAlgebra.algebraMap_injective)

/-- The range of `scalarUnits` is the group of scalars `k^×`, viewed in the positive unit group. -/
theorem range_scalarUnits :
    S.scalarUnits.range =
      (Units.map (algebraMap k ℍ[k,a,b] : k →* ℍ[k,a,b])).range.subgroupOf S.posUnits := by
  ext g
  simp only [MonoidHom.mem_range, Subgroup.mem_subgroupOf, Subtype.ext_iff]
  exact Iff.rfl

/-- The orientation character of the unit group: the sign of the reduced norm at the place. -/
def normSign : ℍ[k,a,b]ˣ →* ℤˣ :=
  (Units.signEquiv ℝ).toMonoidHom.comp ((QuotientGroup.mk' (Units.posSubgroup ℝ)).comp
    (GeneralLinearGroup.det.comp S.unitsToGL))

/-- The orientation character is the sign of the determinant of `S(g)`. -/
theorem normSign_apply (g : ℍ[k,a,b]ˣ) :
    S.normSign g = Units.signEquiv ℝ (QuotientGroup.mk ((S.unitsToGL g).det)) :=
  (rfl)

/-- The orientation character is `1` exactly when the reduced norm is positive at the place. -/
@[simp]
theorem normSign_eq_one_iff {g : ℍ[k,a,b]ˣ} :
    S.normSign g = 1 ↔ 0 < S.place (_root_.QuaternionAlgebra.normForm a 0 b g) := by
  simp [normSign_apply]

/-- The orientation character is `-1` exactly when the reduced norm is negative at the place. -/
@[simp]
theorem normSign_eq_neg_one_iff {g : ℍ[k,a,b]ˣ} :
    S.normSign g = -1 ↔ S.place (_root_.QuaternionAlgebra.normForm a 0 b g) < 0 := by
  simp [normSign_apply]

/-- The kernel of the orientation character is the positive unit group. -/
@[simp]
theorem ker_normSign : S.normSign.ker = S.posUnits := by
  ext g
  simp

/-- Both signs occur, since the norm of `i` or of `j` is negative at the place. -/
theorem normSign_surjective : Function.Surjective S.normSign := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  obtain ⟨x, hx⟩ := S.place.exists_map_normForm_neg_of_pos_or_pos (c₂ := 0)
    S.place_a_pos_or_place_b_pos
  have hu : IsUnit x := (_root_.QuaternionAlgebra.isUnit_iff_normForm_isUnit a 0 b x).mpr
    (isUnit_iff_ne_zero.mpr fun h ↦ hx.ne (by rw [h, map_zero]))
  exact ⟨hu.unit, S.normSign_eq_neg_one_iff.mpr (by rwa [hu.unit_spec])⟩

/-- **The positive unit group has index two.** It is the kernel of the sign of the reduced norm
at the place, which is surjective. -/
theorem index_posUnits : S.posUnits.index = 2 := by
  rw [← S.ker_normSign, Subgroup.index_ker, MonoidHom.range_eq_top.mpr S.normSign_surjective,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

instance : S.posUnits.Normal := by rw [← S.ker_normSign]; infer_instance

instance : S.posUnits.FiniteIndex := ⟨by rw [S.index_posUnits]; decide⟩

/-- The homomorphism `B^×₊ →* PSL(2, ℝ)` of a real splitting: the image `S(g)` of a positive unit
`g`, rescaled to determinant one, taken in `PSL(2, ℝ)`. -/
def toPSL : S.posUnits →* PSL(2, ℝ) :=
  GLPos.toPSL.comp (S.unitsToGL.subgroupComap (GLPos (Fin 2) ℝ))

/-- The value of `toPSL` is the determinant normalization of `S(g)`. -/
theorem toPSL_apply (g : S.posUnits) :
    S.toPSL g = GLPos.toPSL ⟨S.unitsToGL g, S.posUnits_eq_comap.le g.property⟩ :=
  (rfl)

/-- The class of `toPSL g` in `PGL(2, ℝ)` is the class of `S(g)`. -/
@[simp]
theorem toPGL_toPSL (g : S.posUnits) :
    ProjectiveSpecialLinearGroup.toPGL (S.toPSL g) = ProjGenLinGroup.mk (S.unitsToGL g) :=
  GLPos.toPGL_toPSL _

/-- **The kernel of `toPSL` consists of the scalars.** A positive unit `g` maps to the identity
of `PSL(2, ℝ)` exactly when `g` lies in `k`. -/
theorem toPSL_eq_one_iff {g : S.posUnits} :
    S.toPSL g = 1 ↔ ((g : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ∈ Set.range (algebraMap k ℍ[k,a,b]) := by
  rw [← S.splitting_mem_range_algebraMap_iff,
    ← ProjectiveSpecialLinearGroup.toPGL_injective.eq_iff, map_one, toPGL_toPSL,
    ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [← coe_unitsToGL_apply, ← hu]
    simp [Matrix.algebraMap_eq_diagonal]
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact (S.unitsToGL (g : ℍ[k,a,b]ˣ)).ne_zero (by rw [coe_unitsToGL_apply, ← hr, map_zero])
    refine ⟨Units.mk0 r hr0, Units.ext ?_⟩
    rw [coe_unitsToGL_apply, ← hr]
    simp [Matrix.algebraMap_eq_diagonal]

/-- **The kernel of `toPSL` is `k^×`**, so `toPSL` induces an embedding of `B^×₊ / k^×` in
`PSL(2, ℝ)`. -/
theorem ker_toPSL :
    S.toPSL.ker =
      (Units.map (algebraMap k ℍ[k,a,b] : k →* ℍ[k,a,b])).range.subgroupOf S.posUnits := by
  ext g
  rw [MonoidHom.mem_ker, toPSL_eq_one_iff, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact (g : ℍ[k,a,b]ˣ).ne_zero (by rw [← hc, map_zero])
    exact ⟨Units.mk0 c hc0, Units.ext hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by simp [← hc]⟩

/-- The kernel of `toPSL` is the range of `scalarUnits`. -/
theorem ker_toPSL_eq_range_scalarUnits : S.toPSL.ker = S.scalarUnits.range :=
  S.ker_toPSL.trans S.range_scalarUnits.symm

/-- Scalars act trivially: `toPSL` sends them to the identity. -/
@[simp]
theorem toPSL_scalarUnits (c : kˣ) : S.toPSL (S.scalarUnits c) = 1 :=
  MonoidHom.mem_ker.mp (S.ker_toPSL_eq_range_scalarUnits.ge ⟨c, rfl⟩)

instance : S.scalarUnits.range.Normal := by
  rw [← S.ker_toPSL_eq_range_scalarUnits]; infer_instance

/-- The homomorphism `B^×₊ / k^× →* PSL(2, ℝ)` induced by `toPSL`. -/
def quotientToPSL : S.posUnits ⧸ S.scalarUnits.range →* PSL(2, ℝ) :=
  QuotientGroup.lift _ S.toPSL S.ker_toPSL_eq_range_scalarUnits.ge

/-- On the class of a positive unit, `quotientToPSL` is `toPSL`. -/
@[simp]
theorem quotientToPSL_mk (g : S.posUnits) :
    S.quotientToPSL (QuotientGroup.mk g) = S.toPSL g :=
  QuotientGroup.lift_mk _ _ _

/-- **The positive units modulo scalars embed in `PSL(2, ℝ)`.** -/
theorem quotientToPSL_injective : Function.Injective S.quotientToPSL :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr S.ker_toPSL_eq_range_scalarUnits.symm

/-- The reduced-norm-one group lies in the positive unit group. -/
def unitaryToPosUnits : unitary ℍ[k,a,b] →* S.posUnits :=
  (Unitary.toUnits).codRestrict S.posUnits fun x ↦ by
    rw [mem_posUnits_iff, Unitary.val_toUnits_apply,
      (_root_.QuaternionAlgebra.mem_unitary_iff_normForm_eq_one _ _ _ _).mp x.property, map_one]
    exact one_pos

/-- The underlying quaternion of `unitaryToPosUnits x` is `x`. -/
@[simp]
theorem coe_unitaryToPosUnits_apply (x : unitary ℍ[k,a,b]) :
    ((S.unitaryToPosUnits x : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) = x :=
  (rfl)

/-- The inclusion of the reduced-norm-one group in the positive unit group is injective. -/
theorem unitaryToPosUnits_injective : Function.Injective S.unitaryToPosUnits :=
  (MonoidHom.injective_codRestrict _ _ _).mpr Unitary.toUnits_injective

/-- On the reduced-norm-one group, `toPSL` is the class in `PSL(2, ℝ)` of the splitting into
`SL(2, ℝ)`: the matrices `S(x)` already have determinant one. -/
theorem toPSL_comp_unitaryToPosUnits :
    S.toPSL.comp S.unitaryToPosUnits =
      (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp S.unitaryToSpecialLinear := by
  ext x : 1
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [MonoidHom.comp_apply, toPGL_toPSL, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    ProjectiveSpecialLinearGroup.toPGL_mk]
  congr 1
  ext : 1
  simp

/-- On a reduced-norm-one element `x`, `toPSL` is the class of `unitaryToSpecialLinear x`. -/
@[simp]
theorem toPSL_unitaryToPosUnits (x : unitary ℍ[k,a,b]) :
    S.toPSL (S.unitaryToPosUnits x) = QuotientGroup.mk (S.unitaryToSpecialLinear x) :=
  DFunLike.congr_fun S.toPSL_comp_unitaryToPosUnits x

end TauCeti.RealSplitting
