/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.SymmetricSpace
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.AdelicQuotient
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The adelic double quotient of `GL₂` by `ℝ^×O(2)`

For a subgroup `U` of `GL₂(𝔸_f)`, the space `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U` is homeomorphic to the level
space `X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)`; see `TauCeti.AdelicExamples.GL2.adelicQuotientHomeomorph`.
This file replaces `SO(2)` by `O(2)`. The larger group `ℝ^×O(2)` is the stabilizer of `i` for the
action of `GL₂(ℝ)` on `ℍ` in which matrices of negative determinant act through `z ↦ conj z`, and
there is a homeomorphism

`GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U ≃ X_U / ([(z, a)] ∼ [(-conj z, diag(-1, 1) a)])`

onto the quotient of `X_U` by the involution `TauCeti.AdelicExamples.GL2.levelConj`. It sends the
class of `(g_∞, g_f)` to the class of `(g_∞ i, g_f)`, with no condition on the sign of `det g_∞`.
On `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U` the involution is right translation by `diag(-1, 1) ∈ O(2)` at the real
place.

## Main definitions

* `TauCeti.AdelicExamples.GL2.orthogonalAdelicLevel U`: the subgroup `ℝ^×O(2) × U` of `GL₂(𝔸)`.
* `TauCeti.AdelicExamples.GL2.OrthogonalAdelicQuotient U`: the space
  `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U`.
* `TauCeti.AdelicExamples.GL2.orthogonalAdelicQuotientHomeomorph U`: the homeomorphism onto the
  quotient of `X_U` by the involution.

## Main results

* `TauCeti.AdelicExamples.GL2.adelicQuotientHomeomorph_mk_mul_ofReal_J`: the involution of `X_U`
  corresponds to right translation by `diag(-1, 1)` at the real place.
* `TauCeti.AdelicExamples.GL2.orthogonalAdelicQuotientHomeomorph_quotientMapOfLERight`: the
  homeomorphisms for `SO(2)` and `O(2)` are compatible with the projections.
* `TauCeti.AdelicExamples.GL2.t2Space_orthogonalAdelicQuotient`: for compact open `U`, the space
  `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U` is Hausdorff.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public noncomputable section

open IsDedekindDomain Matrix MulAction NumberField Topology
open TauCeti.AdelicGL2 TauCeti.UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicExamples.GL2

variable (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))
  {U' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}

/-! ### The double quotient -/

/-- **The subgroup `ℝ^×O(2) × U` of `GL₂(𝔸)`.** Here `ℝ^×O(2)` is the stabilizer of `i` for the
action of `GL₂(ℝ)` on `ℍ`; see
`TauCeti.UpperHalfPlane.mem_stabilizer_I_iff_exists_orthogonalGroup`. -/
def orthogonalAdelicLevel : Subgroup (GL (Fin 2) (AdeleRing ℤ ℚ)) :=
  ((stabilizer (GL (Fin 2) ℝ) UpperHalfPlane.I).prod U).comap glEquiv.toMonoidHom

variable {U}

/-- An element of `GL₂(𝔸)` lies in `ℝ^×O(2) × U` exactly when its real component fixes `i` in `ℍ`
and its finite component lies in `U`. -/
@[simp]
theorem mem_orthogonalAdelicLevel_iff {x : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    x ∈ orthogonalAdelicLevel U ↔
      (glEquiv x).1 • UpperHalfPlane.I = UpperHalfPlane.I ∧ (glEquiv x).2 ∈ U :=
  Iff.rfl

/-- An element of `GL₂(𝔸)` lies in `ℝ^×O(2) × U` exactly when its real component is a real multiple
of an element of `O(2)` and its finite component lies in `U`. -/
theorem mem_orthogonalAdelicLevel_iff_exists_orthogonalGroup {x : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    x ∈ orthogonalAdelicLevel U ↔
      (∃ r : ℝˣ, ∃ k ∈ orthogonalGroup (Fin 2) ℝ,
        ((glEquiv x).1 : Matrix (Fin 2) (Fin 2) ℝ) = (r : ℝ) • k) ∧ (glEquiv x).2 ∈ U := by
  rw [← mem_stabilizer_I_iff_exists_orthogonalGroup, mem_stabilizer_iff,
    mem_orthogonalAdelicLevel_iff]

/-- The subgroup `ℝ^×O(2) × U` grows with `U`. -/
theorem orthogonalAdelicLevel_mono (h : U' ≤ U) :
    orthogonalAdelicLevel U' ≤ orthogonalAdelicLevel U := fun _ hx ↦
  mem_orthogonalAdelicLevel_iff.2
    ⟨(mem_orthogonalAdelicLevel_iff.1 hx).1, h (mem_orthogonalAdelicLevel_iff.1 hx).2⟩

variable (U) in
/-- `ℝ^×SO(2) × U` is contained in `ℝ^×O(2) × U`. -/
theorem adelicLevel_le_orthogonalAdelicLevel : adelicLevel U ≤ orthogonalAdelicLevel U := by
  intro x hx
  obtain ⟨⟨r, k, hk, hx₁⟩, hx₂⟩ := mem_adelicLevel_iff_exists_specialOrthogonalGroup.1 hx
  exact mem_orthogonalAdelicLevel_iff_exists_orthogonalGroup.2
    ⟨⟨r, k, (mem_specialOrthogonalGroup_iff.1 hk).1, hx₁⟩, hx₂⟩

variable (U) in
/-- **The adelic double quotient** `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U`, with the quotient topology. The class
of `x` is `DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) x`. -/
abbrev OrthogonalAdelicQuotient : Type :=
  DoubleCoset.Quotient (ofRat.range : Set (GL (Fin 2) (AdeleRing ℤ ℚ))) (orthogonalAdelicLevel U)

/-- Two elements `x` and `y` of `GL₂(𝔸)` have the same class exactly when some `γ ∈ GL₂(ℚ)` and
`u ∈ U` satisfy `y_∞ i = γ x_∞ i` in `ℍ` and `y_f = γ x_f u`. -/
theorem orthogonalAdelicQuotient_mk_eq_mk_iff {x y : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) x =
        DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) y ↔
      ∃ γ : GL (Fin 2) ℚ, ∃ u ∈ U,
        (glEquiv y).1 • UpperHalfPlane.I =
            GeneralLinearGroup.map (algebraMap ℚ ℝ) γ • (glEquiv x).1 • UpperHalfPlane.I ∧
          (glEquiv y).2 =
            GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * (glEquiv x).2 * u := by
  rw [orthogonalAdelicLevel, mk_comap_stabilizer_prod_eq_mk_iff]

/-- The class of `γ x` is that of `x` for `γ ∈ GL₂(ℚ)`. -/
@[simp]
theorem orthogonalAdelicQuotient_mk_ofRat_mul (γ : GL (Fin 2) ℚ) (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) (ofRat γ * x) =
      DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) x :=
  DoubleCoset.mk_mem_mul (H := ofRat.range) ⟨ofRat γ, γ, rfl⟩ x

/-! ### The involution on the quotient by `ℝ^×SO(2)` -/

/-- **The involution of the level space is right translation by** `diag(-1, 1) ∈ O(2)` **at the real
place**, under the homeomorphism `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U ≃ X_U`. -/
theorem adelicQuotientHomeomorph_mk_mul_ofReal_J (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    adelicQuotientHomeomorph U
        (DoubleCoset.mk ofRat.range (adelicLevel U) (x * ofReal UpperHalfPlane.J)) =
      levelConj U (adelicQuotientHomeomorph U (DoubleCoset.mk ofRat.range (adelicLevel U) x)) := by
  -- Both sides are unchanged on multiplying `x` on the left by a rational matrix.
  obtain ⟨γ, hγ⟩ := exists_rat_det_mul_det_pos (glEquiv x).1
  rw [← adelicQuotient_mk_ofRat_mul γ x, ← adelicQuotient_mk_ofRat_mul γ (x * _), ← mul_assoc]
  have hy : 0 < (glEquiv (ofRat γ * x)).1.det.val := by
    simpa only [map_mul, glEquiv_ofRat, Prod.fst_mul, Units.val_mul,
      GeneralLinearGroup.val_det_map, eq_ratCast] using hγ
  generalize ofRat γ * x = y at hy
  have hJ : UpperHalfPlane.J • UpperHalfPlane.I = UpperHalfPlane.I := by
    ext
    simp [UpperHalfPlane.coe_J_smul]
  rw [adelicQuotientHomeomorph_mk hy, levelConj_mk,
    adelicQuotientHomeomorph_mk_of_rat ratJ (by
      simpa [map_ratJ, UpperHalfPlane.det_J] using hy)]
  simp [map_ratJ, mul_smul, hJ]

/-! ### The homeomorphism with the quotient of the level space -/

variable (U) in
/-- The map `GL₂(𝔸) → X_U / ∼` sending `x` to the class of `(x_∞ i, x_f)`. -/
private def toLevelConjQuotient (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : LevelConjQuotient U :=
  Quotient.mk _ (Quotient.mk (levelSetoid U) ((glEquiv x).1 • UpperHalfPlane.I, (glEquiv x).2))

/-- `toLevelConjQuotient` is the projection of the class of `x` in `GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U`. -/
private theorem toLevelConjQuotient_eq (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    toLevelConjQuotient U x = Quotient.mk _
      (adelicQuotientHomeomorph U (DoubleCoset.mk ofRat.range (adelicLevel U) x)) := by
  obtain ⟨γ, hγ⟩ := exists_rat_det_mul_det_pos (glEquiv x).1
  rw [adelicQuotientHomeomorph_mk_of_rat γ (by simpa only [map_mul, Units.val_mul,
    GeneralLinearGroup.val_det_map, eq_ratCast] using hγ)]
  exact levelConjQuotient_mk_eq_mk_iff.2 ⟨γ, 1, one_mem U, mul_smul _ _ _, (mul_one _).symm⟩

private theorem isOpenQuotientMap_toLevelConjQuotient :
    IsOpenQuotientMap (toLevelConjQuotient U) := by
  rw [funext toLevelConjQuotient_eq]
  exact isOpenQuotientMap_mk_levelConjQuotient.comp <|
    (adelicQuotientHomeomorph U).isOpenQuotientMap.comp (DoubleCoset.isOpenQuotientMap_mk _ _)

private theorem toLevelConjQuotient_eq_iff {x y : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    toLevelConjQuotient U x = toLevelConjQuotient U y ↔
      DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) x =
        DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) y := by
  rw [orthogonalAdelicQuotient_mk_eq_mk_iff]
  exact levelConjQuotient_mk_eq_mk_iff

variable (U) in
/-- **The adelic double quotient by `ℝ^×O(2)` is the quotient of the level space by the
involution.** For every subgroup `U` of `GL₂(𝔸_f)`, the homeomorphism from
`GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U` to the quotient of `X_U` by
`[(z, a)] ↦ [(-conj z, diag(-1, 1) a)]`, sending the class of `(g_∞, g_f)` to that
of `(g_∞ i, g_f)`. -/
def orthogonalAdelicQuotientHomeomorph : OrthogonalAdelicQuotient U ≃ₜ LevelConjQuotient U :=
  (Homeomorph.Quotient.congrRight fun _ _ ↦
      DoubleCoset.eq''.symm.trans toLevelConjQuotient_eq_iff.symm).trans
    (IsQuotientMap.homeomorph
      (f := ⟨toLevelConjQuotient U, isOpenQuotientMap_toLevelConjQuotient.continuous⟩)
      isOpenQuotientMap_toLevelConjQuotient.isQuotientMap)

/-- `orthogonalAdelicQuotientHomeomorph` sends the class of `x` to that of `(x_∞ i, x_f)`, whatever
the sign of `det x_∞`. -/
@[simp]
theorem orthogonalAdelicQuotientHomeomorph_mk (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    orthogonalAdelicQuotientHomeomorph U
        (DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) x) =
      Quotient.mk _ (Quotient.mk (levelSetoid U)
        ((glEquiv x).1 • UpperHalfPlane.I, (glEquiv x).2)) :=
  (rfl)

/-- The inverse of `orthogonalAdelicQuotientHomeomorph` sends the class of `(g i, a)` to that of
`(g, a)`, for every `g ∈ GL₂(ℝ)`. -/
theorem orthogonalAdelicQuotientHomeomorph_symm_mk_smul_I (g : GL (Fin 2) ℝ)
    (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (orthogonalAdelicQuotientHomeomorph U).symm
        (Quotient.mk _ (Quotient.mk (levelSetoid U) (g • UpperHalfPlane.I, a))) =
      DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) (glEquiv.symm (g, a)) := by
  rw [Homeomorph.symm_apply_eq, orthogonalAdelicQuotientHomeomorph_mk, MulEquiv.apply_symm_apply]

/-- The inverse of `orthogonalAdelicQuotientHomeomorph` sends the class of `(x + i y, a)` to that of
`(!![y, x; 0, 1], a)`. -/
@[simp]
theorem orthogonalAdelicQuotientHomeomorph_symm_mk (z : ℍ)
    (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (orthogonalAdelicQuotientHomeomorph U).symm
        (Quotient.mk _ (Quotient.mk (levelSetoid U) (z, a))) =
      DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U)
        (glEquiv.symm (UpperLowerHalfPlane.sectionGL (UpperLowerHalfPlane.ofUpperHalfPlane z),
          a)) := by
  rw [← orthogonalAdelicQuotientHomeomorph_symm_mk_smul_I,
    UpperLowerHalfPlane.sectionGL_ofUpperHalfPlane_smul_I]

/-- **The homeomorphisms for `SO(2)` and `O(2)` are compatible**: the projection
`GL₂(ℚ)\GL₂(𝔸)/ℝ^×SO(2)U → GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U` corresponds to the projection from `X_U` to its
quotient by the involution. -/
theorem orthogonalAdelicQuotientHomeomorph_quotientMapOfLERight (q : AdelicQuotient U) :
    orthogonalAdelicQuotientHomeomorph U
        (DoubleCoset.quotientMapOfLERight ofRat.range (adelicLevel_le_orthogonalAdelicLevel U) q) =
      Quotient.mk _ (adelicQuotientHomeomorph U q) := by
  obtain ⟨x, hx, rfl⟩ := exists_det_pos_mk_eq q
  rw [DoubleCoset.quotientMapOfLERight_apply_mk, orthogonalAdelicQuotientHomeomorph_mk,
    adelicQuotientHomeomorph_mk hx]

/-- **The fibres of the projection from the quotient by `ℝ^×SO(2)` to that by `ℝ^×O(2)`**: two
classes have the same image exactly when they are equal or differ by right translation by
`diag(-1, 1)` at the real place. -/
theorem orthogonalAdelicQuotient_mk_eq_mk_iff_eq_or_eq {x y : GL (Fin 2) (AdeleRing ℤ ℚ)} :
    DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) x =
        DoubleCoset.mk ofRat.range (orthogonalAdelicLevel U) y ↔
      DoubleCoset.mk ofRat.range (adelicLevel U) y = DoubleCoset.mk ofRat.range (adelicLevel U) x ∨
        DoubleCoset.mk ofRat.range (adelicLevel U) y =
          DoubleCoset.mk ofRat.range (adelicLevel U) (x * ofReal UpperHalfPlane.J) := by
  rw [← (adelicQuotientHomeomorph U).injective.eq_iff,
    ← (adelicQuotientHomeomorph U).injective.eq_iff, adelicQuotientHomeomorph_mk_mul_ofReal_J,
    ← levelConjQuotient_mk_eq_mk_iff_eq_or_eq, ← toLevelConjQuotient_eq, ← toLevelConjQuotient_eq,
    toLevelConjQuotient_eq_iff]

/-- For compact open `U`, the space `GL₂(ℚ)\GL₂(𝔸)/ℝ^×O(2)U` is Hausdorff. -/
theorem t2Space_orthogonalAdelicQuotient
    (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    T2Space (OrthogonalAdelicQuotient U) :=
  have := t2Space_levelConjQuotient hU hU'
  (orthogonalAdelicQuotientHomeomorph U).symm.t2Space

end AdelicExamples.GL2

end TauCeti
