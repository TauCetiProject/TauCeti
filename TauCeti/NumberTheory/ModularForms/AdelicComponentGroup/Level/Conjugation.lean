/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Map
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
public import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The involution of the level space induced by `z ↦ -conj z`

For a subgroup `U` of `GL₂(𝔸_f)`, the level space `X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)` is a quotient by
the rational matrices of positive determinant. A rational matrix `γ` of negative determinant acts on
`ℍ` by an antiholomorphic map, and `[(z, a)] ↦ [(γ z, γ a)]` is an involution of `X_U` that does not
depend on `γ`. For `γ = diag(-1, 1)` it is `[(z, a)] ↦ [(-conj z, diag(-1, 1) a)]`.

The matrix acts on the finite component as well. On `ℍ × GL₂(𝔸_f)`, before dividing by `U`, the rule
`(z, a) ↦ (-conj z, a)` does not carry the orbits of `GL₂(ℚ)^+` to orbits, since `diag(-1, 1)` does
not commute with `GL₂(ℚ)^+` modulo scalars. So this rule does not descend to `X_U` in general.

## Main definitions

* `TauCeti.AdelicExamples.GL2.levelConj U`: the involution of `X_U`, as a homeomorphism.
* `TauCeti.AdelicExamples.GL2.LevelConjQuotient U`: the quotient of `X_U` by this involution.

## Main results

* `TauCeti.AdelicExamples.GL2.levelConj_mk_of_det_neg`: the involution computed with any rational
  matrix of negative determinant.
* `TauCeti.AdelicExamples.GL2.levelMap_levelConj` and
  `TauCeti.AdelicExamples.GL2.translate_levelConj`: the involution commutes with change of level and
  with right translation.
* `TauCeti.AdelicExamples.GL2.levelConjQuotient_mk_eq_mk_iff`: two pairs have the same class in the
  quotient by the involution exactly when they are related by `GL₂(ℚ) × U`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
-/

public noncomputable section

open IsDedekindDomain Matrix MulAction Topology
open TauCeti.UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicExamples.GL2

variable (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))

/-! ### The involution -/

variable {U} in
/-- The map `(z, a) ↦ (-conj z, diag(-1, 1) a)` preserves the relation defining the level space. -/
private theorem levelSetoid_ratJ {x y : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hxy : levelSetoid U x y) :
    levelSetoid U
      (GeneralLinearGroup.map (algebraMap ℚ ℝ) ratJ • x.1,
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * x.2)
      (GeneralLinearGroup.map (algebraMap ℚ ℝ) ratJ • y.1,
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * y.2) := by
  obtain ⟨q, hq, u, hu, h₁, h₂⟩ := (levelSetoid_def U).1 hxy
  refine (levelSetoid_def U).2 ⟨ratJ * q * ratJ, mul_ratJ_mem_glpos_iff.2 ?_, u, hu, ?_, ?_⟩
  · rw [map_mul, Units.val_mul, GeneralLinearGroup.val_det_apply ratJ, det_ratJ, neg_one_mul,
      neg_lt_zero]
    exact (mem_glpos _).1 hq
  · rw [h₁, smul_smul, smul_smul, ← map_mul, ← map_mul, mul_ratJ_mul_ratJ]
  · rw [h₂, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_ratJ_mul_ratJ]

variable {U} in
/-- The map `(z, a) ↦ (-conj z, diag(-1, 1) a)` preserves and reflects the relation defining the
level space, since it is an involution. -/
private theorem levelSetoid_ratJ_iff {x y : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    levelSetoid U
        (GeneralLinearGroup.map (algebraMap ℚ ℝ) ratJ • x.1,
          GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * x.2)
        (GeneralLinearGroup.map (algebraMap ℚ ℝ) ratJ • y.1,
          GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * y.2) ↔
      levelSetoid U x y := by
  refine ⟨fun h ↦ ?_, levelSetoid_ratJ⟩
  have h' := levelSetoid_ratJ h
  simp only [smul_smul, ← mul_assoc, ← map_mul, ratJ_mul_ratJ, map_one, one_smul, one_mul] at h'
  exact h'

/-- **The involution of the level space** `X_U` sending the class of `(z, a)` to the class of
`(-conj z, diag(-1, 1) a)`. -/
def levelConj : LevelSpace U ≃ₜ LevelSpace U :=
  Homeomorph.Quotient.congr
    ((Homeomorph.smul (GeneralLinearGroup.map (algebraMap ℚ ℝ) ratJ)).prodCongr
      (Homeomorph.mulLeft (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ)))
    fun x y ↦ by
      simp only [Homeomorph.coe_prodCongr, Prod.map, Homeomorph.smul_apply, Homeomorph.coe_mulLeft]
      exact levelSetoid_ratJ_iff.symm

/-- The involution `levelConj` sends the class of `(z, a)` to that of `(J z, diag(-1, 1) a)`, where
`J z = -conj z`; see `UpperHalfPlane.coe_J_smul`. -/
@[simp]
theorem levelConj_mk (z : ℍ) (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    levelConj U (Quotient.mk _ (z, a)) = Quotient.mk _ (UpperHalfPlane.J • z,
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) ratJ * a) := by
  rw [← map_ratJ]
  exact (rfl)

/-- **The involution does not depend on the choice of a matrix of negative determinant**: for every
`γ ∈ GL₂(ℚ)` with `det γ < 0`, `levelConj` sends the class of `(z, a)` to that of `(γ z, γ a)`. -/
theorem levelConj_mk_of_det_neg {γ : GL (Fin 2) ℚ} (hγ : γ.det.val < 0) (z : ℍ)
    (a : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    levelConj U (Quotient.mk _ (z, a)) =
      Quotient.mk _ (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ • z,
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * a) := by
  rw [levelConj_mk, ← map_ratJ]
  refine Quotient.sound ((levelSetoid_def U).2
    ⟨γ * ratJ, mul_ratJ_mem_glpos_iff.2 hγ, 1, one_mem _, ?_, ?_⟩)
  · rw [smul_smul, ← map_mul, mul_ratJ_mul_ratJ]
  · rw [mul_one, ← mul_assoc, ← map_mul, mul_ratJ_mul_ratJ]

/-- `levelConj` is an involution. -/
@[simp]
theorem levelConj_levelConj (x : LevelSpace U) : levelConj U (levelConj U x) = x := by
  induction x using Quotient.inductionOn with | _ x
  rw [levelConj_mk, levelConj_mk, smul_smul, ← mul_assoc, ← map_mul, ratJ_mul_ratJ, ← sq,
    UpperHalfPlane.J_sq, one_smul, map_one, one_mul]

/-- `levelConj` is its own inverse. -/
@[simp]
theorem levelConj_symm : (levelConj U).symm = levelConj U :=
  Homeomorph.ext fun x ↦ (levelConj U).symm_apply_eq.2 (levelConj_levelConj U x).symm

/-- The square of `levelConj` is the identity. -/
theorem levelConj_sq : levelConj U ^ 2 = 1 :=
  Homeomorph.ext fun x ↦ by
    rw [sq, Homeomorph.mul_apply, levelConj_levelConj, Homeomorph.one_apply]

variable {U}

/-- **The involution commutes with change of level.** -/
theorem levelMap_levelConj {U' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (h : U' ≤ U)
    (x : LevelSpace U') : levelMap h (levelConj U' x) = levelConj U (levelMap h x) := by
  induction x using Quotient.inductionOn with | _ x
  rw [levelConj_mk, levelMap_mk, levelMap_mk, levelConj_mk]

/-- **The involution commutes with right translation** by `GL₂(𝔸_f)`. -/
theorem translate_levelConj (h : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (x : LevelSpace U) :
    translate U h (levelConj U x) = levelConj _ (translate U h x) := by
  induction x using Quotient.inductionOn with | _ x
  rw [levelConj_mk, translate_mk, translate_mk, levelConj_mk, mul_assoc]

/-! ### The quotient by the involution -/

variable (U) in
/-- **The quotient of the level space** `X_U` **by the involution** `levelConj`, with the quotient
topology. -/
abbrev LevelConjQuotient : Type :=
  orbitRel.Quotient (Subgroup.zpowers (levelConj U)) (LevelSpace U)

/-- Two points of the level space have the same class in the quotient by the involution exactly when
they are equal or exchanged by it. -/
theorem levelConjQuotient_mk_eq_mk_iff_eq_or_eq {x y : LevelSpace U} :
    (Quotient.mk _ x : LevelConjQuotient U) = Quotient.mk _ y ↔ y = x ∨ y = levelConj U x := by
  rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rcases (Subgroup.mem_zpowers_iff_of_sq_eq_one (levelConj_sq U)).1 hg with rfl | rfl
    · exact .inl (by rw [Subgroup.mk_smul, one_smul])
    · exact .inr (by rw [Subgroup.mk_smul, Homeomorph.smul_def])
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨⟨_, Subgroup.mem_zpowers _⟩, by rw [Subgroup.mk_smul, Homeomorph.smul_def]⟩

/-- A point of the level space and its image under the involution have the same class in the
quotient. -/
@[simp]
theorem levelConjQuotient_mk_levelConj (x : LevelSpace U) :
    (Quotient.mk _ (levelConj U x) : LevelConjQuotient U) = Quotient.mk _ x :=
  levelConjQuotient_mk_eq_mk_iff_eq_or_eq.2 (.inr (levelConj_levelConj U x).symm)

/-- **The quotient by the involution as a quotient by** `GL₂(ℚ) × U`: the classes of `(z, a)` and
`(w, b)` agree exactly when some `γ ∈ GL₂(ℚ)`, of either sign of the determinant, and `u ∈ U`
satisfy `w = γ z` and `b = γ a u`. -/
theorem levelConjQuotient_mk_eq_mk_iff {x y : ℍ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} :
    (Quotient.mk _ (Quotient.mk (levelSetoid U) x) : LevelConjQuotient U) =
        Quotient.mk _ (Quotient.mk (levelSetoid U) y) ↔
      ∃ γ : GL (Fin 2) ℚ, ∃ u ∈ U,
        y.1 = GeneralLinearGroup.map (algebraMap ℚ ℝ) γ • x.1 ∧
          y.2 = GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * x.2 * u := by
  rw [levelConjQuotient_mk_eq_mk_iff_eq_or_eq]
  constructor
  · rintro (h | h)
    · obtain ⟨γ, -, u, hu, h₁, h₂⟩ := (levelSetoid_def U).1 (Quotient.exact h.symm)
      exact ⟨γ, u, hu, h₁, h₂⟩
    · rw [levelConj_mk, ← map_ratJ] at h
      obtain ⟨γ, -, u, hu, h₁, h₂⟩ := (levelSetoid_def U).1 (Quotient.exact h.symm)
      exact ⟨γ * ratJ, u, hu, by rw [h₁, smul_smul, map_mul],
        by rw [h₂, map_mul, mul_assoc _ _ x.2]⟩
  · rintro ⟨γ, u, hu, h₁, h₂⟩
    rcases γ.det.ne_zero.lt_or_gt with hγ | hγ
    · refine .inr ?_
      rw [levelConj_mk_of_det_neg U hγ, ← mk_mul_right_of_mem U _ (_ * x.2) hu, ← h₁, ← h₂]
    · exact .inl (Quotient.sound
        ((levelSetoid_def U).2 ⟨γ, (mem_glpos _).2 hγ, u, hu, h₁, h₂⟩)).symm

/-- The projection from the level space to its quotient by the involution is an open quotient
map. -/
theorem isOpenQuotientMap_mk_levelConjQuotient :
    IsOpenQuotientMap (Quotient.mk _ : LevelSpace U → LevelConjQuotient U) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- For compact open `U`, the quotient of the level space by the involution is Hausdorff. -/
theorem t2Space_levelConjQuotient (hU : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    T2Space (LevelConjQuotient U) := by
  have := t2Space_levelSpace hU hU'
  have : LocallyCompactSpace (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
    hU'.locallyCompactSpace_of_mem_nhds_of_group (hU.mem_nhds (one_mem U))
  have : LocallyCompactSpace (LevelSpace U) :=
    (isOpenQuotientMap_mk_levelSetoid U).locallyCompactSpace
  have : Finite (Subgroup.zpowers (levelConj U)) :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, levelConj_sq U⟩).finite_zpowers
  infer_instance

end AdelicExamples.GL2

end TauCeti
