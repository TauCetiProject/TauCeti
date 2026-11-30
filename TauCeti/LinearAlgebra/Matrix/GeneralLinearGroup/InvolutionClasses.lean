/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Classes of homomorphisms from `ℤ/2` to `GL₂`

A homomorphism from `ℤ/2` to a group `H` is the same as an element `h` with `h² = 1`
(`TauCeti.zmodLift`), and two homomorphisms from `ℤ/Nℤ` are conjugate exactly when their values at
the generator are conjugate (`TauCeti.conjugacyClass_eq_iff_isConj_zmod`).

Over a field `F` in which `2 ≠ 0`, an involution of `GL₂(F)` is either scalar, and then `1` or
`-1`, or non-scalar, and then it has trace `0` and determinant `-1`
(`TauCeti.trace_eq_zero_and_det_eq_neg_one_of_sq_eq_one`), as does `diag(1, -1)`. By the
classification of the conjugacy classes of `GL₂(F)`, the classes of homomorphisms `ℤ/2 → GL₂(F)`
are the three classes of `1`, `-1` and `diag(1, -1)`
(`TauCeti.natCard_conjugacyClass_zmodTwo_GL_fin_two`).

## Main results

* `TauCeti.conjugacyClass_eq_iff_isConj_zmod`: classes of homomorphisms from `ℤ/Nℤ` are classes
  of their values at the generator.
* `TauCeti.eq_one_or_eq_neg_one_or_isConj_diagOneNegOne`: when `2 ≠ 0`, an involution of `GL₂(F)`
  is `1`, `-1` or conjugate to `diag(1, -1)`.
* `TauCeti.natCard_conjugacyClass_zmodTwo_GL_fin_two`: there are three classes of homomorphisms
  from `ℤ/2` to `GL₂(F)` when `2 ≠ 0` in `F`.
-/

public section

open Matrix

namespace TauCeti

section Group

variable {H : Type*} [Group H]

/-- Two homomorphisms from `ℤ/Nℤ` are conjugate exactly when their values at the generator are. -/
theorem conjugacyClass_eq_iff_isConj_zmod {N : ℕ} {ρ σ : Multiplicative (ZMod N) →* H} :
    ρ.conjugacyClass = σ.conjugacyClass ↔ IsConj (ρ (.ofAdd 1)) (σ (.ofAdd 1)) := by
  rw [MonoidHom.conjugacyClass_eq_iff, isConj_comm, isConj_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; simp⟩, fun ⟨k, hk⟩ ↦ ⟨k, MonoidHom.ext_mzmod ?_⟩⟩
  simp [hk]

end Group

section GeneralLinear

variable {F : Type*} [Field F]

/-- A non-scalar involution of `GL₂(F)` has trace `0` and determinant `-1`. -/
theorem trace_eq_zero_and_det_eq_neg_one_of_sq_eq_one {g : GL (Fin 2) F} (hg : g ^ 2 = 1)
    (hs : (g : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2))) :
    (g : Matrix (Fin 2) (Fin 2) F).trace = 0 ∧ (g : Matrix (Fin 2) (Fin 2) F).det = -1 := by
  have hM : (g : Matrix (Fin 2) (Fin 2) F) * g = 1 := by
    rw [← sq, ← Units.val_pow_eq_pow_val, hg, Units.val_one]
  generalize (g : Matrix (Fin 2) (Fin 2) F) = M at hM hs ⊢
  have h00 := congrFun (congrFun hM 0) 0
  have h01 := congrFun (congrFun hM 0) 1
  have h10 := congrFun (congrFun hM 1) 0
  have h11 := congrFun (congrFun hM 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, one_apply_eq, one_apply_ne zero_ne_one,
    one_apply_ne one_ne_zero] at h00 h01 h10 h11
  have htr : M 0 0 + M 1 1 = 0 := by
    by_cases hb : M 0 1 = 0
    · by_cases hc : M 1 0 = 0
      · have hae : M 0 0 ≠ M 1 1 := fun hae ↦ hs ⟨M 0 0, by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hb, hc, hae]⟩
        have : (M 0 0 - M 1 1) * (M 0 0 + M 1 1) = 0 := by
          linear_combination h00 - h11
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hae)
      · have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination h10
        exact (mul_eq_zero.mp this).resolve_left hc
    · have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination h01
      exact (mul_eq_zero.mp this).resolve_left hb
  refine ⟨by rw [trace_fin_two]; exact htr, ?_⟩
  rw [det_fin_two]
  have he : M 1 1 = -M 0 0 := by linear_combination htr
  rw [he]
  linear_combination -h00

/-- The involution `diag(1, -1)` of `GL₂(F)`. -/
noncomputable abbrev diagOneNegOne (F : Type*) [Field F] : GL (Fin 2) F := diagGL ![1, -1]

/-- `diag(1, -1)` is an involution. -/
theorem diagOneNegOne_sq : diagOneNegOne F ^ 2 = 1 := by
  rw [← map_pow]
  convert map_one diagGL
  ext i
  fin_cases i <;> simp

/-- The identity of `GL₂(F)` is scalar. -/
theorem one_mem_range_scalar :
    ((1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2)) :=
  ⟨1, by rw [map_one, Units.val_one]⟩

/-- The element `-1` of `GL₂(F)` is scalar. -/
theorem neg_one_mem_range_scalar :
    ((-1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2)) :=
  ⟨-1, by rw [map_neg, map_one, Units.val_neg, Units.val_one]⟩

/-- An involution of `GL₂(F)` is `1`, `-1` or non-scalar with trace `0` and determinant `-1`; in
the scalar case `a² = 1` forces `a = ±1`. -/
theorem eq_one_or_eq_neg_one_or_notMem_range_scalar_of_sq_eq_one {g : GL (Fin 2) F}
    (hg : g ^ 2 = 1) :
    g = 1 ∨ g = -1 ∨ (g : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
  by_cases hs : (g : Matrix (Fin 2) (Fin 2) F) ∈ Set.range (Matrix.scalar (Fin 2))
  · obtain ⟨a, ha⟩ := hs
    have haa : a * a = 1 := by
      have := congrFun (congrFun (show (g : Matrix (Fin 2) (Fin 2) F) * g = 1 by
        rw [← sq, ← Units.val_pow_eq_pow_val, hg, Units.val_one]) 0) 0
      rw [← ha] at this
      simpa using this
    rcases mul_self_eq_one_iff.mp haa with rfl | rfl
    · exact Or.inl (Units.ext (by rw [← ha, map_one, Units.val_one]))
    · exact Or.inr (Or.inl
        (Units.ext (by rw [← ha, map_neg, map_one, Units.val_neg, Units.val_one])))
  · exact Or.inr (Or.inr hs)

variable (hF : (2 : F) ≠ 0)
include hF

/-- When `2 ≠ 0`, the involution `diag(1, -1)` is not scalar. -/
theorem diagOneNegOne_notMem_range_scalar :
    (diagOneNegOne F : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨a, ha⟩
  have h0 := congrFun (congrFun ha 0) 0
  have h1 := congrFun (congrFun ha 1) 1
  simp at h0 h1
  apply hF
  linear_combination h1 - h0

/-- When `2 ≠ 0`, the elements `1` and `-1` of `GL₂(F)` are not conjugate. -/
theorem not_isConj_one_neg_one : ¬IsConj (1 : GL (Fin 2) F) (-1) := fun h ↦ hF (by
  have := congrArg (fun g : GL (Fin 2) F ↦ (g : Matrix (Fin 2) (Fin 2) F) 0 0)
    (eq_of_mem_range_scalar_of_isConj one_mem_range_scalar h)
  simp only [Units.val_one, Units.val_neg, Matrix.neg_apply, one_apply_eq] at this
  linear_combination this)

/-- When `2 ≠ 0`, every involution of `GL₂(F)` is `1`, `-1` or conjugate to `diag(1, -1)`. -/
theorem eq_one_or_eq_neg_one_or_isConj_diagOneNegOne {g : GL (Fin 2) F} (hg : g ^ 2 = 1) :
    g = 1 ∨ g = -1 ∨ IsConj g (diagOneNegOne F) := by
  refine (eq_one_or_eq_neg_one_or_notMem_range_scalar_of_sq_eq_one hg).imp_right
    (Or.imp_right fun hs ↦ ?_)
  have hdns := diagOneNegOne_notMem_range_scalar hF
  obtain ⟨hgt, hgd⟩ := trace_eq_zero_and_det_eq_neg_one_of_sq_eq_one hg hs
  obtain ⟨hdt, hdd⟩ := trace_eq_zero_and_det_eq_neg_one_of_sq_eq_one diagOneNegOne_sq hdns
  exact (isConj_iff_of_notMem_range_scalar hs hdns).mpr ⟨hgt.trans hdt.symm, hgd.trans hdd.symm⟩

/-- **Three classes of homomorphisms `ℤ/2 → GL₂(F)`** when `2 ≠ 0` in `F`: those of the
homomorphisms sending the generator to `1`, to `-1` and to `diag(1, -1)`. -/
theorem natCard_conjugacyClass_zmodTwo_GL_fin_two :
    Nat.card (MonoidHom.ConjugacyClass (Multiplicative (ZMod 2)) (GL (Fin 2) F)) = 3 := by
  let v : Fin 3 → GL (Fin 2) F := ![1, -1, diagOneNegOne F]
  have hv : ∀ i, v i ^ 2 = 1 := fun i ↦ match i with
    | 0 => one_pow 2
    | 1 => neg_one_sq
    | 2 => diagOneNegOne_sq
  let f : Fin 3 → MonoidHom.ConjugacyClass (Multiplicative (ZMod 2)) (GL (Fin 2) F) :=
    fun i ↦ (zmodLift (v i) (hv i) (by simp)).conjugacyClass
  have hf (i : Fin 3) (ρ : Multiplicative (ZMod 2) →* GL (Fin 2) F) :
      f i = ρ.conjugacyClass ↔ IsConj (v i) (ρ (.ofAdd 1)) := by
    rw [conjugacyClass_eq_iff_isConj_zmod, zmodLift_ofAdd_one]
  have hdns := diagOneNegOne_notMem_range_scalar hF
  have h1m1 := not_isConj_one_neg_one hF
  have h1d := not_isConj_of_mem_range_scalar one_mem_range_scalar hdns
  have hm1d := not_isConj_of_mem_range_scalar neg_one_mem_range_scalar hdns
  have hinj : Function.Injective f := by
    intro i j hij
    have key : IsConj (v i) (v j) := by
      simpa using (hf i (zmodLift (v j) (hv j) (by simp))).mp hij
    match i, j, key with
    | 0, 0, _ => rfl
    | 1, 1, _ => rfl
    | 2, 2, _ => rfl
    | 0, 1, h => exact absurd h h1m1
    | 1, 0, h => exact absurd h.symm h1m1
    | 0, 2, h => exact absurd h h1d
    | 2, 0, h => exact absurd h.symm h1d
    | 1, 2, h => exact absurd h hm1d
    | 2, 1, h => exact absurd h.symm hm1d
  have hsurj : Function.Surjective f := by
    intro c
    refine c.induction_on fun ρ ↦ ?_
    have hρ : ρ (.ofAdd 1) ^ 2 = 1 := by
      simpa using (zmodMonoidHomEquiv 2 _ ρ).property
    rcases eq_one_or_eq_neg_one_or_isConj_diagOneNegOne hF hρ with h | h | h
    · exact ⟨0, (hf 0 ρ).mpr (h ▸ IsConj.refl _)⟩
    · exact ⟨1, (hf 1 ρ).mpr (h ▸ IsConj.refl _)⟩
    · exact ⟨2, (hf 2 ρ).mpr h.symm⟩
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

end GeneralLinear

end TauCeti
