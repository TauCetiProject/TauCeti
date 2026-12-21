/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Algebra.Ring.Units
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import Mathlib.Data.Fin.VecNotation

/-!
# Classes of homomorphisms from `ℤ/2` to `GL₂`

A homomorphism from `ℤ/2` to a group `H` is the same as an element `h` with `h² = 1`
(`TauCeti.zmodMonoidHomEquiv`), and two homomorphisms from `ℤ/Nℤ` are conjugate exactly when their
values at the generator are conjugate (`MonoidHom.conjugacyClass_eq_iff_isConj_mzmod`).

Over a field `F` in which `2 ≠ 0`, an involution of `GL₂(F)` of determinant `1` is `1` or `-1`
(`Matrix.det_eq_one_iff_of_mul_self_eq_one_fin_two`). One of determinant `-1` has trace `0`
(`Matrix.trace_eq_zero_of_mul_self_eq_one_of_det_eq_neg_one_fin_two`), so it has the distinct
eigenvalues `1` and `-1` and is conjugate to `diag(1, -1)`
(`TauCeti.isConj_diagGL_of_trace_of_det`).
The scalars `1` and `-1` and the non-scalar `diag(1, -1)` are pairwise non-conjugate
(`TauCeti.isConj_scalar_iff` and `TauCeti.not_isConj_scalar_diagGL`), so the classes of
homomorphisms `ℤ/2 → GL₂(F)` are the three classes of `1`, `-1` and `diag(1, -1)`
(`TauCeti.natCard_conjugacyClass_mzmod_two_GL_fin_two`).

## Main results

* `TauCeti.diagGL_one_neg_one_sq`: `diag(1, -1)` is an involution.
* `TauCeti.eq_one_or_eq_neg_one_or_isConj_diagGL_of_sq_eq_one`: when `2 ≠ 0`, an involution of
  `GL₂(F)` is `1`, `-1` or conjugate to `diag(1, -1)`.
* `TauCeti.natCard_conjugacyClass_mzmod_two_GL_fin_two`: there are three classes of homomorphisms
  from `ℤ/2` to `GL₂(F)` when `2 ≠ 0` in `F`.
-/

public section

open Matrix

namespace TauCeti

/-- `diag(1, -1)` is an involution of `GL₂(R)`. -/
theorem diagGL_one_neg_one_sq {R : Type*} [Ring R] : GeneralLinearGroup.diagonal ![(1 : Rˣ),
    -1] ^ 2 = 1 := by
  rw [← map_pow, ← map_one GeneralLinearGroup.diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

variable {F : Type*} [Field F] (hF : (2 : F) ≠ 0)
include hF

/-- When `2 ≠ 0`, every involution of `GL₂(F)` is `1`, `-1` or conjugate to `diag(1, -1)`. -/
theorem eq_one_or_eq_neg_one_or_isConj_diagGL_of_sq_eq_one {g : GL (Fin 2) F} (hg : g ^ 2 = 1) :
    g = 1 ∨ g = -1 ∨ IsConj g (GeneralLinearGroup.diagonal ![1, -1]) := by
  have hM : (g : Matrix (Fin 2) (Fin 2) F) * g = 1 := by
    rw [← Units.val_mul, ← sq, hg, Units.val_one]
  rcases det_eq_one_or_neg_one_of_mul_self_eq_one hM with hdet | hdet
  · refine ((det_eq_one_iff_of_mul_self_eq_one_fin_two hM hF).mp hdet).imp
      (fun h ↦ Units.ext ?_) (fun h ↦ .inl (Units.ext ?_))
    · rw [h, Units.val_one]
    · rw [h, Units.val_neg, Units.val_one]
  · refine .inr (.inr (isConj_diagGL_of_trace_of_det (Units.ne_neg_self_of_two_ne_zero hF 1)
      ?_ ?_))
    · rw [trace_eq_zero_of_mul_self_eq_one_of_det_eq_neg_one_fin_two hM hdet]
      simp
    · rw [hdet]
      simp

/-- **Three classes of homomorphisms `ℤ/2 → GL₂(F)`** when `2 ≠ 0` in `F`: those of the
homomorphisms sending the generator to `1`, to `-1` and to `diag(1, -1)`. -/
theorem natCard_conjugacyClass_mzmod_two_GL_fin_two :
    Nat.card (MonoidHom.ConjugacyClass (Multiplicative (ZMod 2)) (GL (Fin 2) F)) = 3 := by
  have h1 := Units.ne_neg_self_of_two_ne_zero hF 1
  let v : Fin 3 → GL (Fin 2) F := ![1, -1, GeneralLinearGroup.diagonal ![1, -1]]
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = -1 := by simp [v]
  have hv2 : v 2 = GeneralLinearGroup.diagonal ![1, -1] := by simp [v]
  have hv : ∀ i, v i ^ 2 = 1 := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hv0, hv1, hv2,
      one_pow, neg_one_sq, diagGL_one_neg_one_sq]
  let f : Fin 3 → MonoidHom.ConjugacyClass (Multiplicative (ZMod 2)) (GL (Fin 2) F) :=
    fun i ↦ ((zmodMonoidHomEquiv 2 _).symm ⟨v i, hv i⟩).conjugacyClass
  have hf (i : Fin 3) (ρ : Multiplicative (ZMod 2) →* GL (Fin 2) F) :
      f i = ρ.conjugacyClass ↔ IsConj (v i) (ρ (.ofAdd 1)) := by
    simp only [f]
    rw [MonoidHom.conjugacyClass_eq_iff_isConj_mzmod, zmodMonoidHomEquiv_symm_apply_ofAdd_one]
  have hinj : Function.Injective f := by
    intro i j hij
    have key := (hf i ((zmodMonoidHomEquiv 2 _).symm ⟨v j, hv j⟩)).mp hij
    rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one] at key
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hv0, hv1, hv2] at key ⊢
    all_goals first
      | exact absurd key (by simpa using (isConj_scalar_iff (n := Fin 2) 1 (-1)).not.mpr h1)
      | exact absurd key.symm (by simpa using (isConj_scalar_iff (n := Fin 2) 1 (-1)).not.mpr h1)
      | exact absurd key (by simpa using not_isConj_scalar_diagGL 1 h1)
      | exact absurd key.symm (by simpa using not_isConj_scalar_diagGL 1 h1)
      | exact absurd key (by simpa using not_isConj_scalar_diagGL (-1) h1)
      | exact absurd key.symm (by simpa using not_isConj_scalar_diagGL (-1) h1)
  have hsurj : Function.Surjective f := by
    intro c
    refine c.induction_on fun ρ ↦ ?_
    have hρ : ρ (.ofAdd 1) ^ 2 = 1 := by
      rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one]
    rcases eq_one_or_eq_neg_one_or_isConj_diagGL_of_sq_eq_one hF hρ with h | h | h
    · exact ⟨0, (hf 0 ρ).mpr (by rw [hv0, h])⟩
    · exact ⟨1, (hf 1 ρ).mpr (by rw [hv1, h])⟩
    · exact ⟨2, (hf 2 ρ).mpr (by rw [hv2]; exact h.symm)⟩
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

end TauCeti
