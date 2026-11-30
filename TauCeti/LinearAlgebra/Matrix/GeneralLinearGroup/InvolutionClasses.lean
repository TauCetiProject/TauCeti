/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import Mathlib.Data.Fin.VecNotation

/-!
# Classes of homomorphisms from `ℤ/2` to `GL₂`

A homomorphism from `ℤ/2` to a group `H` is the same as an element `h` with `h² = 1`
(`TauCeti.zmodMonoidHomEquiv`), and two homomorphisms from `ℤ/Nℤ` are conjugate exactly when their
values at the generator are conjugate (`MonoidHom.conjugacyClass_eq_iff_isConj_zmod`).

Over a field `F` in which `2 ≠ 0`, an involution of `GL₂(F)` of determinant `1` is `1` or `-1`
(`Matrix.det_eq_one_iff_of_mul_self_eq_one_fin_two`). One of determinant `-1` has trace `0`
(`Matrix.trace_eq_zero_of_mul_self_eq_one_of_det_eq_neg_one_fin_two`), so it has the distinct
eigenvalues `1` and `-1` and is conjugate to `diag(1, -1)`
(`TauCeti.isConj_diagGL_of_trace_of_det`).
The scalars `1` and `-1` and the non-scalar `diag(1, -1)` are pairwise non-conjugate, so the classes
of homomorphisms `ℤ/2 → GL₂(F)` are the three classes of `1`, `-1` and `diag(1, -1)`
(`TauCeti.natCard_conjugacyClass_zmodTwo_GL_fin_two`).

## Main results

* `TauCeti.eq_one_or_eq_neg_one_or_isConj_diagGL_of_sq_eq_one`: when `2 ≠ 0`, an involution of
  `GL₂(F)` is `1`, `-1` or conjugate to `diag(1, -1)`.
* `TauCeti.natCard_conjugacyClass_zmodTwo_GL_fin_two`: there are three classes of homomorphisms
  from `ℤ/2` to `GL₂(F)` when `2 ≠ 0` in `F`.
-/

public section

open Matrix

namespace TauCeti

variable {F : Type*} [Field F] (hF : (2 : F) ≠ 0)
include hF

/-- When `2 ≠ 0`, the units `1` and `-1` are distinct. -/
private theorem one_ne_neg_one_units : (1 : Fˣ) ≠ -1 := fun h ↦ hF <| by
  have h' := congrArg Units.val h
  rw [Units.val_one, Units.val_neg, Units.val_one] at h'
  linear_combination h'

/-- When `2 ≠ 0`, every involution of `GL₂(F)` is `1`, `-1` or conjugate to `diag(1, -1)`. -/
theorem eq_one_or_eq_neg_one_or_isConj_diagGL_of_sq_eq_one {g : GL (Fin 2) F} (hg : g ^ 2 = 1) :
    g = 1 ∨ g = -1 ∨ IsConj g (diagGL ![1, -1]) := by
  have hM : (g : Matrix (Fin 2) (Fin 2) F) * g = 1 := by
    rw [← Units.val_mul, ← sq, hg, Units.val_one]
  rcases det_eq_one_or_neg_one_of_mul_self_eq_one hM with hdet | hdet
  · refine ((det_eq_one_iff_of_mul_self_eq_one_fin_two hM hF).mp hdet).imp
      (fun h ↦ Units.ext ?_) (fun h ↦ .inl (Units.ext ?_))
    · rw [h, Units.val_one]
    · rw [h, Units.val_neg, Units.val_one]
  · refine .inr (.inr (isConj_diagGL_of_trace_of_det (one_ne_neg_one_units hF) ?_ ?_))
    · rw [trace_eq_zero_of_mul_self_eq_one_of_det_eq_neg_one_fin_two hM hdet]
      simp
    · rw [hdet]
      simp

/-- **Three classes of homomorphisms `ℤ/2 → GL₂(F)`** when `2 ≠ 0` in `F`: those of the
homomorphisms sending the generator to `1`, to `-1` and to `diag(1, -1)`. -/
theorem natCard_conjugacyClass_zmodTwo_GL_fin_two :
    Nat.card (MonoidHom.ConjugacyClass (Multiplicative (ZMod 2)) (GL (Fin 2) F)) = 3 := by
  have h1 := one_ne_neg_one_units hF
  have hs1 : (1 : GL (Fin 2) F) = GeneralLinearGroup.scalar (Fin 2) 1 := (map_one _).symm
  have hsm1 : (-1 : GL (Fin 2) F) = GeneralLinearGroup.scalar (Fin 2) (-1) :=
    Units.ext (by simp [← diagonal_one, diagonal_neg])
  have hd : diagGL ![(1 : Fˣ), -1] ^ 2 = 1 := by
    rw [← map_pow, ← map_one diagGL]
    congr 1
    ext i
    fin_cases i <;> simp
  let v : Fin 3 → GL (Fin 2) F := ![1, -1, diagGL ![1, -1]]
  have hv : ∀ i, v i ^ 2 = 1 := fun i ↦ match i with
    | 0 => one_pow 2
    | 1 => neg_one_sq
    | 2 => hd
  let f : Fin 3 → MonoidHom.ConjugacyClass (Multiplicative (ZMod 2)) (GL (Fin 2) F) :=
    fun i ↦ ((zmodMonoidHomEquiv 2 _).symm ⟨v i, hv i⟩).conjugacyClass
  have hf (i : Fin 3) (ρ : Multiplicative (ZMod 2) →* GL (Fin 2) F) :
      f i = ρ.conjugacyClass ↔ IsConj (v i) (ρ (.ofAdd 1)) := by
    rw [MonoidHom.conjugacyClass_eq_iff_isConj_zmod, zmodMonoidHomEquiv_symm_apply_ofAdd_one]
  have h1m1 : ¬IsConj (1 : GL (Fin 2) F) (-1) := by
    rwa [hsm1, hs1, isConj_scalar_iff]
  have h1d : ¬IsConj (1 : GL (Fin 2) F) (diagGL ![1, -1]) :=
    hs1 ▸ not_isConj_scalar_diagGL 1 h1
  have hm1d : ¬IsConj (-1 : GL (Fin 2) F) (diagGL ![1, -1]) :=
    hsm1 ▸ not_isConj_scalar_diagGL (-1) h1
  have hinj : Function.Injective f := by
    intro i j hij
    have key : IsConj (v i) (v j) := by
      rwa [hf, zmodMonoidHomEquiv_symm_apply_ofAdd_one] at hij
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
      rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one]
    rcases eq_one_or_eq_neg_one_or_isConj_diagGL_of_sq_eq_one hF hρ with h | h | h
    · exact ⟨0, (hf 0 ρ).mpr (h ▸ IsConj.refl _)⟩
    · exact ⟨1, (hf 1 ρ).mpr (h ▸ IsConj.refl _)⟩
    · exact ⟨2, (hf 2 ρ).mpr h.symm⟩
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

end TauCeti
