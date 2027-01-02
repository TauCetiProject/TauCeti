/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Real points of `GLₙ` as fixed points of complex conjugation

For a natural number `n`, embedding real matrices into complex matrices gives a group
homomorphism `realGLMap n : GL(Fin n, ℝ) →* GL(Fin n, ℂ)`. Entrywise complex conjugation
`conjGL n : GL(Fin n, ℂ) →* GL(Fin n, ℂ)` is an involution, and its fixed points are exactly the
complex matrices with real entries, i.e. the image of `realGLMap n`.

Consequently, for a group `Γ`, the real representations `Γ →* GL(Fin n, ℝ)` map injectively onto
the representations `Γ →* GL(Fin n, ℂ)` fixed by entrywise complex conjugation
(`range_realRepToComplex_eq_fixed`). This is the `GLₙ` point-set case of the description of real
points as the fixed set of complex conjugation in the character-variety setting; no topology is
considered here.

## Main definitions and results

* `TauCeti.GeneralLinear.realGLMap`: `GL(Fin n, ℝ) →* GL(Fin n, ℂ)`.
* `TauCeti.GeneralLinear.conjGL`: entrywise complex conjugation on `GL(Fin n, ℂ)`.
* `TauCeti.GeneralLinear.range_realGLMap_eq_fixed`:
  `Set.range (realGLMap n) = {g | conjGL n g = g}`.
* `TauCeti.GeneralLinear.realRepToComplex`: `(Γ →* GL(Fin n, ℝ)) → (Γ →* GL(Fin n, ℂ))`.
* `TauCeti.GeneralLinear.range_realRepToComplex_eq_fixed`: its range is the set of
  representations fixed by entrywise complex conjugation.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace GeneralLinear

/-- Entrywise complex conjugation on `GL(Fin n, ℂ)`. -/
def conjGL (n : ℕ) : GL (Fin n) ℂ →* GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.map (starRingEnd ℂ)

/-- The real matrices embedded into the complex matrices. -/
def realGLMap (n : ℕ) : GL (Fin n) ℝ →* GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)

private lemma conj_entry {n : ℕ} {g : GL (Fin n) ℂ} (hg : conjGL n g = g) (i j : Fin n) :
    (g i j).im = 0 := by
  have h := congrArg (fun x : GL (Fin n) ℂ => (x : Matrix (Fin n) (Fin n) ℂ) i j) hg
  have h' : star (g i j) = g i j := by
    simpa only [conjGL, Matrix.GeneralLinearGroup.map_apply, starRingEnd_apply] using h
  have him := congrArg Complex.im h'
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma conj_inv_entry {n : ℕ} {g : GL (Fin n) ℂ} (hg : conjGL n g = g) (i j : Fin n) :
    ((g⁻¹ : GL (Fin n) ℂ) i j).im = 0 := by
  have hg' : conjGL n (g⁻¹) = g⁻¹ := by
    have h := congrArg (fun x : GL (Fin n) ℂ => x⁻¹) hg
    simpa [conjGL] using h
  exact conj_entry hg' i j

private lemma real_ofReal_re {z : ℂ} (hz : z.im = 0) : ((z.re : ℝ) : ℂ) = z := by
  apply Complex.ext <;> simp [hz]

private lemma realGLMap_injective (n : ℕ) : Function.Injective (realGLMap n) := by
  intro A B h
  ext i j
  have h' := congrArg (fun x : GL (Fin n) ℂ => (x : Matrix (Fin n) (Fin n) ℂ) i j) h
  simp only [realGLMap, Matrix.GeneralLinearGroup.map_apply] at h'
  exact Complex.ofReal_injective h'

/-- **Real points of `GLₙ` are the fixed points of complex conjugation.** -/
theorem range_realGLMap_eq_fixed (n : ℕ) :
    Set.range (realGLMap n) = {g : GL (Fin n) ℂ | conjGL n g = g} := by
  ext g
  constructor
  · rintro ⟨A, rfl⟩
    ext i j
    simp only [conjGL, realGLMap, Matrix.GeneralLinearGroup.map_apply]
    exact Complex.conj_ofReal _
  · intro hg
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (g i j).re
    let B : Matrix (Fin n) (Fin n) ℝ := fun i j => ((g⁻¹ : GL (Fin n) ℂ) i j).re
    have hAB : A * B = 1 := by
      ext i j
      have hmul : ((g : Matrix (Fin n) (Fin n) ℂ) *
          ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) = 1 := Units.mul_inv g
      have h : (∑ k, g i k * ((g⁻¹ : GL (Fin n) ℂ) k j)) =
          (if i = j then (1 : ℂ) else 0) := by
        simpa only [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun x : Matrix (Fin n) (Fin n) ℂ => x i j) hmul
      have hr := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.mul_re, conj_entry hg, conj_inv_entry hg,
        mul_zero, sub_zero] at hr
      rw [Matrix.mul_apply, Matrix.one_apply]
      split_ifs at hr ⊢ <;> simpa [A, B] using hr
    have hBA : B * A = 1 := by
      ext i j
      have hmul : (((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (g : Matrix (Fin n) (Fin n) ℂ)) = 1 := Units.inv_mul g
      have h : (∑ k, ((g⁻¹ : GL (Fin n) ℂ) i k) * g k j) =
          (if i = j then (1 : ℂ) else 0) := by
        simpa only [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun x : Matrix (Fin n) (Fin n) ℂ => x i j) hmul
      have hr := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.mul_re, conj_entry hg, conj_inv_entry hg,
        mul_zero, sub_zero] at hr
      rw [Matrix.mul_apply, Matrix.one_apply]
      split_ifs at hr ⊢ <;> simpa [A, B] using hr
    let Aunit : GL (Fin n) ℝ := ⟨A, B, hAB, hBA⟩
    refine ⟨Aunit, ?_⟩
    ext i j
    exact real_ofReal_re (conj_entry hg i j)

/-- The complexification map on representations of a group. -/
def realRepToComplex {Γ : Type*} [Group Γ] (n : ℕ) :
    (Γ →* GL (Fin n) ℝ) → (Γ →* GL (Fin n) ℂ) :=
  fun ρ => (realGLMap n).comp ρ

/-- Complexification of real representations is injective. -/
theorem realRepToComplex_injective {Γ : Type*} [Group Γ] (n : ℕ) :
    Function.Injective (realRepToComplex (Γ := Γ) n) := by
  intro ρ σ h
  apply MonoidHom.ext
  intro γ
  apply realGLMap_injective n
  exact congrArg (fun f : Γ →* GL (Fin n) ℂ => f γ) h

/-- **Representations with real points are the fixed points of complex conjugation.** -/
theorem range_realRepToComplex_eq_fixed {Γ : Type*} [Group Γ] (n : ℕ) :
    Set.range (realRepToComplex (Γ := Γ) n) =
      {ρ : Γ →* GL (Fin n) ℂ | ∀ γ, conjGL n (ρ γ) = ρ γ} := by
  ext ρ
  constructor
  · rintro ⟨σ, rfl⟩ γ
    exact (Set.ext_iff.mp (range_realGLMap_eq_fixed n) (realGLMap n (σ γ))).mp ⟨σ γ, rfl⟩
  · intro hρ
    have hmem : ∀ γ, ρ γ ∈ Set.range (realGLMap n) := fun γ =>
      (Set.ext_iff.mp (range_realGLMap_eq_fixed n) (ρ γ)).mpr (hρ γ)
    choose σ hσ using hmem
    refine ⟨MonoidHom.mk' σ fun a b => ?_, ?_⟩
    · apply realGLMap_injective n
      have h := hσ (a * b)
      rw [map_mul] at h
      simpa [hσ a, hσ b] using h
    · apply MonoidHom.ext
      intro γ
      simpa [realRepToComplex] using hσ γ

end GeneralLinear

end TauCeti
