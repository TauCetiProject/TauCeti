/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Twisted.Step

/-!
# Change of basis for twisted matrix factorizations

Simultaneous conjugation commutes with the twisted sequence, arbitrary finite windows and
both Schlesinger steps. It preserves and reflects the admissible domains of the two steps.
-/

public section

namespace Units

section Windows

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- Matrix twisting commutes with simultaneous conjugation of the matrix and leading coefficient. -/
theorem twistMatrix_units_conj (G : (Matrix n n R)ˣ) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Matrix n n R) :
    (G : Matrix n n R) * q.twistMatrix L X * (↑G⁻¹ : Matrix n n R) =
      q.twistMatrix (G * L * G⁻¹) ((G : Matrix n n R) * X * (↑G⁻¹ : Matrix n n R)) := by
  simp [twistMatrix_def, mul_assoc]

variable {d : ℕ} [NeZero d]

/-- Conjugating all terms of a twisted sequence conjugates its initial tuple and leading
coefficient. -/
theorem twistedSeq_units_conj (G : (Matrix n n R)ˣ) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (t : ℤ) :
    (G : Matrix n n R) * q.twistedSeq L X t * (↑G⁻¹ : Matrix n n R) =
      q.twistedSeq (G * L * G⁻¹) (fun i ↦ (G : Matrix n n R) * X i * (↑G⁻¹ : Matrix n n R)) t := by
  exact congrFun (eq_twistedSeq_of_coe_fin_eq_of_add_eq q (G * L * G⁻¹) _
    (Q := fun u ↦ (G : Matrix n n R) * q.twistedSeq L X u * (↑G⁻¹ : Matrix n n R))
    (fun i ↦ by rw [twistedSeq_coe_fin])
    (fun u ↦ by
      rw [twistedSeq_add_period]
      exact twistMatrix_units_conj G q L (q.twistedSeq L X u))) t

/-- A window of any finite length commutes with simultaneous conjugation. -/
theorem twistedWindow_units_conj (G : (Matrix n n R)ˣ) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (X : Fin d → Matrix n n R) (a : ℤ) (m : ℕ) :
    (fun r ↦ (G : Matrix n n R) * q.twistedWindow L X a m r * (↑G⁻¹ : Matrix n n R)) =
      q.twistedWindow (G * L * G⁻¹)
        (fun i ↦ (G : Matrix n n R) * X i * (↑G⁻¹ : Matrix n n R)) a m := by
  funext r
  simpa only [twistedWindow_apply] using twistedSeq_units_conj G q L X (a + r)

/-- Undoing a full window commutes with simultaneous conjugation. -/
theorem untwistWindow_units_conj (G : (Matrix n n R)ˣ) (q : Rˣ) (L : (Matrix n n R)ˣ)
    (a : ℤ) (X : Fin d → Matrix n n R) :
    (fun i ↦ (G : Matrix n n R) * q.untwistWindow L a X i * (↑G⁻¹ : Matrix n n R)) =
      q.untwistWindow (G * L * G⁻¹) a
        (fun r ↦ (G : Matrix n n R) * X r * (↑G⁻¹ : Matrix n n R)) := by
  simpa only [untwistWindow_def] using twistedWindow_units_conj G q L X (-a) d

end Windows

section Steps

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- Simultaneous conjugation preserves and reflects the forward step domain. -/
@[simp] theorem canSchlesingerStep_units_conj_iff (G : (Matrix n n K)ˣ) (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) (X : Fin d → Matrix n n K) :
    q.CanSchlesingerStep (G * L * G⁻¹) i
        (fun j ↦ (G : Matrix n n K) * X j * (G : Matrix n n K)⁻¹) ↔
      q.CanSchlesingerStep L i X := by
  rw [← Matrix.coe_units_inv, canSchlesingerStep_iff, canSchlesingerStep_iff,
    ← twistedWindow_units_conj, List.canWordFactorSwap_units_conj_iff]

/-- The forward Schlesinger step commutes with simultaneous conjugation. -/
theorem schlesingerStep_units_conj (G : (Matrix n n K)ˣ) (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) (X : Fin d → Matrix n n K) :
    q.schlesingerStep (G * L * G⁻¹) i
        (fun j ↦ (G : Matrix n n K) * X j * (↑G⁻¹ : Matrix n n K)) =
      fun j ↦ (G : Matrix n n K) * q.schlesingerStep L i X j * (↑G⁻¹ : Matrix n n K) := by
  apply eq_of_twistedWindow_eq q (G * L * G⁻¹) (a := (i : ℤ) + 1 - d)
  rw [twistedWindow_schlesingerStep, ← twistedWindow_units_conj,
    List.wordFactorSwap_units_conj, ← twistedWindow_units_conj, twistedWindow_schlesingerStep]

/-- Simultaneous conjugation preserves and reflects the backward step domain. -/
@[simp] theorem canSchlesingerStepInv_units_conj_iff (G : (Matrix n n K)ˣ) (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) (X : Fin d → Matrix n n K) :
    q.CanSchlesingerStepInv (G * L * G⁻¹) i
        (fun j ↦ (G : Matrix n n K) * X j * (G : Matrix n n K)⁻¹) ↔
      q.CanSchlesingerStepInv L i X := by
  rw [← Matrix.coe_units_inv, canSchlesingerStepInv_iff, canSchlesingerStepInv_iff,
    ← twistedWindow_units_conj, List.canWordFactorSwap_units_conj_iff]

/-- The backward Schlesinger step commutes with simultaneous conjugation. -/
theorem schlesingerStepInv_units_conj (G : (Matrix n n K)ˣ) (q : Kˣ)
    (L : (Matrix n n K)ˣ) (i : Fin d) (X : Fin d → Matrix n n K) :
    q.schlesingerStepInv (G * L * G⁻¹) i
        (fun j ↦ (G : Matrix n n K) * X j * (↑G⁻¹ : Matrix n n K)) =
      fun j ↦ (G : Matrix n n K) * q.schlesingerStepInv L i X j * (↑G⁻¹ : Matrix n n K) := by
  apply eq_of_twistedWindow_eq q (G * L * G⁻¹) (a := (i : ℤ) - d)
  rw [twistedWindow_schlesingerStepInv, ← twistedWindow_units_conj,
    List.wordFactorSwap_units_conj, ← twistedWindow_units_conj, twistedWindow_schlesingerStepInv]

end Steps

end Units
