/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Lipschitz
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The derivative of the one-dimensional lattice interpolant

At mesh one, the multilinear interpolator on a one-dimensional lattice is affine on
each closed unit cell. On the interior its derivative is the forward difference of
the endpoint values. The formulas use the existing interpolator, so its continuity,
hat-function representation, and interpolation at lattice points apply directly.
-/

public noncomputable section

open Filter Set Topology

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In one dimension the lattice interpolant is the affine combination of the two
endpoints of the cell containing the argument. -/
theorem interp_one_eq (v : (Fin 1 → ℤ) → E) (t : ℝ) :
    interp 1 v (WithLp.toLp 2 fun _ : Fin 1 ↦ t) =
      (1 - Int.fract t) • v (fun _ ↦ ⌊t⌋) + Int.fract t • v (fun _ ↦ ⌊t⌋ + 1) := by
  have hup (s : ℝ) : Function.update (0 : Fin 1 → ℝ) 0 s = fun _ ↦ s := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    simp [this]
  have h := interp_update_eq 1 v (0 : EuclideanSpace ℝ (Fin 1)) 0 t
  simp only [WithLp.ofLp_zero, hup, div_one, one_mul] at h
  have hi (k : ℤ) : interp 1 v (WithLp.toLp 2 fun _ : Fin 1 ↦ (k : ℝ)) =
      v (fun _ ↦ k) := by
    simpa only [one_mul] using interp_toLp_mul (by norm_num : (1 : ℝ) ≠ 0) v (fun _ ↦ k)
  have hi' : interp 1 v (WithLp.toLp 2 fun _ : Fin 1 ↦ (⌊t⌋ : ℝ) + 1) =
      v (fun _ ↦ ⌊t⌋ + 1) := by
    simpa only [Int.cast_add, Int.cast_one] using hi (⌊t⌋ + 1)
  simpa only [hi, hi'] using h

/-- The affine formula for the interpolant is valid on the closed cell, including its
upper endpoint where the floor changes. -/
theorem interp_one_eq_of_mem_Icc (v : (Fin 1 → ℤ) → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    interp 1 v (WithLp.toLp 2 fun _ : Fin 1 ↦ t) =
      ((k : ℝ) + 1 - t) • v (fun _ ↦ k) + (t - k) • v (fun _ ↦ k + 1) := by
  rw [interp_one_eq]
  by_cases he : t = (k : ℝ) + 1
  · subst t
    simp
  · have hf : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht.1, lt_of_le_of_ne ht.2 he⟩
    rw [Int.fract, hf]
    congr 2
    ring

end Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inside a unit cell, the derivative of the interpolant is the forward difference
of its lattice values. No completeness of the value space is needed. -/
theorem hasDerivAt_interp_one (v : (Fin 1 → ℤ) → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Ioo (k : ℝ) (k + 1)) :
    HasDerivAt (fun s : ℝ ↦ interp 1 v (WithLp.toLp 2 fun _ : Fin 1 ↦ s))
      (v (fun _ ↦ k + 1) - v (fun _ ↦ k)) t := by
  have hd := (((hasDerivAt_const t ((k : ℝ) + 1)).sub (hasDerivAt_id t)).smul_const
    (v (fun _ ↦ k))).add
      (((hasDerivAt_id t).sub_const (k : ℝ)).smul_const (v (fun _ ↦ k + 1)))
  have hd' : HasDerivAt (fun s : ℝ ↦
      ((k : ℝ) + 1 - s) • v (fun _ ↦ k) + (s - k) • v (fun _ ↦ k + 1))
      (v (fun _ ↦ k + 1) - v (fun _ ↦ k)) t := by
    convert hd using 1
    · rfl
    · simp [sub_eq_add_neg, add_comm]
  apply hd'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact interp_one_eq_of_mem_Icc v k ⟨hs.1.le, hs.2.le⟩

end TauCeti.SymmetricHyperbolic.LatticeGrid
