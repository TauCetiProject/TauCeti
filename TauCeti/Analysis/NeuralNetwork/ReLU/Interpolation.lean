/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Constructions
public import TauCeti.Analysis.Convex.Sequence.Interpolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Width-three ReLU interpolation

A network with three units in each of `n` hidden layers interpolates arbitrary scalar data on
the uniform grid with `n` intervals. The construction also passes the input through to the
output, so that a subsequent network can evaluate a correction at the same point.

This is the coarse interpolant in R. DeVore, B. Hanin and G. Petrova, *Neural network
approximation*, Proposition 3.9 and the proof of Theorem 8.11 (p. 414).
-/

public section

open Set Matrix

namespace TauCeti

/-- Scalar functions on `ℝᵈ` computed by ReLU networks with `L` hidden layers of width `W`.
The output layer is affine. -/
def reluClass (W L d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ReLUNetComputes
    (fun i : Fin (L + 2) ↦ if i = 0 then d else if i = Fin.last (L + 1) then 1 else W) f}

/-- Membership in the fixed-width class in terms of the full list of layer widths. -/
theorem mem_reluClass_iff {W L d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ reluClass W L d ↔ ReLUNetComputes
      (fun i : Fin (L + 2) ↦ if i = 0 then d else if i = Fin.last (L + 1) then 1 else W) f :=
  Iff.rfl

/-- Removing the first affine segment leaves an interpolant evaluated at the shifted ReLU
coordinate. The bias `c` added to the running sum is subtracted from the remaining samples. -/
private theorem interpolate_step (a : ℕ → ℝ) (c : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    let d := a 1 - a 0
    linearInterpolate a z = d * z + c +
      linearInterpolate (fun k ↦ a (k + 1) - d * (k + 1 : ℝ) - c) (max 0 (z - 1)) := by
  dsimp only
  rcases le_total z 1 with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), linearInterpolate_of_mem_Icc a (n := 0)
      (by simpa using And.intro hz h)]
    simp [linearInterpolate_def]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h)]
    set k := ⌊z - 1⌋₊
    have hk : z - 1 ∈ Icc (k : ℝ) (k + 1) :=
      ⟨Nat.floor_le (sub_nonneg.mpr h), (Nat.lt_floor_add_one _).le⟩
    have hz' : z ∈ Icc ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) + 1 : ℝ) := by
      push_cast
      constructor <;> linarith [hk.1, hk.2]
    rw [linearInterpolate_of_mem_Icc a hz', linearInterpolate_of_mem_Icc _ hk]
    push_cast
    ring

-- The three coordinates are the original input, the distance past the current knot,
-- and the accumulated value. A bias compensates for a possibly negative slope.
private theorem exists_interpolation_state (n : ℕ) (a : ℕ → ℝ) :
    ∃ g : (Fin 3 → ℝ) → Fin 2 → ℝ,
      ReLUNetRealizes (fun i : Fin (n + 2) ↦ if i = Fin.last (n + 1) then 2 else 3) g ∧
      ∀ x, 0 ≤ x 0 → x 1 ∈ Icc (0 : ℝ) n → 0 ≤ x 2 →
        g x = ![x 0, x 2 + linearInterpolate a (x 1)] := by
  induction n generalizing a with
  | zero =>
    refine ⟨fun x ↦ ![x 0, x 2 + a 0], reluNetRealizes_depth_one_iff.2
      ⟨by decide, by simp, !![1, 0, 0; 0, 0, 1], ![0, a 0], fun x ↦ ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    · intro x _ hx _
      simp only [Nat.cast_zero, Icc_self, mem_singleton_iff] at hx
      simp [hx, linearInterpolate_def]
  | succ n ih =>
    let d := a 1 - a 0
    let c := |d| * (n + 1 : ℝ)
    obtain ⟨g, hg, he⟩ := ih (fun k ↦ a (k + 1) - d * (k + 1 : ℝ) - c)
    let W : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, d, 1]
    let b : Fin 3 → ℝ := ![0, -1, c]
    refine ⟨_, (hg.comp_relu_affine (by omega) W b).congr_widths rfl ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp [← Fin.succ_last]
    intro x hx hz hp
    rw [Nat.cast_succ] at hz
    have hacc : 0 ≤ d * x 1 + x 2 + c := by
      have h : |d * x 1| ≤ c := by
        rw [abs_mul, abs_of_nonneg hz.1]
        exact mul_le_mul_of_nonneg_left hz.2 (abs_nonneg d)
      linarith [(abs_le.mp h).1]
    have ht : max 0 (x 1 - 1) ∈ Icc (0 : ℝ) n :=
      ⟨le_max_left _ _, max_le n.cast_nonneg (by linarith [hz.2])⟩
    have hstate : (fun i ↦ max 0 ((W *ᵥ x) i + b i)) =
        ![x 0, max 0 (x 1 - 1), d * x 1 + x 2 + c] := by
      funext i
      fin_cases i <;> simp [W, b, dotProduct, Fin.sum_univ_three, max_eq_right hx,
        max_eq_right hacc, sub_eq_add_neg]
    rw [hstate, he ![x 0, max 0 (x 1 - 1), d * x 1 + x 2 + c] hx ht hacc,
      interpolate_step a c hz.1]
    simp [d, add_assoc, add_left_comm, add_comm]

/-- A width-three network with `n` hidden layers returns both the input and the polygonal
interpolant through the values `a k` at `k / n` on the unit interval. For `n = 0` the second
output is constant. -/
theorem exists_reluNetRealizes_input_interpolate (n : ℕ) (a : ℕ → ℝ) :
    ∃ g : (Fin 1 → ℝ) → Fin 2 → ℝ,
      ReLUNetRealizes (fun i : Fin (n + 2) ↦
        if i = 0 then 1 else if i = Fin.last (n + 1) then 2 else 3) g ∧
      ∀ x, x 0 ∈ Icc (0 : ℝ) 1 → g x = ![x 0, linearInterpolate a (n * x 0)] := by
  obtain ⟨g, hg, he⟩ := exists_interpolation_state n a
  let W : Matrix (Fin 3) (Fin 1) ℝ := !![1; (n : ℝ); 0]
  refine ⟨_, (hg.comp_affine (by omega) W 0).congr_widths rfl ?_, ?_⟩
  · intro i
    cases i using Fin.cases <;> simp [Fin.tail]
  intro x hx
  have ht : (n : ℝ) * x 0 ∈ Icc (0 : ℝ) n :=
    ⟨mul_nonneg n.cast_nonneg hx.1, mul_le_of_le_one_right n.cast_nonneg hx.2⟩
  simp [W, dotProduct, he ![x 0, n * x 0, 0] hx.1 ht le_rfl]

/-- The piecewise linear interpolant of `n + 1` samples on the unit interval belongs, after
extension to the line, to the class with `n` hidden layers of width three. -/
theorem exists_reluClass_interpolate (n : ℕ) (a : ℕ → ℝ) :
    ∃ F ∈ reluClass 3 n 1, ∀ x ∈ Icc (0 : ℝ) 1,
      F (fun _ ↦ x) = linearInterpolate a (n * x) := by
  obtain ⟨g, hg, he⟩ := exists_reluNetRealizes_input_interpolate n a
  refine ⟨fun x ↦ g x 1, mem_reluClass_iff.mpr (reluNetComputes_iff_reluNetRealizes.mpr ?_),
    fun x hx ↦ by simp [he (fun _ ↦ x) hx]⟩
  have h := hg.affine_comp (by omega) (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) 0
  have heq : (fun x ↦ !![(0 : ℝ), 1] *ᵥ g x + 0) = fun x (_ : Fin 1) ↦ g x 1 := by
    funext x i
    obtain rfl := Subsingleton.elim i 0
    simp [dotProduct, Fin.sum_univ_two]
  rw [heq] at h
  refine h.congr_widths rfl fun i ↦ ?_
  simp [Function.update_apply]
  split_ifs <;> rfl

end TauCeti
