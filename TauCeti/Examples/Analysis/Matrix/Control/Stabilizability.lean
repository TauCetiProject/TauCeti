/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.Control.AsymptoticControllability
import TauCeti.Analysis.Matrix.Control.UnobservableMotions
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Examples of Schur stabilizability and detectability

The double integrator is controllable with input on the second coordinate
(`TauCeti.isControllable_double_integrator`) and observable from the first
(`TauCeti.isObservable_double_integrator`). An explicit gain drives it to zero in two steps.

Two diagonal systems illustrate which modes need control. A quarter turn shows why
the Hautus test needs complex scalars. Scalar systems distinguish free motion from
feedback and show when a zero output suffices.
-/

open Matrix Filter Topology

namespace TauCeti

/-! ## The double integrator -/

/-- Two inputs at successive times can prescribe both final coordinates. -/
public theorem isControllable_double_integrator :
    IsControllable !![(1 : ℝ), 1; 0, 1] !![0; 1] := by
  rw [isControllable_iff_forall_exists_discreteState, Fintype.card_fin]
  intro x y
  let a := y 0 - x 0 - 2 * x 1
  refine ⟨fun k _ ↦ if k = 0 then a else y 1 - x 1 - a, ?_⟩
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, a]
  ring

/-- The double integrator is stabilizable despite its repeated pole at one. -/
example : IsSchurStabilizable !![1, 1; 0, 1] !![0; 1] :=
  isControllable_double_integrator.isSchurStabilizable

/-- With gain `(-1, -2)` the square of the closed-loop matrix is zero. -/
example :
    let M := !![(1 : ℝ), 1; 0, 1] + !![(0 : ℝ); 1] * !![(-1 : ℝ), -2]
    M = !![1, 1; -1, -1] ∧ M ^ 2 = 0 := by
  intro M
  have h : M = !![1, 1; -1, -1] := by
    norm_num [M, ← Matrix.ext_iff, Fin.forall_fin_two, Matrix.mul_apply]
  exact ⟨h, by norm_num [h, sq, ← Matrix.ext_iff, Fin.forall_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]⟩

/-- The first coordinate at times zero and one determines the initial state. -/
public theorem isObservable_double_integrator :
    IsObservable !![(1 : ℝ), 1; 0, 1] !![1, 0] := by
  refine isObservable_iff_free_outputs_eq_zero.mpr fun x hx ↦ ?_
  have h₀ : x 0 = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hx 0) 0
  have h₁ : x 1 = 0 := by
    simpa [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, h₀] using congrFun (hx 1) 0
  simp [funext_iff, Fin.forall_fin_two, h₀, h₁]

/-- The first coordinate detects the double integrator despite its pole at one. -/
example : IsSchurDetectable !![1, 1; 0, 1] !![1, 0] ∧ ¬IsSchurStable !![(1 : ℝ), 1; 0, 1] := by
  refine ⟨isObservable_double_integrator.isSchurDetectable, fun h ↦ ?_⟩
  have he : (1 : ℂ) ∈ spectrum ℂ ((!![(1 : ℝ), 1; 0, 1]).map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det]
    simp [det_fin_two]
  simpa using h.norm_lt_one he

/-! ## Missing inputs, outputs or states -/

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Without inputs there is no freedom to move the poles. -/
example (A : Matrix n n ℝ) (B : Matrix n (Fin 0) ℝ) :
    IsSchurStabilizable A B ↔ A.IsSchurStable := by
  rw [Subsingleton.elim B 0, isSchurStabilizable_zero]

/-- Without outputs detectability requires stability of the free dynamics. -/
example (A : Matrix n n ℝ) (C : Matrix (Fin 0) n ℝ) :
    IsSchurDetectable A C ↔ A.IsSchurStable := by
  rw [Subsingleton.elim C 0, isSchurDetectable_zero]

/-- With no states every initial condition can be steered asymptotically to zero. -/
example (A : Matrix (Fin 0) (Fin 0) ℝ) (B : Matrix (Fin 0) m ℝ) :
    ∀ x₀, ∃ u, Tendsto (ltvState (fun _ ↦ A) (fun _ ↦ B) x₀ u) atTop (𝓝 0) :=
  (isSchurStabilizable_iff_forall_exists_tendsto A B).mp
    ((IsSchurStable.of_isEmpty A).isSchurStabilizable B)

/-! ## One state -/

/-- A zero output suffices for a contracting state. -/
example : IsSchurDetectable !![1 / 2] (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply IsSchurStable.isSchurDetectable
  rw [isSchurStable_iff, ← diagonal_vec1, diagonal_map (map_zero _), spectrum_diagonal]
  norm_num [Fin.forall_fin_one]

/-- Free motion doubles the scalar state at each step. -/
private theorem two_pow_mulVec (x₀ : Fin 1 → ℝ) (k : ℕ) :
    !![(2 : ℝ)] ^ k *ᵥ x₀ = (2 : ℝ) ^ k • x₀ :=
  pow_mulVec_eq_pow_smul (by simp [funext_iff, dotProduct]) k

/-- Starting at one gives zero outputs and state `2 ^ k` at every time. -/
example (k : ℕ) :
    let x := !![(2 : ℝ)] ^ k *ᵥ ![1]
    (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x = 0 ∧ x = ![2 ^ k] := by
  simp [two_pow_mulVec]

/-- The growing free motion escapes detection when the sensor is zero. -/
example : ¬IsSchurDetectable !![2] (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro h
  have hlim := (isSchurDetectable_iff_tendsto ..).mp h ![1] (by simp)
  apply not_tendsto_nhds_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)) 0
  simpa [two_pow_mulVec] using tendsto_pi_nhds.mp hlim 0

/-- With no control authority the state doubles regardless of the input. -/
example (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    ltvState (fun _ ↦ !![2]) (fun _ ↦ 0) x₀ u k = (2 : ℝ) ^ k • x₀ := by
  simp [ltvState_const, discreteState_eq, two_pow_mulVec]

/-- With unit input coefficient the gain `-2` kills the state in one step and keeps it zero. -/
example (x₀ : Fin 1 → ℝ) :
    ∃ u : ℕ → Fin 1 → ℝ, ∀ k : ℕ,
      let x := ltvState (fun _ ↦ !![2]) (fun _ ↦ !![1]) x₀ u
      u k = !![-2] *ᵥ x k ∧ x (k + 1) = 0 := by
  obtain ⟨u, hu⟩ := exists_forall_eq_mulVec_ltvState (fun _ ↦ !![2]) (fun _ ↦ !![1])
    (fun _ ↦ !![-2]) x₀
  refine ⟨u, fun k ↦ ⟨hu k, ?_⟩⟩
  have h : !![(2 : ℝ)] + !![1] * !![-2] = 0 := by norm_num [← Matrix.ext_iff]
  rw [ltvState_eq_pow_mulVec_of_feedback (F := !![-2]) (fun i _ ↦ hu i), h]
  simp

/-! ## A diagonal system with a single input -/

/-- At the pole on axis `i`, an input along the other axis leaves exactly one independent row. -/
private theorem rank_fromCols_diagonal_other_axis (d : Fin 2 → ℝ) (i : Fin 2) :
    (fromCols (algebraMap ℝ ℂ (d i) • 1 - (diagonal d).map (algebraMap ℝ ℂ))
      ((single (i + 1) (0 : Fin 1) (1 : ℝ)).map (algebraMap ℝ ℂ))).rank = 1 := by
  refine le_antisymm (Nat.le_of_lt_succ ?_) (Nat.one_le_iff_ne_zero.mpr ?_)
  · refine lt_of_lt_of_eq ?_ (Fintype.card_fin 2)
    rw [rank_fromCols_smul_one_sub_lt_card_iff]
    refine ⟨Pi.single i 1, by simp, ?_, ?_⟩
    · rw [diagonal_map (map_zero _), single_vecMul_diagonal, ← Pi.single_smul']
      simp
    · rw [single_one_vecMul]
      ext j
      simp
  · rw [Ne, Matrix.rank_eq_zero_iff]
    intro h
    have he := congrArg (fun M ↦ M (i + 1) (Sum.inr 0)) h
    simp at he

/-- A missed pole on or outside the unit circle precludes stabilization. -/
private theorem not_isSchurStabilizable_diagonal_other_axis (d : Fin 2 → ℝ) (i : Fin 2)
    (hi : 1 ≤ ‖algebraMap ℝ ℂ (d i)‖) :
    ¬IsSchurStabilizable (diagonal d) (single (i + 1) (0 : Fin 1) 1) := by
  intro h
  have hfull := (isSchurStabilizable_iff_rank ..).mp h _ hi
  rw [rank_fromCols_diagonal_other_axis, Fintype.card_fin] at hfull
  contradiction

/-- The pole at one cannot be moved by feedback along the first axis. -/
example : ¬IsSchurStabilizable (diagonal ![1 / 2, 1]) (single 0 (0 : Fin 1) 1) := by
  simpa using not_isSchurStabilizable_diagonal_other_axis ![1 / 2, 1] 1 (by norm_num)

/-- Testing only strictly outside the disc misses this obstruction. -/
example (μ : ℂ) (hμ : 1 < ‖μ‖) :
    (fromCols (μ • 1 - (diagonal ![(1 / 2 : ℝ), 1]).map (algebraMap ℝ ℂ))
      ((single 0 (0 : Fin 1) (1 : ℝ)).map (algebraMap ℝ ℂ))).rank = Fintype.card (Fin 2) := by
  rw [← mulVec_surjective_iff_rank_eq_card]
  apply mulVec_fromCols_surjective_of_notMem_spectrum_add_mul (F := 0)
  rw [Matrix.mul_zero, add_zero, diagonal_map (map_zero _), spectrum_diagonal]
  rintro ⟨i, rfl⟩
  fin_cases i <;> norm_num at hμ

/-- In the system with poles `2` and `1/2`, controlling only the second axis fails. -/
example : ¬IsSchurStabilizable (diagonal ![2, 1 / 2]) (single 1 (0 : Fin 1) 1) := by
  simpa using not_isSchurStabilizable_diagonal_other_axis ![2, 1 / 2] 0 (by norm_num)

/-- The first axis alone suffices for stability. The pole `1/2` remains uncontrollable. -/
example :
    let A := diagonal ![(2 : ℝ), 1 / 2]
    let B := single (0 : Fin 2) (0 : Fin 1) (1 : ℝ)
    ¬IsControllable A B ∧ IsSchurStabilizable A B ∧
      A + B * !![(-2 : ℝ), 0] = diagonal ![0, 1 / 2] := by
  intro A B
  have hF : A + B * !![(-2 : ℝ), 0] = diagonal ![0, 1 / 2] := by
    norm_num [A, B, ← Matrix.ext_iff, Fin.forall_fin_two, diagonal_apply, Matrix.mul_apply,
      single_apply]
  refine ⟨?_, (isSchurStabilizable_iff A B).mpr ⟨!![-2, 0], ?_⟩, hF⟩
  · intro h
    have hfull := (isControllable_iff_forall_rank_fromCols (L := ℂ)).mp h (1 / 2)
    have hdrop := rank_fromCols_diagonal_other_axis ![2, 1 / 2] 1
    have he : (1 : ℕ) = 2 := hdrop.symm.trans (by simpa [A, B] using hfull)
    contradiction
  · rw [hF, isSchurStable_iff, diagonal_map (map_zero _), spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num

/-! ## A quarter turn -/

/-- The characteristic determinant of a quarter turn is `μ ^ 2 + 1`. -/
private theorem det_smul_one_sub_quarter_turn (μ : ℝ) :
    (μ • 1 - !![(0 : ℝ), -1; 1, 0]).det = μ ^ 2 + 1 := by
  simp [det_fin_two, sq]

/-- With zero input the real Hautus matrices nevertheless all have full row rank. -/
example (μ : ℝ) :
    (fromCols (μ • 1 - !![(0 : ℝ), -1; 1, 0]) (0 : Matrix (Fin 2) (Fin 1) ℝ)).rank =
      Fintype.card (Fin 2) := by
  rw [← mulVec_surjective_iff_rank_eq_card]
  apply mulVec_fromCols_surjective_of_notMem_spectrum_add_mul (F := 0)
  simp only [Matrix.zero_mul, add_zero, spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one,
    isUnit_iff_isUnit_det, det_smul_one_sub_quarter_turn, isUnit_iff_ne_zero]
  positivity

/-- The Hautus matrix of the quarter turn with zero input loses rank at `i`. -/
private theorem rank_fromCols_quarter_turn_lt_card :
    (fromCols (Complex.I • 1 - (!![(0 : ℝ), -1; 1, 0]).map (algebraMap ℝ ℂ))
      ((0 : Matrix (Fin 2) (Fin 1) ℝ).map (algebraMap ℝ ℂ))).rank < Fintype.card (Fin 2) := by
  rw [rank_fromCols_smul_one_sub_lt_card_iff]
  refine ⟨![1, Complex.I], by simp [funext_iff, Fin.forall_fin_two], ?_, ?_⟩
  · simp [funext_iff, Fin.forall_fin_two, vecMul, dotProduct, Fin.sum_univ_two]
  · simp

/-- The quarter turn fails Schur stability on the unit circle. -/
example : ¬IsSchurStable !![(0 : ℝ), -1; 1, 0] := by
  intro h
  exact rank_fromCols_quarter_turn_lt_card.ne ((isSchurStabilizable_iff_rank ..).mp
    (h.isSchurStabilizable (0 : Matrix (Fin 2) (Fin 1) ℝ)) Complex.I (by simp))

end TauCeti
