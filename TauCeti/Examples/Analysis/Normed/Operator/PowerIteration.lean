/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Examples.LinearAlgebra.Eigenspace.Dominant
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.Analysis.Normed.Operator.PowerIteration
import TauCeti.LinearAlgebra.Eigenspace.ZeroEndomorphism

/-!
# Checks and examples for power iteration

Worked cases and counterexamples for `Module.End.exists_norm_inv_pow_smul_pow_apply_sub_le`
(power iteration on a finite-dimensional complex normed space):

* **Strictness of the ratio bound** (`strictnessOp`, `diag(2) ⊕ [[1, 1], [0, 1]]` on `Fin 3 → ℂ`
  with the sup norm): `2` is a semisimple eigenvalue and `1` is the only other eigenvalue, so
  `‖μ‖ < r ‖2‖` holds for every `r > 1/2` and fails at `r = 1/2`. Starting from `v = (1, 0, 1)`,
  the scaled error `2⁻ᵏ Tᵏ v - e₀ = (0, k 2⁻ᵏ, 2⁻ᵏ)` satisfies `2ᵏ ‖2⁻ᵏ Tᵏ v - e₀‖ = k` for
  `k ≥ 1`, so it is `O(rᵏ)` for every `r > 1/2` and not `O(2⁻ᵏ)`.
* **Semisimplicity is needed** (`jordanOp`, `[[1, 1], [0, 1]]`):
  `maxGenEigenspace 1 ≠ eigenspace 1`, and `(jordanOp ^ k) e₁ = (k, 1)` is unbounded (so no
  signed geometric bound `‖1⁻ᵏ (jordanOp ^ k) e₁ - u‖ ≤ C * r ^ k` holds for all `k` when
  `r ≤ 1`), even though `k⁻¹ • (jordanOp ^ k) e₁ → e₀`.
* **Two eigenvalues of largest modulus** (`rotationOp`, `[[0, -1], [1, 0]]`): the eigenvalues are
  `±i` of modulus `1`, so no `r ≤ 1` satisfies the dominance hypothesis, `(rotationOp ^ k) e₀`
  cycles through `e₀, e₁, -e₀, -e₁`, and `i⁻ᵏ (rotationOp ^ k) e₀` does not converge.
* **Starting in the complementary generalized eigenspaces** (`diag(2, 1)` at `e₁`): the vector
  lies in `⨆ μ ≠ 2, maxGenEigenspace μ`, and `2⁻ᵏ Tᵏ e₁ = 2⁻ᵏ e₁ → 0`, giving limit `u = 0`.
* **Nonzero dominant eigenvalue is needed** (`0` on `ℂ`, `λ = 0`, `r = 1/2`, `v = 1`): every
  hypothesis except `λ ≠ 0` holds and `1 ∉ ⊥`, yet the scaled iterates are `1, 0, 0, …`, forcing
  `u = 0`.
* **Diagonal `3 × 3` operator** (`diag(3, 2, 1)` on `EuclideanSpace ℂ (Fin 3)`): with `λ = 3`,
  the dominance condition holds exactly for `r > 2/3` and non-membership in the complementary
  generalized eigenspaces holds exactly when `v 0 ≠ 0`; the `O(rᵏ)` bound holds for every
  `r ≥ 2/3`.

## Main definitions

* `TauCeti.Examples.PowerIteration.strictnessOp`: `diag(2) ⊕ [[1, 1], [0, 1]]` on `Fin 3 → ℂ`.
* `TauCeti.Examples.PowerIteration.rotationOp`: the quarter-turn `[[0, -1], [1, 0]]` on
  `Fin 2 → ℂ`.

## Main statements

* `TauCeti.Examples.PowerIteration.pow_two_mul_norm_inv_pow_smul_pow_strictnessOp_sub` and
  `TauCeti.Examples.PowerIteration.not_exists_norm_inv_pow_smul_pow_strictnessOp_le_half`: the
  sup-norm error at `r = 1/2` grows as `k 2⁻ᵏ` and is not `O(2⁻ᵏ)`.
* `TauCeti.Examples.PowerIteration.exists_norm_inv_pow_smul_pow_strictnessOp_le`: the error is
  `O(rᵏ)` for every `r > 1/2`.
* `TauCeti.Examples.PowerIteration.tendsto_norm_pow_jordanOp_single_one` and
  `TauCeti.Examples.PowerIteration.not_exists_norm_inv_pow_smul_pow_jordanOp_le`: powers of the
  Jordan block on `e₁` are unbounded.
* `TauCeti.Examples.PowerIteration.not_forall_norm_lt_of_rotationOp` and
  `TauCeti.Examples.PowerIteration.not_tendsto_inv_pow_smul_pow_rotationOp`: the rotation has no
  strictly dominant eigenvalue and its scaled iterates do not converge.
* `TauCeti.Examples.PowerIteration.not_exists_powerIteration_zero`: `λ ≠ 0` cannot be dropped.
* `TauCeti.Examples.PowerIteration.exists_norm_inv_pow_smul_pow_diagThreeTwoOne_le`: power
  iteration for `diag(3, 2, 1)` at `λ = 3`.
-/

public section

open Filter Module Module.End Polynomial Topology
open TauCeti.Examples.DominantSubspace

namespace TauCeti.Examples.PowerIteration

/-! ### Strictness: `diag(2) ⊕ [[1, 1], [0, 1]]` -/

/-- The complex operator `diag(2) ⊕ [[1, 1], [0, 1]]` on `Fin 3 → ℂ` (with the sup norm). -/
def strictnessOp : End ℂ (Fin 3 → ℂ) :=
  !![(2 : ℂ), 0, 0; 0, 1, 1; 0, 0, 1].mulVecLin

/-- Matrix representation of `strictnessOp`. -/
theorem strictnessOp_def :
    strictnessOp = !![(2 : ℂ), 0, 0; 0, 1, 1; 0, 0, 1].mulVecLin :=
  (rfl)

@[simp]
theorem strictnessOp_apply_zero (x : Fin 3 → ℂ) : strictnessOp x 0 = 2 * x 0 := by
  simp [strictnessOp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem strictnessOp_apply_one (x : Fin 3 → ℂ) : strictnessOp x 1 = x 1 + x 2 := by
  simp [strictnessOp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem strictnessOp_apply_two (x : Fin 3 → ℂ) : strictnessOp x 2 = x 2 := by
  simp [strictnessOp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The characteristic polynomial of `strictnessOp` is `(X - 2) (X - 1)²`. -/
theorem charpoly_strictnessOp : strictnessOp.charpoly = (X - C 2) * (X - C 1) ^ 2 := by
  rw [strictnessOp_def, Matrix.charpoly_mulVecLin, Matrix.charpoly_of_isUpperTriangular]
  · simp [Fin.prod_univ_three, sq, mul_assoc]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

/-- The eigenvalues of `strictnessOp` are `2` and `1`. -/
theorem hasEigenvalue_strictnessOp_iff (μ : ℂ) : strictnessOp.HasEigenvalue μ ↔ μ = 2 ∨ μ = 1 := by
  rw [hasEigenvalue_iff_isRoot_charpoly, charpoly_strictnessOp, IsRoot.def]
  simp [sub_eq_zero]

/-- For `strictnessOp` at `λ = 2`, the ratio hypothesis `‖μ‖ < r ‖2‖` holds for all eigenvalues
`μ ≠ 2` exactly when `1 / 2 < r`. -/
theorem forall_hasEigenvalue_lt_strictnessOp_iff (r : ℝ) :
    (∀ μ, strictnessOp.HasEigenvalue μ → μ ≠ 2 → ‖μ‖ < r * ‖(2 : ℂ)‖) ↔ 1 / 2 < r := by
  simp only [hasEigenvalue_strictnessOp_iff]
  constructor
  · intro h
    have h1 := h 1 (.inr rfl) (by norm_num)
    norm_num at h1
    linarith
  · rintro hr μ (rfl | rfl) hne
    · exact (hne rfl).elim
    · norm_num
      linarith

/-- The `2`-eigenspace of `strictnessOp` is the line of `e₀`. -/
theorem eigenspace_strictnessOp_two :
    strictnessOp.eigenspace 2 = ℂ ∙ Pi.single (0 : Fin 3) (1 : ℂ) := by
  ext x
  rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    simp only [strictnessOp_apply_one, strictnessOp_apply_two, Pi.smul_apply, smul_eq_mul] at h1 h2
    have hx2 : x 2 = 0 := by linear_combination -h2
    have hx1 : x 1 = 0 := by linear_combination -(h1) + hx2
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [hx1, hx2]
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp

/-- The eigenvalue `2` of `strictnessOp` is semisimple. -/
theorem maxGenEigenspace_strictnessOp_two :
    strictnessOp.maxGenEigenspace 2 = strictnessOp.eigenspace 2 := by
  have hspan : Submodule.span ℂ (Set.range (Pi.single · (1 : ℂ) : Fin 3 → Fin 3 → ℂ)) = ⊤ := by
    convert (Pi.basisFun ℂ (Fin 3)).span_eq
    ext x
    simp
  have heig (i : Fin 3) :
      Pi.single i (1 : ℂ) ∈ strictnessOp.maxGenEigenspace (![(2 : ℂ), 1, 1] i) := by
    fin_cases i
    · exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (by ext j; fin_cases j <;> simp))
    · exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (by ext j; fin_cases j <;> simp))
    · refine (mem_maxGenEigenspace strictnessOp 1 _).2 ⟨2, ?_⟩
      ext j
      fin_cases j <;> simp [sq]
  have hdom : strictnessOp.dominantSubspace 2 = ℂ ∙ Pi.single (0 : Fin 3) (1 : ℂ) := by
    rw [strictnessOp.dominantSubspace_eq_span_image hspan heig 2]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · rfl
      · norm_num at hi
      · norm_num at hi
    · rintro rfl
      exact ⟨0, by norm_num, rfl⟩
  refine le_antisymm ?_ eigenspace_le_maxGenEigenspace
  calc strictnessOp.maxGenEigenspace 2 ≤ strictnessOp.dominantSubspace 2 :=
        strictnessOp.maxGenEigenspace_le_dominantSubspace (by norm_num)
    _ = strictnessOp.eigenspace 2 := by rw [hdom, eigenspace_strictnessOp_two]

/-- The `k`-th power of `strictnessOp` in coordinates. -/
theorem pow_strictnessOp_apply (k : ℕ) (x : Fin 3 → ℂ) :
    (strictnessOp ^ k) x = ![2 ^ k * x 0, x 1 + (k : ℂ) * x 2, x 2] := by
  induction k with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext i
    fin_cases i <;> simp [pow_succ'] <;> ring

/-- For `v = (1, 0, 1)`, the scaled error `2⁻ᵏ Tᵏ v - e₀` equals `(0, k 2⁻ᵏ, 2⁻ᵏ)`. -/
theorem inv_pow_smul_pow_strictnessOp_sub (k : ℕ) :
    (2 : ℂ)⁻¹ ^ k • (strictnessOp ^ k) ![1, 0, 1] - ![1, 0, 0] =
      ![0, (k : ℂ) * (2 : ℂ)⁻¹ ^ k, (2 : ℂ)⁻¹ ^ k] := by
  rw [pow_strictnessOp_apply]
  ext i
  fin_cases i <;> simp
  ring

/-- In the sup norm on `Fin 3 → ℂ`, `2ᵏ ‖2⁻ᵏ Tᵏ (1, 0, 1) - e₀‖ = k` for every `k ≥ 1`. -/
theorem pow_two_mul_norm_inv_pow_smul_pow_strictnessOp_sub {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ k * ‖(2 : ℂ)⁻¹ ^ k • (strictnessOp ^ k) ![1, 0, 1] - ![1, 0, 0]‖ = k := by
  rw [inv_pow_smul_pow_strictnessOp_sub]
  have hnorm : ‖(![0, (k : ℂ) * (2 : ℂ)⁻¹ ^ k, (2 : ℂ)⁻¹ ^ k] : Fin 3 → ℂ)‖ =
      (k : ℝ) * (2 : ℝ)⁻¹ ^ k := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_) ?_
    · fin_cases i
      · simp
      · simp
      · simp
        nlinarith [Nat.one_le_cast (α := ℝ) |>.2 hk, pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) k]
    · simpa using norm_le_pi_norm (![0, (k : ℂ) * (2 : ℂ)⁻¹ ^ k, (2 : ℂ)⁻¹ ^ k] : Fin 3 → ℂ) 1
  rw [hnorm, inv_pow]
  field_simp

/-- The scaled error of `strictnessOp` from `(1, 0, 1)` is not `O(2⁻ᵏ)`. -/
theorem not_exists_norm_inv_pow_smul_pow_strictnessOp_le_half :
    ¬ ∃ C : ℝ, ∀ k : ℕ,
      ‖(2 : ℂ)⁻¹ ^ k • (strictnessOp ^ k) ![1, 0, 1] - ![1, 0, 0]‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  rintro ⟨C, hC⟩
  set k : ℕ := max 1 (Nat.floor C + 1)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hCk : C < k := (Nat.lt_floor_add_one C).trans_le (by exact_mod_cast le_max_right 1 _)
  have hle := mul_le_mul_of_nonneg_left (hC k) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
  rw [pow_two_mul_norm_inv_pow_smul_pow_strictnessOp_sub hk1] at hle
  have hmul : (2 : ℝ) ^ k * (C * (1 / 2 : ℝ) ^ k) = C := by
    rw [one_div, inv_pow]
    field_simp
  linarith

/-- For every `r > 1 / 2`, power iteration gives `‖2⁻ᵏ Tᵏ (1, 0, 1) - e₀‖ ≤ C rᵏ`. -/
theorem exists_norm_inv_pow_smul_pow_strictnessOp_le {r : ℝ} (hr : 1 / 2 < r) :
    ∃ C : ℝ, ∀ k : ℕ,
      ‖(2 : ℂ)⁻¹ ^ k • (strictnessOp ^ k) ![1, 0, 1] - ![1, 0, 0]‖ ≤ C * r ^ k := by
  set r' : ℝ := min r (3 / 4)
  have hr' : 1 / 2 < r' := lt_min hr (by norm_num)
  have hr'1 : r' < 1 := (min_le_right r _).trans_lt (by norm_num)
  obtain ⟨u, -, -, C, hC⟩ := strictnessOp.exists_norm_inv_pow_smul_pow_apply_sub_le (lam := 2)
    (r := r') (by norm_num) maxGenEigenspace_strictnessOp_two
    ((forall_hasEigenvalue_lt_strictnessOp_iff r').2 hr') ![1, 0, 1]
  have hu_lim : Tendsto (fun k : ℕ ↦ (2 : ℂ)⁻¹ ^ k • (strictnessOp ^ k) ![1, 0, 1]) atTop (𝓝 u) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hC <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) hr'1).const_mul C
  have he_lim :
      Tendsto (fun k : ℕ ↦ (2 : ℂ)⁻¹ ^ k • (strictnessOp ^ k) ![1, 0, 1]) atTop (𝓝 ![1, 0, 0]) := by
    rw [tendsto_pi_nhds]
    intro i
    have hsub (k : ℕ) : ((2 : ℂ)⁻¹ ^ k • (strictnessOp ^ k) ![1, 0, 1]) i =
        (![1, 0, 0] : Fin 3 → ℂ) i +
          (![0, (k : ℂ) * (2 : ℂ)⁻¹ ^ k, (2 : ℂ)⁻¹ ^ k] : Fin 3 → ℂ) i := by
      have := congrFun (inv_pow_smul_pow_strictnessOp_sub k) i
      simp only [Pi.sub_apply] at this
      linear_combination this
    simp_rw [hsub]
    have h2 : Tendsto (fun k : ℕ ↦ ((2 : ℂ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    fin_cases i
    · simp
    · have hk2 : Tendsto (fun k : ℕ ↦ (k : ℂ) * (2 : ℂ)⁻¹ ^ k) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        have h : ∀ k : ℕ, ‖(k : ℂ) * (2 : ℂ)⁻¹ ^ k‖ = (k : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
          simp [one_div]
        simp_rw [h]
        exact tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
      simpa using hk2
    · simpa using h2
  have hu : u = ![1, 0, 0] := tendsto_nhds_unique hu_lim he_lim
  subst hu
  refine ⟨max C 0, fun k ↦ (hC k).trans ?_⟩
  have hle : C * r' ^ k ≤ max C 0 * r' ^ k :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  exact hle.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (min_le_left r _) k) (le_max_right C 0))

/-! ### Semisimplicity: the Jordan block `[[1, 1], [0, 1]]` -/

/-- The eigenvalue `1` of `jordanOp` is not semisimple. -/
theorem maxGenEigenspace_jordanOp_one_ne_eigenspace :
    jordanOp.maxGenEigenspace 1 ≠ jordanOp.eigenspace 1 := by
  rw [maxGenEigenspace_jordanOp_one, eigenspace_jordanOp_one]
  intro h
  have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈
      ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := h ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
  simp at h1

@[simp]
theorem pow_jordanOp_apply_one (k : ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    (jordanOp ^ k) x 1 = x 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, jordanOp_apply_one, ih]

@[simp]
theorem pow_jordanOp_apply_zero (k : ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    (jordanOp ^ k) x 0 = x 0 + (k : ℂ) * x 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, jordanOp_apply_zero, ih, pow_jordanOp_apply_one]
    push_cast
    ring

/-- For the Jordan block `[[1, 1], [0, 1]]`, `(jordanOp ^ k) e₁ = k • e₀ + e₁`. -/
theorem pow_jordanOp_single_one (k : ℕ) :
    (jordanOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      (k : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  ext i
  fin_cases i <;> simp

/-- The iterates `(jordanOp ^ k) e₁` have norms tending to `∞`. -/
theorem tendsto_norm_pow_jordanOp_single_one :
    Tendsto (fun k : ℕ ↦ ‖(jordanOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖)
      atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
  have h0 := PiLp.norm_apply_le ((jordanOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) 0
  simpa using h0

/-- Because `1` is not semisimple, the iterates `(jordanOp ^ k) e₁` satisfy no signed geometric
bound `‖1⁻ᵏ (jordanOp ^ k) e₁ - u‖ ≤ C * r ^ k` for all `k` when `r ≤ 1` (the conclusion of
`Module.End.exists_norm_inv_pow_smul_pow_apply_sub_le` fails for every `r ≤ 1`). -/
theorem not_exists_norm_inv_pow_smul_pow_jordanOp_le {r : ℝ} (hr : r ≤ 1) :
    ¬ ∃ u : EuclideanSpace ℂ (Fin 2), ∃ C : ℝ, ∀ k : ℕ,
      ‖(1 : ℂ)⁻¹ ^ k • (jordanOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) - u‖ ≤
        C * r ^ k := by
  rintro ⟨u, C, hC⟩
  have hlow (k : ℕ) :
      ‖(jordanOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ - ‖u‖ ≤ C * r ^ k := by
    have h := hC k
    simp only [inv_one, one_pow, one_smul] at h
    exact (norm_sub_norm_le _ u).trans h
  rcases le_or_gt 0 r with hr0 | hr0
  · have hbdd : ∀ k : ℕ,
        ‖(jordanOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ ≤ max C 0 + ‖u‖ := fun k ↦ by
      have h1 : C * r ^ k ≤ max C 0 :=
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hr0 k)).trans
          (mul_le_of_le_one_right (le_max_right C 0) (pow_le_one₀ hr0 hr))
      linarith [hlow k]
    obtain ⟨k, hk⟩ := (tendsto_atTop.1 tendsto_norm_pow_jordanOp_single_one
      (max C 0 + ‖u‖ + 1)).exists
    linarith [hbdd k]
  · rcases le_or_gt C 0 with hC0 | hC0
    · have hmul2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
        tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
      obtain ⟨k, hk⟩ := (tendsto_atTop.1
        (tendsto_norm_pow_jordanOp_single_one.comp hmul2) (‖u‖ + 1)).exists
      dsimp only [Function.comp_apply] at hk
      have hpow : 0 ≤ r ^ (2 * k) := by rw [pow_mul]; positivity
      have hnonpos : C * r ^ (2 * k) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hpow
      linarith [hlow (2 * k), hk]
    · have h1 := hC 1
      have hneg : C * r ^ 1 < 0 := by rw [pow_one]; exact mul_neg_of_pos_of_neg hC0 hr0
      linarith [norm_nonneg ((1 : ℂ)⁻¹ ^ 1 •
        (jordanOp ^ 1) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) - u)]

/-- Although `(jordanOp ^ k) e₁` is unbounded, its direction `k⁻¹ • (jordanOp ^ k) e₁` tends to
`e₀`. -/
theorem tendsto_inv_nat_smul_pow_jordanOp_single_one :
    Tendsto (fun k : ℕ ↦ (k : ℂ)⁻¹ • (jordanOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))
      atTop (𝓝 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) := by
  have heq : ∀ᶠ k : ℕ in atTop,
      (k : ℂ)⁻¹ • (jordanOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          (k : ℂ)⁻¹ • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [pow_jordanOp_single_one, smul_add, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add (hinv.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))

/-! ### Two eigenvalues of largest modulus: the rotation `[[0, -1], [1, 0]]` -/

/-- The quarter-turn rotation `[[0, -1], [1, 0]]` on `Fin 2 → ℂ`. -/
def rotationOp : End ℂ (Fin 2 → ℂ) :=
  !![(0 : ℂ), -1; 1, 0].mulVecLin

/-- Matrix representation of `rotationOp`. -/
theorem rotationOp_def : rotationOp = !![(0 : ℂ), -1; 1, 0].mulVecLin :=
  (rfl)

@[simp]
theorem rotationOp_apply_zero (x : Fin 2 → ℂ) : rotationOp x 0 = -x 1 := by
  simp [rotationOp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem rotationOp_apply_one (x : Fin 2 → ℂ) : rotationOp x 1 = x 0 := by
  simp [rotationOp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The characteristic polynomial of `rotationOp` is `(X - i) (X + i)`. -/
theorem charpoly_rotationOp :
    rotationOp.charpoly = (X - C Complex.I) * (X - C (-Complex.I)) := by
  rw [rotationOp_def, Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  have hI : (C Complex.I) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  linear_combination hI

/-- The eigenvalues of `rotationOp` are `i` and `-i`. -/
theorem hasEigenvalue_rotationOp_iff (μ : ℂ) :
    rotationOp.HasEigenvalue μ ↔ μ = Complex.I ∨ μ = -Complex.I := by
  rw [hasEigenvalue_iff_isRoot_charpoly, charpoly_rotationOp, IsRoot.def]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Because both eigenvalues `±i` of `rotationOp` have modulus `1`, no `r ≤ 1` satisfies the
ratio hypothesis of power iteration for either eigenvalue. -/
theorem not_forall_norm_lt_of_rotationOp {lam : ℂ} (hlam : rotationOp.HasEigenvalue lam)
    {r : ℝ} (hr : r ≤ 1) :
    ¬ ∀ μ, rotationOp.HasEigenvalue μ → μ ≠ lam → ‖μ‖ < r * ‖lam‖ := by
  intro h
  have hIne : (-Complex.I : ℂ) ≠ Complex.I := by
    intro heq
    have := congrArg Complex.im heq
    norm_num at this
  rcases (hasEigenvalue_rotationOp_iff lam).1 hlam with rfl | rfl
  · have h1 := h (-Complex.I) ((hasEigenvalue_rotationOp_iff _).2 (.inr rfl)) hIne
    simp at h1
    linarith
  · have h1 := h Complex.I ((hasEigenvalue_rotationOp_iff _).2 (.inl rfl)) hIne.symm
    simp at h1
    linarith

/-- Four applications of `rotationOp` give the identity. -/
theorem pow_four_rotationOp : rotationOp ^ 4 = 1 := by
  ext x i
  fin_cases i <;> simp [pow_succ']

/-- `(rotationOp ^ (4 * k)) e₀ = e₀`. -/
theorem pow_four_mul_rotationOp_single_zero (k : ℕ) :
    (rotationOp ^ (4 * k)) (Pi.single (0 : Fin 2) (1 : ℂ)) = Pi.single (0 : Fin 2) (1 : ℂ) := by
  rw [pow_mul, pow_four_rotationOp, one_pow, one_apply_eq_self]

/-- `(rotationOp ^ (4 * k + 1)) e₀ = e₁`. -/
theorem pow_four_mul_add_one_rotationOp_single_zero (k : ℕ) :
    (rotationOp ^ (4 * k + 1)) (Pi.single (0 : Fin 2) (1 : ℂ)) =
      Pi.single (1 : Fin 2) (1 : ℂ) := by
  rw [pow_succ', mul_apply_eq_comp, pow_four_mul_rotationOp_single_zero]
  ext i
  fin_cases i <;> simp

/-- `(rotationOp ^ (4 * k + 2)) e₀ = -e₀`. -/
theorem pow_four_mul_add_two_rotationOp_single_zero (k : ℕ) :
    (rotationOp ^ (4 * k + 2)) (Pi.single (0 : Fin 2) (1 : ℂ)) =
      -Pi.single (0 : Fin 2) (1 : ℂ) := by
  rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega, pow_succ', mul_apply_eq_comp,
    pow_four_mul_add_one_rotationOp_single_zero]
  ext i
  fin_cases i <;> simp

/-- `(rotationOp ^ (4 * k + 3)) e₀ = -e₁`. -/
theorem pow_four_mul_add_three_rotationOp_single_zero (k : ℕ) :
    (rotationOp ^ (4 * k + 3)) (Pi.single (0 : Fin 2) (1 : ℂ)) =
      -Pi.single (1 : Fin 2) (1 : ℂ) := by
  rw [show 4 * k + 3 = (4 * k + 2) + 1 by omega, pow_succ', mul_apply_eq_comp,
    pow_four_mul_add_two_rotationOp_single_zero]
  ext i
  fin_cases i <;> simp

/-- The scaled power iterates `i⁻ᵏ (rotationOp ^ k) e₀` do not converge. -/
theorem not_tendsto_inv_pow_smul_pow_rotationOp :
    ¬ ∃ u : Fin 2 → ℂ,
      Tendsto (fun k : ℕ ↦ Complex.I⁻¹ ^ k • (rotationOp ^ k) (Pi.single (0 : Fin 2) (1 : ℂ)))
        atTop (𝓝 u) := by
  rintro ⟨u, hu⟩
  have hI4 : Complex.I⁻¹ ^ 4 = 1 := by
    rw [inv_pow, show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
    norm_num
  have hmul4 : Tendsto (fun k : ℕ ↦ 4 * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have heven : Tendsto (fun k : ℕ ↦ Complex.I⁻¹ ^ (4 * k) •
      (rotationOp ^ (4 * k)) (Pi.single (0 : Fin 2) (1 : ℂ))) atTop (𝓝 u) :=
    hu.comp hmul4
  have hodd : Tendsto (fun k : ℕ ↦ Complex.I⁻¹ ^ (4 * k + 1) •
      (rotationOp ^ (4 * k + 1)) (Pi.single (0 : Fin 2) (1 : ℂ))) atTop (𝓝 u) :=
    hu.comp ((tendsto_add_atTop_nat 1).comp hmul4)
  have h0 : ∀ k, Complex.I⁻¹ ^ (4 * k) • (rotationOp ^ (4 * k)) (Pi.single (0 : Fin 2) (1 : ℂ)) =
      Pi.single (0 : Fin 2) (1 : ℂ) := fun k ↦ by
    rw [pow_mul, hI4, one_pow, one_smul, pow_four_mul_rotationOp_single_zero]
  have h1 : ∀ k, Complex.I⁻¹ ^ (4 * k + 1) •
      (rotationOp ^ (4 * k + 1)) (Pi.single (0 : Fin 2) (1 : ℂ)) =
      Complex.I⁻¹ • Pi.single (1 : Fin 2) (1 : ℂ) := fun k ↦ by
    rw [pow_succ', pow_mul, hI4, one_pow, mul_one, pow_four_mul_add_one_rotationOp_single_zero]
  simp_rw [h0] at heven
  simp_rw [h1] at hodd
  have hu0 : u = Pi.single (0 : Fin 2) (1 : ℂ) := tendsto_nhds_unique heven tendsto_const_nhds
  have hu1 : u = Complex.I⁻¹ • Pi.single (1 : Fin 2) (1 : ℂ) :=
    tendsto_nhds_unique hodd tendsto_const_nhds
  have h00 := congrFun (hu0.symm.trans hu1) 0
  simp at h00

/-! ### Starting in the complementary generalized eigenspaces: `diag(2, 1)` -/

/-- For `T = diag(2, 1)`, the vector `e₁` lies in the sum of the generalized eigenspaces of
eigenvalues other than `2`. -/
theorem mem_iSup_maxGenEigenspace_ne_two_diagTwoOne :
    EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈
      ⨆ (μ : ℂ) (_ : μ ≠ 2),
        maxGenEigenspace ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin :
          End ℂ (EuclideanSpace ℂ (Fin 2))) μ := by
  refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by norm_num) ?_)
  refine eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 ?_)
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply]

/-- For `T = diag(2, 1)` and `v = e₁`, the scaled power iterates are `2⁻ᵏ • e₁`. -/
theorem inv_pow_smul_pow_diagTwoOne_single_one (k : ℕ) :
    (2 : ℂ)⁻¹ ^ k • ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin ^ k)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      (2 : ℂ)⁻¹ ^ k • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rw [← Matrix.toLpLin_pow, Matrix.diagonal_pow]
  congr 1
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply]

/-- For `T = diag(2, 1)` and `v = e₁`, the scaled power iterates `2⁻ᵏ Tᵏ e₁` converge to `0`. -/
theorem tendsto_inv_pow_smul_pow_diagTwoOne_single_one :
    Tendsto (fun k : ℕ ↦ (2 : ℂ)⁻¹ ^ k • ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin ^ k)
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) atTop (𝓝 0) := by
  simp_rw [inv_pow_smul_pow_diagTwoOne_single_one]
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (2 : ℂ)⁻¹)
    (by norm_num)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))

/-- Applying power iteration to `diag(2, 1)` at `λ = 2` and `v = e₁` yields the limit `u = 0`. -/
example :
    ∃ u ∈ eigenspace ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 2))) 2,
      u = 0 ∧ ∃ C : ℝ, ∀ k : ℕ,
        ‖(2 : ℂ)⁻¹ ^ k • ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin ^ k)
            (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) - u‖ ≤ C * (3 / 4 : ℝ) ^ k := by
  set T : End ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin with hT
  have hss : T.maxGenEigenspace 2 = T.eigenspace 2 := by
    rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.maxGenEigenspace_toLin_diagonal_eq_eigenspace]
  have hr : ∀ μ, T.HasEigenvalue μ → μ ≠ 2 → ‖μ‖ < (3 / 4 : ℝ) * ‖(2 : ℂ)‖ := by
    intro μ hμ hne
    rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal, hasEigenvalue_toLin_diagonal_iff,
      Fin.exists_fin_two] at hμ
    rcases hμ with rfl | rfl
    · exact (hne rfl).elim
    · norm_num
  obtain ⟨u, hu, hiff, C, hC⟩ := T.exists_norm_inv_pow_smul_pow_apply_sub_le (lam := 2)
    (r := 3 / 4) (by norm_num) hss hr (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  exact ⟨u, hu, not_ne_iff.1 (mt hiff.1 (not_not.2 mem_iSup_maxGenEigenspace_ne_two_diagTwoOne)),
    C, hC⟩

/-! ### `λ ≠ 0` is needed: `T = 0` on `ℂ` -/

/-- For `T = 0` on `ℂ`, the scaled iterates at `λ = 0` and `v = 1` are `1, 0, 0, …`. -/
theorem inv_pow_smul_pow_zero_apply_one (k : ℕ) :
    (0 : ℂ)⁻¹ ^ k • ((0 : End ℂ ℂ) ^ k) (1 : ℂ) = if k = 0 then 1 else 0 := by
  cases k <;> simp

/-- For `T = 0` on `ℂ` with `λ = 0`, `r = 1/2` and `v = 1`, every hypothesis of power iteration
except `λ ≠ 0` holds, yet the conclusion fails: any `u` with `‖0⁻ᵏ 0ᵏ 1 - u‖ ≤ C (1/2)ᵏ` must
be `0`, while `1` does not lie in `⨆ μ ≠ 0, maxGenEigenspace 0 μ = ⊥`. -/
theorem not_exists_powerIteration_zero :
    (0 : End ℂ ℂ).maxGenEigenspace 0 = (0 : End ℂ ℂ).eigenspace 0 ∧
      (∀ μ, (0 : End ℂ ℂ).HasEigenvalue μ → μ ≠ 0 → ‖μ‖ < (1 / 2 : ℝ) * ‖(0 : ℂ)‖) ∧
      ((1 : ℂ) ∉ ⨆ (μ : ℂ) (_ : μ ≠ 0), (0 : End ℂ ℂ).maxGenEigenspace μ) ∧
      ¬ ∃ u ∈ (0 : End ℂ ℂ).eigenspace 0,
        (u ≠ 0 ↔ (1 : ℂ) ∉ ⨆ (μ : ℂ) (_ : μ ≠ 0), (0 : End ℂ ℂ).maxGenEigenspace μ) ∧
        ∃ C : ℝ, ∀ k : ℕ,
          ‖(0 : ℂ)⁻¹ ^ k • ((0 : End ℂ ℂ) ^ k) (1 : ℂ) - u‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  have heig : (0 : End ℂ ℂ).eigenspace 0 = ⊤ := by simp [eigenspace_zero]
  have hss : (0 : End ℂ ℂ).maxGenEigenspace 0 = (0 : End ℂ ℂ).eigenspace 0 :=
    le_antisymm (heig ▸ le_top) eigenspace_le_maxGenEigenspace
  have hr : ∀ μ, (0 : End ℂ ℂ).HasEigenvalue μ → μ ≠ 0 → ‖μ‖ < (1 / 2 : ℝ) * ‖(0 : ℂ)‖ := by
    intro μ hμ hne
    rw [hasEigenvalue_iff, zero_eigenspace_eq_bot hne] at hμ
    exact (hμ rfl).elim
  have hbot : (⨆ (μ : ℂ) (_ : μ ≠ 0), (0 : End ℂ ℂ).maxGenEigenspace μ) = ⊥ := by
    refine le_antisymm (iSup₂_le fun μ hμ x hx ↦ ?_) bot_le
    obtain ⟨n, hn⟩ := (mem_maxGenEigenspace (0 : End ℂ ℂ) μ x).1 hx
    have hpow : ((0 : End ℂ ℂ) - μ • 1) ^ n = (-μ) ^ n • (1 : End ℂ ℂ) := by
      rw [zero_sub, ← neg_smul, smul_pow, one_pow]
    rw [hpow, LinearMap.smul_apply, one_apply_eq_self, smul_eq_zero] at hn
    exact (Submodule.mem_bot ℂ).2 (hn.resolve_left (pow_ne_zero n (neg_ne_zero.2 hμ)))
  have hv : (1 : ℂ) ∉ ⨆ (μ : ℂ) (_ : μ ≠ 0), (0 : End ℂ ℂ).maxGenEigenspace μ := by
    rw [hbot]
    simp
  refine ⟨hss, hr, hv, ?_⟩
  rintro ⟨u, -, hiff, C, hC⟩
  have hu0 : u = 0 := by
    have hlim : Tendsto (fun k : ℕ ↦ (0 : ℂ)⁻¹ ^ k • ((0 : End ℂ ℂ) ^ k) (1 : ℂ)) atTop (𝓝 u) :=
      tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hC <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul C
    have hzero : Tendsto (fun k : ℕ ↦ (0 : ℂ)⁻¹ ^ k • ((0 : End ℂ ℂ) ^ k) (1 : ℂ)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop 1] with k hk
        simp [Nat.ne_of_gt hk]
    exact tendsto_nhds_unique hlim hzero
  exact hiff.2 hv hu0

/-! ### Diagonal `3 × 3` example: `diag(3, 2, 1)` at `λ = 3` -/

/-- For `T = diag(3, 2, 1)` on `ℂ³` and `λ = 3`, the ratio condition `‖μ‖ < r ‖3‖` for all
eigenvalues `μ ≠ 3` holds exactly when `2 / 3 < r`. -/
theorem forall_hasEigenvalue_lt_diagThreeTwoOne_iff (r : ℝ) :
    (∀ μ, HasEigenvalue ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) μ →
      μ ≠ 3 → ‖μ‖ < r * ‖(3 : ℂ)‖) ↔ 2 / 3 < r := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, hasEigenvalue_toLin_diagonal_iff]
  constructor
  · intro h
    have h2 := h 2 ⟨1, rfl⟩ (by norm_num)
    norm_num at h2
    linarith
  · rintro hr μ ⟨i, rfl⟩ hne
    fin_cases i
    · exact (hne rfl).elim
    · norm_num; linarith
    · norm_num; linarith

/-- For `T = diag(3, 2, 1)` on `ℂ³`, a vector lies outside the sum of the generalized eigenspaces
of eigenvalues other than `3` exactly when its zeroth coordinate is nonzero. -/
theorem notMem_iSup_maxGenEigenspace_ne_three_diagThreeTwoOne_iff
    (v : EuclideanSpace ℂ (Fin 3)) :
    v ∉ (⨆ (μ : ℂ) (_ : μ ≠ 3),
        maxGenEigenspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
          End ℂ (EuclideanSpace ℂ (Fin 3))) μ) ↔ v 0 ≠ 0 := by
  set T : End ℂ (EuclideanSpace ℂ (Fin 3)) :=
    (Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin with hT
  have hmem : v ∈ (⨆ (μ : ℂ) (_ : μ ≠ 3), T.maxGenEigenspace μ) ↔ v 0 = 0 := by
    constructor
    · intro hv
      have hle : (⨆ (μ : ℂ) (_ : μ ≠ 3), T.maxGenEigenspace μ) ≤
          LinearMap.ker (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℂ) 0).toLinearMap := by
        refine iSup₂_le fun μ hμ x hx ↦ ?_
        rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal,
          Matrix.maxGenEigenspace_toLin_diagonal_eq_eigenspace, mem_eigenspace_iff] at hx
        have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 0) hx
        simp only [← Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, PiLp.proj_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0 ⊢
        exact (mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hμ)) (by linear_combination h0))
      exact hle hv
    · intro hv0
      have hv : v = v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℂ) +
          v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℂ) := by
        ext i
        fin_cases i <;> simp [hv0]
      rw [hv]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem
          (by norm_num) (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 ?_))))
        ext i; fin_cases i <;> simp [hT, Matrix.toLpLin_apply]
      · refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem
          (by norm_num) (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 ?_))))
        ext i; fin_cases i <;> simp [hT, Matrix.toLpLin_apply]
  exact hmem.not

/-- Power iteration for `diag(3, 2, 1)` on `ℂ³` at `λ = 3` gives an `O(rᵏ)` error to a vector `u`
of the `3`-eigenspace for every `r ≥ 2 / 3`, with `u ≠ 0` exactly when `v 0 ≠ 0`. For `r > 2 / 3`
this is an instance of `Module.End.exists_norm_inv_pow_smul_pow_apply_sub_le`. -/
theorem exists_norm_inv_pow_smul_pow_diagThreeTwoOne_le {r : ℝ} (hr : 2 / 3 ≤ r)
    (v : EuclideanSpace ℂ (Fin 3)) :
    ∃ u ∈ eigenspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) 3,
      (u ≠ 0 ↔ v 0 ≠ 0) ∧
      ∃ C : ℝ, ∀ k : ℕ,
        ‖(3 : ℂ)⁻¹ ^ k • ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin ^ k) v - u‖ ≤
          C * r ^ k := by
  set T : End ℂ (EuclideanSpace ℂ (Fin 3)) :=
    (Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin with hT
  rcases hr.lt_or_eq with hrlt | rfl
  · have hss : T.maxGenEigenspace 3 = T.eigenspace 3 := by
      rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        Matrix.maxGenEigenspace_toLin_diagonal_eq_eigenspace]
    obtain ⟨u, hu, hiff, C, hC⟩ := T.exists_norm_inv_pow_smul_pow_apply_sub_le (lam := 3) (r := r)
      (by norm_num) hss ((forall_hasEigenvalue_lt_diagThreeTwoOne_iff r).2 hrlt) v
    exact ⟨u, hu, hiff.trans (notMem_iSup_maxGenEigenspace_ne_three_diagThreeTwoOne_iff v), C, hC⟩
  · refine ⟨v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ), mem_eigenspace_iff.2 ?_, by simp,
      ‖v‖, fun k ↦ le_of_sq_le_sq ?_ (by positivity)⟩
    · ext i; fin_cases i <;> simp [hT, Matrix.toLpLin_apply, mul_comm]
    · rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul,
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hcoord (i : Fin 3) :
          ((3 : ℂ)⁻¹ ^ k • (T ^ k) v - v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) i =
            ((3 : ℂ)⁻¹ * ![(3 : ℂ), 2, 1] i) ^ k * v i - if i = 0 then v 0 else 0 := by
        rw [hT, ← Matrix.toLpLin_pow, Matrix.diagonal_pow]
        simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, mul_pow, mul_assoc]
      have h0 : ‖((3 : ℂ)⁻¹ * 3) ^ k * v 0 - v 0‖ ^ 2 = 0 := by norm_num
      have h1 : ‖((3 : ℂ)⁻¹ * 2) ^ k * v 1 - 0‖ ^ 2 = ‖v 1‖ ^ 2 * ((2 / 3 : ℝ) ^ k) ^ 2 := by
        rw [sub_zero, norm_mul, norm_pow, norm_mul, norm_inv]
        norm_num [div_eq_inv_mul]; ring
      have h2 : ‖((3 : ℂ)⁻¹ * 1) ^ k * v 2 - 0‖ ^ 2 ≤ ‖v 2‖ ^ 2 * ((2 / 3 : ℝ) ^ k) ^ 2 := by
        rw [sub_zero, norm_mul, norm_pow, norm_mul, norm_inv, mul_pow]
        have hle : ((1 / 3 : ℝ) ^ k) ^ 2 ≤ ((2 / 3 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k) 2
        norm_num; nlinarith [sq_nonneg ‖v 2‖]
      simp only [hcoord, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte, Matrix.cons_val_one,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Matrix.cons_val, Fin.reduceEq]
      nlinarith [sq_nonneg (‖v 0‖ * (2 / 3 : ℝ) ^ k)]

end TauCeti.Examples.PowerIteration
