/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Checks for symmetric hyperbolicity

For the system with time coefficient the identity and all other coefficients zero, the
lower bound can be taken to be one. When there is an unknown, a zero time coefficient
cannot have a positive lower bound. The system with the identity time coefficient admits
every sufficiently smooth time-independent profile as a classical solution. Scalar
transport with unit spatial coefficient admits speed one.

Further checks:

* The one-dimensional wave equation as the system with `A⁰ = 1` and `A¹ = [[0, -1], [-1, 0]]`:
  it is symmetric hyperbolic with constant `1` and has speed `1`.
* The Jordan block `A¹ = [[0, 1], [0, 0]]` has no symmetrizer: if `A⁰ A¹` is symmetric, then
  `A⁰` is not positive definite.
* With `A⁰ = 1`, `Aʲ = B = 0` and `N ≥ 1` the lower bound `λ` is admissible exactly when
  `0 < λ ≤ 1`.
* Junk values: `matDt` of `|t| • 1` at `t = 0` is `0`.
* For `T < 0` the slab `Icc 0 T ×ˢ univ` is empty and every function is a classical solution.
* Transport `∂ₜu + a ∂ₓu = 0`: `u(t, x) = u₀(x − a t)` is a classical solution for `u₀` of class
  `C¹`, and the least speed is `|a|`.
* `matDt` and `matDx` of `M(t, x) = t x₁ • [[0, 1], [1, 0]]` on `ℝ × ℝ²`.
* The product rule for `matDt` for `P(t) = diag(t, 1)` at `t = 1`, and `matDt P · matDt P ≠
  matDt (P · P)`.
* `u(t, x) = |x − t|` is not a classical solution: `uncurry u` is not `C¹`.
* The wave equation in `n` space dimensions: `Σⱼ dⱼ Aʲ` has eigenvalues `±‖d‖` and `0`.
-/

open Matrix Set TauCeti.SymmetricHyperbolic
open scoped ContDiff

example (n N : ℕ) :
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N).IsSymmetricHyperbolic 1 := by
  refine (LinearSystem.isSymmetricHyperbolic_iff _ _).mpr
    ⟨zero_lt_one, fun _ _ ↦ ⟨isSymm_one, fun _ ↦ isSymm_zero, ?_⟩⟩
  intro ξ
  simp

example (n N : ℕ) (i : Fin N) (c : ℝ) :
    ¬ (⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N).IsSymmetricHyperbolic c := by
  intro hS
  obtain ⟨hc, h⟩ := (LinearSystem.isSymmetricHyperbolic_iff _ _).mp hS
  have hle := (h 0 0).2.2 (Pi.single i (1 : ℝ))
  exact hc.not_ge (by simpa using hle)

example {n N : ℕ} (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    (hg : ContDiff ℝ 1 g) :
    LinearSystem.IsClassicalSolution (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N)
      (fun _ _ ↦ 0) T (fun _ x ↦ g x) := by
  apply (LinearSystem.isClassicalSolution_iff _ _ _ _).mpr
  refine ⟨(hg.comp contDiff_snd).contDiffOn, ?_⟩
  intro t _ x
  simp [LinearSystem.apply_def]

example {n N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (a b : Fin N) :
    matDt (fun _ _ ↦ M) t x a b = 0 ∧ matDx (fun _ _ ↦ M) j t x a b = 0 := by
  simp

example :
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ ↦ 0⟩ : LinearSystem 1 1).IsPropagationSpeed 1 := by
  apply (LinearSystem.isPropagationSpeed_iff _ 1).mpr
  refine ⟨zero_le_one, ?_⟩
  intro t x direction hd v
  have hcoord : |direction 0| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le direction (0 : Fin 1)).trans hd
  have hv : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_self_star_nonneg v
  dsimp only
  simp only [Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, abs_mul, abs_of_nonneg hv, one_mul]
  exact mul_le_of_le_one_left hv hcoord

example {S : LinearSystem 1 1} {F u v : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ}
    {T T' : ℝ} (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution F T v)
    (hT : T' ≤ T) : S.IsClassicalSolution 0 T' (fun t x ↦ u t x - v t x) :=
  (hu.sub_of_same_source hv).mono hT

/-- The wave equation in one space dimension as a first-order system for `(w_t, w_x)`. -/
example : (⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, -1; -1, 0], fun _ _ ↦ 0⟩ :
    LinearSystem 1 2).IsSymmetricHyperbolic 1 ∧
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, -1; -1, 0], fun _ _ ↦ 0⟩ :
      LinearSystem 1 2).IsPropagationSpeed 1 := by
  have hS : (⟨fun _ _ ↦ 1, fun _ _ _ ↦ !![0, -1; -1, 0], fun _ _ ↦ 0⟩ :
      LinearSystem 1 2).IsSymmetricHyperbolic 1 :=
    (LinearSystem.isSymmetricHyperbolic_iff _ _).mpr
      ⟨one_pos, fun _ _ ↦ ⟨isSymm_one,
        fun _ ↦ IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun ξ ↦ by simp⟩⟩
  have hA : ∀ ξ : Fin 2 → ℝ, |ξ ⬝ᵥ (!![(0 : ℝ), -1; -1, 0] *ᵥ ξ)| ≤ 1 * (ξ ⬝ᵥ ξ) := by
    intro ξ
    have hq : ξ ⬝ᵥ (!![(0 : ℝ), -1; -1, 0] *ᵥ ξ) = -2 * (ξ 0 * ξ 1) := by
      simp [dotProduct, Fin.sum_univ_two, mulVec]
      ring
    have hξ : ξ ⬝ᵥ ξ = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      ring
    rw [hq, hξ, one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg (ξ 0 - ξ 1), sq_nonneg (ξ 0 + ξ 1)]
  exact ⟨hS, by simpa using hS.isPropagationSpeed_of_bound zero_le_one fun _ _ _ ↦ hA⟩

/-- The Jordan block has no symmetrizer. -/
example (A0 : Matrix (Fin 2) (Fin 2) ℝ) (hsym : (A0 * !![0, 1; 0, 0]).IsSymm) :
    ¬ A0.PosDef := by
  intro hA
  have h00 : A0 0 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using (hsym.apply 0 1).symm
  exact (hA.diag_pos (i := 0)).ne' h00

/-- With `A⁰ = 1`, `Aʲ = B = 0` and at least one unknown, the admissible lower bounds are exactly
`0 < λ ≤ 1`. -/
example (n N : ℕ) (hN : 0 < N) (c : ℝ) :
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N).IsSymmetricHyperbolic c ↔
      0 < c ∧ c ≤ 1 := by
  rw [LinearSystem.isSymmetricHyperbolic_iff]
  constructor
  · rintro ⟨hc, h⟩
    have := (h 0 0).2.2 (Pi.single ⟨0, hN⟩ 1)
    exact ⟨hc, by simpa using this⟩
  · rintro ⟨hc, hc1⟩
    refine ⟨hc, fun _ _ ↦ ⟨isSymm_one, fun _ ↦ isSymm_zero, fun ξ ↦ ?_⟩⟩
    have hξ : 0 ≤ ξ ⬝ᵥ ξ := by simpa only [star_trivial] using dotProduct_self_star_nonneg ξ
    simpa using mul_le_of_le_one_left hξ hc1

/-- `matDt` takes Mathlib's junk value `0` where the coefficient is not differentiable. -/
example (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    matDt (fun t _ ↦ |t| • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 x = 0 := by
  ext a b
  simp only [matDt_apply, Matrix.smul_apply, smul_eq_mul]
  rw [deriv_mul_const_field, deriv_abs_zero, zero_mul, Matrix.zero_apply]

/-- For `T < 0` every function is a classical solution. -/
example {n N : ℕ} (S : LinearSystem n N) (F u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ))
    {T : ℝ} (hT : T < 0) : S.IsClassicalSolution F T u := by
  refine (LinearSystem.isClassicalSolution_iff _ _ _ _).mpr ⟨?_, fun t ht ↦ ?_⟩
  · rw [Icc_eq_empty (not_le.mpr hT), empty_prod]
    exact contDiffOn_empty
  · exact absurd (ht.1.trans ht.2) (not_lt.mpr hT.le)

/-! ### Transport -/

/-- For `u₀` of class `C¹`, `u(t, x) = u₀(x − a t)` is a classical solution of transport. -/
example (a T : ℝ) (u₀ : ℝ → Fin 1 → ℝ) (hu₀ : ContDiff ℝ 1 u₀) :
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ a • 1, fun _ _ ↦ 0⟩ : LinearSystem 1 1).IsClassicalSolution 0 T
      (fun t x ↦ u₀ (x 0 - a * t)) := by
  have h0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
  have hlin : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 - a * p.1 :=
    h0.sub (contDiff_const.mul contDiff_fst)
  refine (LinearSystem.isClassicalSolution_iff _ _ _ _).mpr
    ⟨(hu₀.comp hlin).contDiffOn, fun t _ x ↦ ?_⟩
  have hd := (hu₀.differentiable one_ne_zero (x 0 - a * t)).hasDerivAt
  have hin : HasDerivAt (fun s ↦ x 0 - a * s) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_sub (x 0)
  have ht : HasDerivAt (fun s ↦ u₀ (x 0 - a * s)) ((-a) • deriv u₀ (x 0 - a * t)) t :=
    hd.scomp t hin
  have hin' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - a * t)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const _
  have hx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ u₀ (y 0 - a * t)) _ x :=
    hd.hasFDerivAt.comp x hin'
  rw [LinearSystem.apply_def, ht.deriv, hx.fderiv]
  ext i
  simp [Matrix.smul_mulVec]

/-- The least speed of transport with speed `a` is `|a|`. -/
example (a c : ℝ) :
    (⟨fun _ _ ↦ 1, fun _ _ _ ↦ a • 1, fun _ _ ↦ 0⟩ : LinearSystem 1 1).IsPropagationSpeed c ↔
      |a| ≤ c := by
  simp only [LinearSystem.isPropagationSpeed_iff, Fin.sum_univ_one, smul_smul,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
  constructor
  · rintro ⟨-, h⟩
    simpa using h 0 0 (EuclideanSpace.single 0 1) (by simp) ![1]
  · intro hc
    refine ⟨(abs_nonneg a).trans hc, fun _ _ direction hdir ξ ↦ ?_⟩
    have hd : |direction 0| ≤ 1 := by
      simpa using (PiLp.norm_apply_le direction 0).trans hdir
    have hξ : 0 ≤ ξ ⬝ᵥ ξ := by simpa only [star_trivial] using dotProduct_self_star_nonneg ξ
    rw [abs_of_nonneg hξ]
    have : |direction 0| * |a| ≤ c := by nlinarith [abs_nonneg a, abs_nonneg (direction 0)]
    exact mul_le_mul_of_nonneg_right this hξ

/-! ### Entrywise derivatives -/

/-- `matDt` and `matDx` of `M(t, x) = t x₁ • [[0, 1], [1, 0]]` on `ℝ × ℝ²`. -/
example (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    matDt (fun s y ↦ (s * y 0) • !![(0 : ℝ), 1; 1, 0]) t x = x 0 • !![0, 1; 1, 0] ∧
      matDx (fun s y ↦ (s * y 0) • !![(0 : ℝ), 1; 1, 0]) 0 t x = t • !![0, 1; 1, 0] ∧
      matDx (fun s y ↦ (s * y 0) • !![(0 : ℝ), 1; 1, 0]) 1 t x = 0 := by
  have hx (c : ℝ) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ t * y 0 * c)
      (c • t • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul t).mul_const c
  have ht (c : ℝ) : HasDerivAt (fun s ↦ s * x 0 * c) (x 0 * c) t := by
    simpa using ((hasDerivAt_id t).mul_const (x 0)).mul_const c
  refine ⟨?_, ?_, ?_⟩ <;> ext a b
  · simp only [matDt_apply, Matrix.smul_apply, smul_eq_mul]
    rw [(ht _).deriv]
  · simp only [matDx_apply, Matrix.smul_apply, smul_eq_mul]
    rw [(hx _).fderiv]
    simp [mul_comm]
  · simp only [matDx_apply, Matrix.smul_apply, smul_eq_mul]
    rw [(hx _).fderiv]
    simp

/-- The product rule for `matDt`, for `P(t) = diag(t, 1)` at `t = 1`: `matDt (P P)` is
`diag(2, 0) = matDt P P + P matDt P`, while `matDt P matDt P = diag(1, 0)`. -/
example (x : EuclideanSpace ℝ (Fin 1)) :
    matDt (fun s _ ↦ diagonal ![s, 1] * diagonal ![s, 1]) 1 x = diagonal ![2, 0] ∧
      matDt (fun s (_ : EuclideanSpace ℝ (Fin 1)) ↦ diagonal ![s, 1]) 1 x * diagonal ![1, 1] +
          diagonal ![1, 1] * matDt (fun s (_ : EuclideanSpace ℝ (Fin 1)) ↦ diagonal ![s, 1]) 1 x =
        diagonal ![2, 0] ∧
      matDt (fun s (_ : EuclideanSpace ℝ (Fin 1)) ↦ diagonal ![s, 1]) 1 x *
          matDt (fun s (_ : EuclideanSpace ℝ (Fin 1)) ↦ diagonal ![s, 1]) 1 x =
        diagonal ![1, 0] := by
  have hP : matDt (fun s (_ : EuclideanSpace ℝ (Fin 1)) ↦ diagonal ![s, 1]) 1 x =
      diagonal ![1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [matDt_apply]
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> norm_num [matDt_apply, diagonal_mul_diagonal]
  · rw [hP, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add]
    congr 1
    ext i
    fin_cases i <;> norm_num
  · rw [hP, diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> norm_num

/-! ### Non-classical solutions -/

/-- `u(t, x) = |x − t|` is not a classical solution on `[0, T]` for `0 < T`, of any system: it is
not `C¹` along the line `x = t`. -/
example (S : LinearSystem 1 1) (F : ℝ → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ)) {T : ℝ}
    (hT : 0 < T) : ¬ S.IsClassicalSolution F T (fun t x ↦ fun _ ↦ |x 0 - t|) := by
  intro hu
  set x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (T / 2)
  have hmem : (T / 2, x₀) ∈ Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    ⟨⟨by positivity, by linarith⟩, mem_univ _⟩
  have hd := hu.differentiableAt_uncurry hmem.1 x₀
  have hs := (TauCeti.hasDerivAt_slice_left hd).differentiableAt
  have h0 : DifferentiableAt ℝ (fun s ↦ |x₀ 0 - s|) (T / 2) := by
    simpa using differentiableAt_pi.1 hs 0
  -- Change of variable `s = T / 2 - r`, moving the kink at `s = T / 2` to `r = 0`.
  have habs : DifferentiableAt ℝ (fun r : ℝ ↦ |x₀ 0 - (T / 2 - r)|) 0 := by
    rwa [differentiableAt_comp_const_sub (f := fun s ↦ |x₀ 0 - s|), sub_zero]
  refine not_differentiableAt_abs_zero ?_
  simpa [x₀] using habs

/-! ### The wave equation in `n` space dimensions -/

/-- For the wave equation in `n` space dimensions, written for `u = (w_t, ∇w) ∈ ℝ^{n+1}` with `Aʲ`
having entries `-1` at `(0, j + 1)` and `(j + 1, 0)`, the matrix `Σⱼ dⱼ Aʲ` has the eigenvectors
`(‖d‖, -d)` and `(‖d‖, d)` with eigenvalues `‖d‖` and `-‖d‖`, and every `(0, w)` with `w ⊥ d` is in
its kernel. -/
example (n : ℕ) (d : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) (hw : ∑ j, d j * w j = 0) :
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      ∑ j : Fin n, d j • -(single 0 j.succ 1 + single j.succ 0 1)
    M *ᵥ Fin.cons ‖d‖ (fun j ↦ -d j) = ‖d‖ • Fin.cons ‖d‖ (fun j ↦ -d j) ∧
      M *ᵥ Fin.cons ‖d‖ (fun j ↦ d j) = -‖d‖ • Fin.cons ‖d‖ (fun j ↦ d j) ∧
      M *ᵥ Fin.cons 0 w = 0 := by
  intro M
  have hM (v : Fin (n + 1) → ℝ) :
      M *ᵥ v = Fin.cons (-∑ j, d j * v j.succ) (fun k ↦ -(d k * v 0)) := by
    simp only [M, sum_mulVec, Matrix.smul_mulVec, neg_mulVec, add_mulVec, single_mulVec]
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [fun x : Fin n ↦ (Fin.succ_ne_zero x).symm]
    · simp [Function.update_apply, Fin.succ_ne_zero]
  have hnorm : ∑ j, d j * d j = ‖d‖ * ‖d‖ := by
    rw [← sq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [sq]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hM] <;> ext i <;> refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [hnorm]
  · simp [mul_comm]
  · simp [hnorm]
  · simp [mul_comm]
  · simp [hw]
  · simp
