/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Contraction
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.SemiconjBy
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import TauCeti.Analysis.Normed.Operator.Completion
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Von Neumann's inequality

For a contraction `V` on a complex inner product space `H` (not necessarily complete) and a
complex polynomial `p`, `‖p(V)‖ ≤ sup_{|z| ≤ 1} |p(z)|` (von Neumann's inequality).

The proof goes through Egervary's finite unitary power dilation. With the defect operators
`D = √(1 - V⋆V)` and `D⋆ = √(1 - VV⋆)`, which satisfy `V D = D⋆ V`, the operator
`ContinuousLinearMap.egervaryDilation V m` on the Hilbert direct sum `H^{m+2}` sends `x` to
`(V x₀ + D⋆ x_{m+1}, D x₀ - V⋆ x_{m+1}, x₁, …, x_m)`. For a contraction `V` it is unitary
(`ContinuousLinearMap.egervaryDilation_mem_unitary`), and for `k ≤ m + 1` the first coordinate of
`U^k (h, 0, …, 0)` is `V^k h` (`ContinuousLinearMap.egervaryDilation_pow_single_zero`). So `p(V)` is
a compression of `p(U)` for `m + 1 ≥ deg p`, and `‖p(U)‖ ≤ sup_{|z| = 1} |p(z)|` because the
spectrum of the unitary `U` lies on the unit circle (`Unitary.norm_aeval_le`). The dilation is
built on a Hilbert space; an incomplete `H` is first replaced by its completion, to which `V`
extends with the same norm.

## Main definitions

* `ContinuousLinearMap.egervaryDilation V m`: Egervary's dilation of `V` on `H^{m+2}`.

## Main statements

* `ContinuousLinearMap.egervaryDilation_mem_unitary`: the dilation of a contraction is unitary.
* `ContinuousLinearMap.aeval_egervaryDilation_single_zero`: `p(V) h` is the first coordinate of
  `p(U) (h, 0, …, 0)` when `deg p ≤ m + 1`.
* `ContinuousLinearMap.norm_aeval_le_of_forall_norm_eq_one`: if `|p(z)| ≤ c` on the unit circle,
  then `‖p(V)‖ ≤ c` for every contraction `V`.
* `ContinuousLinearMap.norm_aeval_le_of_norm_le_one`: **von Neumann's inequality**,
  `‖p(V)‖ ≤ sup_{|z| ≤ 1} |p(z)|`.

## References

* J. von Neumann, *Eine Spektraltheorie fuer allgemeine Operatoren eines unitaeren Raumes*,
  Math. Nachr. 4 (1951), 258-281.
* E. Egervary, *On the contractive linear transformations of n-dimensional vector space*,
  Acta Sci. Math. (Szeged) 15 (1954), 178-182.
-/

public section

noncomputable section

open Polynomial Metric

namespace ContinuousLinearMap

section Dilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Egervary's dilation** of an operator `V` on `H`: the operator on the Hilbert direct sum
`H^{m+2}` sending `x` to `(V x₀ + D⋆ x_{m+1}, D x₀ - V⋆ x_{m+1}, x₁, …, x_m)` (the last block is
empty for `m = 0`), with `D = √(1 - V⋆V)` and `D⋆ = √(1 - VV⋆)`; for `‖V‖ > 1` these square roots
are the junk value `0`. For a contraction `V` it is unitary
(`ContinuousLinearMap.egervaryDilation_mem_unitary`) and its powers up to `m + 1` compress to
those of `V` (`ContinuousLinearMap.egervaryDilation_pow_single_zero`). -/
def egervaryDilation (V : H →L[ℂ] H) (m : ℕ) :
    PiLp 2 (fun _ : Fin (m + 2) => H) →L[ℂ] PiLp 2 (fun _ : Fin (m + 2) => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m + 2) => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (Fin.cons
      (V ∘L PiLp.proj 2 _ 0 + CFC.sqrt (1 - V * star V) ∘L PiLp.proj 2 _ (Fin.last (m + 1)))
      (Fin.cons
        (CFC.sqrt (1 - star V * V) ∘L PiLp.proj 2 _ 0 - star V ∘L PiLp.proj 2 _ (Fin.last (m + 1)))
        fun j : Fin m => PiLp.proj 2 (fun _ : Fin (m + 2) => H) j.succ.castSucc))

variable (V : H →L[ℂ] H) (m : ℕ)

/-- The first coordinate of Egervary's dilation. -/
@[simp]
theorem egervaryDilation_apply_zero (x : PiLp 2 (fun _ : Fin (m + 2) => H)) :
    egervaryDilation V m x 0 = V (x 0) + CFC.sqrt (1 - V * star V) (x (Fin.last (m + 1))) := by
  simp [egervaryDilation]

/-- The second coordinate of Egervary's dilation. -/
@[simp]
theorem egervaryDilation_apply_one (x : PiLp 2 (fun _ : Fin (m + 2) => H)) :
    egervaryDilation V m x 1 = CFC.sqrt (1 - star V * V) (x 0) - star V (x (Fin.last (m + 1))) := by
  simp [egervaryDilation]

/-- The remaining coordinates of Egervary's dilation shift those of the argument. -/
@[simp]
theorem egervaryDilation_apply_succ_succ (x : PiLp 2 (fun _ : Fin (m + 2) => H)) (j : Fin m) :
    egervaryDilation V m x j.succ.succ = x j.succ.castSucc := by
  simp [egervaryDilation]

variable {V}

/-- **The defect identity.** For a contraction `V` on `H` and `D = √(1 - V⋆V)`,
`‖V x‖² + ‖D x‖² = ‖x‖²`. -/
theorem norm_sq_add_norm_sq_cfcSqrt_one_sub_star_mul_self (hV : ‖V‖ ≤ 1) (x : H) :
    ‖V x‖ ^ 2 + ‖CFC.sqrt (1 - star V * V) x‖ ^ 2 = ‖x‖ ^ 2 := by
  set D := CFC.sqrt (1 - star V * V)
  have hD : D * D = 1 - star V * V :=
    CFC.sqrt_mul_sqrt_self _ (CStarAlgebra.one_sub_star_mul_self_nonneg hV)
  have hDs : adjoint D = D := by
    rw [← star_eq_adjoint]; exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hDx : ‖D x‖ ^ 2 = RCLike.re (inner ℂ ((D * D) x) x) := by
    rw [apply_norm_sq_eq_inner_adjoint_left, hDs, mul_def]
  have hVx : ‖V x‖ ^ 2 = RCLike.re (inner ℂ ((star V * V) x) x) := by
    rw [apply_norm_sq_eq_inner_adjoint_left, star_eq_adjoint, mul_def]
  rw [hDx, hVx, hD, sub_apply, one_apply_eq_self, inner_sub_left, map_sub, add_sub_cancel,
    inner_self_eq_norm_sq]

/-- For a contraction `V`, Egervary's dilation is an isometry. -/
theorem norm_egervaryDilation_apply (hV : ‖V‖ ≤ 1) (x : PiLp 2 (fun _ : Fin (m + 2) => H)) :
    ‖egervaryDilation V m x‖ = ‖x‖ := by
  set D := CFC.sqrt (1 - star V * V)
  set D' := CFC.sqrt (1 - V * star V)
  set a := x 0
  set b := x (Fin.last (m + 1))
  -- The two coordinates fed back form the Julia operator `[[V, D'], [D, -V⋆]]`, an isometry.
  have hVD : V * D = D' * V := CStarAlgebra.mul_cfcSqrt_one_sub_star_mul_self V
  have hD' : adjoint D' = D' := by
    rw [← star_eq_adjoint]; exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hcross : inner ℂ (V a) (D' b) = inner ℂ (D a) (star V b) := by
    rw [← hD', adjoint_inner_right, ← mul_apply_eq_comp, ← hVD, mul_apply_eq_comp, star_eq_adjoint,
      adjoint_inner_right]
  have hb := norm_sq_add_norm_sq_cfcSqrt_one_sub_star_mul_self (V := star V)
    (by rwa [norm_star]) b
  rw [star_star] at hb
  have hJ : ‖V a + D' b‖ ^ 2 + ‖D a - star V b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), hcross,
      ← norm_sq_add_norm_sq_cfcSqrt_one_sub_star_mul_self hV a, ← hb]
    ring
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_castSucc]
  simp only [egervaryDilation_apply_zero, Fin.succ_zero_eq_one, egervaryDilation_apply_one,
    egervaryDilation_apply_succ_succ, Fin.succ_last, Fin.succ_castSucc]
  rw [← add_assoc, hJ]
  ring

/-- For a contraction `V`, Egervary's dilation is surjective. -/
theorem surjective_egervaryDilation (hV : ‖V‖ ≤ 1) :
    Function.Surjective (egervaryDilation V m) := by
  have hD' : CFC.sqrt (1 - V * star V) * CFC.sqrt (1 - V * star V) = 1 - V * star V := by
    simpa using CFC.sqrt_mul_sqrt_self _ (CStarAlgebra.one_sub_star_mul_self_nonneg
      (a := star V) (by rwa [norm_star]))
  have hD : CFC.sqrt (1 - star V * V) * CFC.sqrt (1 - star V * V) = 1 - star V * V :=
    CFC.sqrt_mul_sqrt_self _ (CStarAlgebra.one_sub_star_mul_self_nonneg hV)
  have hVD := CStarAlgebra.mul_cfcSqrt_one_sub_star_mul_self V
  have hDV : CFC.sqrt (1 - star V * V) * star V = star V * CFC.sqrt (1 - V * star V) := by
    have h := congrArg star hVD
    rwa [star_mul, star_mul, (CFC.sqrt_nonneg (1 - star V * V)).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg (1 - V * star V)).isSelfAdjoint.star_eq] at h
  have hD'y (z : H) : CFC.sqrt (1 - V * star V) (CFC.sqrt (1 - V * star V) z) =
      z - V (star V z) := by
    simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] using congrArg (· z) hD'
  have hDy (z : H) : CFC.sqrt (1 - star V * V) (CFC.sqrt (1 - star V * V) z) =
      z - star V (V z) := by
    simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] using congrArg (· z) hD
  have hVDy (z : H) : V (CFC.sqrt (1 - star V * V) z) = CFC.sqrt (1 - V * star V) (V z) := by
    simpa only [mul_apply_eq_comp] using congrArg (· z) hVD
  have hDVy (z : H) :
      CFC.sqrt (1 - star V * V) (star V z) = star V (CFC.sqrt (1 - V * star V) z) := by
    simpa only [mul_apply_eq_comp] using congrArg (· z) hDV
  intro y
  refine ⟨WithLp.toLp 2 (Fin.cons (star V (y 0) + CFC.sqrt (1 - star V * V) (y 1))
    (Fin.snoc (fun j : Fin m => y j.succ.succ)
      (CFC.sqrt (1 - V * star V) (y 0) - V (y 1)))), ?_⟩
  ext i
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
  · simp only [egervaryDilation_apply_zero, Fin.cons_zero, ← Fin.succ_last,
      Fin.cons_succ, Fin.snoc_last, map_add, map_sub, hVDy, hD'y]
    abel
  · simp only [Fin.succ_zero_eq_one, egervaryDilation_apply_one, Fin.cons_zero,
      ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last, map_add, map_sub, hDVy, hDy]
    abel
  · simp

/-- **Egervary's dilation of a contraction is unitary.** -/
theorem egervaryDilation_mem_unitary (hV : ‖V‖ ≤ 1) :
    egervaryDilation V m ∈ unitary (PiLp 2 (fun _ : Fin (m + 2) => H) →L[ℂ]
      PiLp 2 (fun _ : Fin (m + 2) => H)) := by
  let e := LinearIsometryEquiv.ofSurjective
    ⟨(egervaryDilation V m).toLinearMap, norm_egervaryDilation_apply m hV⟩
    (surjective_egervaryDilation m hV)
  convert (Unitary.linearIsometryEquiv.symm e).property
  ext x
  simp [e]

/-- The powers of Egervary's dilation on a vector `(h, 0, …, 0)`: for `k ≤ m + 1`, `U^k` sends it
to `(V^k h, D V^{k-1} h, …, D h, 0, …, 0)`, with `D = √(1 - V⋆V)`. -/
private theorem egervaryDilation_pow_single {k : ℕ} (hk : k ≤ m + 1) (h : H) :
    (egervaryDilation V m ^ k) (PiLp.single 2 0 h) = WithLp.toLp 2 (fun i : Fin (m + 2) =>
      if i = 0 then (V ^ k) h
      else if (i : ℕ) ≤ k then CFC.sqrt (1 - star V * V) ((V ^ (k - i)) h) else 0) := by
  induction k with
  | zero =>
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
    ext i
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
    · simp [show ¬ m < k by omega, pow_succ']
    · simp [show ¬ m < k by omega]
    · have h₁ : ((j.succ.castSucc : Fin (m + 2)) : ℕ) = j + 1 := by simp
      have h₂ : ((j.succ.succ : Fin (m + 2)) : ℕ) = j + 1 + 1 := by simp
      simp only [egervaryDilation_apply_succ_succ, h₁, h₂,
        Fin.succ_ne_zero, Fin.castSucc_ne_zero_iff.2 (Fin.succ_ne_zero j), ite_false]
      congr 1
      · simp
      · rw [show k + 1 - (j + 1 + 1) = k - (j + 1) by omega]

/-- **The powers of Egervary's dilation compress to those of `V`**: for `k ≤ m + 1`, the first
coordinate of `U^k (h, 0, …, 0)` is `V^k h`. -/
theorem egervaryDilation_pow_single_zero {k : ℕ} (hk : k ≤ m + 1) (h : H) :
    (egervaryDilation V m ^ k) (PiLp.single 2 0 h) 0 = (V ^ k) h := by
  simp [egervaryDilation_pow_single m hk]

variable (V) in
/-- **Polynomials in Egervary's dilation compress to polynomials in `V`**: if `deg p ≤ m + 1`, the
first coordinate of `p(U) (h, 0, …, 0)` is `p(V) h`. -/
theorem aeval_egervaryDilation_single_zero {p : ℂ[X]} (hp : p.natDegree ≤ m + 1) (h : H) :
    aeval (egervaryDilation V m) p (PiLp.single 2 0 h) 0 = aeval V p h := by
  rw [aeval_eq_sum_range' (n := m + 2) (by omega), aeval_eq_sum_range' (n := m + 2) (by omega)]
  simp only [sum_apply, smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [egervaryDilation_pow_single_zero m (by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hk)]

end Dilation

section Inequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : H →L[ℂ] H}

/-- **Von Neumann's inequality, circle form.** If `|p(z)| ≤ c` on the unit circle, then
`‖p(V)‖ ≤ c` for every contraction `V` on a complex inner product space. -/
theorem norm_aeval_le_of_forall_norm_eq_one (hV : ‖V‖ ≤ 1) (p : ℂ[X]) {c : ℝ}
    (hc : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ c) : ‖aeval V p‖ ≤ c := by
  -- Pass to the Hilbert space completion, where `V` extends with the same norm.
  have hpow (x : H) (n : ℕ) : (V.completion ^ n) (x : UniformSpace.Completion H) =
      ((V ^ n) x : H) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, completion_apply_coe, pow_succ',
        mul_apply_eq_comp]
  have hp (q : ℂ[X]) (x : H) :
      aeval V.completion q (x : UniformSpace.Completion H) = (aeval V q x : H) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, UniformSpace.Completion.coe_add]
    | monomial n a => simp [Algebra.algebraMap_eq_smul_one, hpow, UniformSpace.Completion.coe_smul]
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 1 norm_one)
  -- On the completion, `p(V)` is a compression of `p(U)` for Egervary's unitary dilation `U`.
  set U := egervaryDilation V.completion p.natDegree
  have hU : ‖aeval U p‖ ≤ c :=
    Unitary.norm_aeval_le ⟨_, egervaryDilation_mem_unitary p.natDegree
      (by rwa [norm_completion])⟩ p fun z hz => hc z (by simpa using hz)
  refine opNorm_le_bound _ hc0 fun x => ?_
  let y : PiLp 2 (fun _ : Fin (p.natDegree + 2) => UniformSpace.Completion H) :=
    PiLp.single 2 0 (x : UniformSpace.Completion H)
  rw [← UniformSpace.Completion.norm_coe, ← hp,
    ← aeval_egervaryDilation_single_zero V.completion p.natDegree (Nat.le_succ _)]
  calc ‖aeval U p y 0‖ ≤ ‖aeval U p y‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖aeval U p‖ * ‖y‖ := le_opNorm _ _
    _ ≤ c * ‖x‖ := by rw [PiLp.norm_single, UniformSpace.Completion.norm_coe]; gcongr

/-- **Von Neumann's inequality.** For a contraction `V` on a complex inner product space and a
complex polynomial `p`, `‖p(V)‖ ≤ sup_{|z| ≤ 1} |p(z)|`. -/
theorem norm_aeval_le_of_norm_le_one (V : H →L[ℂ] H) (hV : ‖V‖ ≤ 1) (p : Polynomial ℂ) :
    ‖Polynomial.aeval V p‖ ≤ sSup ((fun z => ‖p.eval z‖) '' closedBall (0 : ℂ) 1) :=
  norm_aeval_le_of_forall_norm_eq_one hV p fun z hz =>
    le_csSup ((isCompact_closedBall 0 1).image (by fun_prop)).bddAbove
      ⟨z, by simp [hz], rfl⟩

end Inequality

end ContinuousLinearMap
