/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.BestApproximation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.LebesgueConstant

/-!
# The Chebyshev projection is near-best

Let `f` be a real function continuous on `[-1, 1]`, `f_n` its Chebyshev projection of degree `n`
and `Eₙ(f)` the error of best uniform approximation of `f` on `[-1, 1]` by polynomials of degree at
most `n`. The projection reproduces the polynomials of degree at most `n`, so its error is at most
`(1 + Λ_n) Eₙ(f)`, where `Λ_n` is its Lebesgue constant. As `Λ_n` grows only logarithmically, the
projection is within the factor `4 + (4/π²) log(n + 1)` of the best approximation.

## Main results

* `IntervalIntegrable.abs_sub_chebyshevProj_le_of_forall_abs_sub_eval_le`: for `θ ↦ f (cos θ)`
  interval integrable on `[0, π]`, a polynomial of degree at most `n` within `M` of `f` on
  `[-1, 1]` gives `|f - f_n| ≤ (1 + Λ_n) M` there.
* `ContinuousOn.abs_sub_chebyshevProj_le_mul_bestApproxError`: `|f - f_n| ≤ (1 + Λ_n) Eₙ(f)` on
  `[-1, 1]`.
* `ContinuousOn.abs_sub_chebyshevProj_le_bestApproxError`:
  `|f - f_n| ≤ (4 + (4/π²) log(n + 1)) Eₙ(f)` on `[-1, 1]`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 16.1,
  (16.1), from Theorems 15.1 and 15.3.
-/

public section

open MeasureTheory Polynomial Real Set

namespace TauCeti

variable {f : ℝ → ℝ} {n : ℕ} {x : ℝ}

/-- If `θ ↦ f (cos θ)` is interval integrable on `[0, π]` and a polynomial of degree at most `n` is
within `M` of `f` on `[-1, 1]`, then the Chebyshev projection of `f` of degree `n` is within
`(1 + Λ_n) M` of `f` there, where `Λ_n` is the Lebesgue constant of the projection. -/
theorem _root_.IntervalIntegrable.abs_sub_chebyshevProj_le_of_forall_abs_sub_eval_le
    (hf : IntervalIntegrable (fun θ ↦ f (cos θ)) volume 0 π) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {M : ℝ} (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |f y - p.eval y| ≤ M) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |f x - chebyshevProj f n x| ≤ (1 + chebyshevProjLebesgue n) * M := by
  have hpi : IntervalIntegrable (fun θ ↦ p.eval (cos θ)) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  -- The projection fixes `p`, so the error is that of `f - p`.
  have hid : f x - chebyshevProj f n x =
      (f x - p.eval x) - chebyshevProj (f - fun y ↦ p.eval y) n x := by
    rw [chebyshevProj_sub n hf hpi,
      chebyshevProj_eval_of_degree_le n (natDegree_le_iff_degree_le.1 hp), Pi.sub_apply]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  have hproj := norm_chebyshevProj_le_chebyshevProjLebesgue_mul (f := f - fun y ↦ p.eval y)
    (hf.sub hpi) (fun y hy ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hM y hy) n hx
  rw [Real.norm_eq_abs] at hproj
  rw [hid, add_mul, one_mul]
  exact (abs_sub _ _).trans (add_le_add (hM x hx) hproj)

/-- **The Chebyshev projection is near-best**, with its Lebesgue constant: for `f` continuous on
`[-1, 1]` the error of the projection of degree `n` is at most `(1 + Λ_n) Eₙ(f)` at every point of
`[-1, 1]`, where `Eₙ(f)` is the error of best uniform approximation by polynomials of degree at
most `n`. -/
theorem _root_.ContinuousOn.abs_sub_chebyshevProj_le_mul_bestApproxError
    (hf : ContinuousOn f (Icc (-1) 1)) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |f x - chebyshevProj f n x| ≤ (1 + chebyshevProjLebesgue n) *
      bestApproxError (-1) 1 n ⟨(Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩ := by
  obtain ⟨p, hp, hM⟩ := hf.exists_forall_abs_sub_eval_le_bestApproxError n
  exact ((hf.comp_continuous continuous_cos cos_mem_Icc).intervalIntegrable _ _
    ).abs_sub_chebyshevProj_le_of_forall_abs_sub_eval_le hp hM hx

/-- **The Chebyshev projection is near-best**: for `f` continuous on `[-1, 1]` the error of the
projection of degree `n` is at most `(4 + (4/π²) log(n + 1)) Eₙ(f)` at every point of `[-1, 1]`,
where `Eₙ(f)` is the error of best uniform approximation by polynomials of degree at most `n`. -/
theorem _root_.ContinuousOn.abs_sub_chebyshevProj_le_bestApproxError
    (hf : ContinuousOn f (Icc (-1) 1)) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |f x - chebyshevProj f n x| ≤ (4 + 4 / π ^ 2 * Real.log (n + 1)) *
      bestApproxError (-1) 1 n ⟨(Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩ :=
  (hf.abs_sub_chebyshevProj_le_mul_bestApproxError hx).trans <|
    mul_le_mul_of_nonneg_right (by linarith [chebyshevProjLebesgue_le n])
      (bestApproxError_nonneg _)

end TauCeti
