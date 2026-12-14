/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Star
public import TauCeti.Algebra.TemperleyLieb.Trace.Basic

/-!
# The first-strand shift of the Temperley–Lieb tower

Adding a straight strand on the left sends each generator to its successor. This operation
commutes with adding a strand on the right, so it defines a shift along the tower. Like the
right inclusion, it multiplies the unnormalized Markov trace by the loop parameter. This is
the trace identity needed to descend the shift to the positive Jones quotients.

The trace calculation uses the tower normal form, as in
`TauCeti.TemperleyLieb.IsMarkovTraceUpTo.unique`. It needs no division by the loop parameter.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25.
-/

public section

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommSemiring R] {δ : R} {n : ℕ}

/-- Add a straight strand at the left of an element on `n` strands. -/
def strandShift : ∀ n : ℕ, TemperleyLieb R δ n →ₐ[R] TemperleyLieb R δ (n + 1)
  | 0 => strandInclAll 0
  | n + 1 => lift (fun i : Fin n ↦ e δ i.succ) (fun _ ↦ e_mul_self _)
      (fun h ↦ e_mul_e_mul_e (by simpa using h)) (fun h ↦ (commute_e (by simpa using h)).eq)

/-- On zero strands the two ways of adjoining a strand agree. -/
@[simp]
theorem strandShift_zero : strandShift (R := R) (δ := δ) 0 = strandInclAll 0 := (rfl)

/-- Adding a first strand increases each generator index by one. -/
@[simp]
theorem strandShift_e (i : Fin n) :
    strandShift (n + 1) (e δ i) = e δ i.succ := by
  rw [strandShift, lift_e]

/-- The first-strand shift preserves the analytic adjoint. -/
@[simp]
theorem strandShift_star [StarRing R] [Fact (IsSelfAdjoint δ)] (n : ℕ)
    (x : TemperleyLieb R δ n) : strandShift n (star x) = star (strandShift n x) := by
  apply map_star_iff.mpr _ x
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n => intro i; rw [strandShift_e]; exact isSelfAdjoint_e _

/-- Adjoining straight strands on opposite sides commutes. -/
@[simp]
theorem strandShift_strandIncl (x : TemperleyLieb R δ (n + 1)) :
    strandShift (n + 2) (strandIncl x) = strandIncl (strandShift (n + 1) x) := by
  have h : (strandShift (R := R) (δ := δ) (n + 2)).comp strandIncl =
      strandIncl.comp (strandShift (n + 1)) :=
    hom_ext fun i ↦ by simp [Fin.castSucc_succ]
  exact DFunLike.congr_fun h x

/-- Adjoining strands on opposite sides commutes also at the bottom of the tower. -/
@[simp]
theorem strandShift_strandInclAll (n : ℕ) (x : TemperleyLieb R δ n) :
    strandShift (n + 1) (strandInclAll n x) = strandInclAll (n + 1) (strandShift n x) := by
  cases n with
  | zero => simp
  | succ n => simp

/-- A straight first strand contributes a factor of `δ` to the Markov trace. -/
@[simp]
theorem IsMarkovTrace.map_strandShift {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (n : ℕ) (x : TemperleyLieb R δ n) :
    tr (n + 1) (strandShift n x) = δ * tr n x := by
  induction n with
  | zero => rw [strandShift_zero, htr.map_strandInclAll]
  | succ n ih =>
    cases n with
    | zero =>
      rw [eq_algebraMap_aug_of_le_one le_rfl x]
      simp [Algebra.algebraMap_eq_smul_one, htr.map_one, pow_two, mul_left_comm]
    | succ n =>
      suffices tr (n + 3) ∘ₗ (strandShift (n + 2)).toLinearMap = δ • tr (n + 2) from
        LinearMap.congr_fun this x
      refine LinearMap.ext_on (span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top n) ?_
      rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
      · simp [htr.map_strandIncl, ih]
      · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, strandShift_strandIncl,
          strandShift_e, Fin.succ_last, htr.map_strandIncl_mul_e_last_mul, LinearMap.smul_apply,
          smul_eq_mul]
        rw [← map_mul, ih]

end TauCeti.TemperleyLieb
