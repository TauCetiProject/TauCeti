/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Rational numbers of bounded denominator in a bounded set

A bounded set in a normed division algebra over `ℝ` (such as `ℝ` itself, or `ℂ`) contains only
finitely many rational numbers whose denominator is at most a given bound `N`: such a rational
`r` is determined by the pair `(r.num, r.den)`, and both coordinates are bounded. This is the
finiteness behind the fact that infinitely many rational approximations to a real number must
have unbounded denominators.

## Main results

* `Submodule.FG.exists_forall_den_dvd`: the coordinates of the vectors in a finitely generated
  `ℤ`-submodule of `ι → ℚ`, for instance a lattice, have a common denominator.
* `Bornology.IsBounded.finite_setOf_rat_den_le`: for a bounded set `s` in a normed division ring
  `K` that is a normed `ℝ`-algebra, and `N : ℕ`, the rationals `r` with `r.den ≤ N` and
  `(r : K) ∈ s` form a finite set.
-/

public section

open Submodule in
/-- **Finitely generated groups of rational vectors have bounded denominators.** The coordinates of
all vectors in a finitely generated `ℤ`-submodule of `ι → ℚ` have a common denominator. -/
theorem Submodule.FG.exists_forall_den_dvd {ι : Type*} [Finite ι] {Γ : Submodule ℤ (ι → ℚ)}
    (hΓ : Γ.FG) : ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ Γ, ∀ i, (v i).den ∣ N := by
  have := Fintype.ofFinite ι
  obtain ⟨s, rfl⟩ := hΓ
  refine ⟨∏ v ∈ s, ∏ i, (v i).den, Finset.prod_ne_zero_iff.2 fun v _ ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ (v i).den_ne_zero, fun v hv i ↦ ?_⟩
  induction hv using span_induction with
  | mem v hv =>
    exact (Finset.dvd_prod_of_mem (fun i ↦ (v i).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun v : ι → ℚ ↦ ∏ i, (v i).den) hv)
  | zero => simp
  | add v w _ _ hv hw => exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hv hw)
  | smul a v _ hv =>
    rw [Pi.smul_apply, zsmul_eq_mul]
    exact (Rat.mul_den_dvd _ _).trans (by simpa using hv)

namespace Bornology.IsBounded

/-- A bounded set in a normed division algebra over `ℝ` (for instance a bounded set of real or
complex numbers) contains only finitely many rational numbers of denominator at most `N`. -/
theorem finite_setOf_rat_den_le {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]
    {s : Set K} (hs : Bornology.IsBounded s) (N : ℕ) :
    {r : ℚ | r.den ≤ N ∧ (r : K) ∈ s}.Finite := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  set M : ℤ := ⌈C * N⌉
  have hinj : Function.Injective fun r : ℚ ↦ (r.num, r.den) := fun a b hab ↦ by
    simp only [Prod.mk.injEq] at hab
    exact Rat.ext hab.1 hab.2
  refine ((Set.finite_Icc (-M) M).prod (Set.finite_Iic N)).preimage hinj.injOn |>.subset ?_
  rintro r ⟨hden, hr⟩
  have hrC : |(r : ℝ)| ≤ C := by
    rw [← Real.norm_eq_abs, ← norm_algebraMap' K, map_ratCast]
    exact hC _ hr
  have hnum : (r.num : ℝ) = r * r.den := by exact_mod_cast (Rat.mul_den_eq_num r).symm
  have habs : |(r.num : ℝ)| ≤ M := by
    rw [hnum, abs_mul, Nat.abs_cast]
    exact (mul_le_mul hrC (by exact_mod_cast hden) (Nat.cast_nonneg _)
      ((abs_nonneg _).trans hrC)).trans (Int.le_ceil _)
  have hM : |r.num| ≤ M := by exact_mod_cast habs
  exact ⟨abs_le.mp hM, hden⟩

end Bornology.IsBounded
