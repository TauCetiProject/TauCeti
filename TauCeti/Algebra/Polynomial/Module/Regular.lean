/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.GroupWithZero.Action.Regular

/-!
# Polynomials acting injectively on polynomial modules

For an `R`-module `M`, a polynomial `f : R[X]` acts injectively on the polynomial module
`PolynomialModule R M` exactly when no nonzero element of `M` is killed by every coefficient of `f`
(`PolynomialModule.isSMulRegular_iff`). This is the module version of McCoy's theorem, which
Mathlib proves for the ring `R[X]` (`Polynomial.mem_nonZeroDivisors_iff`). In particular `f` acts
injectively when its leading coefficient is `M`-regular, for instance a unit, without any
torsion-freeness assumption on `M` (`PolynomialModule.isSMulRegular_of_isSMulRegular_leadingCoeff`).

## Main results

* `PolynomialModule.isSMulRegular_iff`: McCoy's theorem for polynomial modules.
* `PolynomialModule.isSMulRegular_of_isSMulRegular_leadingCoeff`: a polynomial whose leading
  coefficient is `M`-regular acts injectively on `PolynomialModule R M`.

## Implementation notes

Let `f • x = 0` with `x ≠ 0`, let `d` be the degree of `x`, and let `l` be the largest index with
`f.coeff l • x ≠ 0`. The coefficient of `f • x` in degree `l + d` is `f.coeff l • x.coeff d`, so
`f.coeff l • x` is a nonzero element killed by `f` whose support misses `d`. Induction on the size
of the support ends at an element `x` killed by every coefficient of `f`, and the top coefficient of
that `x` is a nonzero element of `M` killed by every coefficient of `f`.

## References

* N. H. McCoy, *Remarks on divisors of zero*, Amer. Math. Monthly **49** (1942), 286–295.
-/

public section

open Polynomial

namespace PolynomialModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If the coefficients of `f` above `l` kill `x` and the coefficients of `x` above `d` vanish, the
coefficient of `f • x` in degree `l + d` is `f.coeff l • x.coeff d`. -/
private theorem coeff_smul_add_of_forall_lt {f : R[X]} {x : PolynomialModule R M} {l d : ℕ}
    (hf : ∀ i, l < i → f.coeff i • x = 0) (hx : ∀ j, d < j → x.coeff j = 0) :
    (f • x).coeff (l + d) = f.coeff l • x.coeff d := by
  rw [smul_apply, Finset.sum_eq_single (l, d) _ (by simp)]
  rintro ⟨i, j⟩ hij hne
  rw [Finset.mem_antidiagonal] at hij
  obtain hi | rfl | hi := lt_trichotomy i l
  · rw [hx j (by lia), smul_zero]
  · exact absurd (by simp only [Prod.mk.injEq, true_and]; lia) hne
  · exact congr($(hf i hi).coeff j)

/-- If `f` kills a nonzero `x : PolynomialModule R M`, some nonzero element of `M` is killed by
every coefficient of `f`. -/
private theorem exists_ne_zero_forall_coeff_smul_eq_zero {f : R[X]} {x : PolynomialModule R M}
    (hx : x ≠ 0) (hfx : f • x = 0) : ∃ m : M, m ≠ 0 ∧ ∀ i, f.coeff i • m = 0 := by
  classical
  induction h : x.coeff.support.card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  -- `d` is the degree of `x`.
  have hs : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hx)
  set d := x.coeff.support.max' hs
  have hxd : x.coeff d ≠ 0 := Finsupp.mem_support_iff.1 (x.coeff.support.max'_mem hs)
  have hxgt : ∀ j, d < j → x.coeff j = 0 := fun j hj ↦
    Finsupp.notMem_support_iff.1 fun hj' ↦ (x.coeff.support.le_max' j hj').not_gt hj
  by_cases hall : ∀ i, f.coeff i • x = 0
  · exact ⟨x.coeff d, hxd, fun i ↦ congr($(hall i).coeff d)⟩
  -- `l` is the largest index with `f.coeff l • x ≠ 0`.
  set T := f.support.filter fun i ↦ f.coeff i • x ≠ 0
  have hT : ∀ i, f.coeff i • x ≠ 0 → i ∈ T := fun i hi ↦
    Finset.mem_filter.2 ⟨mem_support_iff.2 fun h0 ↦ hi (by rw [h0, zero_smul]), hi⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hall
  set l := T.max' ⟨i₀, hT i₀ hi₀⟩
  have hl : f.coeff l • x ≠ 0 := (Finset.mem_filter.1 (T.max'_mem _)).2
  have hgt : ∀ i, l < i → f.coeff i • x = 0 := fun i hi ↦
    by_contra fun h ↦ (T.le_max' i (hT i h)).not_gt hi
  have hld : f.coeff l • x.coeff d = 0 := by
    rw [← coeff_smul_add_of_forall_lt hgt hxgt, hfx]
    rfl
  -- So `f.coeff l • x` is killed by `f`, and its support is that of `x` without `d`, at most.
  refine ih _ ?_ hl (by rw [smul_comm, hfx, smul_zero]) rfl
  rw [← h]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finsupp.support_smul).2
    ⟨d, x.coeff.support.max'_mem hs, by rw [Finsupp.mem_support_iff, not_not]; exact hld⟩)

/-- **McCoy's theorem** for polynomial modules: a polynomial `f` acts injectively on
`PolynomialModule R M` if and only if no nonzero element of `M` is killed by every coefficient
of `f`. -/
theorem isSMulRegular_iff {f : R[X]} :
    IsSMulRegular (PolynomialModule R M) f ↔ ∀ m : M, (∀ i, f.coeff i • m = 0) → m = 0 := by
  refine ⟨fun hf m hm ↦ ?_, fun h ↦ IsSMulRegular.of_right_eq_zero_of_smul fun x hx ↦ ?_⟩
  · have h0 : f • single R 0 m = 0 := by
      ext n
      simp [hm]
    simpa using congr($(hf.right_eq_zero_of_smul h0).coeff 0)
  · by_contra hx0
    obtain ⟨m, hm, hfm⟩ := exists_ne_zero_forall_coeff_smul_eq_zero hx0 hx
    exact hm (h m hfm)

/-- A polynomial whose leading coefficient is `M`-regular, for instance a unit, acts injectively on
`PolynomialModule R M`. -/
theorem isSMulRegular_of_isSMulRegular_leadingCoeff {f : R[X]}
    (hf : IsSMulRegular M f.leadingCoeff) : IsSMulRegular (PolynomialModule R M) f :=
  isSMulRegular_iff.2 fun _ hm ↦ hf.right_eq_zero_of_smul (hm _)

end PolynomialModule
