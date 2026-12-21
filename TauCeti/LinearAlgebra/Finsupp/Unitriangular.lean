/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import TauCeti.Data.Finsupp.Single

/-!
# Unitriangular linear maps between free modules

Let `f : (K →₀ R) →ₗ[R] (L →₀ R)` be a linear map over a ring `R`, commutative or not, with `K`
finite and in bijection with `L` by `J`, and let `r` be a strict order on `K`. Suppose that `f` is
*unitriangular* for `r`: the coefficient of `J k` in `f (single k 1)` is a unit for every `k`, and
the coefficient of `J k'` in `f (single k 1)` vanishes for `k' ≠ k` unless `r k k'`. Then `f` is
bijective (`Finsupp.bijective_of_isUnit_of_lt`).

It is injective because at an `r`-minimal point `k₀` of the support of a chain `w`, only the
diagonal coefficient contributes to the coefficient of `J k₀` in `f w`. It is surjective by
induction downwards from the top of `r`: the image of `single k (a u⁻¹)`, with `u` the diagonal
coefficient, is `single (J k) a` plus terms at the points `J k'` with `r k k'`. No determinant is
involved, so the ring need not be commutative.
-/

public section

namespace Finsupp

variable {R K L : Type*} [Ring R] {r : K → K → Prop} [IsTrans K r] [Std.Irrefl r] [Finite K]
  {f : (K →₀ R) →ₗ[R] (L →₀ R)} (J : K ≃ L)

omit [IsTrans K r] [Std.Irrefl r] [Finite K] in
/-- The coefficients of the image of `single k a` are those of the image of `single k 1`,
multiplied on the left by `a`. -/
private theorem apply_single_apply (k : K) (a : R) (l : L) :
    f (single k a) l = a * f (single k 1) l := by
  rw [← smul_single_one, map_smul, smul_apply, smul_eq_mul]

omit [IsTrans K r] [Std.Irrefl r] [Finite K] in
/-- The coefficient of `J k'` in the image of a chain `w`. -/
private theorem apply_eq_sum [Fintype K] (w : K →₀ R) (k' : K) :
    f w (J k') = ∑ k : K, w k * f (single k 1) (J k') := by
  conv_lhs => rw [← univ_sum_single w]
  rw [map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ apply_single_apply k (w k) (J k')

variable (hunit : ∀ k : K, IsUnit (f (single k 1) (J k)))
  (hlt : ∀ k k' : K, k ≠ k' → f (single k 1) (J k') ≠ 0 → r k k')

include hunit hlt in
/-- A unitriangular map is injective: at an `r`-minimal point of the support of a chain, only the
diagonal coefficient contributes to its image. -/
private theorem injective_of_isUnit_of_lt : Function.Injective f := by
  classical
  have := Fintype.ofFinite K
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  by_contra hw0
  have hne : (w.support : Set K).Nonempty := by
    simpa [Finset.coe_nonempty, support_nonempty_iff] using hw0
  set k₀ := hwf.min _ hne
  have hk₀ : w k₀ ≠ 0 := mem_support_iff.1 (hwf.min_mem _ hne)
  have h := apply_eq_sum (f := f) J w k₀
  rw [hw, zero_apply, Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (by simp)] at h
  · exact hk₀ ((hunit k₀).mul_left_eq_zero.1 h.symm)
  · by_cases hwk : w k = 0
    · rw [hwk, zero_mul]
    by_cases hc : f (single k 1) (J k₀) = 0
    · rw [hc, mul_zero]
    exact absurd (hlt k k₀ hk hc) (hwf.not_lt_min _ (mem_support_iff.2 hwk))

include hunit hlt in
/-- A unitriangular map hits every `single (J k) a`, by induction on `k` downwards from the top of
`r`: the image of `single k (a u⁻¹)`, with `u` the diagonal coefficient, is `single (J k) a` plus
terms at the points `J k'` with `r k k'`. -/
private theorem single_mem_range_of_isUnit_of_lt (k : K) (a : R) :
    single (J k) a ∈ LinearMap.range f := by
  classical
  have := Fintype.ofFinite K
  have hwf : WellFounded (Function.swap r) :=
    Finite.wellFounded_of_trans_of_irrefl (Function.swap r)
  induction k using hwf.induction generalizing a with
  | _ k ih =>
    set u := f (single k 1) (J k)
    have hrest : single (J k) a =
        f (single k (a * Ring.inverse u)) -
          ∑ k' ∈ Finset.univ.erase k,
            single (J k') (a * Ring.inverse u * f (single k 1) (J k')) := by
      rw [eq_sub_iff_add_eq, ← univ_sum_single_equiv J (f (single k (a * Ring.inverse u))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k), apply_single_apply, mul_assoc,
        Ring.inverse_mul_cancel _ (hunit k), mul_one]
      refine congrArg _ (Finset.sum_congr rfl fun k' _ ↦ ?_)
      rw [apply_single_apply k (a * Ring.inverse u)]
    rw [hrest]
    refine Submodule.sub_mem _ (LinearMap.mem_range_self _ _) (Submodule.sum_mem _ fun k' hk' ↦ ?_)
    by_cases hc : f (single k 1) (J k') = 0
    · rw [hc, mul_zero, single_zero]
      exact Submodule.zero_mem _
    exact ih k' (hlt k k' (Finset.ne_of_mem_erase hk').symm hc) _

include hunit hlt in
/-- **A unitriangular map between free modules is bijective.** Let `K` be finite and in bijection
with `L` by `J`, and `r` a strict order on `K`. If the coefficient of `J k` in `f (single k 1)` is a
unit for every `k`, and the coefficient of `J k'` in `f (single k 1)` vanishes for `k' ≠ k` unless
`r k k'`, then `f` is bijective. -/
theorem bijective_of_isUnit_of_lt : Function.Bijective f := by
  have := Fintype.ofFinite K
  refine ⟨injective_of_isUnit_of_lt J hunit hlt, fun v ↦ ?_⟩
  rw [← univ_sum_single_equiv J v]
  exact Submodule.sum_mem _ fun k _ ↦ single_mem_range_of_isUnit_of_lt J hunit hlt k _

end Finsupp
