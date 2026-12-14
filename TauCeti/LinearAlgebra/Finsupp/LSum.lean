/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Linear maps out of free modules in terms of their values on the basis

A semilinear map `f : (ι →₀ R) →ₛₗ[σ] M` out of the free module `ι →₀ R` is determined by its
values on the basis vectors `Finsupp.single i 1`. This file records the resulting expansion of
`f z` as a finite sum, and its coordinatewise form for maps between free modules, where the
values `f (Finsupp.single i 1) j` are the matrix coefficients of `f`. For a linear map,
`σ = RingHom.id R` and `RingHom.id_apply` removes the twist.

## Main results

* `LinearMap.apply_eq_finsuppSum_smul`:
  `f z = z.sum fun i a ↦ σ a • f (Finsupp.single i 1)`.
* `LinearMap.apply_eq_sum_smul`: for a finite type `ι`,
  `f z = ∑ i, σ (z i) • f (Finsupp.single i 1)`.
* `LinearMap.apply_apply_eq_finsuppSum_mul`: the `j`-th coordinate of `f z` is
  `z.sum fun i a ↦ σ a * f (Finsupp.single i 1) j`.
* `LinearMap.apply_single_apply_eq_mul`: the `j`-th coordinate of `f (Finsupp.single i r)` is
  `σ r * f (Finsupp.single i 1) j`.
* `Finsupp.lhom_ext_of_forall_eq`: on the free module on a type with a single point `q`, two
  linear maps agreeing at `Finsupp.single q 1` are equal.
* `Finsupp.apply_single_ne_zero_of_forall_eq`: on such a module, a nonzero linear map is nonzero
  at `Finsupp.single q 1`.
* `Finsupp.domLCongr_apply_apply`: relabelling the domain of `a : α →₀ M` along `e : α ≃ β`
  gives `a i` at the relabelled point `e i`.
-/

public section

namespace LinearMap

variable {R S M ι κ : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [AddCommMonoid M]
  [Module S M]

/-- A semilinear map out of a free module is the finite sum of its values on the basis vectors,
weighted by the images under `σ` of the coordinates. -/
theorem apply_eq_finsuppSum_smul (f : (ι →₀ R) →ₛₗ[σ] M) (z : ι →₀ R) :
    f z = z.sum fun i a ↦ σ a • f (Finsupp.single i 1) := by
  simp [← map_smulₛₗ, ← map_finsuppSum]

/-- A semilinear map out of the free module on a finite type is the sum over the points `i` of its
values on the basis vectors, weighted by the images under `σ` of the coordinates. -/
theorem apply_eq_sum_smul [Fintype ι] (f : (ι →₀ R) →ₛₗ[σ] M) (z : ι →₀ R) :
    f z = ∑ i, σ (z i) • f (Finsupp.single i 1) := by
  rw [f.apply_eq_finsuppSum_smul z, Finsupp.sum_fintype _ _ fun _ ↦ by simp]

/-- A semilinear map between free modules is determined by its matrix coefficients: the `j`-th
coordinate of `f z` is `∑ i, σ (z i) * (f (Finsupp.single i 1)) j`. -/
theorem apply_apply_eq_finsuppSum_mul (f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (z : ι →₀ R) (j : κ) :
    f z j = z.sum fun i a ↦ σ a * f (Finsupp.single i 1) j := by
  simp [f.apply_eq_finsuppSum_smul z, Finsupp.sum_apply]

/-- The coefficient of `j` in the image under a semilinear map between free modules of `r` times
a generator `i` is `σ r` times the coefficient of `j` in the image of `i`. -/
theorem apply_single_apply_eq_mul (f : (ι →₀ R) →ₛₗ[σ] (κ →₀ S)) (i : ι) (r : R) (j : κ) :
    f (Finsupp.single i r) j = σ r * f (Finsupp.single i 1) j := by
  rw [← Finsupp.smul_single_one, map_smulₛₗ, Finsupp.smul_apply, smul_eq_mul]

end LinearMap

namespace Finsupp

/-- On the free module on a type whose only point is `q`, two linear maps that agree at
`single q 1` are equal. -/
theorem lhom_ext_of_forall_eq {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {q : ι}
    (hq : ∀ r, r = q) {a b : (ι →₀ R) →ₗ[R] M} (h : a (single q 1) = b (single q 1)) : a = b :=
  lhom_ext' fun r ↦ LinearMap.ext_ring (by rw [hq r]; exact h)

/-- On the free module on a type whose only point is `q`, a nonzero linear map is nonzero at
`single q 1`. -/
theorem apply_single_ne_zero_of_forall_eq {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {q : ι} (hq : ∀ r, r = q) {a : (ι →₀ R) →ₗ[R] M} (ha : a ≠ 0) :
    a (single q 1) ≠ 0 :=
  fun h ↦ ha (lhom_ext_of_forall_eq hq (h.trans (LinearMap.zero_apply _).symm))

/-- Relabelling the domain of a finitely supported function along `e` reads off its value at a
relabelled point `e i` as the original value at `i`. -/
theorem domLCongr_apply_apply {R M α β : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : α ≃ β) (a : α →₀ M) (i : α) : Finsupp.domLCongr (R := R) e a (e i) = a i := by
  rw [domLCongr_apply, domCongr_apply, equivMapDomain_apply, Equiv.symm_apply_apply]

end Finsupp
