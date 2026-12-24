/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Invariant forms between a weight and its reflection

Let `(·, ·)` be an invariant form of a root pairing. For a weight `x`, a root `β` and a scalar `t`,

`(x - t β, x - t β) = (x, x) - t (⟨x, β^∨⟩ - t) (β, β)`.

So, over a ring without zero divisors, `x` and its reflection `s_β x = x - ⟨x, β^∨⟩ β` are the only
weights `x - t β` with the same value of the form as `x`, and no other weight `x - t β` is in the
Weyl group orbit of `x`. If the ring has a preorder for which addition and multiplication by
positive elements are strictly monotone, then `(x - t β, x - t β) < (x, x)` for
`0 < t < ⟨x, β^∨⟩` and `(β, β) > 0`.

This is used for affine reflections. The reflection of `x` in a hyperplane `⟨·, β^∨⟩ = c` is
`x - (⟨x, β^∨⟩ - c) β`. It is not in the orbit of `x` if `c ≠ 0` and `c ≠ ⟨x, β^∨⟩`.

## Main results

* `RootPairing.InvariantForm.form_sub_smul_root_self`: the value of `(x - t β, x - t β)`.
* `RootPairing.InvariantForm.form_sub_smul_root_lt`: `(x - t β, x - t β) < (x, x)` if
  `0 < t < ⟨x, β^∨⟩` and `(β, β) > 0`.
* `RootPairing.InvariantForm.smul_sub_smul_root_ne`: `w • (x - t β) ≠ x` for every `w` in the Weyl
  group, if `t ≠ 0` and `t ≠ ⟨x, β^∨⟩`.
* `RootPairing.InvariantForm.sub_root_mem_orbit_weylGroup_iff` and
  `RootPairing.InvariantForm.add_root_mem_orbit_weylGroup_iff`: for `y` in a Weyl group orbit,
  `y - β` lies in the same orbit exactly when `⟨y, β^∨⟩ = 1`, and `y + β` when `⟨y, β^∨⟩ = -1`.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- `(x - t β, x - t β) = (x, x) - t (⟨x, β^∨⟩ - t) (β, β)` for an invariant form. -/
theorem InvariantForm.form_sub_smul_root_self (B : P.InvariantForm) (x : M) (i : ι) (t : R) :
    B.form (x - t • P.root i) (x - t • P.root i) =
      B.form x x - t * (P.coroot' i x - t) * B.form (P.root i) (P.root i) := by
  have hs : B.form (P.root i) x = B.form x (P.root i) := B.symm.eq (P.root i) x
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hs]
  linear_combination -t * B.two_mul_apply_root x i

/-- If a root pairing over a ring without zero divisors has an invariant form, then a weight
`x - t β` other than `x` and its reflection `s_β x` is not in the Weyl group orbit of `x`. -/
theorem InvariantForm.smul_sub_smul_root_ne [NoZeroDivisors R] (B : P.InvariantForm) {x : M} {i : ι}
    {t : R} (ht : t ≠ 0) (hx : t ≠ P.coroot' i x) (w : P.weylGroup) :
    w • (x - t • P.root i) ≠ x := by
  intro h
  have hw := InvariantForm.apply_weylGroup_smul P (B := B) w (x - t • P.root i) (x - t • P.root i)
  rw [h, B.form_sub_smul_root_self, eq_comm, sub_eq_self] at hw
  exact mul_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr hx.symm)) (B.ne_zero i) hw

/-- If a root pairing over a ring without zero divisors has an invariant form, then for `y` in a
Weyl group orbit, `y - β` lies in the same orbit exactly when `⟨y, β^∨⟩ = 1`. -/
theorem InvariantForm.sub_root_mem_orbit_weylGroup_iff [NoZeroDivisors R] (B : P.InvariantForm)
    {x y : M} (hy : y ∈ MulAction.orbit P.weylGroup x) {i : ι} :
    y - P.root i ∈ MulAction.orbit P.weylGroup x ↔ P.coroot' i y = 1 := by
  have := nontrivial_of_ne _ _ (B.ne_zero i)
  refine ⟨fun h ↦ ?_, RootPairing.sub_root_mem_orbit_weylGroup hy⟩
  rw [← MulAction.orbit_eq_iff.mpr hy, MulAction.mem_orbit_symm] at h
  obtain ⟨w, hw⟩ := h
  by_contra hne
  exact B.smul_sub_smul_root_ne one_ne_zero (Ne.symm hne) w (by simpa using hw)

/-- If a root pairing over a ring without zero divisors has an invariant form, then for `y` in a
Weyl group orbit, `y + β` lies in the same orbit exactly when `⟨y, β^∨⟩ = -1`. -/
theorem InvariantForm.add_root_mem_orbit_weylGroup_iff [NoZeroDivisors R] (B : P.InvariantForm)
    {x y : M} (hy : y ∈ MulAction.orbit P.weylGroup x) {i : ι} :
    y + P.root i ∈ MulAction.orbit P.weylGroup x ↔ P.coroot' i y = -1 := by
  simpa [RootPairing.coroot'_reflectionPerm_self, neg_eq_iff_eq_neg] using
    B.sub_root_mem_orbit_weylGroup_iff hy (i := P.reflectionPerm i i)

/-- If `0 < t < ⟨x, β^∨⟩` and `(β, β) > 0`, then `(x - t β, x - t β) < (x, x)` for an invariant
form. The ring needs only a preorder for which addition and multiplication by positive elements are
strictly monotone; the order need not be antisymmetric or total, or satisfy `0 ≤ 1`. -/
theorem InvariantForm.form_sub_smul_root_lt [Preorder R] [AddLeftStrictMono R]
    [PosMulStrictMono R] (B : P.InvariantForm) {x : M} {i : ι} {t : R}
    (hi : 0 < B.form (P.root i) (P.root i)) (ht : 0 < t) (hx : t < P.coroot' i x) :
    B.form (x - t • P.root i) (x - t • P.root i) < B.form x x := by
  rw [B.form_sub_smul_root_self, sub_lt_self_iff]
  exact mul_pos (mul_pos ht (sub_pos.mpr hx)) hi

end RootPairing
