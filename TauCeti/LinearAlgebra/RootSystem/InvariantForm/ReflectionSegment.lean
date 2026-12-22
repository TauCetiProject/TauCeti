/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# Invariant forms between a weight and its reflection

Let `(·, ·)` be an invariant form of a root pairing with `(β, β) > 0`. A weight `x` and its
reflection `s_β x = x - ⟨x, β^∨⟩ β` have the same value of `(x, x)`, and a weight strictly between
them has a smaller one: `(x - t β, x - t β) < (x, x)` for `0 < t < ⟨x, β^∨⟩`. The root form of a
finite root pairing over an ordered ring is such a form, so `x - t β` is not in the Weyl group orbit
of `x`.

This is used for affine reflections. The reflection of `x` in a hyperplane `⟨·, β^∨⟩ = c` with
`0 < c < ⟨x, β^∨⟩` is `x - (⟨x, β^∨⟩ - c) β`.

## Main results

* `RootPairing.InvariantForm.form_sub_smul_root_self`: the value of `(x - t β, x - t β)`.
* `RootPairing.InvariantForm.form_sub_smul_root_lt`: the inequality.
* `RootPairing.smul_sub_smul_root_ne`: `w • (x - t β) ≠ x` for every `w` in the Weyl group.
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

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A weight strictly between `x` and its reflection `s_β x` has a smaller value of an invariant
form with `(β, β) > 0`. -/
theorem InvariantForm.form_sub_smul_root_lt (B : P.InvariantForm) {x : M} {i : ι} {t : R}
    (hi : 0 < B.form (P.root i) (P.root i)) (ht : 0 < t) (hx : t < P.coroot' i x) :
    B.form (x - t • P.root i) (x - t • P.root i) < B.form x x := by
  rw [B.form_sub_smul_root_self, sub_lt_self_iff]
  exact mul_pos (mul_pos ht (sub_pos.mpr hx)) hi

/-- A weight strictly between `x` and its reflection `s_β x` is not in the Weyl group orbit of `x`,
for a finite root pairing. -/
theorem smul_sub_smul_root_ne [Finite ι] {x : M} {i : ι} {t : R} (ht : 0 < t)
    (hx : t < P.coroot' i x) (w : P.weylGroup) : w • (x - t • P.root i) ≠ x := by
  intro h
  have := Fintype.ofFinite ι
  have : P.IsAnisotropic := P.isAnisotropic_of_isValuedIn R
  have hi : 0 < P.toInvariantForm.form (P.root i) (P.root i) :=
    P.rootForm_pos_of_ne_zero (Submodule.subset_span (Set.mem_range_self i)) (P.ne_zero i)
  have hlt := P.toInvariantForm.form_sub_smul_root_lt hi ht hx
  have hw := InvariantForm.apply_weylGroup_smul P (B := P.toInvariantForm) w
    (x - t • P.root i) (x - t • P.root i)
  rw [h] at hw
  exact (hw ▸ hlt).false

end RootPairing
