/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Conjugation of principal congruence subgroups by rational matrices

Let `A` be a domain with fraction field `F`. For an ideal `I` of `A` the principal congruence
subgroup `Γ(I)` is the kernel of `SL(n, A) → SL(n, A ⧸ I)`. Conjugation by a matrix `k ∈ SL(n, F)`
need not preserve `SL(n, A)`, but it carries `Γ(J)` into `Γ(I)` for a suitable nonzero `J`: if
`s k` and `t k⁻¹` are integral, then `J = s t I` works. So conjugation by `k` is continuous for the
topology defined by the principal congruence subgroups of nonzero level.

## Main results

* `Matrix.SpecialLinearGroup.exists_forall_map_eq_conj_map_ker_map_quotientMk`: for `k ∈ SL(n, F)`
  and `I ≠ 0` there is `J ≠ 0` with `k Γ(J) k⁻¹ ⊆ Γ(I)`.
-/

public section

namespace Matrix.SpecialLinearGroup

/-- **Conjugation by rational matrices and congruence levels.** Let `F` be the fraction field of a
domain `A`, let `k ∈ SL(n, F)` and let `I` be a nonzero ideal of `A`. There is a nonzero ideal `J`
such that `k Γ(J) k⁻¹ ⊆ Γ(I)`. -/
theorem exists_forall_map_eq_conj_map_ker_map_quotientMk {n : Type*} [Fintype n] [DecidableEq n]
    {A F : Type*} [CommRing A] [Field F] [Algebra A F] [IsFractionRing A F]
    (k : SpecialLinearGroup n F) {I : Ideal A} (hI : I ≠ ⊥) :
    ∃ J : Ideal A, J ≠ ⊥ ∧ ∀ x ∈ (map (n := n) (Ideal.Quotient.mk J)).ker,
      ∃ y ∈ (map (n := n) (Ideal.Quotient.mk I)).ker,
        map (algebraMap A F) y = k * map (algebraMap A F) x * k⁻¹ := by
  have := (IsFractionRing.injective A F).isDomain
  -- clear the denominators of `k` and `k⁻¹`: `s k = K` and `t k⁻¹ = L`
  obtain ⟨s, K, hK⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors A)
    (k : Matrix n n F)
  obtain ⟨t, L, hL⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors A)
    ((k⁻¹ : SpecialLinearGroup n F) : Matrix n n F)
  refine ⟨Ideal.span {(t * s : A)} * I, mul_ne_zero ?_ hI, fun x hx ↦ ?_⟩
  · simp
  -- if `x = 1 + t s C` with `C` in `I`, then `k x k⁻¹ = 1 + K C L`
  choose C hCI hC using fun i j ↦
    Ideal.mem_span_singleton_mul.1 (mem_ker_map_quotientMk_iff.1 hx i j)
  have hxC : (x : Matrix n n A) = 1 + (t * s : A) • Matrix.of C := by
    ext i j
    simp [hC]
  have hy : (1 + K * Matrix.of C * L).map (algebraMap A F) =
      ((k * map (algebraMap A F) x * k⁻¹ : SpecialLinearGroup n F) : Matrix n n F) := by
    rw [Matrix.map_one_add_mul_mul_eq hL hK (coe_mul_coe_inv k), coe_mul, coe_mul, map_apply_coe,
      hxC]
  have hdet : (1 + K * Matrix.of C * L).det = 1 := by
    apply IsFractionRing.injective A F
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hy, det_coe, map_one]
  obtain ⟨y, hyM⟩ : ∃ y : SpecialLinearGroup n A, (y : Matrix n n A) = 1 + K * Matrix.of C * L :=
    ⟨⟨_, hdet⟩, rfl⟩
  refine ⟨y, mem_ker_map_quotientMk_iff.2 fun i j ↦ ?_,
    Subtype.ext (by rw [map_apply_coe, hyM, hy])⟩
  simp only [hyM, Matrix.add_apply, add_sub_cancel_left, Matrix.mul_apply, Matrix.of_apply]
  exact I.sum_mem fun _ _ ↦ I.mul_mem_right _ (I.sum_mem fun _ _ ↦ I.mul_mem_left _ (hCI _ _))

end Matrix.SpecialLinearGroup
