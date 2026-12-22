/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Convex.PartitionOfUnity

/-!
# Density of vector-valued trigonometric polynomials

Let `E` be a complex normed space. The continuous loops `x ↦ fourier n x • v`, for `n : ℤ` and
`v : E`, span a uniformly dense subspace of `C(AddCircle T, E)`
(`AddCircle.span_fourier_smul_const_closure_eq_top`). This extends Mathlib's
`AddCircle.span_fourier_closure_eq_top` from scalar functions to functions with values in `E`, with
no completeness assumption on `E`: a continuous loop is uniformly close to a finite sum
`∑ ρₖ • vₖ` with scalar continuous coefficients, by a partition of unity on the circle.

A trigonometric polynomial becomes an ordinary polynomial in `z = fourier 1` after multiplication
by a power of `z`. In this form, density says that the loops `f` for which some `zᴺ • f` is a
polynomial `∑ zᵏ • aₖ` with coefficients in `E` are dense
(`AddCircle.dense_setOf_fourier_smul_eq_sum`).

The invertible loop `zⁿ` with values in the scalars of a complex normed algebra `A` is the unit
`AddCircle.fourierUnit A n` of `C(AddCircle T, A)`.

## Main definitions

* `AddCircle.fourierUnit`: the invertible loop `zⁿ`, with values in the scalars of `A`.

## Main statements

* `AddCircle.span_fourier_smul_const_closure_eq_top`: trigonometric polynomials with coefficients
  in `E` are dense in `C(AddCircle T, E)`.
* `AddCircle.dense_setOf_fourier_smul_eq_sum`: the same statement for polynomials in `z` and `z⁻¹`,
  written as `z⁻ᴺ` times a polynomial in `z`.
-/

public section

open Submodule Set

namespace AddCircle

variable {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Vector-valued trigonometric polynomials are dense**: the linear span of the loops
`x ↦ fourier n x • v`, for `n : ℤ` and `v : E`, is uniformly dense in the continuous functions from
the circle to the complex normed space `E`. -/
theorem span_fourier_smul_const_closure_eq_top :
    (span ℂ (range fun p : ℤ × E ↦
      fourier (T := T) p.1 • ContinuousMap.const (AddCircle T) p.2)).topologicalClosure = ⊤ := by
  set R := span ℂ (range fun p : ℤ × E ↦
    fourier (T := T) p.1 • ContinuousMap.const (AddCircle T) p.2)
  set P : Submodule ℂ C(AddCircle T, E) := R.topologicalClosure
  have hPcl : IsClosed (P : Set C(AddCircle T, E)) := R.isClosed_topologicalClosure
  -- The loops `g(x) v`, for `g` scalar and `v ∈ E`, are uniform limits of trigonometric
  -- polynomials with coefficients in `ℂ v`.
  have hsmul (v : E) (g : C(AddCircle T, ℂ)) :
      g • ContinuousMap.const (AddCircle T) v ∈ P := by
    set m := ContinuousLinearMap.compLeftContinuous ℂ (AddCircle T)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v)
    have hm (f : C(AddCircle T, ℂ)) : m f = f • ContinuousMap.const (AddCircle T) v :=
      ContinuousMap.ext fun _ ↦ by simp [m]
    rw [← hm]
    have hle : span ℂ (range (fourier (T := T))) ≤ P.comap m.toLinearMap :=
      span_le.2 <| by
        rintro _ ⟨n, rfl⟩
        refine R.le_topologicalClosure ?_
        rw [ContinuousLinearMap.coe_coe, hm]
        exact subset_span ⟨(n, v), rfl⟩
    have hcl : (P.comap m.toLinearMap).topologicalClosure = P.comap m.toLinearMap :=
      (hPcl.preimage m.continuous).submodule_topologicalClosure_eq
    have := topologicalClosure_mono hle
    rw [span_fourier_closure_eq_top, hcl] at this
    exact this mem_top
  -- Every continuous loop is a uniform limit of finite sums of such loops, via a partition of
  -- unity on the circle.
  refine eq_top_iff.2 fun ψ _ ↦ ?_
  rw [← SetLike.mem_coe, ← hPcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, ρ, hρ⟩ := ψ.exists_partitionOfUnity_dist_finsum_smul_le (half_pos hε)
  refine ⟨∑ k : u, (⟨fun x ↦ (ρ k x : ℂ), Complex.continuous_ofReal.comp (ρ k).continuous⟩ :
      C(AddCircle T, ℂ)) • ContinuousMap.const (AddCircle T) (ψ k),
    SetLike.mem_coe.2 (P.sum_mem fun k _ ↦ hsmul _ _), ?_⟩
  calc dist ψ _
      ≤ ε / 2 := (ContinuousMap.dist_le (half_pos hε).le).2 fun x ↦ by
        rw [dist_comm]
        simpa only [FunLike.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply',
          ContinuousMap.coe_mk, ContinuousMap.const_apply, Complex.coe_smul,
          finsum_eq_sum_of_fintype] using hρ x
    _ < ε := half_lt_self hε

/-- **Laurent polynomial loops are dense**: writing `z = fourier 1`, the continuous loops `f` in
the complex normed space `E` for which some `zᴺ • f` is a polynomial `∑ zᵏ • aₖ` in `z`, with
coefficients `aₖ` in `E`, are uniformly dense in `C(AddCircle T, E)`. -/
theorem dense_setOf_fourier_smul_eq_sum :
    Dense {f : C(AddCircle T, E) | ∃ (N : ℕ) (a : ℕ → E), ∀ x, fourier N x • f x =
      ∑ k ∈ Finset.range (2 * N + 1), fourier (k : ℤ) x • a k} := by
  -- Every large enough power of `z` serves, so that the property is stable under sums.
  let Q (f : C(AddCircle T, E)) : Prop := ∃ N : ℕ, ∀ M ≥ N, ∃ a : ℕ → E, ∀ x,
    fourier (M : ℤ) x • f x = ∑ k ∈ Finset.range (2 * M + 1), fourier (k : ℤ) x • a k
  refine (dense_iff_topologicalClosure_eq_top.2
    (span_fourier_smul_const_closure_eq_top (T := T) (E := E))).mono fun f hf ↦ ?_
  suffices hQ : Q f by
    obtain ⟨N, hN⟩ := hQ
    exact ⟨N, hN N le_rfl⟩
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨⟨n, v⟩, rfl⟩ := hf
    refine ⟨n.natAbs, fun M hM ↦ ⟨fun k ↦ if k = (n + M).toNat then v else 0, fun x ↦ ?_⟩⟩
    have hk : (((n + M).toNat : ℕ) : ℤ) = M + n := by lia
    have hmem : (n + M).toNat ∈ Finset.range (2 * M + 1) := Finset.mem_range.2 (by lia)
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', hmem, ite_true, hk, fourier_add,
      ContinuousMap.smul_apply', ContinuousMap.const_apply, mul_smul]
  | zero => exact ⟨0, fun M _ ↦ ⟨0, fun x ↦ by simp⟩⟩
  | add f g _ _ hf hg =>
    obtain ⟨N, hN⟩ := hf
    obtain ⟨N', hN'⟩ := hg
    refine ⟨max N N', fun M hM ↦ ?_⟩
    obtain ⟨a, ha⟩ := hN M (le_of_max_le_left hM)
    obtain ⟨b, hb⟩ := hN' M (le_of_max_le_right hM)
    exact ⟨fun k ↦ a k + b k, fun x ↦ by
      simp only [add_apply, smul_add, ha, hb, Finset.sum_add_distrib]⟩
  | smul c f _ hf =>
    obtain ⟨N, hN⟩ := hf
    refine ⟨N, fun M hM ↦ ?_⟩
    obtain ⟨a, ha⟩ := hN M hM
    exact ⟨fun k ↦ c • a k, fun x ↦ by
      simp only [smul_apply, smul_comm _ c, ha, Finset.smul_sum]⟩

section FourierUnit

variable {T : ℝ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

open ContinuousMap

variable (A) in
/-- The invertible loop `zⁿ = fourier n`, as a loop in the scalars of the algebra `A`. -/
noncomputable def fourierUnit (n : ℤ) : C(AddCircle T, A)ˣ where
  val := fourier n • 1
  inv := fourier (-n) • 1
  val_inv := ContinuousMap.ext fun x ↦ by
    rw [mul_apply, ContinuousMap.smul_apply', ContinuousMap.smul_apply', one_apply,
      smul_mul_smul_comm, ← fourier_add]
    simp
  inv_val := ContinuousMap.ext fun x ↦ by
    rw [mul_apply, ContinuousMap.smul_apply', ContinuousMap.smul_apply', one_apply,
      smul_mul_smul_comm, ← fourier_add]
    simp

@[simp]
theorem fourierUnit_apply (n : ℤ) (x : AddCircle T) :
    (fourierUnit A n : C(AddCircle T, A)ˣ).val x = fourier n x • 1 :=
  (rfl)

@[simp]
theorem fourierUnit_zero : fourierUnit A (T := T) 0 = 1 :=
  Units.ext <| ContinuousMap.ext fun x ↦ by simp

theorem fourierUnit_add (m n : ℤ) :
    fourierUnit A (T := T) (m + n) = fourierUnit A m * fourierUnit A n :=
  Units.ext <| ContinuousMap.ext fun x ↦ by
    rw [Units.val_mul, mul_apply, fourierUnit_apply, fourierUnit_apply,
      fourierUnit_apply, fourier_add, smul_mul_smul_comm, one_mul]

@[simp]
theorem fourierUnit_one_pow (k : ℕ) : fourierUnit A (T := T) 1 ^ k = fourierUnit A k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourierUnit_add]

/-- The inverse of the loop `zⁿ` is `z⁻ⁿ`. -/
@[simp]
theorem fourierUnit_neg (n : ℤ) : fourierUnit A (T := T) (-n) = (fourierUnit A n)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← fourierUnit_add, neg_add_cancel, fourierUnit_zero]

@[simp]
theorem fourierUnit_one_zpow (n : ℤ) : fourierUnit A (T := T) 1 ^ n = fourierUnit A n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

end FourierUnit

end AddCircle
