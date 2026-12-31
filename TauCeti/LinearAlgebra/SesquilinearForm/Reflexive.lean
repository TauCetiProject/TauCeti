/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# Classification of reflexive sesquilinear forms

A sesquilinear form `B : M →ₛₗ[σ] M →ₗ[R] R` is reflexive (`LinearMap.IsRefl`) when
`B x y = 0 → B y x = 0` for all `x` and `y`. This file proves the Birkhoff–von Neumann
classification of reflexive forms, without any restriction on the characteristic:

* `LinearMap.IsRefl.map_mul_eq`: for any `x, y, z`, `σ (B x y) * B z x = σ (B x z) * B y x`.
* `LinearMap.IsRefl.apply_self_mul_map_eq`: over a commutative ring without zero divisors with an
  involutive ring endomorphism `σ`, any pivot `p` satisfies
  `B p p * σ (B x y) = σ (B p p) * B y x` for all `x, y`.
* `LinearMap.IsRefl.isSymm_or_isAlt`: over a commutative ring without zero divisors, every
  reflexive bilinear form is either symmetric or alternating.
* `LinearMap.IsRefl.exists_smul_isSymm`: over a commutative ring without zero divisors with a
  non-identity involutive ring endomorphism `σ`, some nonzero scalar multiple of `B` is
  `σ`-Hermitian (`LinearMap.IsSymm`).
* `LinearMap.IsRefl.exists_mul_map_eq`: over a field with an involutive ring endomorphism `σ`,
  every reflexive `σ`-sesquilinear form satisfies `B y x = c * σ (B x y)` for a nonzero scalar `c`
  with `c * σ c = 1`.

These results turn the polarity-induced orthogonality relation `h x y = 0 ↔ h y x = 0` into a
symmetric or Hermitian form in the proofs of the real and complex Kakutani–Mackey theorems.

## References

* E. Artin, *Geometric Algebra*, Chapter III, §1 (orthogonality and reflexive forms).
* G. Birkhoff, J. von Neumann, *The logic of quantum mechanics*, Ann. of Math. 37 (1936),
  823–843.
* M. Pankov, *Wigner-type theorems for Hilbert Grassmannians*, London Mathematical Society
  Lecture Note Series 460, Cambridge University Press, 2020, §3.3.
-/

public section

namespace LinearMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R}
  {B : M →ₛₗ[σ] M →ₗ[R] R}

/-- A reflexive `σ`-sesquilinear form satisfies the identity
`σ (B x y) * B z x = σ (B x z) * B y x` for all `x, y, z`. -/
theorem IsRefl.map_mul_eq (hB : B.IsRefl) (x y z : M) :
    σ (B x y) * B z x = σ (B x z) * B y x := by
  have h : B x (B x y • z - B x z • y) = 0 := by
    simp [map_sub, map_smul, smul_eq_mul, mul_comm]
  have h' := hB x _ h
  simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h'
  exact sub_eq_zero.mp h'

/-- **Fixed-pivot identity for reflexive forms.** Over a commutative ring without zero divisors
with an involutive ring endomorphism `σ`, if `B` is reflexive, then every pivot `p` satisfies
`B p p * σ (B x y) = σ (B p p) * B y x` for all `x, y`. -/
theorem IsRefl.apply_self_mul_map_eq [NoZeroDivisors R] (hσ : Function.Involutive σ)
    (hB : B.IsRefl) (p x y : M) :
    B p p * σ (B x y) = σ (B p p) * B y x := by
  by_cases hp : B p p = 0
  · simp [hp]
  have hp_row (z : M) : B p p * σ (B p z) = σ (B p p) * B z p := by
    simpa [mul_comm] using hB.map_mul_eq p z p
  have h_ne {u : M} (hu : B p u ≠ 0) (v : M) :
      B p p * σ (B u v) = σ (B p p) * B v u := by
    have hpu : σ (B p p) * B p u = B p p * σ (B u p) := by
      simpa [map_mul, hσ _] using congrArg σ (hp_row u)
    have h1 := hB.map_mul_eq u v p
    refine mul_left_cancel₀ hu ?_
    calc B p u * (B p p * σ (B u v))
        = B p p * (σ (B u v) * B p u) := by rw [mul_left_comm, mul_comm (B p u)]
      _ = B p p * (σ (B u p) * B v u) := by rw [h1]
      _ = (B p p * σ (B u p)) * B v u := (mul_assoc _ _ _).symm
      _ = (σ (B p p) * B p u) * B v u := by rw [hpu]
      _ = B p u * (σ (B p p) * B v u) := by rw [mul_assoc, mul_left_comm]
  by_cases hx : B p x ≠ 0
  · exact h_ne hx y
  push Not at hx
  have hpx : B p (p + x) ≠ 0 := by rwa [map_add, hx, add_zero]
  have h := h_ne hpx y
  simp only [map_add, LinearMap.add_apply, mul_add, hp_row y] at h
  exact add_left_cancel h

/-- Over a commutative ring without zero divisors, every reflexive bilinear form is either
symmetric or alternating. -/
theorem IsRefl.isSymm_or_isAlt [NoZeroDivisors R] {B : M →ₗ[R] M →ₗ[R] R} (hB : B.IsRefl) :
    B.IsSymm ∨ B.IsAlt := by
  by_cases halt : B.IsAlt
  · exact Or.inr halt
  obtain ⟨p, hp⟩ : ∃ p : M, B p p ≠ 0 := by by_contra! h; exact halt h
  exact Or.inl ⟨fun x y ↦ mul_left_cancel₀ hp (hB.apply_self_mul_map_eq (fun _ ↦ rfl) p x y)⟩

/-- Over a commutative ring without zero divisors with a non-identity involutive ring
endomorphism `σ`, every reflexive `σ`-sesquilinear form becomes `σ`-Hermitian after scaling by a
nonzero scalar. -/
theorem IsRefl.exists_smul_isSymm [NoZeroDivisors R] (hσ : Function.Involutive σ)
    (hσne : σ ≠ RingHom.id R) (hB : B.IsRefl) :
    ∃ α : R, α ≠ 0 ∧ (α • B).IsSymm := by
  obtain ⟨z, hz⟩ : ∃ z : R, σ z ≠ z := by
    by_contra! hz; exact hσne (RingHom.ext hz)
  by_cases hB0 : B = 0
  · have : Nontrivial R := ⟨⟨σ z, z, hz⟩⟩
    exact ⟨1, one_ne_zero, ⟨fun x y ↦ by simp [hB0]⟩⟩
  have hz' : z - σ z ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hz.symm)
  obtain ⟨p, hp⟩ : ∃ p : M, B p p ≠ 0 := by
    by_contra! h
    exact hB0 (eq_zero_of_forall_apply_self_eq_zero hz' h)
  refine ⟨σ (B p p), (map_ne_zero_iff σ hσ.injective).mpr hp, ⟨fun x y ↦ ?_⟩⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hσ _]
  exact hB.apply_self_mul_map_eq hσ p x y

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K}

/-- **Birkhoff–von Neumann reflexive-form lemma.** Over a field (of arbitrary characteristic) with
an involutive ring endomorphism `σ`, every reflexive `σ`-sesquilinear form satisfies
`B y x = c * σ (B x y)` for a nonzero scalar `c` with `c * σ c = 1`. -/
theorem IsRefl.exists_mul_map_eq (hσ : Function.Involutive σ) (hB : B.IsRefl) :
    ∃ c : K, c ≠ 0 ∧ c * σ c = 1 ∧ ∀ x y, B y x = c * σ (B x y) := by
  by_cases hσid : σ = RingHom.id K
  · subst hσid
    rcases hB.isSymm_or_isAlt with hS | hA
    · exact ⟨1, one_ne_zero, by simp, fun x y ↦ by simpa using (hS.eq x y).symm⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp, fun x y ↦ by simpa using (hA.neg x y).symm⟩
  by_cases hB0 : B = 0
  · exact ⟨1, one_ne_zero, by simp, fun x y ↦ by simp [hB0]⟩
  obtain ⟨z, hz⟩ : ∃ z : K, σ z ≠ z := by
    by_contra! hz; exact hσid (RingHom.ext hz)
  have hz' : z - σ z ∈ nonZeroDivisors K :=
    mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hz.symm)
  obtain ⟨p, hp⟩ : ∃ p : V, B p p ≠ 0 := by
    by_contra! h
    exact hB0 (eq_zero_of_forall_apply_self_eq_zero hz' h)
  have hσp : σ (B p p) ≠ 0 := (map_ne_zero_iff σ hσ.injective).mpr hp
  refine ⟨B p p / σ (B p p), div_ne_zero hp hσp, ?_, fun x y ↦ ?_⟩
  · simp only [map_div₀, hσ _]
    field_simp [hp, hσp]
  · rw [div_mul_eq_mul_div, eq_div_iff hσp, mul_comm (B y x)]
    exact (hB.apply_self_mul_map_eq hσ p x y).symm

end Field

end LinearMap
