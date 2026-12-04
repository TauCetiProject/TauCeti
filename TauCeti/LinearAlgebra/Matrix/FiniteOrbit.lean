/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Finite orbits of integer vectors and roots of unity among eigenvalues

For an integer matrix `A`, a nonzero integer vector `n` with `A^p *ᵥ n = n` for some `p > 0`
exists exactly when some complex eigenvalue `μ` of `A` satisfies `μ ^ p = 1`: both say that `1` is
an eigenvalue of `A^p`, an integer matrix, so that `det (A^p - 1) = 0`, and the complex eigenvalues
of `A^p` are the `p`-th powers of those of `A` (`spectrum.map_pow_of_pos`).

When `det A ≠ 0`, the map `n ↦ A *ᵥ n` is injective, so a nonzero vector has a finite orbit under
it exactly when it is periodic. Hence some nonzero integer vector has a finite orbit under `A` iff
some eigenvalue of `A` is a root of unity (`Matrix.exists_ne_zero_finite_orbit_mulVec_iff`). By
`spectrum_transpose` the same holds for `Aᵀ`. This translates the Fourier criterion for
ergodicity of the toral endomorphism of `A` (every nonzero frequency has an infinite orbit under
`Aᵀ`) into the eigenvalue criterion of the roadmap.

## Main results

* `Matrix.exists_ne_zero_pow_mulVec_eq_self_iff`: periodic nonzero integer vectors of period
  dividing `p` and eigenvalues `μ` with `μ ^ p = 1`.
* `Matrix.exists_ne_zero_finite_orbit_mulVec_iff`: for `det A ≠ 0`, finite orbits of nonzero
  integer vectors and roots of unity among the eigenvalues.
-/

public section

open Set

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The iterates of `n ↦ A *ᵥ n` are multiplication by the powers of `A`. -/
theorem iterate_mulVec {R : Type*} [Semiring R] (A : Matrix ι ι R) (p : ℕ) (n : ι → R) :
    (A *ᵥ ·)^[p] n = (A ^ p) *ᵥ n := by
  induction p with
  | zero => simp
  | succ p ih => rw [Function.iterate_succ_apply', ih, mulVec_mulVec, pow_succ']

/-- For an integer matrix `B`, a nonzero integer vector fixed by `B` exists iff `1` is a complex
eigenvalue of `B`. -/
theorem exists_ne_zero_mulVec_eq_self_iff_one_mem_spectrum (B : Matrix ι ι ℤ) :
    (∃ n : ι → ℤ, n ≠ 0 ∧ B *ᵥ n = n) ↔ (1 : ℂ) ∈ spectrum ℂ (B.map (Int.castRingHom ℂ)) := by
  have h₁ : (∃ n : ι → ℤ, n ≠ 0 ∧ B *ᵥ n = n) ↔ (B - 1).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    simp only [sub_mulVec, one_mulVec, sub_eq_zero]
  have h₂ : ((B - 1).map (Int.castRingHom ℂ)).det = 0 ↔ (B - 1).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← (Int.castRingHom ℂ).map_det,
      map_eq_zero_iff _ (Int.castRingHom ℂ).injective_int]
  rw [h₁, ← h₂, spectrum.mem_iff, map_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
    show (1 : Matrix ι ι ℂ) - B.map (Int.castRingHom ℂ) = -(B.map (Int.castRingHom ℂ) - 1) from
      (neg_sub _ _).symm, det_neg, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))]

/-- **Periodic integer vectors and roots of unity.** For an integer matrix `A` and `p > 0`, some
nonzero integer vector satisfies `A ^ p *ᵥ n = n` iff some complex eigenvalue `μ` of `A` has
`μ ^ p = 1`. -/
theorem exists_ne_zero_pow_mulVec_eq_self_iff (A : Matrix ι ι ℤ) {p : ℕ} (hp : 0 < p) :
    (∃ n : ι → ℤ, n ≠ 0 ∧ (A ^ p) *ᵥ n = n) ↔
      ∃ μ ∈ spectrum ℂ (A.map (Int.castRingHom ℂ)), μ ^ p = 1 := by
  rw [exists_ne_zero_mulVec_eq_self_iff_one_mem_spectrum, Matrix.map_pow,
    spectrum.map_pow_of_pos _ hp]
  simp only [mem_image]

/-- **Finite orbits and roots of unity.** For an integer matrix `A` with `det A ≠ 0`, some nonzero
integer vector has a finite orbit under `n ↦ A *ᵥ n` iff some complex eigenvalue of `A` is a root
of unity. -/
theorem exists_ne_zero_finite_orbit_mulVec_iff {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    (∃ n : ι → ℤ, n ≠ 0 ∧ (range fun k : ℕ ↦ (A *ᵥ ·)^[k] n).Finite) ↔
      ∃ μ ∈ spectrum ℂ (A.map (Int.castRingHom ℂ)), ∃ p : ℕ, 0 < p ∧ μ ^ p = 1 := by
  constructor
  · rintro ⟨n, hn, hfin⟩
    -- two iterates agree, and injectivity makes `n` periodic
    obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ ↦
      (A *ᵥ ·)^[k] n) (fun k ↦ mem_range_self k) hfin
    have hinj : Function.Injective (A *ᵥ ·)^[i] :=
      (mulVec_injective_of_det_ne_zero hA).iterate i
    have hper : (A *ᵥ ·)^[j - i] n = n := by
      refine hinj ?_
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le, heq]
    obtain ⟨μ, hμ, hpow⟩ := (exists_ne_zero_pow_mulVec_eq_self_iff A (Nat.sub_pos_of_lt hij)).1
      ⟨n, hn, by rwa [← iterate_mulVec]⟩
    exact ⟨μ, hμ, j - i, Nat.sub_pos_of_lt hij, hpow⟩
  · rintro ⟨μ, hμ, p, hp, hpow⟩
    obtain ⟨n, hn, hfix⟩ := (exists_ne_zero_pow_mulVec_eq_self_iff A hp).2 ⟨μ, hμ, hpow⟩
    have hper : Function.IsPeriodicPt (A *ᵥ ·) p n := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_mulVec, hfix]
    refine ⟨n, hn, ((finite_Iio p).image fun k ↦ (A *ᵥ ·)^[k] n).subset ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨k % p, Nat.mod_lt k hp, hper.iterate_mod_apply k⟩

end Matrix
