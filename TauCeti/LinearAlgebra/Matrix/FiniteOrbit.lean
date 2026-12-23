/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Finite orbits of integer vectors and roots of unity among eigenvalues

Let `R` be a commutative ring inside a field `K`, for instance `ℤ` inside `ℂ`. Such an `R` is an
integral domain, so this need not be assumed separately. For a matrix `A`
over `R`, a nonzero vector `n` over `R` with `A^p *ᵥ n = n` exists exactly when some eigenvalue `μ`
of `A` in `K` satisfies `μ ^ p = 1`, provided `K` is algebraically closed: both say that `1` is an
eigenvalue of `A^p`, a matrix over `R`, so that `det (1 - A^p) = 0`, and the eigenvalues of `A^p`
in `K` are the `p`-th powers of those of `A` (`spectrum.map_pow_of_nonempty`).

When `det A ≠ 0`, the map `n ↦ A *ᵥ n` is injective, so a nonzero vector has a finite orbit under
it exactly when it is periodic. Hence some nonzero vector over `R` has a finite orbit under `A`
iff some eigenvalue of `A` in `K` is a root of unity
(`Matrix.exists_ne_zero_finite_orbit_mulVec_iff`). By `spectrum_transpose` the same holds for
`Aᵀ`. For an integer matrix `A` with `det A ≠ 0` this translates the Fourier criterion for
ergodicity of the toral endomorphism of `A` (every nonzero frequency has an infinite orbit under
`Aᵀ`) into the criterion that this endomorphism is ergodic iff no complex eigenvalue of `A` is a
root of unity.

## Main results

* `Matrix.exists_ne_zero_mulVec_eq_self_iff_det_one_sub_eq_zero`: nonzero fixed vectors and
  `det (1 - M) = 0`.
* `Matrix.exists_ne_zero_pow_mulVec_eq_self_iff`: periodic nonzero vectors of period dividing `p`
  and eigenvalues `μ` with `μ ^ p = 1`.
* `Matrix.exists_ne_zero_finite_orbit_mulVec_iff`: for `det A ≠ 0`, finite orbits of nonzero
  vectors and roots of unity among the eigenvalues.
-/

public section

open Set

namespace Matrix

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Field K]
  [Algebra R K] [FaithfulSMul R K]

/-- For a matrix `M` over an integral domain `R`, a nonzero vector fixed by `M` exists iff
`det (1 - M) = 0`: the case `μ = 1` of `Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul`. -/
theorem exists_ne_zero_mulVec_eq_self_iff_det_one_sub_eq_zero [IsDomain R] (M : Matrix ι ι R) :
    (∃ v : ι → R, v ≠ 0 ∧ M *ᵥ v = v) ↔ (1 - M).det = 0 := by
  simpa [Polynomial.IsRoot.def, eval_charpoly] using
    (isRoot_charpoly_iff_exists_mulVec_eq_smul (A := M) (μ := 1)).symm

/-- For a matrix `B` over a commutative ring `R` inside a field `K`, a nonzero vector over `R`
fixed by `B` exists iff `1` is an eigenvalue of `B` in `K`. -/
theorem exists_ne_zero_mulVec_eq_self_iff_one_mem_spectrum (B : Matrix ι ι R) :
    (∃ n : ι → R, n ≠ 0 ∧ B *ᵥ n = n) ↔ (1 : K) ∈ spectrum K (B.map (algebraMap R K)) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain (algebraMap R K)
  have h₂ : (1 : Matrix ι ι K) - B.map (algebraMap R K) = (algebraMap R K).mapMatrix (1 - B) := by
    rw [map_sub, map_one, RingHom.mapMatrix_apply]
  rw [exists_ne_zero_mulVec_eq_self_iff_det_one_sub_eq_zero, spectrum.mem_iff, map_one,
    isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, h₂, ← RingHom.map_det,
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R K)]

/-- **Periodic vectors and roots of unity.** For a matrix `A` over a commutative ring `R` inside
an algebraically closed field `K`, some nonzero vector over `R` satisfies `A ^ p *ᵥ n = n` iff
some eigenvalue `μ` of `A` in `K` has `μ ^ p = 1`. -/
theorem exists_ne_zero_pow_mulVec_eq_self_iff [IsAlgClosed K] (A : Matrix ι ι R) (p : ℕ) :
    (∃ n : ι → R, n ≠ 0 ∧ A ^ p *ᵥ n = n) ↔
      ∃ μ ∈ spectrum K (A.map (algebraMap R K)), μ ^ p = 1 := by
  rw [exists_ne_zero_mulVec_eq_self_iff_one_mem_spectrum (K := K), Matrix.map_pow]
  cases isEmpty_or_nonempty ι
  · simp [spectrum.of_subsingleton]
  · rw [spectrum.map_pow_of_nonempty (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K _)]
    simp only [mem_image]

/-- **Finite orbits and roots of unity.** For a matrix `A` over a commutative ring `R` inside an
algebraically closed field `K`, with `det A ≠ 0`, some nonzero vector over `R` has a finite orbit
under `n ↦ A *ᵥ n` iff some eigenvalue of `A` in `K` is a root of unity. -/
theorem exists_ne_zero_finite_orbit_mulVec_iff [IsAlgClosed K] (A : Matrix ι ι R)
    (hA : A.det ≠ 0) :
    (∃ n : ι → R, n ≠ 0 ∧ (range fun k : ℕ ↦ (A *ᵥ ·)^[k] n).Finite) ↔
      ∃ μ ∈ spectrum K (A.map (algebraMap R K)), ∃ p : ℕ, 0 < p ∧ μ ^ p = 1 := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain (algebraMap R K)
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
    obtain ⟨μ, hμ, hpow⟩ := (exists_ne_zero_pow_mulVec_eq_self_iff (K := K) A (j - i)).1
      ⟨n, hn, by rwa [← mulVec_iterate_apply]⟩
    exact ⟨μ, hμ, j - i, Nat.sub_pos_of_lt hij, hpow⟩
  · rintro ⟨μ, hμ, p, hp, hpow⟩
    obtain ⟨n, hn, hfix⟩ := (exists_ne_zero_pow_mulVec_eq_self_iff A p).2 ⟨μ, hμ, hpow⟩
    have hper : Function.IsPeriodicPt (A *ᵥ ·) p n := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, mulVec_iterate_apply, hfix]
    refine ⟨n, hn, ((finite_Iio p).image fun k ↦ (A *ᵥ ·)^[k] n).subset ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨k % p, Nat.mod_lt k hp, hper.iterate_mod_apply k⟩

end Matrix
