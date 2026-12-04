/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ToralEndomorphism.Ergodic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.FiniteOrbit

/-!
# Ergodic toral endomorphisms and roots of unity

The toral endomorphism of an integer matrix `A` is ergodic for the Haar probability iff every
nonzero frequency has an infinite orbit under `n ↦ Aᵀ *ᵥ n`
(`TauCeti.ergodic_toralEndomorphism_iff`). Ergodicity forces `det A ≠ 0`, and for `det A ≠ 0` some
nonzero integer vector has a finite orbit under `Aᵀ` iff some eigenvalue of `Aᵀ`, equivalently of
`A` (`Matrix.spectrum_transpose`), is a root of unity
(`Matrix.exists_ne_zero_finite_orbit_mulVec_iff`). Hence the toral endomorphism of `A` is ergodic
iff `det A ≠ 0` and no eigenvalue of `A`, in any algebraically closed field of characteristic
zero, is a root of unity (`TauCeti.ergodic_toralEndomorphism_iff_forall_pow_ne_one`).

An eigenvalue `μ` of `A` has `μ ^ p = 1` iff `1` is an eigenvalue of `A ^ p`, that is
`det (1 - A ^ p) = 0`. This gives a criterion in terms of integer determinants
(`TauCeti.ergodic_toralEndomorphism_iff_det_one_sub_pow_ne_zero`).

## Main results

* `TauCeti.ergodic_toralEndomorphism_iff_forall_pow_ne_one`: ergodic iff `det A ≠ 0` and no
  eigenvalue of `A` is a root of unity.
* `TauCeti.ergodic_toralEndomorphism_iff_det_one_sub_pow_ne_zero`: ergodic iff `det A ≠ 0` and
  `det (1 - A ^ p) ≠ 0` for every `p > 0`.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Chapter 1, §1.5 (ergodicity of endomorphisms of compact abelian groups and of tori).
-/

public section

open MeasureTheory Matrix Set

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-- **Ergodic toral endomorphisms and roots of unity.** The toral endomorphism of an integer
matrix `A` is ergodic for the Haar probability iff `det A ≠ 0` and no eigenvalue of `A` in an
algebraically closed field `K` of characteristic zero is a root of unity. -/
theorem ergodic_toralEndomorphism_iff_forall_pow_ne_one (K : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] :
    Ergodic (toralEndomorphism A) volume ↔
      A.det ≠ 0 ∧ ∀ μ ∈ spectrum K (A.map (algebraMap ℤ K)), ∀ p : ℕ, 0 < p → μ ^ p ≠ 1 := by
  have hspec : spectrum K (Aᵀ.map (algebraMap ℤ K)) = spectrum K (A.map (algebraMap ℤ K)) := by
    rw [transpose_map, spectrum_transpose]
  constructor
  · intro h
    have hA := det_ne_zero_of_measurePreserving_toralEndomorphism h.toMeasurePreserving
    refine ⟨hA, fun μ hμ p hp hpow ↦ ?_⟩
    obtain ⟨n, hn, hfin⟩ := (exists_ne_zero_finite_orbit_mulVec_iff (K := K) Aᵀ
      (by rwa [det_transpose])).2 ⟨μ, hspec ▸ hμ, p, hp, hpow⟩
    exact ergodic_toralEndomorphism_iff.1 h n hn hfin
  · rintro ⟨hA, h⟩
    refine ergodic_toralEndomorphism_iff.2 fun n hn hfin ↦ ?_
    obtain ⟨μ, hμ, p, hp, hpow⟩ := (exists_ne_zero_finite_orbit_mulVec_iff (K := K) Aᵀ
      (by rwa [det_transpose])).1 ⟨n, hn, hfin⟩
    exact h μ (hspec ▸ hμ) p hp hpow

/-- A nonzero integer vector fixed by `A ^ p` exists iff `det (1 - A ^ p) = 0`. -/
private theorem exists_ne_zero_pow_mulVec_eq_self_iff_det (p : ℕ) :
    (∃ n : ι → ℤ, n ≠ 0 ∧ A ^ p *ᵥ n = n) ↔ (1 - A ^ p).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- **An integer criterion for ergodic toral endomorphisms.** The toral endomorphism of an integer
matrix `A` is ergodic for the Haar probability iff `det A ≠ 0` and `det (1 - A ^ p) ≠ 0` for every
`p > 0`. -/
theorem ergodic_toralEndomorphism_iff_det_one_sub_pow_ne_zero :
    Ergodic (toralEndomorphism A) volume ↔
      A.det ≠ 0 ∧ ∀ p : ℕ, 0 < p → (1 - A ^ p).det ≠ 0 := by
  rw [ergodic_toralEndomorphism_iff_forall_pow_ne_one ℂ]
  have h (p : ℕ) := (exists_ne_zero_pow_mulVec_eq_self_iff (K := ℂ) A p).symm.trans
    (exists_ne_zero_pow_mulVec_eq_self_iff_det p)
  refine and_congr_right fun _ ↦ ⟨fun hμ p hp hdet ↦ ?_, fun hdet μ hμs p hp hpow ↦ ?_⟩
  · obtain ⟨μ, hμs, hpow⟩ := (h p).2 hdet
    exact hμ μ hμs p hp hpow
  · exact hdet p hp ((h p).1 ⟨μ, hμs, hpow⟩)

end TauCeti
