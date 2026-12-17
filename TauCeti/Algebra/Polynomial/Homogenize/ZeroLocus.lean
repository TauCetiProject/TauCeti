/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation

/-!
# Zeros of the binary form of a polynomial without roots

Let `p` be a polynomial of positive degree over a field `K` with no root in `K`. Its
homogenization `p.homogenize p.natDegree` is a binary form whose only point in `K²` is the origin
(`Polynomial.zeroLocus_span_homogenize_natDegree`). Its quotient is nevertheless large: the class
of `X 1` modulo the binary form `p.homogenize n` is transcendental over `K` for every
`n ≥ p.natDegree` (`Polynomial.transcendental_quotient_mk_X_one_span_homogenize`). For example
`x ^ 2 + 1` over `ℝ` gives the form `x ^ 2 + y ^ 2`, whose only real zero is the origin and whose
quotient contains the polynomial ring `ℝ[y]`.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K]

/-- If `p` has positive degree and no root in `K`, the origin is the only point in `K²` of the
binary form `p.homogenize p.natDegree`. -/
theorem zeroLocus_span_homogenize_natDegree {p : K[X]} (hp : 0 < p.natDegree)
    (hroot : ∀ a, ¬p.IsRoot a) :
    MvPolynomial.zeroLocus K (Ideal.span {p.homogenize p.natDegree}) = {0} := by
  ext x
  simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_eq_eval,
    eval_homogenize_natDegree_eq_zero_iff hp hroot]

/-- If `p` has positive degree and `p.natDegree ≤ n`, the class of `X 1` modulo the binary form
`p.homogenize n` is transcendental over `K`. -/
theorem transcendental_quotient_mk_X_one_span_homogenize {p : K[X]} (hp : 0 < p.natDegree)
    {n : ℕ} (hn : p.natDegree ≤ n) :
    Transcendental K (Ideal.Quotient.mk (Ideal.span {p.homogenize n}) (MvPolynomial.X 1)) := by
  -- Evaluate at `(α T, T)` in `L[T]`, for a root `α` of `p` in an algebraic closure `L`.
  let L := AlgebraicClosure K
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero L p (natDegree_pos_iff_degree_pos.mp hp).ne'
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] L[X] := MvPolynomial.aeval ((X : L[X]) • ![C α, 1])
  -- The form is homogeneous of degree `n`, so its value there is `T ^ n * p(α) = 0`.
  have hψ : ψ (p.homogenize n) = 0 := by
    have hhom := (isHomogeneous_homogenize (n := n) p).map (algebraMap K L[X])
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, hhom.eval_smul,
      MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    simpa [aeval_homogenize_of_eq_one hn, hα] using aeval_algebraMap_apply L[X] α p
  have hI : ∀ a ∈ Ideal.span {p.homogenize n}, ψ a = 0 := fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hψ, mul_zero]
  let φ := Ideal.Quotient.liftₐ (Ideal.span {p.homogenize n}) ψ hI
  have hX : φ (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = X := by
    have h := congr($(Ideal.Quotient.liftₐ_comp _ ψ hI) (MvPolynomial.X 1))
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    rw [h]
    simp [ψ]
  intro halg
  have h := halg.algHom φ
  rw [hX] at h
  exact (transcendental_X L).restrictScalars (algebraMap K L).injective h

end Polynomial
