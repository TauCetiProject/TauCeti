/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Trace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.CharP.Two
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.QuadraticForm.Arf.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.Binary.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.Trace.RestrictScalars

/-!
# Normal forms of nonsingular quadratic forms over a finite field of characteristic two

Let `k` be a finite field of characteristic two, viewed as an algebra over `ZMod 2`. A
finite-dimensional quadratic form over `k` is nonsingular when its polar form is nondegenerate.
Over `k` the Arf invariant is the absolute-trace invariant `QuadraticMap.traceArf` in `ZMod 2`.
This file proves that every nonsingular form is an orthogonal sum of hyperbolic planes and at most
one anisotropic plane `[1, c]`.

A form with invariant `0` is a sum of hyperbolic planes
(`QuadraticMap.traceArf_eq_zero_iff_equivalent_pi_binaryQuadraticForm_zero`). A form with
invariant `1` has the invariant of `[a, b]` plus hyperbolic planes for each `a`, `b` with
`Tr (a * b) = 1`,
so Arf's theorem `QuadraticMap.equivalent_iff_finrank_eq_and_traceArf_eq` makes the two forms
isometric.

## Main statements

* `QuadraticMap.traceArf_eq_one_iff_equivalent_binaryQuadraticForm_prod_pi`: a form of
  dimension `2 * (m + 1)` has invariant `1` exactly when it is isometric to `[a, b]` plus `m`
  hyperbolic planes, for any `a`, `b` with `Tr (a * b) = 1`.
* `QuadraticMap.exists_equivalent_pi_binaryQuadraticForm_zero_or_anisotropic_prod_pi`: a
  nonsingular form is isometric to a sum of hyperbolic planes, or to an anisotropic plane `[1, c]`
  plus hyperbolic planes.

## References

* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Chapter II, §13.
* P. J. Cameron, *Projective and Polar Spaces*, second edition, Chapter 6, Theorem 6.7.
-/

public section

open TauCeti

attribute [local instance] charP_two_of_algebra_zmod_two

namespace QuadraticMap

variable {k : Type*} [Field k] [Algebra (ZMod 2) k]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- Over a field `k` of characteristic two, fix `a b : k` with `Tr (a * b) = 1`; such `a`, `b`
exist only when `k` is finite. A quadratic form on a space of dimension `2 * (m + 1)` has
absolute-trace Arf invariant `1` if and only if it is isometric to the plane `[a, b]` plus `m`
hyperbolic planes. -/
theorem traceArf_eq_one_iff_equivalent_binaryQuadraticForm_prod_pi
    {Q : QuadraticForm k V} {m : ℕ} (hdim : Module.finrank k V = 2 * (m + 1)) {a b : k}
    (hab : Algebra.trace (ZMod 2) k (a * b) = 1) :
    Q.traceArf = 1 ↔
      Q.Equivalent ((binaryQuadraticForm k a b).prod
        (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm k 0 0)) := by
  have : Finite k := Algebra.finite_of_trace_ne_zero (R := ZMod 2) (x := a * b)
    (by rw [hab]; exact one_ne_zero)
  have hP : ((binaryQuadraticForm k a b).prod
      (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm k 0 0)).traceArf = 1 := by
    rw [traceArf_prod (nondegenerate_polarBilin_binaryQuadraticForm a b)
        nondegenerate_polarBilin_pi_binaryQuadraticForm_zero,
      traceArf_pi fun _ ↦ nondegenerate_polarBilin_binaryQuadraticForm (0 : k) 0]
    simp [hab]
  refine ⟨fun harf ↦ ?_, fun h ↦ h.traceArf_eq.trans hP⟩
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  have hQ : Q.polarBilin.Nondegenerate := by
    by_contra h
    simp [traceArf_of_not_nondegenerate_polarBilin Q h] at harf
  refine (equivalent_iff_finrank_eq_and_traceArf_eq hQ (nondegenerate_polarBilin_prod_iff.mpr
    ⟨nondegenerate_polarBilin_binaryQuadraticForm a b,
      nondegenerate_polarBilin_pi_binaryQuadraticForm_zero⟩)).mpr ⟨?_, harf.trans hP.symm⟩
  rw [Module.finrank_prod, Module.finrank_fin_fun,
    show Module.finrank k (Fin m → Fin 2 → k) = Module.finrank k (Matrix (Fin m) (Fin 2) k) from
      rfl, Module.finrank_matrix, hdim]
  simp only [Fintype.card_fin, Module.finrank_self]
  ring

/-- **Hyperbolic planes and at most one anisotropic plane.** Over a finite field `k` of
characteristic two, a finite-dimensional quadratic form with nondegenerate polar form is
isometric to a sum of hyperbolic planes, or to an anisotropic plane `[1, c]` plus hyperbolic
planes. -/
theorem exists_equivalent_pi_binaryQuadraticForm_zero_or_anisotropic_prod_pi [Finite k]
    [FiniteDimensional k V] {Q : QuadraticForm k V} (hQ : Q.polarBilin.Nondegenerate) :
    ∃ m : ℕ, Q.Equivalent (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm k 0 0) ∨
      ∃ c : k, (binaryQuadraticForm k 1 c).Anisotropic ∧
        Q.Equivalent ((binaryQuadraticForm k 1 c).prod
          (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm k 0 0)) := by
  obtain ⟨n, hn⟩ := Q.even_finrank_of_nondegenerate_polarBilin hQ
  rcases ZMod.eq_zero_or_eq_one Q.traceArf with h0 | h1
  · exact ⟨n, .inl ((traceArf_eq_zero_iff_equivalent_pi_binaryQuadraticForm_zero hQ
      (by omega)).mp h0)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero fun h ↦ by
    have : Subsingleton V := (Module.finrank_zero_iff (R := k)).mp (by omega)
    simp at h1)
  obtain ⟨c, hc⟩ := Algebra.trace_surjective (ZMod 2) k 1
  have hc' : Algebra.trace (ZMod 2) k (1 * c) = 1 := by rw [one_mul, hc]
  refine ⟨m, .inr ⟨c, (anisotropic_binaryQuadraticForm_iff_trace_mul_ne_zero 1 c).mpr
    (by rw [hc']; exact one_ne_zero), ?_⟩⟩
  exact (traceArf_eq_one_iff_equivalent_binaryQuadraticForm_prod_pi (by omega) hc').mp h1

end QuadraticMap
