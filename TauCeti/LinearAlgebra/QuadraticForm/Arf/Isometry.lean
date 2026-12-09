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
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Nonsingular
import TauCeti.RingTheory.Finite.ArtinSchreier

/-!
# Arf's isometry classification over a finite field of characteristic two

Let `k` be a finite field of characteristic two, viewed as an algebra over `ZMod 2`. A
finite-dimensional quadratic form over `k` is nonsingular when its polar form is nondegenerate.
Over `k` the Arf invariant is the absolute-trace invariant `QuadraticMap.traceArf` in `ZMod 2`.
This file proves that nonsingular forms of equal dimension are isometric exactly when their
invariants agree, and that every nonsingular form is an orthogonal sum of hyperbolic planes and
at most one anisotropic plane `[1, c]`.

The isometry criterion follows from Witt cancellation: if `Q₁` and `Q₂` have equal dimension and
equal invariants, then `Q₂ ⊥ Q₁` has invariant `0`, so it is hyperbolic, as is `Q₂ ⊥ Q₂`, and
`Q₂` cancels.

## Main statements

* `TauCeti.anisotropic_binaryQuadraticForm_one_iff_trace_ne_zero`: the plane `[1, c]` is
  anisotropic exactly when `Tr c ≠ 0`.
* `TauCeti.traceArf_binaryQuadraticForm_prod_pi_zero`: the invariant of `[a, b]` plus hyperbolic
  planes is `Tr (a * b)`.
* `QuadraticMap.equivalent_iff_finrank_eq_and_traceArf_eq`: **Arf's classification**, two
  nonsingular forms are isometric exactly when they have the same dimension and invariant.
* `QuadraticMap.traceArf_eq_one_iff_equivalent_binaryQuadraticForm_one_prod_pi`: a form of
  dimension `2 * (m + 1)` has invariant `1` exactly when it is isometric to `[1, c]` plus `m`
  hyperbolic planes, for any `c` with `Tr c = 1`.
* `QuadraticMap.exists_equivalent_pi_or_anisotropic_prod_pi`: a nonsingular form is isometric to
  a sum of hyperbolic planes, or to an anisotropic plane `[1, c]` plus hyperbolic planes.

## References

* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Chapter II, §13, and Example 7.6.
* P. J. Cameron, *Projective and Polar Spaces*, second edition, Chapter 6, Theorem 6.7.
-/

public section

open TauCeti

attribute [local instance] charP_two_of_algebra_zmod_two

namespace TauCeti

variable {k : Type*} [Field k] [Finite k] [Algebra (ZMod 2) k]

/-- Over a finite field `k` of characteristic two, the plane `[1, c]`, that is
`x ^ 2 + x * y + c * y ^ 2`, is anisotropic exactly when the absolute trace of `c` is nonzero.
The plane is isotropic exactly when `c = t ^ 2 + t` for some `t : k`, and over a finite field
these `c` are the elements of trace zero. -/
theorem anisotropic_binaryQuadraticForm_one_iff_trace_ne_zero (c : k) :
    (binaryQuadraticForm k 1 c).Anisotropic ↔ Algebra.trace (ZMod 2) k c ≠ 0 :=
  (not_anisotropic_binaryQuadraticForm_one_iff c).not_right.trans
    exists_sq_add_self_eq_iff_trace_eq_zero.not

/-- Over a finite field `k` of characteristic two, the absolute-trace Arf invariant of the plane
`[a, b]` plus `m` hyperbolic planes is `Tr (a * b)`. -/
theorem traceArf_binaryQuadraticForm_prod_pi_zero (a b : k) (m : ℕ) :
    ((binaryQuadraticForm k a b).prod
      (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm k 0 0)).traceArf =
      Algebra.trace (ZMod 2) k (a * b) := by
  rw [QuadraticMap.traceArf_prod (nondegenerate_polarBilin_binaryQuadraticForm a b)
      nondegenerate_polarBilin_pi_binaryQuadraticForm_zero,
    QuadraticMap.traceArf_pi fun _ ↦ nondegenerate_polarBilin_binaryQuadraticForm (0 : k) 0]
  simp

end TauCeti

namespace QuadraticMap

variable {k : Type*} [Field k] [Finite k] [Algebra (ZMod 2) k]
  {V V₁ V₂ : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

/-- **Arf's classification over a finite field.** Over a finite field `k` of characteristic two,
two finite-dimensional quadratic forms with nondegenerate polar forms are isometric if and only if
they have the same dimension and the same absolute-trace Arf invariant. -/
theorem equivalent_iff_finrank_eq_and_traceArf_eq
    [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {Q₁ : QuadraticForm k V₁} {Q₂ : QuadraticForm k V₂}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔
      Module.finrank k V₁ = Module.finrank k V₂ ∧ Q₁.traceArf = Q₂.traceArf := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv.finrank_eq, e.traceArf_eq⟩, fun ⟨hdim, harf⟩ ↦ ?_⟩
  have h21 : (Q₂.prod Q₁).traceArf = 0 := by
    rw [traceArf_prod hQ₂ hQ₁, harf, CharTwo.add_self_eq_zero]
  have hH : (Q₂.prod Q₁).Equivalent
      (QuadraticMap.pi fun _ : Fin (Module.finrank k V₂) ↦ binaryQuadraticForm k 0 0) :=
    (traceArf_eq_zero_iff_equivalent_pi_binaryQuadraticForm_zero
      (nondegenerate_polarBilin_prod_iff.mpr ⟨hQ₂, hQ₁⟩)
      (by rw [Module.finrank_prod, hdim, two_mul])).mp h21
  exact equivalent_of_equivalent_prod_of_nondegenerate_polarBilin hQ₂
    (hH.trans (equivalent_prod_self_pi_binaryQuadraticForm_zero hQ₂).symm)

/-- Over a finite field `k` of characteristic two, fix `c : k` with `Tr c = 1`. A quadratic form
on a space of dimension `2 * (m + 1)` has absolute-trace Arf invariant `1` if and only if it is
isometric to the plane `[1, c]` plus `m` hyperbolic planes. -/
theorem traceArf_eq_one_iff_equivalent_binaryQuadraticForm_one_prod_pi
    {Q : QuadraticForm k V} {m : ℕ} (hdim : Module.finrank k V = 2 * (m + 1)) {c : k}
    (hc : Algebra.trace (ZMod 2) k c = 1) :
    Q.traceArf = 1 ↔
      Q.Equivalent ((binaryQuadraticForm k 1 c).prod
        (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm k 0 0)) := by
  have hP := traceArf_binaryQuadraticForm_prod_pi_zero (1 : k) c m
  rw [one_mul, hc] at hP
  refine ⟨fun harf ↦ ?_, fun h ↦ h.traceArf_eq.trans hP⟩
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  have hQ : Q.polarBilin.Nondegenerate := by
    by_contra h
    simp [traceArf_of_not_nondegenerate_polarBilin Q h] at harf
  refine (equivalent_iff_finrank_eq_and_traceArf_eq hQ (nondegenerate_polarBilin_prod_iff.mpr
    ⟨nondegenerate_polarBilin_binaryQuadraticForm 1 c,
      nondegenerate_polarBilin_pi_binaryQuadraticForm_zero⟩)).mpr ⟨?_, harf.trans hP.symm⟩
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdim]
  ring

/-- **Hyperbolic planes and at most one anisotropic plane.** Over a finite field `k` of
characteristic two, a finite-dimensional quadratic form with nondegenerate polar form is
isometric to a sum of hyperbolic planes, or to an anisotropic plane `[1, c]` plus hyperbolic
planes. -/
theorem exists_equivalent_pi_or_anisotropic_prod_pi [FiniteDimensional k V]
    {Q : QuadraticForm k V} (hQ : Q.polarBilin.Nondegenerate) :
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
  refine ⟨m, .inr ⟨c, (anisotropic_binaryQuadraticForm_one_iff_trace_ne_zero c).mpr
    (by rw [hc]; exact one_ne_zero), ?_⟩⟩
  exact (traceArf_eq_one_iff_equivalent_binaryQuadraticForm_one_prod_pi (by omega) hc).mp h1

end QuadraticMap
