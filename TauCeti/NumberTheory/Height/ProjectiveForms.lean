/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.Forms
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.Nullstellensatz

import Mathlib.NumberTheory.Height.MvPolynomial

/-!
# Height comparison for projective forms

For a fixed family of homogeneous polynomials of degree `d`, the logarithmic projective
height of the value tuple is at most `d` times the height of the input plus a constant. For
forms without a common projective zero on a homogeneous algebraic set, the reverse inequality
holds up to a constant on that set. Both inequalities use Mathlib's native `Height.logHeight`.
-/

public section

open Finset MvPolynomial

namespace Height

variable {K σ ι : Type*} [Field K] [AdmissibleAbsValues K]

/-- If the forms have no common nonzero zero over `AlgebraicClosure K` on the zero set of the
homogeneous equations `S`, then their value tuple has height bounded below by the degree times the
input height minus a constant. In degree zero the lower bound follows from nonnegativity. -/
theorem exists_logHeight_eval_ge_of_zeroLocus [Finite σ] [Finite ι] {d : ℕ}
    (S : Set (MvPolynomial σ K)) (hS : d ≠ 0 → ∀ P ∈ S, ∃ e, P.IsHomogeneous e)
    (F : ι → MvPolynomial σ K) (hF : d ≠ 0 → ∀ j, (F j).IsHomogeneous d)
    (hzero : d ≠ 0 →
      zeroLocus (AlgebraicClosure K) (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → K, (∀ P ∈ S, eval x P = 0) →
      d * logHeight x ≤ logHeight (fun j => eval x (F j)) + C := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, le_rfl, fun x _ => by simpa using logHeight_nonneg (fun j => eval x (F j))⟩
  classical
  let := Fintype.ofFinite ι
  obtain ⟨n, hn, G, hG, hcert⟩ :=
    TauCeti.exists_homogeneous_coordinate_certificate S (hS hd) F (hF hd) (hzero hd)
  obtain ⟨A, hA⟩ := logHeight_eval_ge' (N := d) (q := fun a => G a.2 a.1)
    (fun a => hG a.2 a.1)
  refine ⟨max 0 (-A), le_max_left _ _, fun x hx => ?_⟩
  have hker : Ideal.span S ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr (hx P hP)
  have he (i : σ) : ∑ j, eval x (G j i) * eval x (F j) = x i ^ (n - d + d) := by
    have h := RingHom.mem_ker.mp (hker (hcert i))
    rw [Nat.sub_add_cancel hn]
    exact (sub_eq_zero.mp (by simpa only [map_sub, map_pow, eval_X, map_sum, map_mul] using h)).symm
  linarith [hA F he, le_max_right 0 (-A)]

/-- Projective forms multiply the input height by their degree up to a bounded error on the
homogeneous algebraic set cut out by `S`. In positive degree, this requires that the forms have
no common nonzero zeros over `AlgebraicClosure K` on that set. -/
theorem exists_abs_logHeight_eval_sub_le [Finite σ] [Finite ι] {d : ℕ}
    (S : Set (MvPolynomial σ K)) (hS : d ≠ 0 → ∀ P ∈ S, ∃ e, P.IsHomogeneous e)
    (F : ι → MvPolynomial σ K) (hF : ∀ j, (F j).IsHomogeneous d)
    (hzero : d ≠ 0 →
      zeroLocus (AlgebraicClosure K) (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → K, (∀ P ∈ S, eval x P = 0) →
      |logHeight (fun j => eval x (F j)) - d * logHeight x| ≤ C := by
  let A := Real.log (max (mulHeightBound F) 1)
  have hA : 0 ≤ A := Real.log_nonneg (le_max_right _ _)
  obtain ⟨B, _, hl⟩ := exists_logHeight_eval_ge_of_zeroLocus S hS F (fun _ => hF) hzero
  refine ⟨max A B, hA.trans (le_max_left _ _), fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hl x hx, le_max_right A B]
  · linarith [logHeight_eval_le hF x, le_max_left A B]

/-- A projective map given by equal-degree forms multiplies the logarithmic height of
projective points by its degree up to a uniform bounded error, provided there is no common
projective zero over the algebraic closure in positive degree. -/
theorem exists_abs_logHeight_projectiveFormsMap_sub_le [Finite σ] [Finite ι] {d : ℕ}
    (F : ι → MvPolynomial σ K) (hF : ∀ j, (F j).IsHomogeneous d)
    (hbase : ∀ x : σ → K, x ≠ 0 → (fun j => eval x (F j)) ≠ 0)
    (hzero : d ≠ 0 → zeroLocus (AlgebraicClosure K) (Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Projectivization K (σ → K),
      |(TauCeti.projectiveFormsMap F hF hbase x).logHeight - d * x.logHeight| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_abs_logHeight_eval_sub_le ∅ (by simp) F hF
    (by simpa using hzero)
  refine ⟨C, hC, fun x => ?_⟩
  rw [← x.mk_rep, TauCeti.projectiveFormsMap_mk, Projectivization.logHeight_mk,
    Projectivization.logHeight_mk]
  exact h x.rep (by simp)

end Height
