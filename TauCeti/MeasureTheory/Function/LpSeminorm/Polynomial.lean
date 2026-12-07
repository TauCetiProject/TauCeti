/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.AtInfinity
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Polynomial moments over finite measures

A polynomial over a proper normed ring with multiplicative norm, of natural degree `d`, has
the same `L^q` membership condition as the `d`-th power of its argument, for every exponent `q`.
The zero polynomial is included: its natural degree is zero, and both the zero function and
the constant one belong to `L^q` over a finite measure. The ring may be trivial.
The pointwise comparison is the existing global polynomial growth bound.

## References

* W. Rudin, *Functional Analysis*, second edition, Chapter 13 (spectral integrals).
-/

public noncomputable section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {R : Type*} [NormedRing R] [NormMulClass R] [ProperSpace R] {q : ENNReal}

/-- A polynomial of degree at most `n` preserves `L^q` membership on the `n`-th moment class.
No nontrivial-ring, nonzero-polynomial, or positive-degree hypothesis is needed. -/
theorem MemLp.polynomial_eval_of_degree_le {f : X → R} {n : ℕ}
    (hfn : MemLp (fun x ↦ f x ^ n) q μ) (hf : AEStronglyMeasurable f μ)
    (p : Polynomial R) (hp : p.degree ≤ (n : WithBot ℕ)) :
    MemLp (fun x ↦ p.eval (f x)) q μ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have hconst : (fun x : X ↦ p.eval (f x)) = (fun _ : X ↦ (0 : R)) :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact memLp_const (0 : R)
  obtain ⟨C, _, hC⟩ := Polynomial.exists_norm_eval_le_mul_one_add_norm_eval
    (A := p) (Q := Polynomial.X ^ n) (by simpa only [Polynomial.degree_X_pow] using hp)
  have hbound : MemLp (fun x ↦ C * (1 + ‖f x ^ n‖)) q μ :=
    ((memLp_const (1 : ℝ)).add hfn.norm).const_mul C
  refine hbound.mono' (p.continuous.comp_aestronglyMeasurable hf) ?_
  exact .of_forall fun x ↦ by simpa only [Polynomial.eval_X_pow] using hC (f x)

/-- Over a finite measure, evaluating a polynomial at an almost everywhere strongly measurable
function belongs to `L^q` exactly when its highest natural moment does, including `q = 0` and `∞`.
The zero polynomial and the trivial ring are included. -/
theorem AEStronglyMeasurable.memLp_polynomial_eval_iff_pow_natDegree {f : X → R}
    (hf : AEStronglyMeasurable f μ) (p : Polynomial R) :
    MemLp (fun x ↦ p.eval (f x)) q μ ↔ MemLp (fun x ↦ f x ^ p.natDegree) q μ := by
  constructor
  · intro hp
    by_cases hp0 : p = 0
    · simpa [hp0] using (memLp_const (1 : R) (p := q) (μ := μ))
    rcases subsingleton_or_nontrivial R with _ | _
    · have hpzero : p = 0 := by
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro n
        exact Subsingleton.elim (p.coeff n) ((0 : Polynomial R).coeff n)
      exact False.elim (hp0 hpzero)
    obtain ⟨C, _, hC⟩ := Polynomial.exists_norm_eval_le_mul_one_add_norm_eval
      (A := Polynomial.X ^ p.natDegree) (Q := p)
      (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp0])
    have hbound : MemLp (fun x ↦ C * (1 + ‖p.eval (f x)‖)) q μ :=
      ((memLp_const (1 : ℝ)).add hp.norm).const_mul C
    refine hbound.mono' (hf.pow p.natDegree) ?_
    exact .of_forall fun x ↦ by simpa only [Polynomial.eval_X_pow] using hC (f x)
  · intro hfn
    exact hfn.polynomial_eval_of_degree_le hf p Polynomial.degree_le_natDegree

end MeasureTheory
