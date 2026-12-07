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

A complex polynomial of natural degree `d` has the same square-integrability condition as the
`d`-th power of its argument. The zero polynomial is included: its natural degree is zero,
and both the zero function and the constant one are square integrable over a finite measure.
The pointwise comparison is the existing global polynomial growth bound.

## References

* W. Rudin, *Functional Analysis*, second edition, Chapter 13 (spectral integrals).
-/

public noncomputable section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A polynomial of degree at most `n` preserves square integrability on the `n`-th moment
class. No nonzero-polynomial or positive-degree hypothesis is needed. -/
theorem MemLp.polynomial_eval_of_degree_le {f : X → ℂ} {n : ℕ}
    (hfn : MemLp (fun x ↦ f x ^ n) 2 μ) (hf : AEStronglyMeasurable f μ)
    (p : Polynomial ℂ) (hp : p.degree ≤ (n : WithBot ℕ)) :
    MemLp (fun x ↦ p.eval (f x)) 2 μ := by
  obtain ⟨C, _, hC⟩ := Polynomial.exists_norm_eval_le_mul_one_add_norm_eval
    (A := p) (Q := Polynomial.X ^ n) (by simpa only [Polynomial.degree_X_pow] using hp)
  have hbound : MemLp (fun x ↦ C * (1 + ‖f x ^ n‖)) 2 μ :=
    ((memLp_const (1 : ℝ)).add hfn.norm).const_mul C
  refine hbound.mono' (p.continuous.comp_aestronglyMeasurable hf) ?_
  exact .of_forall fun x ↦ by simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hC (f x)

/-- Over a finite measure, evaluating a complex polynomial at an almost everywhere strongly
measurable function is square integrable exactly when its highest natural moment is. -/
theorem AEStronglyMeasurable.memLp_polynomial_eval_iff_pow_natDegree {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (p : Polynomial ℂ) :
    MemLp (fun x ↦ p.eval (f x)) 2 μ ↔ MemLp (fun x ↦ f x ^ p.natDegree) 2 μ := by
  constructor
  · intro hp
    by_cases hp0 : p = 0
    · simpa [hp0] using (memLp_const (1 : ℂ) (p := 2) (μ := μ))
    obtain ⟨C, _, hC⟩ := Polynomial.exists_norm_eval_le_mul_one_add_norm_eval
      (A := Polynomial.X ^ p.natDegree) (Q := p)
      (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp0])
    have hbound : MemLp (fun x ↦ C * (1 + ‖p.eval (f x)‖)) 2 μ :=
      ((memLp_const (1 : ℝ)).add hp.norm).const_mul C
    refine hbound.mono' (hf.pow p.natDegree) ?_
    exact .of_forall fun x ↦ by simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hC (f x)
  · intro hfn
    exact hfn.polynomial_eval_of_degree_le hf p Polynomial.degree_le_natDegree

end MeasureTheory
