/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import TauCeti.Topology.ContinuousMap.CompactConvergence.StoneWeierstrass

/-!
# Polynomial functions of several variables are dense on compact sets

The polynomial functions on `EuclideanSpace ℝ ι` form an algebra of continuous functions that
separates points. By the Stone–Weierstrass theorem they approximate every function continuous on a
compact set, uniformly on that set (`TauCeti.denseOnCompacts_polynomialEvalₗ`). The univariate
statement is `TauCeti.denseOnCompacts_polynomial_eval`. For approximation together with derivatives
see `TauCeti.Analysis.MvPolynomial.Approximation`.

## Main results

* `TauCeti.denseOnCompacts_polynomialEvalₗ`: polynomial functions on `EuclideanSpace ℝ ι` are dense
  on compact sets.
-/

public section

open TauCeti

variable {ι : Type*}

/-- **The Stone–Weierstrass theorem for polynomial functions of several variables**: the polynomial
functions on `EuclideanSpace ℝ ι` are dense on compact sets. -/
theorem TauCeti.denseOnCompacts_polynomialEvalₗ [Finite ι] :
    DenseOnCompacts
      (Set.range fun p : MvPolynomial ι ℝ ↦ (polynomialEvalₗ ι p : EuclideanSpace ℝ ι → ℝ)) := by
  have := Fintype.ofFinite ι
  let A : Subalgebra ℝ C(EuclideanSpace ℝ ι, ℝ) :=
    (MvPolynomial.aeval fun i ↦ (⟨fun x ↦ x i, by fun_prop⟩ : C(EuclideanSpace ℝ ι, ℝ))).range
  have hcoe (p : MvPolynomial ι ℝ) :
      ⇑(MvPolynomial.aeval (fun i ↦ (⟨fun x ↦ x i, by fun_prop⟩ : C(EuclideanSpace ℝ ι, ℝ))) p) =
        polynomialEvalₗ ι p := by
    ext x
    rw [← ContinuousMap.evalAlgHom_apply ℝ ℝ x, MvPolynomial.comp_aeval_apply,
      polynomialEvalₗ_apply]
    simp [MvPolynomial.aeval_eq_eval]
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (PiLp.ext h)
    exact ⟨_, ⟨_, ⟨MvPolynomial.X i, rfl⟩, rfl⟩, by simpa using hi⟩
  have hA : ((⇑) '' (A : Set C(EuclideanSpace ℝ ι, ℝ))) =
      Set.range fun p : MvPolynomial ι ℝ ↦ (polynomialEvalₗ ι p : EuclideanSpace ℝ ι → ℝ) := by
    rw [AlgHom.coe_range, ← Set.range_comp]
    exact congrArg Set.range (funext hcoe)
  exact hA ▸ hsep.denseOnCompacts
