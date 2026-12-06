/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Algebra.Polynomial.Roots

/-!
# Analytic roots with constant multiplicity

A continuous root of an analytic polynomial family is analytic if its positive multiplicity
is locally constant. This includes repeated roots: the derivative of order one less than that
multiplicity has a simple root, to which the analytic implicit-root theorem applies.

This supplies the analytic regularity of continuous root sections when delineability has
already established constant multiplicities. The polynomial degree need only be locally bounded;
no separability of the original family is required.

The reduction to a simple root does not depend on the regularity of the coefficients
(`isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq`):
it serves the analytic theorem here and its smooth counterpart
`TauCeti.Polynomial.contDiffAt_of_eventually_rootMultiplicity_eq`.

## References

S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*,
Springer (1998), 242–268 (analytic delineability).
-/

public section

open Filter Polynomial Topology

namespace TauCeti.Polynomial

/-- **Reduction of a root of constant multiplicity to a simple root.** Let `F x` be polynomials of
degree at most `d` near `x₀` over a domain of characteristic zero, and let `r x` be a root of
`F x` of the same positive multiplicity `m` for all `x` near `x₀`. Then `m ≤ d`, and near `x₀` the
derivative of order `m - 1` of `F x`, whose coefficients are multiples of those of `F x`
(`Polynomial.coeff_iterate_derivative`), has degree at most `d - (m - 1)` and the root `r x`,
which is simple at `x₀`. -/
theorem
    isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {X : Type*} [TopologicalSpace X]
    {F : X → R[X]} {r : X → R} {x₀ : X} {d m : ℕ} (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d)
    (hm : 0 < m) (hmult : ∀ᶠ x in 𝓝 x₀, (F x).rootMultiplicity (r x) = m) :
    m ≤ d ∧ (∀ᶠ x in 𝓝 x₀, (derivative^[m - 1] (F x)).natDegree ≤ d - (m - 1)) ∧
      (∀ᶠ x in 𝓝 x₀, (derivative^[m - 1] (F x)).IsRoot (r x)) ∧
      (derivative (derivative^[m - 1] (F x₀))).eval (r x₀) ≠ 0 := by
  classical
  have h₀ := hmult.self_of_nhds
  have hne : F x₀ ≠ 0 := by
    rintro h
    simp [h] at h₀
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h₀, ← count_roots]
    exact ((Multiset.count_le_card _ _).trans (card_roots' _)).trans hdeg.self_of_nhds
  · exact hdeg.mono fun x hx ↦ (natDegree_iterate_derivative _ _).trans (Nat.sub_le_sub_right hx _)
  · filter_upwards [hmult] with x hx
    exact isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← Function.iterate_succ_apply' derivative (m - 1), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm, ← h₀]
    exact eval_iterate_derivative_rootMultiplicity_ne_zero hne _

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : E → 𝕜[X]} {r : E → 𝕜} {x₀ : E} {d m : ℕ}

/-- A continuous root of an analytic polynomial family is analytic wherever its positive
multiplicity is locally constant. The degrees of the fibers need only be locally bounded. -/
theorem analyticAt_of_eventually_rootMultiplicity_eq
    (hF : ∀ i ≤ d, AnalyticAt 𝕜 (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) (hr : ContinuousAt r x₀)
    (hm : 0 < m) (hmult : ∀ᶠ x in 𝓝 x₀, (F x).rootMultiplicity (r x) = m) :
    AnalyticAt 𝕜 r x₀ := by
  obtain ⟨hmd, hdegree, hroot, hsimple⟩ :=
    isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq
      hdeg hm hmult
  refine analyticAt_of_eventually_isRoot (fun i hi ↦ ?_) hdegree hr hroot hsimple
  simp only [coeff_iterate_derivative, nsmul_eq_mul]
  exact (hF _ (by omega)).const_smul (c := ((i + (m - 1)).descFactorial (m - 1) : 𝕜))

end TauCeti.Polynomial
