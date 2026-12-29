/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Basic

/-!
# Minimum of the quadratic exponent of a Nahm sum

Gaussian summability gives finite sublevel sets on the nonnegative lattice.
Thus the least exponent `NahmDatum.minExponent` is attained with finite positive
multiplicity, which determines the leading term at infinity.
-/

public section

open Filter

namespace TauCeti

variable {ι : Type*} [Fintype ι]

namespace NahmDatum

variable (D : NahmDatum ℝ ι)

/-- Every sublevel set of the quadratic exponent on the nonnegative lattice is finite. -/
theorem northcott_quadraticExponent :
    Northcott fun n : ι → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ) := by
  constructor
  intro b
  have h := (summable_exp_neg_quadraticExponent D.posDef D.B D.C).tendsto_cofinite_zero
  simpa only [eventually_cofinite, Real.exp_lt_exp, neg_lt_neg_iff, not_lt] using
    h.eventually (gt_mem_nhds (Real.exp_pos (-b)))

/-- The least exponent in the numerators of the analytic Nahm sum. -/
noncomputable def minExponent : ℝ :=
  ⨅ n : ι → ℕ, quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)

theorem minExponent_def :
    D.minExponent = ⨅ n : ι → ℕ, quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ) :=
  (rfl)

/-- The minimum is attained, including for empty coordinate sets. -/
theorem isLeast_minExponent :
    IsLeast (Set.range fun n : ι → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ))
      D.minExponent := by
  let Q := fun n : ι → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)
  have : Northcott Q := D.northcott_quadraticExponent
  obtain ⟨n, -, hn⟩ := Northcott.exists_min_image Q Set.univ Set.univ_nonempty
  have h : IsLeast (Set.range Q) (Q n) := by
    refine ⟨Set.mem_range_self n, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hn m (Set.mem_univ m)
  rw [minExponent_def, iInf, h.csInf_eq]
  exact h

/-- Every term of the sum has exponent at least the minimum. -/
theorem minExponent_le (n : ι → ℕ) :
    D.minExponent ≤ quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) :=
  D.isLeast_minExponent.2 (Set.mem_range_self n)

/-- A lower bound on the quadratic exponent is a lower bound on the minimum,
and conversely. -/
theorem le_minExponent_iff {v : ℝ} :
    v ≤ D.minExponent ↔ ∀ n : ι → ℕ, v ≤ quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) :=
  le_ciInf_iff D.isLeast_minExponent.bddBelow

/-- The zero tuple bounds the order at infinity from above by the constant shift. -/
theorem minExponent_le_const : D.minExponent ≤ D.C := by
  simpa [← Pi.zero_def] using D.minExponent_le 0

/-- The constant shift is the least exponent precisely when the zero tuple minimizes `Q`. -/
theorem minExponent_eq_const_iff :
    D.minExponent = D.C ↔
      ∀ n : ι → ℕ, D.C ≤ quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) := by
  rw [← D.le_minExponent_iff, le_antisymm_iff, and_iff_right D.minExponent_le_const]

/-- In rank zero the only exponent is the constant shift. -/
@[simp]
theorem minExponent_of_isEmpty [IsEmpty ι] : D.minExponent = D.C := by
  simp [D.minExponent_eq_const_iff]

/-- The minimizers form a finite set. -/
theorem finite_minimizers :
    {n : ι → ℕ | quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) = D.minExponent}.Finite :=
  (D.northcott_quadraticExponent.finite_le D.minExponent).subset fun _ h ↦ le_of_eq h

/-- The multiplicity of the least exponent is positive. -/
theorem ncard_minimizers_pos :
    0 < {n : ι → ℕ | quadraticExponent D.A D.B D.C (fun i ↦ (n i : ℝ)) = D.minExponent}.ncard :=
  (Set.ncard_pos D.finite_minimizers).mpr D.isLeast_minExponent.1

end NahmDatum

end TauCeti
