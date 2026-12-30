/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.FreeModule.PeriodCell
import TauCeti.Algebra.Group.Periods

/-!
# Periodic charge distributions on a lattice

A charge distribution on a lattice `L` is a function `ε : L → ℝ`. It is `N`-periodic when it is
invariant under the translations by the vectors of `N L`, and it is admissible with period `N` when
moreover it is neutral, `∑ ε = 0`, and normalised, `∑ ε² = N ^ d`, both sums running over a period
cell. Such distributions are the competitors in Born's problem on the energy of ionic crystals.

Only the group structure of `L` and a finite `ℤ`-basis of it enter, so the definitions are stated
for an additive commutative group.

## Main definitions and statements

* `TauCeti.IsPeriodicCharge`: `N`-periodicity. By
  `Module.Basis.isPeriodicCharge_iff_forall_periodic` it suffices to check it on the vectors of a
  basis, and by `TauCeti.isPeriodicCharge_iff_exists_comp_mkQ` the `N`-periodic distributions are
  the functions on `L / N L`.
* `Module.Basis.IsAdmissibleCharge`: periodic, neutral and normalised distributions.
* `Module.Basis.IsAdmissibleCharge.of_basis`: admissibility does not depend on the basis; by
  `Module.Basis.isAdmissibleCharge_iff_of_bijOn` the period cell can be replaced by any set of
  representatives of `L / N L`.
* `Module.Basis.IsAdmissibleCharge.mul_period`: an admissible distribution with period `N` is
  admissible with period `k * N`.
* `Module.Basis.not_isAdmissibleCharge_one`: no distribution is admissible with period `1`.

## References

* L. Bétermin, M. Faulhuber, S. Steinerberger, *A variational principle for Gaussian lattice sums*,
  Forum Math. Pi 14 (2026), arXiv:2110.06008v2, Appendix A.4.
-/

public section

open Module

namespace TauCeti

variable {G ι ι' : Type*} [AddCommGroup G] {N : ℕ} {ε : G → ℝ}

/-- A charge distribution `ε` on `G` is `N`-periodic if it is invariant under the translations by
all the multiples `N • z`. -/
def IsPeriodicCharge (N : ℕ) (ε : G → ℝ) : Prop :=
  ∀ z, Function.Periodic ε (N • z)

/-- The defining property of an `N`-periodic charge distribution. -/
theorem isPeriodicCharge_iff : IsPeriodicCharge N ε ↔ ∀ z, Function.Periodic ε (N • z) :=
  Iff.rfl

/-- The `N`-periodic charge distributions on `G` are the functions on `G / NG`. -/
theorem isPeriodicCharge_iff_exists_comp_mkQ :
    IsPeriodicCharge N ε ↔ ∃ f : ModN G N → ℝ, ε = f ∘ ModN.mkQ N :=
  isPeriodicCharge_iff.trans ModN.forall_periodic_iff_exists_comp_mkQ

/-- A charge distribution is `N`-periodic exactly when it is invariant under the translations by
`N • b i` for the vectors `b i` of a basis. -/
theorem _root_.Module.Basis.isPeriodicCharge_iff_forall_periodic (b : Basis ι ℤ G) :
    IsPeriodicCharge N ε ↔ ∀ i, Function.Periodic ε (N • b i) := by
  refine isPeriodicCharge_iff.trans ⟨fun h i ↦ h (b i), fun h z ↦ ?_⟩
  rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  refine Function.mem_periods.mp (sum_mem fun i _ ↦ ?_)
  rw [smul_comm]
  exact zsmul_mem (Function.mem_periods.mpr (h i)) _

namespace IsPeriodicCharge

/-- An `N`-periodic charge distribution has the period `N • z`, for every `z`. -/
protected theorem periodic (h : IsPeriodicCharge N ε) (z : G) : Function.Periodic ε (N • z) :=
  isPeriodicCharge_iff.mp h z

/-- An `N`-periodic charge distribution is `k * N`-periodic. -/
theorem mul_period (h : IsPeriodicCharge N ε) (k : ℕ) : IsPeriodicCharge (k * N) ε :=
  isPeriodicCharge_iff.mpr fun z ↦ by
    rw [mul_comm, mul_smul]
    exact h.periodic (k • z)

/-- The sum of two `N`-periodic charge distributions is `N`-periodic. -/
protected theorem add {ε' : G → ℝ} (h : IsPeriodicCharge N ε) (h' : IsPeriodicCharge N ε') :
    IsPeriodicCharge N (ε + ε') :=
  isPeriodicCharge_iff.mpr fun z ↦ (h.periodic z).add (h'.periodic z)

/-- The multiples of an `N`-periodic charge distribution are `N`-periodic. -/
protected theorem smul (h : IsPeriodicCharge N ε) (c : ℝ) : IsPeriodicCharge N (c • ε) :=
  isPeriodicCharge_iff.mpr fun z ↦ (h.periodic z).smul c

/-- The opposite of an `N`-periodic charge distribution is `N`-periodic. -/
protected theorem neg (h : IsPeriodicCharge N ε) : IsPeriodicCharge N (-ε) := by
  simpa using h.smul (-1)

/-- A translate of an `N`-periodic charge distribution is `N`-periodic. -/
theorem comp_add_right (h : IsPeriodicCharge N ε) (z : G) :
    IsPeriodicCharge N fun x ↦ ε (x + z) :=
  isPeriodicCharge_iff.mpr fun w ↦ (h.periodic w).add_const z

/-- The square of an `N`-periodic charge distribution is `N`-periodic. -/
theorem sq (h : IsPeriodicCharge N ε) : IsPeriodicCharge N fun x ↦ ε x ^ 2 :=
  isPeriodicCharge_iff.mpr fun z ↦ (h.periodic z).comp (· ^ 2)

end IsPeriodicCharge

/-- If `G / NG` is finite, for instance if `G` is finitely generated and `N ≠ 0`, an `N`-periodic
charge distribution on `G` takes finitely many values. -/
theorem IsPeriodicCharge.finite_range [Finite (ModN G N)] (h : IsPeriodicCharge N ε) :
    (Set.range ε).Finite :=
  ModN.finite_range_of_periodic h.periodic

end TauCeti

namespace Module.Basis

open TauCeti

variable {G ι ι' : Type*} [AddCommGroup G] [Fintype ι] [Fintype ι'] {N : ℕ} {ε : G → ℝ}
  {b : Basis ι ℤ G}

/-- A charge distribution is admissible with period `N` if it is `N`-periodic, neutral and
normalised: over the period cell of the basis `b` with side `N`, the sum of the charges is `0` and
the sum of their squares is the number `N ^ rank` of points of the cell. It does not depend on the
basis, by `Module.Basis.IsAdmissibleCharge.of_basis`. -/
structure IsAdmissibleCharge (b : Basis ι ℤ G) (N : ℕ) (ε : G → ℝ) : Prop where
  /-- An admissible charge distribution is periodic. -/
  isPeriodicCharge : IsPeriodicCharge N ε
  /-- An admissible charge distribution is neutral. -/
  sum_eq_zero : ∑ x ∈ b.periodCell N, ε x = 0
  /-- An admissible charge distribution is normalised. -/
  sum_sq_eq : ∑ x ∈ b.periodCell N, ε x ^ 2 = (N : ℝ) ^ Fintype.card ι

/-- Admissibility can be tested on any set of representatives of `G / NG`. -/
theorem isAdmissibleCharge_iff_of_bijOn (b : Basis ι ℤ G) {s : Finset G}
    (hs : Set.BijOn (ModN.mkQ N) (s : Set G) Set.univ) :
    b.IsAdmissibleCharge N ε ↔ IsPeriodicCharge N ε ∧ ∑ x ∈ s, ε x = 0 ∧
      ∑ x ∈ s, ε x ^ 2 = (N : ℝ) ^ Fintype.card ι := by
  refine ⟨fun h ↦ ⟨h.isPeriodicCharge, ?_, ?_⟩, fun h ↦ ⟨h.1, ?_, ?_⟩⟩
  · rw [← b.sum_periodCell_eq_sum_of_bijOn h.isPeriodicCharge.periodic hs, h.sum_eq_zero]
  · rw [← b.sum_periodCell_eq_sum_of_bijOn h.isPeriodicCharge.sq.periodic hs, h.sum_sq_eq]
  · rw [b.sum_periodCell_eq_sum_of_bijOn h.1.periodic hs, h.2.1]
  · rw [b.sum_periodCell_eq_sum_of_bijOn h.1.sq.periodic hs, h.2.2]

/-- No charge distribution is admissible with period `1`: it would be a constant which is `0` and
has square `1`. -/
@[simp]
theorem not_isAdmissibleCharge_one : ¬ b.IsAdmissibleCharge 1 ε := fun h ↦ by
  have h₀ := h.sum_eq_zero
  have h₁ := h.sum_sq_eq
  simp_all

namespace IsAdmissibleCharge

/-- Translations and changes of the basis preserve admissibility: the common proof of
`IsAdmissibleCharge.of_basis` and `IsAdmissibleCharge.comp_add_right`. -/
private theorem comp_add_right_of_basis (h : b.IsAdmissibleCharge N ε) (b' : Basis ι' ℤ G) (z : G) :
    b'.IsAdmissibleCharge N fun x ↦ ε (x + z) where
  isPeriodicCharge := h.isPeriodicCharge.comp_add_right z
  sum_eq_zero := by rw [b'.sum_periodCell_comp_add b h.isPeriodicCharge.periodic, h.sum_eq_zero]
  sum_sq_eq := by
    rw [b'.sum_periodCell_comp_add b h.isPeriodicCharge.sq.periodic, h.sum_sq_eq,
      Fintype.card_congr (b.indexEquiv b')]

/-- Admissibility does not depend on the basis. -/
theorem of_basis (h : b.IsAdmissibleCharge N ε) (b' : Basis ι' ℤ G) :
    b'.IsAdmissibleCharge N ε := by
  simpa using h.comp_add_right_of_basis b' 0

/-- A translate of an admissible charge distribution is admissible. -/
theorem comp_add_right (h : b.IsAdmissibleCharge N ε) (z : G) :
    b.IsAdmissibleCharge N fun x ↦ ε (x + z) :=
  h.comp_add_right_of_basis b z

/-- The opposite of an admissible charge distribution is admissible. -/
protected theorem neg (h : b.IsAdmissibleCharge N ε) : b.IsAdmissibleCharge N (-ε) where
  isPeriodicCharge := h.isPeriodicCharge.neg
  sum_eq_zero := by simp [h.sum_eq_zero]
  sum_sq_eq := by simp [h.sum_sq_eq]

/-- An admissible charge distribution with period `N` is admissible with period `k * N`. -/
theorem mul_period (h : b.IsAdmissibleCharge N ε) (k : ℕ) : b.IsAdmissibleCharge (k * N) ε where
  isPeriodicCharge := h.isPeriodicCharge.mul_period k
  sum_eq_zero := by
    rw [b.sum_periodCell_mul k h.isPeriodicCharge.periodic, h.sum_eq_zero, smul_zero]
  sum_sq_eq := by
    rw [b.sum_periodCell_mul k h.isPeriodicCharge.sq.periodic, h.sum_sq_eq, nsmul_eq_mul]
    push_cast
    rw [mul_pow]

end IsAdmissibleCharge

end Module.Basis
