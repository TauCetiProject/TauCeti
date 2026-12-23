/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
import TauCeti.Analysis.Matrix.Exponential.Trace
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The logarithmic partition function of a quantum spin system

For an interaction `Φ` of a quantum spin system, a finite region `Λ` and an inverse temperature
`β`, the *logarithmic partition function* is `log Tr exp (-β H_Φ(Λ))`, where `H_Φ(Λ)` is the local
Hamiltonian, `QuantumSpin.Interaction.logPartitionFunction`. Divided by the number of sites of
`Λ` it is the finite-volume pressure, whose limit over large regions is the pressure of the
interaction.

This file proves the finite-volume estimates from which that limit is built:

* At `β = 0` it is `|Λ| log |S|`, the logarithm of the number of configurations of `Λ`, and for
  every `β` it differs from this value by at most `|β| ∑_{X ⊆ Λ} ‖Φ X‖`. This is the a priori
  bound by the volume.
* It is Lipschitz in the interaction: for two interactions `Φ` and `Ψ` the log partition
  functions differ by at most `|β| ∑_{X ⊆ Λ} ‖Φ X - Ψ X‖`. This is the finite-volume form of the
  continuity of the pressure in the interaction.
* It is almost additive: for disjoint regions `Λ₁` and `Λ₂`, the log partition function of
  `Λ₁ ∪ Λ₂` differs from the sum of those of `Λ₁` and `Λ₂` by at most `|β|` times the total norm
  of the interactions of the subregions of `Λ₁ ∪ Λ₂` contained in neither. More generally, for a
  finite family of pairwise disjoint regions the error is controlled by the interactions of the
  subregions of their union contained in none of them.

The proofs rest on the estimate `|log Tr exp A - log Tr exp B| ≤ ‖A - B‖` for Hermitian matrices,
`Matrix.IsHermitian.abs_log_re_trace_exp_sub_log_re_trace_exp_le`, and on the factorization
`Tr exp (x ⊗ 1 + 1 ⊗ y) = Tr exp x * Tr exp y` for observables of disjoint regions,
`QuantumSpin.trace_exp_inclusion_add_inclusion`. Norms of matrices are operator norms on
Euclidean space.

## Main results

* `QuantumSpin.Interaction.logPartitionFunction`: `log Tr exp (-β H_Φ(Λ))`.
* `QuantumSpin.Interaction.abs_logPartitionFunction_sub_card_mul_log_le`: the volume bound.
* `QuantumSpin.Interaction.abs_logPartitionFunction_sub_le`: the Lipschitz bound in the
  interaction.
* `QuantumSpin.Interaction.abs_logPartitionFunction_union_sub_le`: almost additivity over two
  disjoint regions.
* `QuantumSpin.Interaction.abs_logPartitionFunction_biUnion_sub_sum_le`: almost additivity over a
  finite family of pairwise disjoint regions.

## References

* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, second
  edition, Springer (1997), Section 6.2, Theorem 6.2.40 and its proof, for the pressure of a
  quantum spin system and the finite-volume estimates it is built from.
-/

public section

noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TauCeti.QuantumSpin.Interaction

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- The **logarithmic partition function** `log Tr exp (-β H_Φ(Λ))` of an interaction `Φ` in a
finite region `Λ` at inverse temperature `β`. Divided by the number of sites of `Λ`, it is the
finite-volume pressure. -/
def logPartitionFunction (Φ : Interaction ℂ L S) (β : ℝ) (Λ : Finset L) : ℝ :=
  Real.log (exp (-(β • Φ.localHamiltonian Λ))).trace.re

theorem logPartitionFunction_def (Φ : Interaction ℂ L S) (β : ℝ) (Λ : Finset L) :
    Φ.logPartitionFunction β Λ = Real.log (exp (-(β • Φ.localHamiltonian Λ))).trace.re :=
  (rfl)

/-- The Hermitian matrix `-β H_Φ(Λ)`. -/
private theorem isHermitian_neg_smul_localHamiltonian (Φ : Interaction ℂ L S) (β : ℝ)
    (Λ : Finset L) : (-(β • Φ.localHamiltonian Λ)).IsHermitian :=
  ((Φ.isHermitian_localHamiltonian Λ).smul (IsSelfAdjoint.all β)).neg

/-- The partition function `Tr exp (-β H_Φ(Λ))` is positive. -/
theorem trace_exp_neg_smul_localHamiltonian_pos [Nonempty S] (Φ : Interaction ℂ L S) (β : ℝ)
    (Λ : Finset L) : 0 < (exp (-(β • Φ.localHamiltonian Λ))).trace :=
  (isHermitian_neg_smul_localHamiltonian Φ β Λ).trace_exp_pos

/-- The log partition function recovers the partition function:
`exp (log Tr exp (-β H_Φ(Λ))) = Tr exp (-β H_Φ(Λ))`. -/
theorem ofReal_exp_logPartitionFunction [Nonempty S] (Φ : Interaction ℂ L S) (β : ℝ)
    (Λ : Finset L) :
    (Real.exp (Φ.logPartitionFunction β Λ) : ℂ) = (exp (-(β • Φ.localHamiltonian Λ))).trace := by
  obtain ⟨Z, hZ, hZtr⟩ :=
    RCLike.pos_iff_exists_ofReal.1 (Φ.trace_exp_neg_smul_localHamiltonian_pos β Λ)
  rw [logPartitionFunction_def, ← hZtr]
  simp [Real.exp_log hZ]

/-- Two log partition functions of a region `Λ` differ by at most the operator norm of the
difference `β • H_Φ(Λ) - β' • H_Ψ(Λ)` of their exponents. -/
private theorem abs_logPartitionFunction_sub_le_norm (Φ Ψ : Interaction ℂ L S) (β β' : ℝ)
    (Λ : Finset L) :
    |Φ.logPartitionFunction β Λ - Ψ.logPartitionFunction β' Λ| ≤
      ‖β • Φ.localHamiltonian Λ - β' • Ψ.localHamiltonian Λ‖ := by
  have h :=
    (isHermitian_neg_smul_localHamiltonian Φ β Λ).abs_log_re_trace_exp_sub_log_re_trace_exp_le
      (isHermitian_neg_smul_localHamiltonian Ψ β' Λ)
  rw [neg_sub_neg, norm_sub_rev] at h
  simpa only [logPartitionFunction_def, RCLike.re_to_complex] using h

/-- At infinite temperature the log partition function is the logarithm `|Λ| log |S|` of the
number of configurations of `Λ`. -/
@[simp]
theorem logPartitionFunction_zero (Φ : Interaction ℂ L S) (Λ : Finset L) :
    Φ.logPartitionFunction 0 Λ = Λ.card * Real.log (Fintype.card S) := by
  simp only [logPartitionFunction_def, zero_smul, neg_zero, exp_zero, trace_one,
    Fintype.card_fun, Fintype.card_coe]
  rw [Complex.natCast_re, Nat.cast_pow, Real.log_pow]

/-- The log partition function of the empty region vanishes. -/
@[simp]
theorem logPartitionFunction_empty (Φ : Interaction ℂ L S) (β : ℝ) :
    Φ.logPartitionFunction β ∅ = 0 := by
  simp [logPartitionFunction_def]

/-- Without basis states the log partition function vanishes: the local algebra of a nonempty
region is zero, with trace `0`, and that of the empty region is `ℂ`, with `Tr exp 0 = 1`. -/
@[simp]
theorem logPartitionFunction_of_isEmpty [IsEmpty S] (Φ : Interaction ℂ L S) (β : ℝ)
    (Λ : Finset L) : Φ.logPartitionFunction β Λ = 0 := by
  obtain rfl | ⟨x, hx⟩ := Λ.eq_empty_or_nonempty
  · exact Φ.logPartitionFunction_empty β
  have : IsEmpty (Λ → S) := ⟨fun σ => isEmptyElim (σ ⟨x, hx⟩)⟩
  simp [logPartitionFunction_def, Matrix.trace]

/-- **The volume bound.** The log partition function differs from its value `|Λ| log |S|` at
`β = 0` by at most `|β| ∑_{X ⊆ Λ} ‖Φ X‖`. -/
theorem abs_logPartitionFunction_sub_card_mul_log_le (Φ : Interaction ℂ L S) (β : ℝ)
    (Λ : Finset L) :
    |Φ.logPartitionFunction β Λ - Λ.card * Real.log (Fintype.card S)| ≤
      |β| * ∑ X ∈ Λ.powerset, ‖Φ X‖ := by
  rw [← Φ.logPartitionFunction_zero Λ]
  refine (abs_logPartitionFunction_sub_le_norm Φ Φ β 0 Λ).trans ?_
  let : NormedAlgebra ℝ (Matrix (Λ → S) (Λ → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Φ.norm_localHamiltonian_le Λ) (abs_nonneg β)

/-- **Continuity of the log partition function in the interaction.** For two interactions `Φ`
and `Ψ`, the log partition functions of a region `Λ` differ by at most
`|β| ∑_{X ⊆ Λ} ‖Φ X - Ψ X‖`. -/
theorem abs_logPartitionFunction_sub_le (Φ Ψ : Interaction ℂ L S) (β : ℝ) (Λ : Finset L) :
    |Φ.logPartitionFunction β Λ - Ψ.logPartitionFunction β Λ| ≤
      |β| * ∑ X ∈ Λ.powerset, ‖Φ X - Ψ X‖ := by
  refine (abs_logPartitionFunction_sub_le_norm Φ Ψ β β Λ).trans ?_
  let : NormedAlgebra ℝ (Matrix (Λ → S) (Λ → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Φ.norm_localHamiltonian_sub_le Ψ Λ) (abs_nonneg β)

/-- The operator norm of a sum of interactions of the subregions of `Λ` satisfying `p` is at most
their total norm. -/
private theorem norm_sum_filter_inclusion_le (Φ : Interaction ℂ L S) (Λ : Finset L)
    (p : Finset L → Prop) [DecidablePred p] :
    ‖∑ X ∈ Λ.powerset.attach.filter fun X : Λ.powerset => p X,
        inclusion (Finset.mem_powerset.1 X.property) (Φ X)‖ ≤
      ∑ X ∈ Λ.powerset with p X, ‖Φ X‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_attach Λ.powerset fun X => if p X then ‖Φ X‖ else 0]
  refine Finset.sum_le_sum fun X _ => ?_
  split_ifs
  · exact NonUnitalStarAlgHom.norm_apply_le _ _
  · rfl

/-- The log partition function of two non-interacting regions: for disjoint `Λ₁` and `Λ₂`,
`log Tr exp (-β (H_Φ(Λ₁) ⊗ 1 + 1 ⊗ H_Φ(Λ₂)))` is the sum of the log partition functions. -/
private theorem log_re_trace_exp_inclusion_add_inclusion [Nonempty S] (Φ : Interaction ℂ L S)
    (β : ℝ) {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂) :
    Real.log (exp (-(β • (inclusion Finset.subset_union_left (Φ.localHamiltonian Λ₁) +
        inclusion Finset.subset_union_right (Φ.localHamiltonian Λ₂))))).trace.re =
      Φ.logPartitionFunction β Λ₁ + Φ.logPartitionFunction β Λ₂ := by
  -- the exponent is the sum of the exponents of the two regions
  have hexp : -(β • (inclusion Finset.subset_union_left (Φ.localHamiltonian Λ₁) +
      inclusion Finset.subset_union_right (Φ.localHamiltonian Λ₂))) =
      inclusion Finset.subset_union_left (-(β • Φ.localHamiltonian Λ₁)) +
        inclusion Finset.subset_union_right (-(β • Φ.localHamiltonian Λ₂)) := by
    rw [smul_add, neg_add, map_neg, map_neg, map_real_smul _ (continuous_inclusion _),
      map_real_smul _ (continuous_inclusion _)]
  -- so the partition function factors into the two real partition functions
  rw [hexp, trace_exp_inclusion_add_inclusion hd, ← ofReal_exp_logPartitionFunction,
    ← ofReal_exp_logPartitionFunction, ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.exp_add,
    Real.log_exp]

/-- **Almost additivity of the log partition function.** For disjoint regions `Λ₁` and `Λ₂`, the
log partition function of `Λ₁ ∪ Λ₂` differs from the sum of those of `Λ₁` and `Λ₂` by at most
`|β|` times the total norm of the interactions of the subregions of `Λ₁ ∪ Λ₂` contained in
neither region. -/
theorem abs_logPartitionFunction_union_sub_le (Φ : Interaction ℂ L S) (β : ℝ)
    {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂) :
    |Φ.logPartitionFunction β (Λ₁ ∪ Λ₂) -
        (Φ.logPartitionFunction β Λ₁ + Φ.logPartitionFunction β Λ₂)| ≤
      |β| * ∑ X ∈ (Λ₁ ∪ Λ₂).powerset with ¬X ⊆ Λ₁ ∧ ¬X ⊆ Λ₂, ‖Φ X‖ := by
  cases isEmpty_or_nonempty S
  · simpa using mul_nonneg (abs_nonneg β) (Finset.sum_nonneg fun X _ => norm_nonneg (Φ X))
  -- compare with the decoupled Hamiltonian `H_Φ(Λ₁) ⊗ 1 + 1 ⊗ H_Φ(Λ₂)`
  have hH := (Φ.isHermitian_inclusion_localHamiltonian (Finset.subset_union_left (s₂ := Λ₂))).add
    (Φ.isHermitian_inclusion_localHamiltonian (Finset.subset_union_right (s₁ := Λ₁)))
  rw [abs_sub_comm, ← log_re_trace_exp_inclusion_add_inclusion Φ β hd]
  have h := (hH.smul (IsSelfAdjoint.all β)).neg.abs_log_re_trace_exp_sub_log_re_trace_exp_le
    (isHermitian_neg_smul_localHamiltonian Φ β (Λ₁ ∪ Λ₂))
  simp only [RCLike.re_to_complex] at h
  rw [← logPartitionFunction_def] at h
  refine h.trans ?_
  let : NormedAlgebra ℝ (Matrix (↥(Λ₁ ∪ Λ₂) → S) (↥(Λ₁ ∪ Λ₂) → S) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  -- the two Hamiltonians differ by the interactions between the regions
  rw [neg_sub_neg, ← smul_sub, norm_smul, Real.norm_eq_abs, Φ.localHamiltonian_union hd,
    add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left
    (Φ.norm_sum_filter_inclusion_le (Λ₁ ∪ Λ₂) fun X => ¬X ⊆ Λ₁ ∧ ¬X ⊆ Λ₂) (abs_nonneg β)

/-- The interactions counted by the almost additivity of a family of regions: those between a
region `A` and a union `U` of regions disjoint from it, and the nonzero ones inside `U` counted
for the regions making up `U`, are among the interactions of `A ∪ U` counted for the enlarged
family. -/
private theorem sum_norm_union_le {ι : Type*} [DecidableEq ι] (Φ : Interaction ℂ L S)
    {A : ι → Finset L} {j : ι} {s : Finset ι} (hd : Disjoint (A j) (s.biUnion A)) :
    ∑ X ∈ (A j ∪ s.biUnion A).powerset with ¬X ⊆ A j ∧ ¬X ⊆ s.biUnion A, ‖Φ X‖ +
        ∑ X ∈ (s.biUnion A).powerset with ∀ i ∈ s, ¬X ⊆ A i, ‖Φ X‖ ≤
      ∑ X ∈ (A j ∪ s.biUnion A).powerset with ∀ i ∈ insert j s, ¬X ⊆ A i, ‖Φ X‖ := by
  -- only nonempty regions carry energy
  have hne : ∑ X ∈ (s.biUnion A).powerset with ∀ i ∈ s, ¬X ⊆ A i, ‖Φ X‖ =
      ∑ X ∈ (s.biUnion A).powerset with (∀ i ∈ s, ¬X ⊆ A i) ∧ X ≠ ∅, ‖Φ X‖ := by
    rw [← Finset.filter_filter]
    exact (Finset.sum_filter_of_ne (p := fun X => X ≠ ∅) fun X _ hX hX₀ =>
      hX (by subst hX₀; simp)).symm
  rw [hne, ← Finset.sum_union]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => norm_nonneg _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset] at hX
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.forall_mem_insert]
    rcases hX with ⟨hXU, hXj, hXs⟩ | ⟨hXs, hX, hne⟩
    · exact ⟨hXU, hXj, fun i hi hXi => hXs (hXi.trans (Finset.subset_biUnion_of_mem A hi))⟩
    · refine ⟨hXs.trans Finset.subset_union_right, fun hXj => hne ?_, hX⟩
      exact Finset.subset_empty.1 fun x hx => (Finset.disjoint_left.1 hd (hXj hx) (hXs hx)).elim
  · refine Finset.disjoint_left.2 fun X hX₁ hX₂ => ?_
    exact (Finset.mem_filter.1 hX₁).2.2 (Finset.mem_powerset.1 (Finset.mem_filter.1 hX₂).1)

/-- **Almost additivity of the log partition function over a family of regions.** For pairwise
disjoint regions `A i`, `i ∈ s`, the log partition function of their union differs from the sum of
theirs by at most `|β|` times the total norm of the interactions of the subregions of the union
contained in none of the `A i`. -/
theorem abs_logPartitionFunction_biUnion_sub_sum_le {ι : Type*} (Φ : Interaction ℂ L S) (β : ℝ)
    {A : ι → Finset L} {s : Finset ι} (hs : (s : Set ι).PairwiseDisjoint A) :
    |Φ.logPartitionFunction β (s.biUnion A) - ∑ i ∈ s, Φ.logPartitionFunction β (A i)| ≤
      |β| * ∑ X ∈ (s.biUnion A).powerset with ∀ i ∈ s, ¬X ⊆ A i, ‖Φ X‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hd : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hs (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi hj).symm
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    -- split off the region `A j` and apply the induction hypothesis to the rest
    calc _ = |(Φ.logPartitionFunction β (A j ∪ s.biUnion A) -
            (Φ.logPartitionFunction β (A j) + Φ.logPartitionFunction β (s.biUnion A))) +
          (Φ.logPartitionFunction β (s.biUnion A) - ∑ i ∈ s, Φ.logPartitionFunction β (A i))| := by
          ring_nf
      _ ≤ |Φ.logPartitionFunction β (A j ∪ s.biUnion A) -
            (Φ.logPartitionFunction β (A j) + Φ.logPartitionFunction β (s.biUnion A))| +
          |Φ.logPartitionFunction β (s.biUnion A) - ∑ i ∈ s, Φ.logPartitionFunction β (A i)| :=
        abs_add_le _ _
      _ ≤ |β| * ∑ X ∈ (A j ∪ s.biUnion A).powerset with ¬X ⊆ A j ∧ ¬X ⊆ s.biUnion A, ‖Φ X‖ +
          |β| * ∑ X ∈ (s.biUnion A).powerset with ∀ i ∈ s, ¬X ⊆ A i, ‖Φ X‖ :=
        add_le_add (Φ.abs_logPartitionFunction_union_sub_le β hd)
          (ih (hs.subset (Finset.coe_subset.2 (Finset.subset_insert j s))))
      _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (Φ.sum_norm_union_le hd) (abs_nonneg β)

end TauCeti.QuantumSpin.Interaction
