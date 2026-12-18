/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Probability.Independence.Integration
public import TauCeti.Combinatorics.TreeWalk.Product
public import TauCeti.LinearAlgebra.Matrix.Trace.Pow
public import TauCeti.Probability.RandomMatrix.Wigner.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Trace words of Wigner matrices

The moment method for the semicircle law expands the expected moment `E trace Hₙᵏ` of a Wigner
matrix `Hₙ` into a sum over closed walks `w : Fin k → Fin n` of the expectations of the products
`∏ₜ Hₙ (w t) (w (t + 1))` of the entries read along the walk (`Matrix.trace_pow_eq_sum_prod`).
Each step `w t → w (t + 1)` reads the entry at the unordered position `s(w t, w (t + 1))`, its
*edge*; a loop `w t = w (t + 1)` reads a diagonal entry.

When the corner entries are independent, two products of entries reading disjoint sets of
unordered positions are independent and factor in expectation. When the corner entries are also
centred, a product of entries in which some edge is read exactly once has expectation zero: that
entry is independent of all the others and has mean zero. Consequently only the closed walks
traversing each of their edges at least twice contribute to the expected moment. This is the first
reduction of the trace-word expansion; the remaining walks are then classified by their numbers of
vertices and distinct edges.

For a leading word of length `2 * m`, the maximal `m + 1` visited vertices force a
double-traversal tree. Pairing each discovery with its reverse reduces the entry product
to independent squared absolute values. Common off-diagonal second moment `s` in the `n × n` corner
then gives `((n : ℂ)⁻¹ * s) ^ m` (in particular `n⁻ᵐ` when `s = 1`), without centering, higher
moments, or any assumptions on the diagonal entries. The path formulation includes the zero-step
case and proves integrability first.

For words in a family of jointly independent Wigner matrices, each step also records its matrix
index. Singleton vanishing and block factorization then apply to pairs of a matrix index and an
unordered position, yielding a trace expansion for products of different matrices.

## Main results

* `TauCeti.indepFun_prod_wignerMatrix_apply_of_disjoint` and
  `TauCeti.integral_prod_mul_prod_wignerMatrix_apply_of_disjoint`: for independent corner entries,
  entry products reading disjoint sets of unordered positions are independent and factor in
  expectation.
* `TauCeti.integral_prod_wignerMatrix_apply_eq_zero_of_ne` and
  `TauCeti.integral_prod_wignerMatrix_apply_eq_zero`: for independent corner entries with centred
  upper entries, a product of entries reading some off-diagonal unordered position (or any
  unordered position when the diagonal is also centred) exactly once has expectation zero.
* `TauCeti.integral_prod_wignerMatrix_apply_eq_prod`: for independent corner entries, the
  expected product of entries factors over the unordered positions read.
* `TauCeti.norm_integral_prod_wignerMatrix_apply_le_of_no_singleton_edge`: for independent
  corner entries, an entry product reading each of its `e` unordered positions at least twice has
  expectation of norm at most `c ^ e * b ^ (k - 2 * e)`, where `k` is the number of factors,
  provided `∫ ‖Hₙ i j‖ ^ d ≤ b ^ (d - 2) * c` for each position `s(i, j)` read `d` times.
* `TauCeti.integral_trace_pow_wignerMatrix_eq_sum_no_singleton_nonloop_edge` and
  `TauCeti.integral_trace_pow_wignerMatrix`: for `k > 0`, when the corner entries are independent
  and in `Lᵏ` with centred upper entries, the expectation of `(Hₙ ^ k).trace` restricts to closed
  walks traversing each nonloop edge at least twice (and each edge at least twice when the diagonal
  is also centred). The integrability of `(Hₙ ^ k).trace` for corner entries
  in `Lᵏ`, which needs neither independence nor centering, is
  `TauCeti.integrable_trace_pow_wignerMatrix` in
  `TauCeti.Probability.RandomMatrix.Wigner.Trace.Integrability`; that theorem covers every `k`
  and assumes a finite measure when `k = 0`.

* `TauCeti.integrable_prod_wignerMatrix_apply_path`,
  `TauCeti.integral_prod_wignerMatrix_apply_path`, and
  `TauCeti.integral_prod_wignerMatrix_apply_path_of_integral_norm_sq_eq`: integrability and
  second-moment product formulas for double-traversal tree paths (including `m = 0`).
* `TauCeti.integral_prod_wignerMatrix_apply_leading`,
  `TauCeti.integral_prod_wignerMatrix_apply_leading_of_integral_norm_sq_eq`, and
  `TauCeti.integral_prod_wignerMatrix_apply_leading_of_integral_norm_sq_eq_one`: second-moment
  product formulas for leading cyclic Wigner words, giving `((n : ℂ)⁻¹ * s) ^ m` under
  independence and common off-diagonal second moment `s` in the `n × n` corner (and `n⁻ᵐ` when
  `s = 1`).

* `TauCeti.indepFun_prod_wignerMatrix_family_apply_of_disjoint` and
  `TauCeti.integral_prod_mul_prod_wignerMatrix_family_apply_of_disjoint`: entry products of a
  family reading disjoint sets of pairs of a matrix index and an unordered position are
  independent and factor in expectation.
* `TauCeti.integral_prod_wignerMatrix_family_apply_eq_zero_of_ne`: a singleton off-diagonal
  position of one matrix in a family gives expectation zero.
* `TauCeti.integral_wignerMatrix_apply_mul_wignerMatrix_apply`: the covariance of oppositely
  oriented off-diagonal entries, within one matrix or across two matrices of the family.
* `TauCeti.integral_prod_wignerMatrix_family_apply_eq_prod_parts`: expected entry products
  factor over partition blocks that keep equal matrix-index and position pairs together.
* `TauCeti.integral_trace_list_ofFn_wignerMatrix_eq_sum`: the trace-word expansion for a family.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.1.3.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS (2012),
  §2.3.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : StrictUpper → Ω → ℂ}
  {η : ℕ → Ω → ℝ}

section SingleEdge

/-- The coordinate of the `n × n` corner entry array read by the `(i, j)` entry of an `n × n`
Wigner matrix. -/
private def entryIndex {n : ℕ} (i j : Fin n) :
    {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} :=
  if h : i.val < j.val then .inl ⟨⟨(i, j), h⟩, j.isLt⟩
  else if h' : j.val < i.val then .inl ⟨⟨(j, i), h'⟩, i.isLt⟩
  else .inr ⟨i, i.isLt⟩

/-- Two entries read the same coordinate of the corner array exactly when they sit at the same
unordered position. -/
private theorem entryIndex_eq_entryIndex_iff {n : ℕ} {i j i' j' : Fin n} :
    entryIndex i j = entryIndex i' j' ↔ s(i, j) = s(i', j') := by
  unfold entryIndex
  split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- The `(i, j)` entry of a Wigner matrix, up to the factor `1/√n`, as a function of the
coordinate of the array it reads: the coordinate itself above the diagonal, its conjugate below
it, and its real part on it. -/
private def orientEntry {n : ℕ} (i j : Fin n) (z : ℂ) : ℂ :=
  if i.val < j.val then z else if j.val < i.val then star z else (z.re : ℂ)

private theorem measurable_orientEntry {n : ℕ} (i j : Fin n) : Measurable (orientEntry i j) := by
  unfold orientEntry
  split_ifs
  · exact measurable_id
  · exact continuous_star.measurable
  · exact Complex.measurable_ofReal.comp Complex.measurable_re

omit [MeasurableSpace Ω] in
private theorem wignerMatrix_apply_eq_orientEntry {n : ℕ} (ω : Ω) (i j : Fin n) :
    wignerMatrix ξ η n ω i j = (Real.sqrt n : ℂ)⁻¹ *
      orientEntry i j
        (Sum.elim (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val)
          (fun i : {i : ℕ // i < n} ↦ fun ω ↦ (η i.val ω : ℂ)) (entryIndex i j) ω) := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [orientEntry, entryIndex, h]
  · obtain rfl := Fin.ext h
    simp [orientEntry, entryIndex]
  · simp [orientEntry, entryIndex, h, h.not_gt]

/-- The coordinates of the `n × n` corner entry array are almost everywhere measurable. -/
private theorem aemeasurable_cornerEntry {n : ℕ}
    (hξm : ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ ij) P)
    (hηm : ∀ i < n, AEMeasurable (η i) P)
    (r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) :
    AEMeasurable (Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P := by
  cases r with
  | inl ij => exact hξm ij.val ij.property
  | inr i => exact Complex.measurable_ofReal.comp_aemeasurable (hηm i.val i.property)

/-- The coordinate of the corner entry array read by the `(i, j)` entry is almost everywhere
measurable when the upper entry at the unordered position `{i, j}` is, or, for `i = j`, the
diagonal entry. -/
private theorem aemeasurable_cornerEntry_entryIndex {n : ℕ} {i j : Fin n}
    (hξm : ∀ ij : StrictUpper, s(ij.val.1, ij.val.2) = s(i.val, j.val) → AEMeasurable (ξ ij) P)
    (hηm : i = j → AEMeasurable (η i.val) P) :
    AEMeasurable (Sum.elim (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val)
      (fun i ω ↦ (η i.val ω : ℂ)) (entryIndex i j)) P := by
  unfold entryIndex
  split_ifs with h h'
  · exact hξm _ rfl
  · exact hξm _ Sym2.eq_swap
  · exact Complex.measurable_ofReal.comp_aemeasurable (hηm (Fin.ext (by omega)))

/-- **Family products reading disjoint coordinates are independent.** Let the corner entries of
size `n` of a family of Wigner arrays be jointly independent. Two finite products of entries of the
matrices of the family, the factors reading the matrices of indices `c₁ s` and `c₂ t`, are
independent when no factor of the first reads the same unordered position of the same matrix as a
factor of the second. No centering or finite-moment assumption is required. -/
theorem indepFun_prod_wignerMatrix_family_apply_of_disjoint {κ ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ} {n : ℕ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (c₁ : ι₁ → κ) (u₁ v₁ : ι₁ → Fin n) (c₂ : ι₂ → κ) (u₂ v₂ : ι₂ → Fin n)
    (hdisj : ∀ s t, c₁ s = c₂ t → s(u₁ s, v₁ s) ≠ s(u₂ t, v₂ t)) :
    IndepFun
      (fun ω ↦ ∏ s, wignerMatrix (ξ (c₁ s)) (η (c₁ s)) n ω (u₁ s) (v₁ s))
      (fun ω ↦ ∏ t, wignerMatrix (ξ (c₂ t)) (η (c₂ t)) n ω (u₂ t) (v₂ t)) P := by
  refine (hindep.indepFun_fun_prod_comp_of_disjoint
    (fun r ↦ aemeasurable_cornerEntry (hξm r.1) (hηm r.1) r.2)
    (e₁ := fun s ↦ (c₁ s, entryIndex (u₁ s) (v₁ s)))
    (e₂ := fun t ↦ (c₂ t, entryIndex (u₂ t) (v₂ t)))
    (fun s t h ↦ hdisj s t (Prod.ext_iff.mp h).1
      (entryIndex_eq_entryIndex_iff.mp (Prod.ext_iff.mp h).2))
    (g₁ := fun s z ↦ (Real.sqrt n : ℂ)⁻¹ * orientEntry (u₁ s) (v₁ s) z)
    (g₂ := fun t z ↦ (Real.sqrt n : ℂ)⁻¹ * orientEntry (u₂ t) (v₂ t) z)
    (fun _ ↦ measurable_const.mul (measurable_orientEntry _ _))
    (fun _ ↦ measurable_const.mul (measurable_orientEntry _ _))).congr ?_ ?_ <;>
  exact .of_forall fun ω ↦ by simp only [wignerMatrix_apply_eq_orientEntry]

/-- **Factorization of family products reading disjoint coordinates.** Let the corner entries of
size `n` of a family of Wigner arrays be jointly independent. When no factor of a first finite
product of entries of the matrices of the family reads the same unordered position of the same
matrix as a factor of a second one, the integral of their product equals the product of their
integrals. -/
theorem integral_prod_mul_prod_wignerMatrix_family_apply_of_disjoint {κ ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ} {n : ℕ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (c₁ : ι₁ → κ) (u₁ v₁ : ι₁ → Fin n) (c₂ : ι₂ → κ) (u₂ v₂ : ι₂ → Fin n)
    (hdisj : ∀ s t, c₁ s = c₂ t → s(u₁ s, v₁ s) ≠ s(u₂ t, v₂ t)) :
    ∫ ω, (∏ s, wignerMatrix (ξ (c₁ s)) (η (c₁ s)) n ω (u₁ s) (v₁ s)) *
        (∏ t, wignerMatrix (ξ (c₂ t)) (η (c₂ t)) n ω (u₂ t) (v₂ t)) ∂P =
      (∫ ω, ∏ s, wignerMatrix (ξ (c₁ s)) (η (c₁ s)) n ω (u₁ s) (v₁ s) ∂P) *
        ∫ ω, ∏ t, wignerMatrix (ξ (c₂ t)) (η (c₂ t)) n ω (u₂ t) (v₂ t) ∂P := by
  have hW (a : κ) := aemeasurable_wignerMatrix (hξm a) (hηm a)
  exact (indepFun_prod_wignerMatrix_family_apply_of_disjoint hξm hηm hindep c₁ u₁ v₁ c₂ u₂ v₂
    hdisj).integral_fun_mul_eq_mul_integral
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ ↦
      ((Matrix.measurable_apply (i := u₁ s) (j := v₁ s)).comp_aemeasurable
        (hW (c₁ s))).aestronglyMeasurable)
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ ↦
      ((Matrix.measurable_apply (i := u₂ t) (j := v₂ t)).comp_aemeasurable
        (hW (c₂ t))).aestronglyMeasurable)

/-- **Edge-disjoint Wigner products are independent.** Let the entries in the `n × n` corner be
independent. Two finite products of entries of the `n × n` Wigner matrix reading disjoint sets of
unordered positions are independent. No centering or finite-moment assumption is required. -/
theorem indepFun_prod_wignerMatrix_apply_of_disjoint {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {n : ℕ} (hξm : ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ ij) P)
    (hηm : ∀ i < n, AEMeasurable (η i) P)
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (u₁ v₁ : ι₁ → Fin n) (u₂ v₂ : ι₂ → Fin n)
    (hdisj : ∀ s t, s(u₁ s, v₁ s) ≠ s(u₂ t, v₂ t)) :
    IndepFun
      (fun ω ↦ ∏ s, wignerMatrix ξ η n ω (u₁ s) (v₁ s))
      (fun ω ↦ ∏ t, wignerMatrix ξ η n ω (u₂ t) (v₂ t)) P :=
  indepFun_prod_wignerMatrix_family_apply_of_disjoint (ξ := fun _ : Unit ↦ ξ) (η := fun _ ↦ η)
    (fun _ ↦ hξm) (fun _ ↦ hηm) (iIndepFun_unit_family_of_iIndepFun hindep)
    (fun _ ↦ ()) u₁ v₁ (fun _ ↦ ()) u₂ v₂ fun s t _ ↦ hdisj s t

/-- **Factorization of edge-disjoint Wigner products.** Let the entries in the `n × n` corner be
independent. When two finite products of entries of the `n × n` Wigner matrix read disjoint sets of
unordered positions, the integral of their product equals the product of their integrals. -/
theorem integral_prod_mul_prod_wignerMatrix_apply_of_disjoint {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {n : ℕ}
    (hξm : ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ ij) P)
    (hηm : ∀ i < n, AEMeasurable (η i) P)
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (u₁ v₁ : ι₁ → Fin n) (u₂ v₂ : ι₂ → Fin n)
    (hdisj : ∀ s t, s(u₁ s, v₁ s) ≠ s(u₂ t, v₂ t)) :
    ∫ ω, (∏ s, wignerMatrix ξ η n ω (u₁ s) (v₁ s)) *
        (∏ t, wignerMatrix ξ η n ω (u₂ t) (v₂ t)) ∂P =
      (∫ ω, ∏ s, wignerMatrix ξ η n ω (u₁ s) (v₁ s) ∂P) *
        ∫ ω, ∏ t, wignerMatrix ξ η n ω (u₂ t) (v₂ t) ∂P :=
  integral_prod_mul_prod_wignerMatrix_family_apply_of_disjoint (ξ := fun _ : Unit ↦ ξ)
    (η := fun _ ↦ η) (fun _ ↦ hξm) (fun _ ↦ hηm) (iIndepFun_unit_family_of_iIndepFun hindep)
    (fun _ ↦ ()) u₁ v₁ (fun _ ↦ ()) u₂ v₂ fun s t _ ↦ hdisj s t

private theorem integral_prod_wignerMatrix_apply_eq_zero_of_integral_eq_zero
    {ι κ : Type*} [Fintype ι] {n : ℕ}
    {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (c : ι → κ) (u v : ι → Fin n) {t : ι} (ht : ∀ s, c s = c t → s(u s, v s) = s(u t, v t) → s = t)
    (hzero : ∫ ω, wignerMatrix (ξ (c t)) (η (c t)) n ω (u t) (v t) ∂P = 0) :
    ∫ ω, ∏ s, wignerMatrix (ξ (c s)) (η (c s)) n ω (u s) (v s) ∂P = 0 := by
  have h := hindep.integral_fun_prod_comp_eq_zero
    (fun r ↦ aemeasurable_cornerEntry (hξm r.1) (hηm r.1) r.2)
    (e := fun s ↦ (c s, entryIndex (u s) (v s)))
    (g := fun s z ↦ (Real.sqrt n : ℂ)⁻¹ * orientEntry (u s) (v s) z)
    (fun _ ↦ measurable_const.mul (measurable_orientEntry _ _)) (t := t)
    (fun s hs ↦ ht s (Prod.ext_iff.mp hs).1
      (entryIndex_eq_entryIndex_iff.mp (Prod.ext_iff.mp hs).2))
    (by simpa only [wignerMatrix_apply_eq_orientEntry] using hzero)
  simpa only [wignerMatrix_apply_eq_orientEntry] using h

/-- **Singleton off-diagonal edges vanish.** Let the entries in the `n × n` corner be independent
with centred strictly upper coordinates. For a finite family of positions `(u s, v s)`, if an
off-diagonal unordered position `s(u t, v t)` (`u t ≠ v t`) is read by no other member of the
family, then the product of the corresponding entries of the `n × n` Wigner matrix has expectation
zero. Diagonal coordinates need not be centred. -/
theorem integral_prod_wignerMatrix_apply_eq_zero_of_ne {ι : Type*} [Fintype ι] {n : ℕ}
    (hξm : ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ ij) P)
    (hηm : ∀ i < n, AEMeasurable (η i) P)
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ ij ω ∂P = 0) (u v : ι → Fin n)
    {t : ι} (hne : u t ≠ v t) (ht : ∀ s, s(u s, v s) = s(u t, v t) → s = t) :
    ∫ ω, ∏ s, wignerMatrix ξ η n ω (u s) (v s) ∂P = 0 :=
  integral_prod_wignerMatrix_apply_eq_zero_of_integral_eq_zero
    (ξ := fun _ : Unit ↦ ξ) (η := fun _ ↦ η) (fun _ ↦ hξm) (fun _ ↦ hηm)
    (iIndepFun_unit_family_of_iIndepFun hindep)
    (fun _ ↦ ()) u v (fun s _ ↦ ht s)
    (integral_wignerMatrix_apply_eq_zero_of_ne hξ hne)

/-- **Singleton edges vanish.** Let the entries in the `n × n` corner be independent and centred.
For a finite family of positions `(u s, v s)`, if the unordered position `s(u t, v t)` is read by
no other member of the family, then the product of the corresponding entries of the `n × n` Wigner
matrix has expectation zero. -/
theorem integral_prod_wignerMatrix_apply_eq_zero {ι : Type*} [Fintype ι] {n : ℕ}
    (hξm : ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ ij) P)
    (hηm : ∀ i < n, AEMeasurable (η i) P)
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ ij ω ∂P = 0)
    (hη : ∀ i < n, ∫ ω, η i ω ∂P = 0) (u v : ι → Fin n)
    {t : ι} (ht : ∀ s, s(u s, v s) = s(u t, v t) → s = t) :
    ∫ ω, ∏ s, wignerMatrix ξ η n ω (u s) (v s) ∂P = 0 :=
  integral_prod_wignerMatrix_apply_eq_zero_of_integral_eq_zero
    (ξ := fun _ : Unit ↦ ξ) (η := fun _ ↦ η) (fun _ ↦ hξm) (fun _ ↦ hηm)
    (iIndepFun_unit_family_of_iIndepFun hindep)
    (fun _ ↦ ()) u v (fun s _ ↦ ht s)
    (integral_wignerMatrix_apply_eq_zero hξ hη (u t) (v t))

end SingleEdge

end TauCeti

namespace TauCeti

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ}

section Family

/-! ### Words in a family of Wigner matrices

The matrices `wignerMatrix (ξ a) (η a) n` indexed by `a : κ` are built from the arrays `ξ a` and
`η a`. A word in them reads, at each factor, an entry of the matrix of a given index. When all the
corner entries of all the arrays are jointly independent, a factor reads the coordinate indexed
by its matrix index and its unordered position, so the vanishing of singleton edges and the
factorization of expected products of the single-matrix case hold with these pairs in place of
unordered positions. -/

/-- **Singleton edges of a family vanish.** Let the corner entries of size `n` of a family of
Wigner arrays be jointly independent, with centred strictly upper coordinates. In a finite
product of entries of the matrices of the family, the factor `t` reading the entry at
`(u t, v t)` of the matrix of index `c t`, if the off-diagonal position `s(u t, v t)` of that
matrix is read by no other factor, then the product has expectation zero. Diagonal coordinates
need not be centred. -/
theorem integral_prod_wignerMatrix_family_apply_eq_zero_of_ne {ι : Type*} [Fintype ι] {n : ℕ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (c : ι → κ) (u v : ι → Fin n) {t : ι} (hne : u t ≠ v t)
    (ht : ∀ s, c s = c t → s(u s, v s) = s(u t, v t) → s = t) :
    ∫ ω, ∏ s, wignerMatrix (ξ (c s)) (η (c s)) n ω (u s) (v s) ∂P = 0 :=
  integral_prod_wignerMatrix_apply_eq_zero_of_integral_eq_zero hξm hηm hindep c u v ht
    (integral_wignerMatrix_apply_eq_zero_of_ne (hξ (c t)) hne)

/-- **Covariance of entries of a family.** Let the corner entries of size `n` of a family of
Wigner arrays be jointly independent, with centred strictly upper coordinates of second absolute
moments `s a`. Reading the off-diagonal position `s(i, j)` in the two opposite directions, in the
matrices of indices `a` and `b`, gives an expected product `n⁻¹ s a` when `a = b` and `0`
otherwise. -/
theorem integral_wignerMatrix_apply_mul_wignerMatrix_apply [DecidableEq κ] {n : ℕ} {s : κ → ℝ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (a b : κ) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, wignerMatrix (ξ a) (η a) n ω i j * wignerMatrix (ξ b) (η b) n ω j i ∂P =
      if a = b then (n : ℂ)⁻¹ * s a else 0 := by
  split_ifs with hab
  · subst hab
    have hsq (ω : Ω) : wignerMatrix (ξ a) (η a) n ω i j * wignerMatrix (ξ a) (η a) n ω j i =
        ((‖wignerMatrix (ξ a) (η a) n ω i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← (wignerMatrix_isHermitian (ξ a) (η a) ω n).apply j i, Complex.ofReal_pow]
      exact Complex.mul_conj' _
    rw [integral_congr_ae (.of_forall hsq), integral_complex_ofReal,
      integral_norm_wignerMatrix_apply_sq_of_ne (hξsq a) hij]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  · have h := integral_prod_wignerMatrix_family_apply_eq_zero_of_ne hξm hηm hindep hξ ![a, b]
      ![i, j] ![j, i] (t := 0) hij fun t ht _ ↦ by
        fin_cases t
        · rfl
        · exact absurd ht.symm (by simpa using hab)
    simpa [Fin.prod_univ_two] using h

/-- **Factorization of words in a family over blocks.** Let the corner entries of size `n` of a
family of Wigner arrays be jointly independent. Group the factors of a finite product of entries
of the matrices of the family into the blocks of a partition `Q`, so that two factors reading the
same position of the same matrix lie in the same block. Then the expected product is the
product, over the blocks, of the expected products of the factors in each block. No integrability
or centering is assumed. -/
theorem integral_prod_wignerMatrix_family_apply_eq_prod_parts {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ}
    (hξm : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ a ij) P)
    (hηm : ∀ a, ∀ i < n, AEMeasurable (η a i) P)
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (c : ι → κ) (u v : ι → Fin n) (Q : Finpartition (univ : Finset ι))
    (hQ : ∀ s t, c s = c t → s(u s, v s) = s(u t, v t) → t ∈ Q.part s) :
    ∫ ω, ∏ s, wignerMatrix (ξ (c s)) (η (c s)) n ω (u s) (v s) ∂P =
      ∏ B ∈ Q.parts, ∫ ω, ∏ s ∈ B, wignerMatrix (ξ (c s)) (η (c s)) n ω (u s) (v s) ∂P := by
  have h := hindep.integral_fun_prod_comp_eq_prod_parts
    (e := fun s ↦ (c s, entryIndex (u s) (v s)))
    (fun s ↦ aemeasurable_cornerEntry (hξm (c s)) (hηm (c s)) (entryIndex (u s) (v s)))
    (φ := fun s z ↦ (Real.sqrt n : ℂ)⁻¹ * orientEntry (u s) (v s) z)
    (fun _ ↦ (measurable_const.mul (measurable_orientEntry _ _)).aestronglyMeasurable) Q
    (fun s t hst ↦ hQ s t (Prod.ext_iff.mp hst).1
      (entryIndex_eq_entryIndex_iff.mp (Prod.ext_iff.mp hst).2))
  simpa only [wignerMatrix_apply_eq_orientEntry] using h

/-- **Trace-word expansion of words in a family.** Let the corner entries of size `n` of a
family of Wigner arrays be jointly independent and in `Lᵏ` (`k ≠ 0`), with centred strictly
upper coordinates. Then the expected trace of the product of the matrices of indices
`c 0, …, c (k - 1)` is the sum, over the closed walks `w : Fin k → Fin n` in which every nonloop
step shares its matrix index and its unordered edge with another step, of the expected product of
the entries read along the walk. -/
theorem integral_trace_list_ofFn_wignerMatrix_eq_sum [DecidableEq κ] {k n : ℕ} [NeZero k]
    (hindep : iIndepFun
      (fun r : κ × ({ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n}) ↦
        Sum.elim (fun ij ↦ ξ r.1 ij.val) (fun i ω ↦ (η r.1 i.val ω : ℂ)) r.2) P)
    (hξ : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ a ij ω ∂P = 0)
    (hξk : ∀ a, ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ a ij) k P)
    (hηk : ∀ a, ∀ i < n, MemLp (η a i) k P) (c : Fin k → κ) :
    ∫ ω, (List.ofFn fun t ↦ wignerMatrix (ξ (c t)) (η (c t)) n ω).prod.trace ∂P =
      ∑ w : Fin k → Fin n with
        ∀ t, w t ≠ w (finRotate k t) → ∃ s ≠ t, c s = c t ∧
          s(w s, w (finRotate k s)) = s(w t, w (finRotate k t)),
        ∫ ω, ∏ t, wignerMatrix (ξ (c t)) (η (c t)) n ω (w t) (w (finRotate k t)) ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  simp_rw [trace_list_ofFn_prod]
  rw [integral_finsetSum _ fun w _ ↦ integrable_fun_prod_of_memLp_card fun t _ ↦ by
    simpa using memLp_wignerMatrix_apply (hξk (c t)) (hηk (c t)) (w t) (w (finRotate k t))]
  refine (Finset.sum_filter_of_ne fun w _ hw t hne ↦ ?_).symm
  by_contra! h
  exact hw (integral_prod_wignerMatrix_family_apply_eq_zero_of_ne
    (fun a ij hij ↦ (hξk a ij hij).aestronglyMeasurable.aemeasurable)
    (fun a i hi ↦ (hηk a i hi).aestronglyMeasurable.aemeasurable) hindep hξ c _ _ hne
    fun s hc hs ↦ by_contra fun hst ↦ h s hst hc hs)

end Family

end TauCeti

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : StrictUpper → Ω → ℂ}
  {η : ℕ → Ω → ℝ}

section SingleEdge

/-- **Trace-word expansion of Wigner moments without diagonal centering.** Let the entries in the
`n × n` corner be independent and in `Lᵏ` (`k ≠ 0`), with centred strictly upper coordinates. Then
the expected trace of `Hₙᵏ` is the sum, over closed walks `w : Fin k → Fin n` with no singleton
nonloop edge, of the expected product of the entries of `Hₙ` along the walk. -/
theorem integral_trace_pow_wignerMatrix_eq_sum_no_singleton_nonloop_edge {k n : ℕ} (hk : k ≠ 0)
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ ij ω ∂P = 0)
    (hξk : ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ ij) k P)
    (hηk : ∀ i < n, MemLp (η i) k P) :
    ∫ ω, (wignerMatrix ξ η n ω ^ k).trace ∂P =
      ∑ w : Fin k → Fin n with
        ∀ t, w t ≠ w (finRotate k t) →
          ∃ s ≠ t, s(w s, w (finRotate k s)) = s(w t, w (finRotate k t)),
        ∫ ω, ∏ t, wignerMatrix ξ η n ω (w t) (w (finRotate k t)) ∂P := by
  have : NeZero k := ⟨hk⟩
  simpa only [List.ofFn_const, List.prod_replicate, true_and, exists_and_left, and_true] using
    integral_trace_list_ofFn_wignerMatrix_eq_sum (ξ := fun _ : Unit ↦ ξ) (η := fun _ ↦ η)
      (iIndepFun_unit_family_of_iIndepFun hindep)
      (fun _ ↦ hξ) (fun _ ↦ hξk) (fun _ ↦ hηk) (fun _ ↦ ())

/-- **Trace-word expansion of Wigner moments.** Let the entries in the `n × n` corner be
independent, centred and in `Lᵏ`, `k ≠ 0`. Then the expected trace of `Hₙᵏ` is the sum, over the
closed walks `w : Fin k → Fin n` that traverse each of their edges `s(w t, w (t + 1))` at least
twice, of the expected product of the entries of `Hₙ` along the walk: the closed walks with an edge
traversed exactly once contribute zero. -/
theorem integral_trace_pow_wignerMatrix {k n : ℕ} (hk : k ≠ 0)
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ξ ij ω ∂P = 0)
    (hη : ∀ i < n, ∫ ω, η i ω ∂P = 0)
    (hξk : ∀ ij : StrictUpper, ij.val.2 < n → MemLp (ξ ij) k P)
    (hηk : ∀ i < n, MemLp (η i) k P) :
    ∫ ω, (wignerMatrix ξ η n ω ^ k).trace ∂P =
      ∑ w : Fin k → Fin n with
        ∀ t, ∃ s ≠ t, s(w s, w (finRotate k s)) = s(w t, w (finRotate k t)),
        ∫ ω, ∏ t, wignerMatrix ξ η n ω (w t) (w (finRotate k t)) ∂P := by
  rw [integral_trace_pow_wignerMatrix_eq_sum_no_singleton_nonloop_edge hk hindep hξ hξk hηk]
  symm
  refine Finset.sum_subset
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun t _ ↦ (Finset.mem_filter.mp hw).2 t⟩)
    fun w _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists, not_and] at hnot
  obtain ⟨t, ht⟩ := hnot
  exact integral_prod_wignerMatrix_apply_eq_zero
    (fun ij hij ↦ (hξk ij hij).aestronglyMeasurable.aemeasurable)
    (fun i hi ↦ (hηk i hi).aestronglyMeasurable.aemeasurable) hindep hξ hη _ _
    fun s hs ↦ by_contra fun hst ↦ ht s hst hs

/-- The coordinate of the `n × n` corner entry array read at an unordered position. -/
private def sym2Index {n : ℕ} :
    Sym2 (Fin n) → {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} :=
  Sym2.lift ⟨entryIndex, fun _ _ ↦ entryIndex_eq_entryIndex_iff.mpr Sym2.eq_swap⟩

private theorem sym2Index_injective {n : ℕ} : Function.Injective (sym2Index (n := n)) := by
  intro x y
  refine Sym2.inductionOn₂ x y fun a b c d h ↦ ?_
  simp only [sym2Index, Sym2.lift_mk] at h
  exact entryIndex_eq_entryIndex_iff.mp h

open Finset in
/-- **Factorization of expected Wigner words.** Let the entries in the `n × n` corner be
independent. Then the expected product of the entries `Hₙ (u s) (v s)` is the product, over the
unordered positions `x` read, of the expected products of the factors read at `x`. No
integrability or centering is assumed. -/
theorem integral_prod_wignerMatrix_apply_eq_prod {ι : Type*} [Fintype ι] {n : ℕ}
    (hξm : ∀ ij : StrictUpper, ij.val.2 < n → AEMeasurable (ξ ij) P)
    (hηm : ∀ i < n, AEMeasurable (η i) P)
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (u v : ι → Fin n) :
    ∫ ω, ∏ s, wignerMatrix ξ η n ω (u s) (v s) ∂P =
      ∏ x ∈ univ.image (fun s ↦ s(u s, v s)),
        ∫ ω, ∏ s with s(u s, v s) = x, wignerMatrix ξ η n ω (u s) (v s) ∂P := by
  classical
  have hfactor := hindep.integral_fun_prod_comp_fiberwise_of_maps_to
    (s := univ) (t := (univ.image fun s ↦ s(u s, v s)).image sym2Index)
    (e := fun s ↦ sym2Index s(u s, v s))
    (fun s _ ↦ mem_image_of_mem _ (mem_image_of_mem _ (mem_univ s)))
    (fun j _ ↦ aemeasurable_cornerEntry hξm hηm j)
    (φ := fun s z ↦ (Real.sqrt n : ℂ)⁻¹ * orientEntry (u s) (v s) z)
    (fun s _ ↦ (measurable_const.mul (measurable_orientEntry _ _)).aestronglyMeasurable)
  refine Eq.trans ?_ (hfactor.trans ?_)
  · simp only [sym2Index, Sym2.lift_mk, wignerMatrix_apply_eq_orientEntry]
  · rw [prod_image fun x _ y _ h ↦ sym2Index_injective h]
    refine prod_congr rfl fun x _ ↦ integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [sym2Index_injective.eq_iff]
    refine prod_congr rfl fun s hs ↦ ?_
    rw [← (mem_filter.mp hs).2]
    simp only [sym2Index, Sym2.lift_mk, wignerMatrix_apply_eq_orientEntry]

open Finset in
/-- **Expected Wigner words reading each position at least twice.** Let the entries in the
`n × n` corner be independent, and let each unordered position read by the family `(u s, v s)`
be read at least twice, the upper and diagonal entries read being almost everywhere measurable.
If the position of each factor `s` is read `d` times and
`∫ ‖Hₙ (u s) (v s)‖ ^ d ≤ b ^ (d - 2) * c`, the expected product of the entries has norm at most
`c ^ e * b ^ (card ι - 2 * e)`, where `e` is the number of distinct unordered positions read. -/
theorem norm_integral_prod_wignerMatrix_apply_le_of_no_singleton_edge {ι : Type*} [Fintype ι]
    {n : ℕ} {b c : ℝ}
    (hindep : iIndepFun
      (fun r : {ij : StrictUpper // ij.val.2 < n} ⊕ {i : ℕ // i < n} ↦
        Sum.elim (fun ij ↦ ξ ij.val) (fun i ω ↦ (η i.val ω : ℂ)) r) P)
    (u v : ι → Fin n)
    (hξm : ∀ s, ∀ ij : StrictUpper, s(ij.val.1, ij.val.2) = s((u s).val, (v s).val) →
      AEMeasurable (ξ ij) P)
    (hηm : ∀ s, u s = v s → AEMeasurable (η (u s).val) P)
    (huv : ∀ t, ∃ s ≠ t, s(u s, v s) = s(u t, v t))
    (hmom : ∀ s, ∫ ω, ‖wignerMatrix ξ η n ω (u s) (v s)‖ ^ #{t | s(u t, v t) = s(u s, v s)} ∂P ≤
      b ^ (#{t | s(u t, v t) = s(u s, v s)} - 2) * c) :
    ‖∫ ω, ∏ s, wignerMatrix ξ η n ω (u s) (v s) ∂P‖ ≤
      c ^ #(univ.image fun s ↦ s(u s, v s)) *
        b ^ (Fintype.card ι - 2 * #(univ.image fun s ↦ s(u s, v s))) := by
  classical
  -- The entry at `(u s, v s)` reads the corner coordinate `entryIndex (u s) (v s)`, and two
  -- entries read the same coordinate exactly when they sit at the same unordered position.
  have hfib (s : ι) : #{t | entryIndex (u t) (v t) = entryIndex (u s) (v s)} =
      #{t | s(u t, v t) = s(u s, v s)} := by
    simp only [entryIndex_eq_entryIndex_iff]
  have hcard : #(univ.image fun s ↦ entryIndex (u s) (v s)) =
      #(univ.image fun s ↦ s(u s, v s)) := by
    rw [← card_image_of_injective _ sym2Index_injective, image_image]
    simp [Function.comp_def, sym2Index]
  have h := hindep.norm_integral_fun_prod_comp_le_of_no_singleton_fiber
    (e := fun s ↦ entryIndex (u s) (v s))
    (fun s ↦ aemeasurable_cornerEntry_entryIndex (hξm s) (hηm s))
    (fun t ↦ by simpa only [entryIndex_eq_entryIndex_iff] using huv t)
    (φ := fun s z ↦ (Real.sqrt n : ℂ)⁻¹ * orientEntry (u s) (v s) z)
    (fun s ↦ (measurable_const.mul (measurable_orientEntry _ _)).aestronglyMeasurable)
    (b := b) (c := c) fun s ↦ ?_
  · simpa only [← wignerMatrix_apply_eq_orientEntry, hcard] using h
  -- Every factor reading the coordinate of `s` has the norm of the entry at `(u s, v s)`.
  rw [hfib s]
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans_le (hmom s)
  rw [← hfib s, ← prod_const]
  refine prod_congr rfl fun t ht ↦ ?_
  have ht := (mem_filter.mp ht).2
  rw [← ht, ← wignerMatrix_apply_eq_orientEntry,
    norm_wignerMatrix_apply_eq_of_mk_eq ω (entryIndex_eq_entryIndex_iff.mp ht)]

end SingleEdge

end TauCeti

open MeasureTheory ProbabilityTheory Matrix Finset
open TauCeti.TreeWalk

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ} {m n : ℕ}

private abbrev DiscoverySteps (v : Fin (2 * m + 1) → Fin n) :=
  ↥({i : Fin (2 * m) | canonicalWalk v i.succ = i.succ} : Finset _)

private noncomputable def discoveryFactor (v : Fin (2 * m + 1) → Fin n)
    (i : DiscoverySteps v) (ω : Ω) : ℝ :=
  ‖wignerMatrix ξ η n ω (v i.val.castSucc) (v i.val.succ)‖ ^ 2

private theorem indep_discoveryFactor (v : Fin (2 * m + 1) → Fin n)
    (hindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P) :
    iIndepFun (discoveryFactor (ξ := ξ) (η := η) v) P :=
  iIndepFun_norm_wignerMatrix_apply_sq_of_ne _ _
    (fun i ↦ ne_of_canonicalWalk_succ_eq v i.val (mem_filter.mp i.property).2)
    (fun i j hij ↦ Subtype.ext (injOn_edge_setOf_canonicalWalk_succ_eq v
      (mem_filter.mp i.property).2 (mem_filter.mp j.property).2 hij)) hindep

private theorem integrable_discoveryFactor (v : Fin (2 * m + 1) → Fin n)
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → Integrable (fun ω ↦ ‖ξ ij ω‖ ^ 2) P)
    (i : DiscoverySteps v) :
    Integrable (discoveryFactor (ξ := ξ) (η := η) v i) P := by
  unfold discoveryFactor
  have hne := ne_of_canonicalWalk_succ_eq v i.val (mem_filter.mp i.property).2
  simp only [norm_wignerMatrix_apply_sq_of_ne _ _ _ hne]
  exact (hξ _ (max_lt (v i.val.castSucc).isLt (v i.val.succ).isLt)).const_mul _

omit [MeasurableSpace Ω] in
private theorem prod_path_eq_prod_discoveryFactor (v : Fin (2 * m + 1) → Fin n)
    (hclosed : v (Fin.last (2 * m)) = v 0) (hv : #(univ.image v) = m + 1)
    (he : ∀ i : Fin (2 * m),
      #{j : Fin (2 * m) | s(v j.castSucc, v j.succ) = s(v i.castSucc, v i.succ)} = 2)
    (ω : Ω) :
    ∏ i : Fin (2 * m), wignerMatrix ξ η n ω (v i.castSucc) (v i.succ) =
      ((∏ i : DiscoverySteps v, discoveryFactor (ξ := ξ) (η := η) v i ω : ℝ) : ℂ) := by
  rw [prod_path_eq_prod_up_mul_reverse v hclosed hv he
    (fun i j ↦ wignerMatrix ξ η n ω i j)]
  unfold discoveryFactor DiscoverySteps
  rw [Complex.ofReal_prod, Finset.prod_coe_sort _
    (fun i : Fin (2 * m) ↦ ((‖wignerMatrix ξ η n ω (v i.castSucc) (v i.succ)‖ ^ 2 : ℝ) : ℂ))]
  apply prod_congr rfl
  intro i _
  rw [← (wignerMatrix_isHermitian ξ η ω n).apply (v i.succ) (v i.castSucc)]
  rw [Complex.ofReal_pow]
  exact Complex.mul_conj' _

/-- A double-traversal tree word is integrable when the upper entries in the `n × n` corner are
independent and their squared absolute values are integrable. The diagonal entries may be
arbitrary. -/
theorem integrable_prod_wignerMatrix_apply_path
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → Integrable (fun ω ↦ ‖ξ ij ω‖ ^ 2) P)
    (hindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P)
    (v : Fin (2 * m + 1) → Fin n) (hclosed : v (Fin.last (2 * m)) = v 0)
    (hv : #(univ.image v) = m + 1)
    (he : ∀ i : Fin (2 * m),
      #{j : Fin (2 * m) | s(v j.castSucc, v j.succ) = s(v i.castSucc, v i.succ)} = 2) :
    Integrable (fun ω ↦ ∏ i : Fin (2 * m),
      wignerMatrix ξ η n ω (v i.castSucc) (v i.succ)) P := by
  have hint := (indep_discoveryFactor (η := η) v hindep).integrable_fun_prod
    (integrable_discoveryFactor v hξ)
  exact hint.ofReal.congr (.of_forall fun ω ↦
    (prod_path_eq_prod_discoveryFactor v hclosed hv he ω).symm)

/-- The expected product along a double-traversal tree path is the product of the second
absolute moments at its discovery steps whenever the upper entries in the `n × n` corner are
independent and have almost-everywhere strongly measurable squared norms. No centering, identical
distribution, or diagonal assumption is needed. -/
theorem integral_prod_wignerMatrix_apply_path
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → AEStronglyMeasurable (fun ω ↦ ‖ξ ij ω‖ ^ 2) P)
    (hindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P)
    (v : Fin (2 * m + 1) → Fin n) (hclosed : v (Fin.last (2 * m)) = v 0)
    (hv : #(univ.image v) = m + 1)
    (he : ∀ i : Fin (2 * m),
      #{j : Fin (2 * m) | s(v j.castSucc, v j.succ) = s(v i.castSucc, v i.succ)} = 2) :
    ∫ ω, ∏ i : Fin (2 * m), wignerMatrix ξ η n ω (v i.castSucc) (v i.succ) ∂P =
      ((∏ i : Fin (2 * m) with canonicalWalk v i.succ = i.succ,
        ∫ ω, ‖wignerMatrix ξ η n ω (v i.castSucc) (v i.succ)‖ ^ 2 ∂P : ℝ) : ℂ) := by
  rw [integral_congr_ae (.of_forall (prod_path_eq_prod_discoveryFactor v hclosed hv he)),
    integral_complex_ofReal]
  rw [(indep_discoveryFactor (η := η) v hindep).integral_fun_prod_eq_prod_integral
    (fun i ↦ by
      unfold discoveryFactor
      have hne := ne_of_canonicalWalk_succ_eq v i.val (mem_filter.mp i.property).2
      simp only [norm_wignerMatrix_apply_sq_of_ne _ _ _ hne]
      exact (hξ _ (max_lt (v i.val.castSucc).isLt (v i.val.succ).isLt)).const_mul _)]
  unfold discoveryFactor DiscoverySteps
  rw [Finset.prod_coe_sort _ (fun i : Fin (2 * m) ↦
    ∫ ω, ‖wignerMatrix ξ η n ω (v i.castSucc) (v i.succ)‖ ^ 2 ∂P)]

/-- Along any closed double-traversal tree path `v : Fin (2 * m + 1) → Fin n`, the expected product
of Wigner entries equals `((n : ℂ)⁻¹ * s) ^ m` whenever the strictly upper coordinates `ξ` in the
`n × n` corner are independent, have almost-everywhere strongly measurable squared norms, and have
common second absolute moment `s`. The zero-step path (`m = 0`) contributes `1`, and neither
centering nor any assumption on the diagonal entries `η` is needed. -/
theorem integral_prod_wignerMatrix_apply_path_of_integral_norm_sq_eq {s : ℝ}
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → AEStronglyMeasurable (fun ω ↦ ‖ξ ij ω‖ ^ 2) P)
    (hξindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P)
    (hξsq : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = s)
    (v : Fin (2 * m + 1) → Fin n) (hclosed : v (Fin.last (2 * m)) = v 0)
    (hv : #(univ.image v) = m + 1)
    (he : ∀ i : Fin (2 * m),
      #{j : Fin (2 * m) | s(v j.castSucc, v j.succ) = s(v i.castSucc, v i.succ)} = 2) :
    ∫ ω, ∏ i : Fin (2 * m), wignerMatrix ξ η n ω (v i.castSucc) (v i.succ) ∂P =
      ((n : ℂ)⁻¹ * s) ^ m := by
  rw [integral_prod_wignerMatrix_apply_path (η := η) hξ hξindep v hclosed hv he]
  have hterm (i : Fin (2 * m)) (hi : i ∈
      ({i : Fin (2 * m) | canonicalWalk v i.succ = i.succ} : Finset _)) :
      ∫ ω, ‖wignerMatrix ξ η n ω (v i.castSucc) (v i.succ)‖ ^ 2 ∂P = (n : ℝ)⁻¹ * s := by
    have hne := ne_of_canonicalWalk_succ_eq v i (mem_filter.mp hi).2
    simp only [norm_wignerMatrix_apply_sq_of_ne _ _ _ hne, integral_const_mul]
    rw [hξsq _ (max_lt (v i.castSucc).isLt (v i.succ).isLt)]
  rw [prod_congr rfl hterm, prod_const, card_filter_canonicalWalk_succ_eq, hv,
    Nat.add_sub_cancel]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- With independent upper entries in the `n × n` corner having unit second absolute moments, every
double-traversal tree path of length `2 * m` has expected entry product `n⁻ᵐ`. The zero-step path
contributes `1`. -/
theorem integral_prod_wignerMatrix_apply_path_of_integral_norm_sq_eq_one
    (hindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P)
    (hsecond : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = 1)
    (v : Fin (2 * m + 1) → Fin n) (hclosed : v (Fin.last (2 * m)) = v 0)
    (hv : #(univ.image v) = m + 1)
    (he : ∀ i : Fin (2 * m),
      #{j : Fin (2 * m) | s(v j.castSucc, v j.succ) = s(v i.castSucc, v i.succ)} = 2) :
    ∫ ω, ∏ i : Fin (2 * m), wignerMatrix ξ η n ω (v i.castSucc) (v i.succ) ∂P =
      (n : ℂ)⁻¹ ^ m := by
  simpa using integral_prod_wignerMatrix_apply_path_of_integral_norm_sq_eq (η := η)
    (fun ij hij ↦ (integrable_of_integral_eq_one (hsecond ij hij)).aestronglyMeasurable)
    hindep hsecond v hclosed hv he

/-- A leading cyclic Wigner word is integrable when the upper entries in the `n × n` corner are
independent and their squared absolute values are integrable. The diagonal entries may be
arbitrary. -/
theorem integrable_prod_wignerMatrix_apply_leading
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → Integrable (fun ω ↦ ‖ξ ij ω‖ ^ 2) P)
    (hindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P)
    (w : Fin (2 * m) → Fin n)
    (h : ∀ i, ∃ j ≠ i,
      s(w j, w (finRotate (2 * m) j)) = s(w i, w (finRotate (2 * m) i)))
    (hv : #(univ.image w) = m + 1) :
    Integrable (fun ω ↦ ∏ i,
      wignerMatrix ξ η n ω (w i) (w (finRotate (2 * m) i))) P := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hv
  have := NeZero.mk hm
  have hp := integrable_prod_wignerMatrix_apply_path
    (η := η) hξ hindep (cyclicPath w) (by simp) (by simpa using hv)
    (card_edge_fiber_cyclicPath w h hv)
  simpa only [cyclicPath_castSucc, cyclicPath_succ] using hp

/-- The expected product along a leading cyclic Wigner word is the product of the second
absolute moments at its discovery steps. Only measurability of the squared upper entries and
independence in the `n × n` corner are required; the diagonal entries may be arbitrary. -/
theorem integral_prod_wignerMatrix_apply_leading [NeZero m]
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → AEStronglyMeasurable (fun ω ↦ ‖ξ ij ω‖ ^ 2) P)
    (hindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P)
    (w : Fin (2 * m) → Fin n)
    (h : ∀ i, ∃ j ≠ i,
      s(w j, w (finRotate (2 * m) j)) = s(w i, w (finRotate (2 * m) i)))
    (hv : #(univ.image w) = m + 1) :
    ∫ ω, ∏ i, wignerMatrix ξ η n ω (w i) (w (finRotate (2 * m) i)) ∂P =
      ((∏ i : Fin (2 * m) with canonicalWalk (cyclicPath w) i.succ = i.succ,
        ∫ ω, ‖wignerMatrix ξ η n ω (w i) (w (finRotate (2 * m) i))‖ ^ 2 ∂P : ℝ) : ℂ) := by
  simpa only [cyclicPath_castSucc, cyclicPath_succ] using
    integral_prod_wignerMatrix_apply_path (η := η) hξ hindep (cyclicPath w)
      (by simp) (by simpa using hv) (card_edge_fiber_cyclicPath w h hv)

/-- Along any leading cyclic word `w : Fin (2 * m) → Fin n`, the expected product of Wigner entries
equals `((n : ℂ)⁻¹ * s) ^ m` whenever the strictly upper coordinates `ξ` in the `n × n` corner are
independent, have almost-everywhere strongly measurable squared norms, and have common second
absolute moment `s`. Neither centering nor any assumption on the diagonal entries `η` is needed,
because leading words have no self-loops. -/
theorem integral_prod_wignerMatrix_apply_leading_of_integral_norm_sq_eq {s : ℝ}
    (hξ : ∀ ij : StrictUpper, ij.val.2 < n → AEStronglyMeasurable (fun ω ↦ ‖ξ ij ω‖ ^ 2) P)
    (hξindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P)
    (hξsq : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = s)
    (w : Fin (2 * m) → Fin n)
    (h : ∀ t, ∃ r ≠ t, s(w r, w (finRotate (2 * m) r)) = s(w t, w (finRotate (2 * m) t)))
    (hv : #(univ.image w) = m + 1) :
    ∫ ω, ∏ t, wignerMatrix ξ η n ω (w t) (w (finRotate (2 * m) t)) ∂P =
      ((n : ℂ)⁻¹ * s) ^ m := by
  have : NeZero m := ⟨by rintro rfl; simp at hv⟩
  simpa only [cyclicPath_castSucc, cyclicPath_succ] using
    integral_prod_wignerMatrix_apply_path_of_integral_norm_sq_eq (η := η) hξ hξindep hξsq
      (cyclicPath w) (by simp) (by simpa using hv) (card_edge_fiber_cyclicPath w h hv)

/-- **Leading Wigner words.** A cyclic word of length `2 * m`, with no singleton unordered
edge and `m + 1` distinct vertices, contributes exactly `n⁻ᵐ` to the expected trace.
Only independence and unit second absolute moments of the upper entries in the `n × n` corner are
required; centering, higher moments, and all conditions on the diagonal are unnecessary here. -/
theorem integral_prod_wignerMatrix_apply_leading_of_integral_norm_sq_eq_one
    (hindep : iIndepFun (fun ij : {ij : StrictUpper // ij.val.2 < n} ↦ ξ ij.val) P)
    (hsecond : ∀ ij : StrictUpper, ij.val.2 < n → ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = 1)
    (w : Fin (2 * m) → Fin n)
    (h : ∀ i, ∃ j ≠ i,
      s(w j, w (finRotate (2 * m) j)) = s(w i, w (finRotate (2 * m) i)))
    (hv : #(univ.image w) = m + 1) :
    ∫ ω, ∏ i, wignerMatrix ξ η n ω (w i) (w (finRotate (2 * m) i)) ∂P =
      (n : ℂ)⁻¹ ^ m := by
  simpa using integral_prod_wignerMatrix_apply_leading_of_integral_norm_sq_eq (η := η)
    (fun ij hij ↦ (integrable_of_integral_eq_one (hsecond ij hij)).aestronglyMeasurable)
    hindep hsecond w h hv

end TauCeti
