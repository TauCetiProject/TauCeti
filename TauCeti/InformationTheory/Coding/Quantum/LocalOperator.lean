/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.InformationTheory.Coding.Quantum.Distance
import TauCeti.Data.Finset.Update

/-!
# Operators acting on a set of qubits

For a register of qubits indexed by a finite type `ι` and a set `A : Finset ι` of qubits, an
operator `x` on the qubits of `A` embeds into the whole register via the full-lattice inclusion
`TauCeti.QuantumSpin.inclusionUniv (R := ℂ) (S := ZMod 2) A x = x ⊗ 1`: it acts as `x` on the
qubits of `A` and as the identity on the others. Its entry in row `s` and column `t` is
`x (s|_A) (t|_A)` when the configurations `s` and `t` agree outside `A`, and `0` otherwise
(`TauCeti.QuantumSpin.inclusionUniv_apply`). As a unital ⋆-algebra homomorphism it is compatible
with the inclusions between regions (`TauCeti.QuantumSpin.inclusionUniv_inclusion`), and
splitting a configuration into its restrictions to `A` and to the complement of `A` turns it into
the Kronecker product `x ⊗ₖ 1` (`TauCeti.QuantumSpin.reindex_inclusionUniv`), the form used by
the partial traces.

The main result is the locality of the Pauli basis: the operators acting only on `A` are exactly
the linear combinations of the Pauli operators `X(a) Z(b)` with `a` and `b` vanishing outside `A`
(`TauCeti.QuantumSpin.range_inclusionUniv_eq_span_pauliOp`). The Pauli operator of the labels
`(a|_A, b|_A)` on the qubits of `A` is sent to `X(a) Z(b)`
(`TauCeti.QuantumSpin.inclusionUniv_pauliOp`), and the Pauli operators on the qubits of `A` span
all the operators on them.

Since such Pauli operators have weight at most `|A|`, a code that detects every Pauli error of
weight at most `t` detects every operator acting on at most `t` qubits
(`Submodule.DetectsUpTo.isDetectable_inclusionUniv`), and a code that corrects every Pauli error of
weight at most `t` corrects every family of operators each acting on at most `t` qubits
(`Submodule.isCorrectable_inclusionUniv_of_isCorrectable_pauliOp`). This is how statements about the
Pauli errors of bounded weight apply to arbitrary errors on few qubits.

## Main statements

* `TauCeti.QuantumSpin.inclusionUniv_pauliOp`: a Pauli operator whose labels vanish outside `A` is
  the image under `inclusionUniv A` of the Pauli operator of the restricted labels.
* `TauCeti.QuantumSpin.range_inclusionUniv_eq_span_pauliOp`: the operators acting only on `A` are
  the linear combinations of the Pauli operators supported in `A`.
* `Submodule.DetectsUpTo.isDetectable_inclusionUniv`: detecting the Pauli errors of weight at most
  `t` implies detecting every operator acting on at most `t` qubits.
* `Submodule.isCorrectable_inclusionUniv_of_isCorrectable_pauliOp`: correcting the Pauli errors of
  weight at most `t` implies correcting every family of operators each acting on at most `t`
  qubits.

## References

* A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, *Quantum error correction via codes
  over GF(4)*, IEEE Transactions on Information Theory 44 (1998), §2, p. 3; arXiv:quant-ph/9608006.
* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), Theorem 2, p. 4;
  arXiv:0904.2557.
-/

public section

open Matrix

namespace TauCeti.QuantumSpin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Pauli operator `X(a) Z(b)` whose labels vanish outside `A` is the operator `x ⊗ 1` for `x`
the Pauli operator `X(a|_A) Z(b|_A)` on the qubits of `A`. -/
theorem inclusionUniv_pauliOp {A : Finset ι} {a b : ι → ZMod 2} (ha : ∀ i ∉ A, a i = 0)
    (hb : ∀ i ∉ A, b i = 0) :
    inclusionUniv (R := ℂ) (S := ZMod 2) A (pauliOp (A.restrict a) (A.restrict b)) =
      pauliOp a b := by
  ext s t
  have hdot : A.restrict b ⬝ᵥ A.restrict t = b ⬝ᵥ t := by
    simp only [dotProduct, Finset.restrict]
    rw [Finset.sum_coe_sort A fun i ↦ b i * t i]
    exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [hb i hi]
  have hcond : ((∀ i ∉ A, s i = t i) ∧ A.restrict s = A.restrict t + A.restrict a) ↔
      s = t + a := by
    refine ⟨fun ⟨hoff, hA⟩ ↦ funext fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ A
      · simpa using congr_fun hA ⟨i, hi⟩
      · simp [hoff i hi, ha i hi]
    · rintro rfl
      exact ⟨fun i hi ↦ by simp [ha i hi], rfl⟩
  rw [inclusionUniv_apply, pauliOp_apply, pauliOp_apply, ← ite_and, hdot]
  exact if_congr hcond rfl rfl

/-- The operators `x ⊗ 1` acting only on the qubits of `A` are exactly the linear combinations of
the Pauli operators `X(a) Z(b)` whose labels `a` and `b` vanish outside `A`. -/
theorem range_inclusionUniv_eq_span_pauliOp (A : Finset ι) :
    Set.range (inclusionUniv (R := ℂ) (S := ZMod 2) A) = Submodule.span ℂ
      ((fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) ''
        {v | ∀ i ∉ A, v.1 i = 0 ∧ v.2 i = 0}) := by
  have hgen : Set.range (fun v : (A → ZMod 2) × (A → ZMod 2) ↦
        inclusionUniv (R := ℂ) (S := ZMod 2) A (pauliOp v.1 v.2)) =
      (fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) ''
        {v | ∀ i ∉ A, v.1 i = 0 ∧ v.2 i = 0} := by
    ext M
    constructor
    · rintro ⟨v, rfl⟩
      have h0 (c : A → ZMod 2) : ∀ i ∉ A, Function.updateFinset (0 : ι → ZMod 2) A c i = 0 :=
        fun i hi ↦ Function.updateFinset_apply_of_notMem hi
      refine ⟨(Function.updateFinset (0 : ι → ZMod 2) A v.1, Function.updateFinset 0 A v.2),
        fun i hi ↦ ⟨h0 _ i hi, h0 _ i hi⟩, ?_⟩
      simp only [← inclusionUniv_pauliOp (h0 v.1) (h0 v.2), Function.restrict_updateFinset]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(A.restrict v.1, A.restrict v.2),
        inclusionUniv_pauliOp (fun i hi ↦ (hv i hi).1) fun i hi ↦ (hv i hi).2⟩
  have hmap := Submodule.map_span (inclusionUniv (R := ℂ) (S := ZMod 2) A).toAlgHom.toLinearMap
    (Set.range fun v : (A → ZMod 2) × (A → ZMod 2) ↦ pauliOp v.1 v.2)
  rw [span_pauliOp_eq_top, ← LinearMap.range_eq_map, ← Set.range_comp] at hmap
  rw [← hgen]
  exact (LinearMap.coe_range _).symm.trans (congrArg SetLike.coe hmap)

/-- An operator acting only on the qubits of `A` is a linear combination of the Pauli operators
`X(a) Z(b)` whose labels `a` and `b` vanish outside `A`. -/
theorem inclusionUniv_mem_span_pauliOp (A : Finset ι) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    inclusionUniv (R := ℂ) (S := ZMod 2) A x ∈ Submodule.span ℂ
      ((fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) ''
        {v | ∀ i ∉ A, v.1 i = 0 ∧ v.2 i = 0}) := by
  rw [← SetLike.mem_coe, ← range_inclusionUniv_eq_span_pauliOp]
  exact Set.mem_range_self x

end TauCeti.QuantumSpin

namespace Submodule

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {t : ℕ}

/-- A code that detects every Pauli error of weight at most `t` detects every operator acting only
on a set of at most `t` qubits. -/
theorem DetectsUpTo.isDetectable_inclusionUniv (hQ : Q.DetectsUpTo t) {A : Finset ι}
    (hA : A.card ≤ t) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    Q.IsDetectable (TauCeti.QuantumSpin.inclusionUniv (R := ℂ) (S := ZMod 2) A x) := by
  refine mem_detectableOperators.1 <|
    (span_le (p := Q.detectableOperators)).2 ?_
      (TauCeti.QuantumSpin.inclusionUniv_mem_span_pauliOp A x)
  rintro _ ⟨v, hv, rfl⟩
  exact mem_detectableOperators.2 <|
    detectsUpTo_iff.1 hQ v.1 v.2 ((TauCeti.pauliWeight_le_card_of_forall_notMem hv).trans hA)

/-- A code that corrects every Pauli error of weight at most `t` corrects every family of operators
each acting only on a set of at most `t` qubits. -/
theorem isCorrectable_inclusionUniv_of_isCorrectable_pauliOp
    (hQ : Q.IsCorrectable
      (fun v : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} ↦
        TauCeti.pauliOp v.val.1 v.val.2))
    {A : κ → Finset ι} (hA : ∀ k, (A k).card ≤ t)
    (x : ∀ k, Matrix (A k → ZMod 2) (A k → ZMod 2) ℂ) :
    Q.IsCorrectable fun k ↦
      TauCeti.QuantumSpin.inclusionUniv (R := ℂ) (S := ZMod 2) (A k) (x k) := by
  rw [isCorrectable_pauliOp_iff] at hQ
  refine isCorrectable_iff_isDetectable.2 fun k l ↦ ?_
  have hcard : (A k ∪ A l).card ≤ 2 * t :=
    (Finset.card_union_le _ _).trans (by have := hA k; have := hA l; omega)
  rw [← star_eq_conjTranspose, ← map_star,
    ← TauCeti.QuantumSpin.inclusionUniv_inclusion (Finset.subset_union_left : A k ⊆ A k ∪ A l),
    ← TauCeti.QuantumSpin.inclusionUniv_inclusion (Finset.subset_union_right : A l ⊆ A k ∪ A l),
    ← map_mul]
  exact hQ.isDetectable_inclusionUniv hcard _

end Submodule
